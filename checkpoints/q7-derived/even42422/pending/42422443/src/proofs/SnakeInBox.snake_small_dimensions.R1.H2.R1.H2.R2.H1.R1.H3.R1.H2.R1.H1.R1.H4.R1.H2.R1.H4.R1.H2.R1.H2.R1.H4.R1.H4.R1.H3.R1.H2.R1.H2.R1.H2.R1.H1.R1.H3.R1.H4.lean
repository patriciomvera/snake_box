import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33663 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 129753513033766) (lf 57349)) (node (lf 1318945) (lf 1008911880586788928) (lf 1318945) (lf 1318945)) (node (lf 12322848423038629232654) (lf 116559507521576) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726059) (lf 12818546724) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740061028098951421956) (lf 3490139) (lf 107759924904004) (lf 9740061028098951421956)) (node (lf 128104447402121) (lf 1135039058432458864) (lf 128104447402121) (lf 128104447402121)) (node (lf 14497259716) (lf 9298023799943902789678) (lf 14497259716) (lf 14497259716)) (node (lf 17248952553) (lf 122608835002438) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 94568939282476) (lf 13892706443) (lf 13892706443)) (node (lf 16577388695) (lf 7822194189957278826520) (lf 16577388695) (lf 16577388695)) (node (lf 1126021967331868826) (lf 8855446067257749012544) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255266875) (lf 8560235080896750436360) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330573015638421438472) (lf 864783498371137576) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1441222253865320480) (lf 9150368772665060474908) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047258149) (lf 1004393985495842824) (lf 7047258149) (lf 7047258149)) (node (lf 17249018081) (lf 11408850964) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3391803) (lf 11409457194) (lf 1204363)) (node (lf 15100813465) (lf 14631067738) (lf 15100813465) (lf 15100813465)) (node (lf 16175079569) (lf 9298167911833444024360) (lf 16175079569) (lf 16175079569)) (node (lf 13429788193594314407980) (lf 1062972118746890278) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5033271307) (lf 3228003) (lf 1062968266563747928) (lf 5033271307)) (node (lf 129204361715851) (lf 8264898028930557345808) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116164759) (lf 9150666020136072118318) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724936103172250681444) (lf 1062977062656868447) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731940489) (lf 13087408144) (lf 9731940489) (lf 9731940489)) (node (lf 16711688361) (lf 9297996766251510611992) (lf 16711688361) (lf 16711688361)) (node (lf 12839492374438441811996) (lf 138552693194836) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366109) (lf 9395535884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 963864889196724268) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 131951865233436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 1004393985764278284) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 972892974139195412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 118760409858116) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 963883583041880142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8043744303020015894674) (lf 7896071249239915102252) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211047) (lf 753727) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3408241) (lf 15944059559941) (lf 15944059559941)) (node (lf 129753983303820) (lf 131951059927056) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526963769369) (lf 8855301948771138011194) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130775) (lf 74774575480840) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 927831143637172248) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953542813) (lf 8855392002071987912728) (lf 12953542813) (lf 12953542813)) (node (lf 12987084341976450695200) (lf 8043735292514105196622) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909375) (lf 8560054939110678544396) (lf 909375) (lf 909375))) (node (node (lf 51129505521677) (lf 864791194952532022) (lf 51129505521677) (lf 51129505521677)) (node (lf 118211393151111) (lf 9150666010240467468316) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642341) (lf 1062972117002059788) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 13288128548) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 14093615186) (lf 13355835527)) (node (lf 100617059360903) (lf 1008923975214694486) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672078421) (lf 9298113870836938735660) (lf 64327672078421) (lf 64327672078421)) (node (lf 16040911023) (lf 127556167467058) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119757) (lf 3187075) (lf 11611119757) (lf 11611119757)) (node (lf 8781505959233624260750) (lf 8855139800492854706200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1117012018962530456) (lf 131954281152576) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 136905775456473) (lf 118756383326216) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642899) (lf 13087506460) (lf 14429642899) (lf 14429642899)) (node (lf 2072733) (lf 7084306414808068325404) (lf 2072733) (lf 2072733)) (node (lf 1876131) (lf 9298140915524447191126) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 945832895347048460) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778263) (lf 1008908582051905594) (lf 778263) (lf 778263)) (node (lf 14698504331) (lf 100066832859176) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579048063144) (lf 129749620613140) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473695) (lf 1044953867785797668) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 1044926379995136038) (lf 155659)) (node (lf 6509830173) (lf 1116998271643877440) (lf 6509830173) (lf 6509830173)) (node (lf 16040714439) (lf 131952670539816) (lf 16040714439) (lf 16040714439)) (node (lf 16846250155) (lf 14966226980) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122371432581) (lf 3293533) (lf 972886377337913414) (lf 84122371432581)) (node (lf 32438747504683) (lf 83572547584016) (lf 32438747504683) (lf 32438747504683)) (node (lf 65426780905495) (lf 119858445107246) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679251) (lf 115455097012306) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 117658683621443) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499289) (lf 9297933715856727310360) (lf 1499289) (lf 1499289)) (node (lf 68725987057755) (lf 116562057658446) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 1044909887320719368) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805780617) (lf 13087604776) (lf 10805780617) (lf 10805780617)) (node (lf 565315) (lf 9150422815860589019164) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9127583752) (lf 7852564549) (lf 7852564549)) (node (lf 9482761497348356702400) (lf 13556596756) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597587) (lf 3522875) (lf 8707908131370195288106) (lf 1597587)) (node (lf 8265006124671490523280) (lf 16107044899) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 50033483997203) (lf 7822203208151649861676) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980484331) (lf 1004413778987139114) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033517067) (lf 3178857) (lf 1062977062656868444) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 94567664025616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798002144061472918) (lf 8855301946572114755638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172250566740) (lf 76974940848136) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1204243) (lf 963859940119330832) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 9150449835259330035736) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 136353804124246) (lf 778327) (lf 778327)) (node (lf 14020088513050675347548) (lf 1044912086343516172) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550643867) (lf 1080958479508570156) (lf 12550643867) (lf 12550643867)) (node (lf 15369543813) (lf 8043735265026314502172) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 12818939916) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 7785381908) (lf 3195149) (lf 3195149)))) (node (node (node (lf 107761535877253) (lf 3211591) (lf 13154287684) (lf 107761535877253)) (node (lf 30239724216359) (lf 1080977173353726030) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 9298023798844391161900) (lf 1744981) (lf 1744981)) (node (lf 7449960495) (lf 15570821224) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594852390) (lf 8265096187314162008080) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 136903762043093) (lf 136351925076026) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781943) (lf 74772964999176) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187332) (lf 963877532842246168) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2072763) (lf 9298122867041077215256) (lf 2072763) (lf 2072763)) (node (lf 1153045214564909216) (lf 9298122896727891165262) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105583) (lf 111060070252556) (lf 2105583) (lf 2105583))) (node (node (lf 10478164982626875817996) (lf 954870335600754742) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575395639430) (lf 6862963506918730334248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 1564692) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326229) (lf 753700) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 127557845188696) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 1117010368419266646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327403610133) (lf 9150593961442522431532) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946281) (lf 909834883244310596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 3416479) (lf 3154255887) (lf 3154255887)) (node (lf 11289668611578869858322) (lf 6862945483724127797272) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398278219) (lf 8265069192104676802624) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018089) (lf 9127755784) (lf 17249018089) (lf 17249018089))) (node (node (lf 7896026202252887867526) (lf 963877533110681628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516155) (lf 8043537106642709839900) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 9150593986731289870426) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 972854493111320588) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 1319055) (lf 1319055)) (node (lf 1663117) (lf 102265856147496) (lf 1663117) (lf 1663117)) (node (lf 1117024664621449384) (lf 122606955348004) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195173) (lf 129749620588580) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 107763548586026) (lf 1138821)) (node (lf 4362346513) (lf 13825761358) (lf 4362346513) (lf 4362346513)) (node (lf 1974479) (lf 7896161319033439420456) (lf 1974479) (lf 1974479)) (node (lf 68727060930667) (lf 1004410480183771174) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6198790635083801870468) (lf 3408225) (lf 8560262138778398425162) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 6198808649475800924176) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215052822) (lf 9150512897748741242926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315731) (lf 122609640308818) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 878285499884830736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711606425) (lf 7895990173451506008088) (lf 16711606425) (lf 16711606425)) (node (lf 68725718605853) (lf 131955220676686) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 76968230027276) (lf 16846250203) (lf 16846250203))) (node (node (lf 972865490711134344) (lf 1134999476013858856) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1614019) (lf 8265006121918684200988) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1004410478170505224) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 15570108436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 14496235570) (lf 1409359877)) (node (lf 352291) (lf 16644333688) (lf 352291) (lf 352291)) (node (lf 120410953392339) (lf 100067101294636) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104396091565) (lf 13154902084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 105562780467216) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526426882133) (lf 131953610063926) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 8559919828922833928200) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 1134996725959720976) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957843482) (lf 119856968712216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827031) (lf 136354072559706) (lf 1827031) (lf 1827031)) (node (lf 140754468946156) (lf 91268860657676) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12550627467) (lf 11678277678) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 9298113862040845713436) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 122604942147596) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 972868784883023908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 129755660517446) (lf 4764803079)) (node (lf 30239724199943) (lf 981901277938794580) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933972369429) (lf 119858310889516) (lf 48933972369429) (lf 48933972369429)) (node (lf 110620845065368920025317422) (lf 15839518828) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95117487743115) (lf 3309941) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 9298167898639304491024) (lf 96218744414351) (lf 96218744414351)) (node (lf 136903762043033) (lf 9298167921729048674362) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440393833) (lf 91268592222216) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 1116999920173121560) (lf 3691192343) (lf 3691192343)) (node (lf 1581229) (lf 8855446045267516456984) (lf 1581229) (lf 1581229)) (node (lf 876647) (lf 8855419056655101018196) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 127552744914956) (lf 2056431) (lf 2056431))) (node (node (lf 10805813389) (lf 1135007172595253302) (lf 10805813389) (lf 10805813389)) (node (lf 12175328519692063694914) (lf 7822194198753371848744) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803303) (lf 122608700391444) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244315) (lf 6174425124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 15838576732) (lf 13745036271621)) (node (lf 22542605918217) (lf 1008926176385433690) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135043605) (lf 7822239238048180518958) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657395039200723052) (lf 1062957271447494724) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154239495) (lf 3383707) (lf 3154239495) (lf 3154239495)) (node (lf 30239992635415) (lf 7895963151853741735960) (lf 30239992635415) (lf 30239992635415)) (node (lf 104575551798932480008470554) (lf 8265096213702441074752) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 882780299929878536) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346057) (lf 1008913529384468508) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564859) (lf 94568469331996) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 9298240000213807661152) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 1062926485658894348) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 13087801408) (lf 1269903) (lf 1269903)) (node (lf 1941701) (lf 9150422822457658785832) (lf 1941701) (lf 1941701)) (node (lf 7315742795) (lf 1826852) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 129750157590564) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 118758665027626) (lf 1138823)) (node (lf 10805813393) (lf 14227767363) (lf 10805813393) (lf 10805813393)) (node (lf 16174932113) (lf 8265105207707556298792) (lf 16174932113) (lf 16174932113)) (node (lf 68727060930605) (lf 1004421475300212774) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 756688309946753158) (lf 3514795) (lf 8560262143176444936274) (lf 756688309946753158)) (node (lf 96218878664843) (lf 8855139796094808195088) (lf 96218878664843) (lf 96218878664843)) (node (lf 135804250415303) (lf 8265105211006091182126) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867109) (lf 122610042962008) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224996691971768328) (lf 819744752043212816) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1384601) (lf 100065759117336) (lf 1384601) (lf 1384601)) (node (lf 68725718556701) (lf 119860995244116) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 945832893064839180) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 11544059948) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 116558702215196) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1062924286098661384) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 945863679390810132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 950322) (lf 2483134469)) (node (lf 24741763391493) (lf 16912449603) (lf 24741763391493) (lf 24741763391493)) (node (lf 120410819158163) (lf 8264979109117012951084) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980484269) (lf 14966898758) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624500363) (lf 3342701) (lf 13624500363) (lf 13624500363)) (node (lf 11611234445) (lf 116557896908816) (lf 11611234445) (lf 11611234445)) (node (lf 66526426882073) (lf 9150666024534118629430) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798647) (lf 9126969352) (lf 7986798647) (lf 7986798647))) (node (node (lf 115459056910483) (lf 837759151089598488) (lf 115459056910483) (lf 115459056910483)) (node (lf 16845856923) (lf 138548666662936) (lf 16845856923) (lf 16845856923)) (node (lf 53332555800609) (lf 138553498501216) (lf 53332555800609) (lf 53332555800609)) (node (lf 1007727) (lf 747674511742386188) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 1080971124630487086) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 9298140883638609985564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1004418175020449804) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 882798990016725028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 127556905664586) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 1117009268907638868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158341) (lf 138550008840236) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194287) (lf 122608700391474) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 7084252369413516525592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136904298930329) (lf 116561118134336) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643749955258445950943320) (lf 9127215112) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10268893319) (lf 819744752848519196) (lf 10268893319) (lf 10268893319)) (node (lf 16980123821) (lf 9298239960631389061144) (lf 16980123821) (lf 16980123821)) (node (lf 1892581) (lf 9150593983432754987092) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 7969903243938975268876) (lf 2023647) (lf 2023647))) (node (node (lf 270351) (lf 927848738104918074) (lf 270351) (lf 270351)) (node (lf 99740291233317385788735498) (lf 9150359772062875484200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388457) (lf 122609640030228) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490077) (lf 107759924707364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3211609) (lf 15838642284) (lf 9739988966106397196292)) (node (lf 1333122667058085924) (lf 1117015863829921888) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 118761551708356) (lf 7822284274044454305838) (lf 118761551708356) (lf 118761551708356)) (node (lf 16175194349) (lf 1004421477447696454) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 11437512784544503578646) (lf 6420241640352802766872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 8855401031261475225664) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 909801897694150664) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330320810210796666888) (lf 774711497837576227) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 175926223028256) (lf 9297933718055750565916) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 1564767) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 118753161674772) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564823) (lf 954868679756505152) (lf 1564823) (lf 1564823)) (node (lf 129755929673868) (lf 8265006128515753967656) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255266859) (lf 111057050353700) (lf 8255266859) (lf 8255266859)) (node (lf 3424553) (lf 108862791794726) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 11141021734) (lf 90117)) (node (lf 2214830105) (lf 1080969471201902627) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339945998) (lf 117659019165736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943819) (lf 6376095780) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122371432583) (lf 3178845) (lf 8707908145663846449220) (lf 84122371432583)) (node (lf 15637749897) (lf 5756068777307456864272) (lf 15637749897) (lf 15637749897)) (node (lf 1761367) (lf 113261375242286) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 972888576562495562) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 102265520676922) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220062870) (lf 8264916047727113371672) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1126021967331803290) (lf 9150593972437638709312) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8255135803) (lf 945830696323792904) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893321) (lf 11274616867) (lf 10268893321) (lf 10268893321)) (node (lf 1581217) (lf 100066027552796) (lf 1581217) (lf 1581217)) (node (lf 7852630117) (lf 860280996443275272) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 1062942977795899412) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335435) (lf 3440955) (lf 8707746001783609655338) (lf 1335435)) (node (lf 12953329809) (lf 14631329882) (lf 12953329809) (lf 12953329809)) (node (lf 131956429406352) (lf 9150666016837537234984) (lf 131956429406352) (lf 131956429406352)) (node (lf 13429788191944845590572) (lf 122606687518758) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2885804043) (lf 3260771) (lf 118755041181784) (lf 2885804043)) (node (lf 6862972516324592599178) (lf 9297915697060171284496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798002144061571270) (lf 102266795671606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936103172250681428) (lf 129757338304620) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10805715085) (lf 927831143100301328) (lf 10805715085) (lf 10805715085)) (node (lf 16711688345) (lf 105563317338136) (lf 16711688345) (lf 16711688345)) (node (lf 1826911) (lf 119861129461846) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619436) (lf 882782497342259212) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 85232590957988797898440714) (lf 981879287706239020) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11953940565910645915652) (lf 136349911810076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 860280996711710732) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 115454895603732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 13154091076) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 981897979403911246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929188018558074372242) (lf 8265006130714777223212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211023) (lf 1564764) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 3441009) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 136349106503696) (lf 1433647) (lf 1433647)) (node (lf 12691900407449987498068) (lf 119859250413626) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577880279) (lf 9127100424) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046451145187346) (lf 927848735823216664) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16980123835) (lf 8265105198911463276568) (lf 16980123835) (lf 16980123835)) (node (lf 12987084341976450662432) (lf 8265096221399022469198) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 115457138689183988937637950) (lf 765688910251900940) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 12215148598) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865442498) (lf 9298275991627431346204) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454227497) (lf 6375637012) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227925) (lf 13556596772) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 129756465823826) (lf 11208417415)) (node (lf 127005875364007) (lf 1008923977362178134) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133264076821) (lf 9150548925446248644652) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040714415) (lf 129757338239026) (lf 16040714415) (lf 16040714415))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32439284424723) (lf 9150287705672744402968) (lf 32439284424723) (lf 32439284424723)) (node (lf 1117015867454570648) (lf 136352327729216) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130793) (lf 9127559176) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159239) (lf 927831143905607708) (lf 12282159239) (lf 12282159239)) (node (lf 16979959965) (lf 92369446043676) (lf 16979959965) (lf 16979959965)) (node (lf 1925351) (lf 9150593984532266614870) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 972854491500707852) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 1008913531397734458) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 7896026211044618059816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461608) (lf 129757338238996) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490079) (lf 1062968266563715108) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3506479) (lf 1062940778773053478) (lf 286739)) (node (lf 2214797329) (lf 1135012667535654947) (lf 2214797329) (lf 2214797329)) (node (lf 13893165199) (lf 136350717116456) (lf 13893165199) (lf 13893165199)) (node (lf 15772246187) (lf 12819152934) (lf 15772246187) (lf 15772246187))) (node (node (lf 92918464454789) (lf 3342685) (lf 8707836089169320017990) (lf 92918464454789)) (node (lf 58827026571307) (lf 8264825971336519286800) (lf 58827026571307) (lf 58827026571307)) (node (lf 103367511432038939215151174) (lf 123156980039726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679219) (lf 122609640112210) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 119857706909763) (lf 1187857) (lf 1187857)) (node (lf 2039991) (lf 7084333434206809341976) (lf 2039991) (lf 2039991)) (node (lf 53332555816989) (lf 117661569302606) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 74774576070664) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307817394313) (lf 954855490918711336) (lf 119307817394313) (lf 119307817394313)) (node (lf 581699) (lf 105563585773596) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 14966390792) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 14093533204) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 13153894450) (lf 7158066364012550996100)) (node (lf 1335331) (lf 16107462768) (lf 1335331) (lf 1335331)) (node (lf 102158438020456222141603906) (lf 8043564137036567134252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 15906726061) (lf 1062972119015325738) (lf 15906726061) (lf 15906726061))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 9150359758868735950864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798001593970114710) (lf 116560447045686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7453115184498247565320) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 981874338628845584) (lf 1543675923) (lf 1543675923)) (node (lf 67623924949035) (lf 9298023787849274884120) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 138552827412566) (lf 778319) (lf 778319)) (node (lf 14020102025498824900700) (lf 1062926485121433612) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14698127515) (lf 1116987276527599660) (lf 14698127515) (lf 14698127515)) (node (lf 125908377182341) (lf 8265096193911231774748) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 9396019212) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 11140382756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 115462009143366) (lf 1006706695)) (node (lf 56628003282983) (lf 1135020366734786638) (lf 56628003282983) (lf 56628003282983)) (node (lf 51133264076883) (lf 113261241024556) (lf 51133264076883) (lf 51133264076883)) (node (lf 7449927759) (lf 15571083368) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652997286160605194) (lf 3539313) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11142328850567594852366) (lf 9298113855443775946768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441764505) (lf 138550948364346) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577650871) (lf 1044909887320260616) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 1008895936929988632) (lf 1237015) (lf 1237015)) (node (lf 12550774941) (lf 8265123213309972791320) (lf 12550774941) (lf 12550774941)) (node (lf 843877) (lf 9150593980134220103758) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 115458116829196) (lf 2105567) (lf 2105567))) (node (node (lf 10478164980977407000588) (lf 981884785264377910) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486466157489704943750) (lf 7084324435803647606824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 1826836) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375385) (lf 15570108452) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3293523) (lf 129756868477016) (lf 1122313)) (node (lf 8486322021408760414342) (lf 1135024764781297750) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045637) (lf 9298167914032467279916) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926084186217) (lf 945863680263340100) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301739535) (lf 3506557) (lf 5301739535) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 7084306412609045069848) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626206978123) (lf 8855365002464456196160) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018073) (lf 1044909887320375304) (lf 17249018073) (lf 17249018073))) (node (node (lf 1253401) (lf 981874339434151964) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 8264898035527627112476) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 9298167939321234718810) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 1044912086343974924) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 12885426211) (lf 1564833) (lf 1564833)) (node (lf 15906463941) (lf 7822257249148155150376) (lf 15906463941) (lf 15906463941)) (node (lf 1925227) (lf 516132) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 7785381924) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 108863060230186) (lf 1204357)) (node (lf 6509830161) (lf 13826023502) (lf 6509830161) (lf 6509830161)) (node (lf 1695889) (lf 8265096200508301541416) (lf 1695889) (lf 1695889)) (node (lf 68726792478765) (lf 1004411579695415334) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 684626317392527492) (lf 3440993) (lf 972888577971781706) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 7084252365015470014480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441748167) (lf 9298086850338686091310) (lf 119311441748167) (lf 119311441748167)) (node (lf 137455464243410) (lf 118753631895640) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 1224988445433233416) (lf 734172510832263184) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1581225) (lf 8264925054926368129048) (lf 1581225) (lf 1581225)) (node (lf 68725987057749) (lf 136353267253326) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 9395404812) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 819749701120606252) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 8855301932278463594524) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1004411577682149384) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 15838576660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 753714) (lf 2483101701)) (node (lf 417827) (lf 16644595832) (lf 417827) (lf 417827)) (node (lf 133605092925651) (lf 7822239236948668891180) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175177901) (lf 13154115652) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 7822284257551779889168) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106603545) (lf 136351656640566) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147447) (lf 8707493781512778776584) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 734172511369134104) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124557991190806554) (lf 123155503644696) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827023) (lf 138553095848026) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 7969741114352389636108) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 13087653934) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 9298122869240100470812) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 882782499154460684) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 91265639432228) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 13288505414) (lf 4764852231)) (node (lf 56628540203047) (lf 1008922877850550356) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995625029) (lf 123156845821996) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194347) (lf 1564788) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940491) (lf 3342709) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971431) (lf 6198808653873847435288) (lf 131403384971431) (lf 131403384971431)) (node (lf 136904298930389) (lf 9150666026733141884986) (lf 136904298930389) (lf 136904298930389)) (node (lf 66528440295513) (lf 747672311108517896) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838675991) (lf 1134996726496591896) (lf 5838675991) (lf 5838675991)) (node (lf 1581213) (lf 9150593950447406153752) (lf 1581213) (lf 1581213)) (node (lf 942183) (lf 9150566961834990714964) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 129751768203276) (lf 2056415) (lf 2056415))) (node (node (lf 87971467575436) (lf 864793393975787578) (lf 87971467575436) (lf 87971467575436)) (node (lf 12175256455500754599946) (lf 8043555127638289121320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789404841) (lf 122608834625556) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375389) (lf 972885277557686308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541129293829) (lf 3408215) (lf 950364) (lf 22541129293829)) (node (lf 57727112241189) (lf 1080983768276009050) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762974726248130400632900) (lf 102266258800686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657395039200723048) (lf 1062972120760156228) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723143) (lf 3408255) (lf 5301723143) (lf 5301723143)) (node (lf 65424633258023) (lf 8264898033328603856920) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 8855392024062220468288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 8560172030501967134728) (lf 8389615731) (lf 8389615731))) (node (node (lf 48930482233365) (lf 1080953531236483100) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564855) (lf 7822194192156302082076) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 9298276029010826690656) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 294932) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 927847087293972544) (lf 1564827) (lf 1564827)) (node (lf 1613965) (lf 105564391079976) (lf 1613965) (lf 1613965)) (node (lf 7315742763) (lf 14965686308) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 93469628776486) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 11409260586) (lf 1204359)) (node (lf 12953329821) (lf 14228676692) (lf 12953329821) (lf 12953329821)) (node (lf 1974497) (lf 9298122875837170237480) (lf 1974497) (lf 1974497)) (node (lf 68726792429613) (lf 122606687322150) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 756688309946753156) (lf 3539297) (lf 972892976018292818) (lf 756688309946753156)) (node (lf 129204361732267) (lf 6346436645261274316816) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311441649815) (lf 9150548926545760272430) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867093) (lf 127556167467100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956877) (lf 837759150552727568) (lf 9731956877) (lf 9731956877)) (node (lf 2039977) (lf 102264782405656) (lf 2039977) (lf 2039977)) (node (lf 12839492374438441861204) (lf 123159530176596) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732084845) (lf 76971988123660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959644179) (lf 13087637548) (lf 3959644179) (lf 3959644179)) (node (lf 1459221260487139394) (lf 117658213859356) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7986815079) (lf 76972189450252) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 972885277557686292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 108864805060676) (lf 4630618117)) (node (lf 55528357437477) (lf 16913031292) (lf 55528357437477) (lf 55528357437477)) (node (lf 133605361377491) (lf 9150422824656682041388) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298240007368016167084) (lf 13557555274) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 3211631) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218155) (lf 117657408552976) (lf 15906218155) (lf 15906218155)) (node (lf 66526963769429) (lf 105565599039546) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 882780298318872584) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496403) (lf 864780748853870616) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126004372998013082) (lf 9298086838244058185752) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450695256) (lf 136355548954736) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007711) (lf 93467883945996) (lf 1007711) (lf 1007711))) (node (node (lf 15944730714125) (lf 1116988373152940067) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504384708614) (lf 8855446047466539712540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 76972190040076) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 1044928579017981988) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 129755928952906) (lf 11208302727)) (node (lf 100617059377319) (lf 1135023665269669972) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734814781461) (lf 7822347323339725979692) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040943823) (lf 122608834625586) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537279629) (lf 3449251) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664260774) (lf 85772107743256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1117015867454570708) (lf 117660629778496) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 13872528070710259515496) (lf 107761266884616) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282175639) (lf 837759151358033948) (lf 12282175639) (lf 12282175639)) (node (lf 16980123805) (lf 9298275989428408090648) (lf 16980123805) (lf 16980123805)) (node (lf 1925349) (lf 9298167936022699835476) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 909804098328018956) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 954865386523361338) (lf 221207) (lf 221207)) (node (lf 14698537163) (lf 9297933724652820332584) (lf 14698537163) (lf 14698537163)) (node (lf 136904835899561) (lf 118753631862804) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522845) (lf 115454895603748) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 118753430536242) (lf 9740061023700435124228)) (node (lf 1333122667058085896) (lf 1117015865977405536) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14497259730) (lf 7896071250339426730030) (lf 14497259730) (lf 14497259730)) (node (lf 16175194345) (lf 108858027245638) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (node (lf 11437512784544503480342) (lf 6862963498122637312024) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003407855771) (lf 9298122889031309770816) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332443) (lf 8560199052099731406856) (lf 8255332443) (lf 8255332443))) (node (node (lf 84628054144109948558278664) (lf 774711505823563816) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 175930450911294) (lf 95667980976156) (lf 175930450911294) (lf 175930450911294)) (node (lf 7315726437) (lf 122608834625599) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 6174310420) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 963875879145439267) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 8855301938875533361192) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 122609103093796) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 118758396592166) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 7969876236634862157862) (lf 155653)) (node (lf 2214830097) (lf 1080969474624847936) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339913230) (lf 119858042454056) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943787) (lf 129749620613156) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454791) (lf 3244381) (lf 1044942873474957380) (lf 92918464454791)) (node (lf 127554691580040) (lf 6346364587667236257808) (lf 127554691580040) (lf 127554691580040)) (node (lf 65426915254343) (lf 116559910174766) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 111057050501194) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 105564055560256) (lf 13892706439) (lf 13892706439)) (node (lf 1581239) (lf 8855211858086892765208) (lf 1581239) (lf 1581239)) (node (lf 9224371956382669815962) (lf 9298167925027583557696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 972852292477452296) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307280507017) (lf 11275624488) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105537) (lf 7822239228152575868956) (lf 2105537) (lf 2105537)) (node (lf 7315693637) (lf 9127321608) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 409620) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3473723) (lf 8707809052178392956970) (lf 1597579)) (node (lf 15100813457) (lf 15033720928) (lf 15100813457) (lf 15100813457)) (node (lf 1728595) (lf 7084333445201925619756) (lf 1728595) (lf 1728595)) (node (lf 13429788193594314358828) (lf 12819185706) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5033287691) (lf 3309923) (lf 8707908156658962727000) (lf 5033287691)) (node (lf 8633913991695816810658) (lf 6715389541134645952528) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8191327264458147414166) (lf 7822257256844736544822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724918087124272316500) (lf 630578715964833800) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10805715081) (lf 954852740864573456) (lf 10805715081) (lf 10805715081)) (node (lf 1116998272919339160) (lf 8265006119719660945432) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 794719) (lf 123159664394326) (lf 794719) (lf 794719)) (node (lf 14020102025499227619420) (lf 972854491231846412) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361555) (lf 1008900885470511148) (lf 10537361555) (lf 10537361555)) (node (lf 15369674949) (lf 138548935098396) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 765688908842614796) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 118753430536212) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 127556503011396) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 1008919577168183374) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929206032956583854226) (lf 8855301941074556616748) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584210991) (lf 778332) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957888517) (lf 3457393) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026049777679) (lf 138548129792016) (lf 61026049777679) (lf 61026049777679)) (node (lf 12691792317210438565912) (lf 123157785346106) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577880247) (lf 882780298319003656) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981044251920580612) (lf 954870333587488792) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1532077) (lf 8855401009271242670104) (lf 1532077) (lf 1532077)) (node (lf 17248821465) (lf 9298113889528636407886) (lf 17248821465) (lf 17248821465)) (node (lf 2105595) (lf 9395650572) (lf 2105595) (lf 2105595))) (node (node (lf 10477894764999764770828) (lf 13087719478) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 963883583311200390) (lf 6420241649148895789096) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 122606686879764) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277077) (lf 14093533220) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 14093811794) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 1080981569252753494) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327403610181) (lf 8265123224305089069100) (lf 64327403610181) (lf 64327403610181)) (node (lf 8855513644349823500462) (lf 14966226994) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 9297861658262689251352) (lf 63225878470707) (lf 63225878470707)) (node (lf 1117015867454554264) (lf 138551351017536) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 16712130777) (lf 127552476479496) (lf 16712130777) (lf 16712130777))) (node (node (lf 14429642887) (lf 954852741669879836) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671697289372) (lf 7822176177757792567324) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1990887) (lf 9298167937122211463254) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 8560262104693537964044) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 1080966176089964602) (lf 1319067) (lf 1319067)) (node (lf 1663173) (lf 8264961092519480180776) (lf 1663173) (lf 1663173)) (node (lf 1117020816129425576) (lf 14966226964) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522847) (lf 118755041148964) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 91267250487334) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 1135012670153392192) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092016033906830) (lf 138549740404776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 14966636582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001325701) (lf 3318163) (lf 108859436531782) (lf 92919001325701)) (node (lf 32438613270539) (lf 9150269686876188377104) (lf 32438613270539) (lf 32438613270539)) (node (lf 103366625961301253300994070) (lf 136351119769646) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7718199347) (lf 1062964968028889170) (lf 7718199347) (lf 7718199347))) (node (node (lf 9346855575561) (lf 138549404860483) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953510057) (lf 95667712540696) (lf 12953510057) (lf 12953510057)) (node (lf 68725718605909) (lf 119860592590926) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 1044909888126124040) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563942553) (lf 981877088682983464) (lf 14563942553) (lf 14563942553)) (node (lf 614467) (lf 7822284264148849655836) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 105012487667720) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 14496235540) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3375425) (lf 13288128562) (lf 1089541)) (node (lf 303139) (lf 16107044931) (lf 303139) (lf 303139)) (node (lf 102158438002440724053245970) (lf 9150368781461153497132) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177957) (lf 1564722) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 95667175669776) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 119858981978166) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 7969624018563054534664) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422724115) (lf 1008895936393117712) (lf 3422724115) (lf 3422724115)) (node (lf 67623924883483) (lf 116558433779736) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843423) (lf 123159932829786) (lf 1843423) (lf 1843423)) (node (lf 16980599021) (lf 76973598867468) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550627475) (lf 1116999921515298860) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 8855392004271011168284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 14966423564) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 882796790993436708) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 118760544075846) (lf 1543577607)) (node (lf 30239321546759) (lf 963886879429279828) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933972369477) (lf 116559775957036) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449927727) (lf 15839256684) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997285959254020) (lf 3178869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11142328850567594819598) (lf 8265123208911926280208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136904298930391) (lf 8265123232001670463546) (lf 136904298930391) (lf 136904298930391)) (node (lf 9150697582724241866934) (lf 1062924286098178056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677910035) (lf 1008913529116033048) (lf 1677910035) (lf 1677910035)) (node (lf 16980074669) (lf 9150566928849641881624) (lf 16980074669) (lf 16980074669)) (node (lf 876645) (lf 8043744303011894837332) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 118756651761676) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875768844) (lf 981891933365026870) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1663051) (lf 94569274638376) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044840) (lf 14965686292) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424537) (lf 15838576676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 14496464984) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 1135024762163740739) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995510293) (lf 9150666019036560490540) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577380161132323242088) (lf 1004421477313478724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239499) (lf 3539325) (lf 3154239499) (lf 3154239499)) (node (lf 11289920815357025861650) (lf 92369177608216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398212635) (lf 9298086860234290741312) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712016089) (lf 7748515291257270468616) (lf 16712016089) (lf 16712016089))) (node (node (lf 13745439023113) (lf 981891931620196380) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 9150341751067296202780) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 9298276025712291807322) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 76973599326220) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 12886237248) (lf 1826977) (lf 1826977)) (node (lf 13624713357) (lf 8043618178033072422952) (lf 13624713357) (lf 13624713357)) (node (lf 7449976939) (lf 1564708) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 1062977062656868388) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 111062083518506) (lf 1335429)) (node (lf 6510092321) (lf 14227767331) (lf 6510092321) (lf 6510092321)) (node (lf 16175079631) (lf 8855392010868080934952) (lf 16175079631) (lf 16175079631)) (node (lf 68727060930661) (lf 1004413778718703654) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 756683911430455428) (lf 3473761) (lf 1044946171204436042) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 85771570872336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804250415315) (lf 9150539919346505515054) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867123) (lf 1062968266563772504) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971784716) (lf 756694357259911184) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581209) (lf 9150368770466037219352) (lf 1581209) (lf 1581209)) (node (lf 53332555767837) (lf 138552290541646) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 882782497342128140) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378259) (lf 837764099630121004) (lf 1946378259) (lf 1946378259)) (node (lf 1663171) (lf 9298023790048298139676) (lf 1663171) (lf 1663171)) (node (lf 129757943210180) (lf 74772965220360) (lf 129757943210180) (lf 129757943210180)) (node (lf 3260675) (lf 950292) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 15570108466) (lf 4630585349)) (node (lf 1368227) (lf 16912449571) (lf 1368227) (lf 1368227)) (node (lf 118211795902611) (lf 9150404810258172526636) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980484325) (lf 14966882372) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3260781) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 8265006115321614434320) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769431) (lf 138550679928886) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896983) (lf 630578722407284744) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161207443) (lf 774708756306296856) (lf 14161207443) (lf 14161207443)) (node (lf 12550758555) (lf 131951596797976) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 131956428636256) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 747674510131773452) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 927848737299611694) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504854511682) (lf 8265123215508996046876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 909804096918732812) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 91267250044964) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 118760812511306) (lf 4765048839)) (node (lf 56628540137479) (lf 1080980469741125716) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327672045651) (lf 131952938975276) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194343) (lf 950367) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246859) (lf 3252619) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971407) (lf 6346382606463792283672) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709622493337) (lf 9298276008120105762874) (lf 123709622493337) (lf 123709622493337)) (node (lf 70926621122665) (lf 93467615510536) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 756694358065217564) (lf 5838921751) (lf 5838921751)) (node (lf 2072769) (lf 9298167903037351002136) (lf 2072769) (lf 2072769)) (node (lf 942187) (lf 9298140914424935563348) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 9396191244) (lf 2056383) (lf 2056383))) (node (node (lf 270363) (lf 12483584058) (lf 270363) (lf 270363)) (node (lf 12175328513094792527882) (lf 8264916056523206393896) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835915945) (lf 111057050353684) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391773) (lf 1044942872669356068) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 129757942218856) (lf 22541666230281)) (node (lf 57727112241161) (lf 1135026963804553306) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530437) (lf 7822257252446690033710) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657395039200706664) (lf 122608700784708) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 3441023) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258007) (lf 8855193843688383250456) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 9150539929242110165056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 882780301540491272) (lf 8389615723) (lf 8389615723))) (node (node (lf 48929945329673) (lf 1116982328255512604) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564847) (lf 8264916049926136627228) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 9298276037806919712880) (lf 1597603) (lf 1597603)) (node (lf 8657969217) (lf 107756703219732) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 954868679756480547) (lf 1826971) (lf 1826971)) (node (lf 1941645) (lf 7600923341861002149928) (lf 1941645) (lf 1941645)) (node (lf 7449960523) (lf 122608700391460) (lf 7449960523) (lf 7449960523)) (node (lf 3309863) (lf 11140481062) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 127554758180906) (lf 1335431)) (node (lf 15100813469) (lf 14362632278) (lf 15100813469) (lf 15100813469)) (node (lf 1843345) (lf 8265123222106065813544) (lf 1843345) (lf 1843345)) (node (lf 13429788193594314408036) (lf 1044957720237375526) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1138699) (lf 3162467) (lf 115456506298450) (lf 1138699)) (node (lf 102816082649227) (lf 7084306408210998558736) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804250415255) (lf 9150566940944269787182) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306045013) (lf 129749620613212) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731956873) (lf 864780748316999696) (lf 9731956873) (lf 9731956873)) (node (lf 2039961) (lf 8855274908481676066840) (lf 2039961) (lf 2039961)) (node (lf 12839366271999406669852) (lf 131955623329876) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727732019293) (lf 1062926485121302540) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107127827) (lf 927836092177694764) (lf 6107127827) (lf 6107127827)) (node (lf 1459212463387459588) (lf 119857237147676) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274567) (lf 76972189581324) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 107758314094612) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 111063828348996) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 954876383787122766) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410953375891) (lf 105564659515436) (lf 120410953375891) (lf 120410953375891)) (node (lf 1957999) (lf 14094426194) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 119856431841296) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332377) (lf 7896071256936496496698) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130803) (lf 945830694041583624) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 10939990040) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581243) (lf 8043735262827291246616) (lf 1581243) (lf 1581243)) (node (lf 12986944728738600517664) (lf 138554572243056) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 974959) (lf 765688905822715916) (lf 974959) (lf 974959))) (node (node (lf 51129237069837) (lf 1116988373153112110) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821735768159698950) (lf 9150593952646429409308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243881) (lf 1044912086343999500) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522833) (lf 409636) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 13556940874) (lf 13355786375)) (node (lf 96218610196615) (lf 981902377450422358) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135158293) (lf 8265096202707324796972) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040943791) (lf 122609640030258) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611021453) (lf 3506553) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176664260750) (lf 8043483061248158040088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1008925627905638552) (lf 119859653066816) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 13872528070710259515480) (lf 111059801817096) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14429659287) (lf 864780749122306076) (lf 14429659287) (lf 14429659287)) (node (lf 1417373) (lf 6346436651858344083484) (lf 1417373) (lf 1417373)) (node (lf 1990885) (lf 9150666041026793046100) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 945832893736435724) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 963872585778118714) (lf 221199) (lf 221199)) (node (lf 15772278987) (lf 95668786282536) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803241) (lf 122610042732564) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359007) (lf 115456506216484) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061028098481635332) (lf 3359067) (lf 7969939303522319876164) (lf 9740061028098481635332)) (node (lf 11342766217) (lf 1135030262339436640) (lf 11342766217) (lf 11342766217)) (node (lf 118761551708356) (lf 8855301942174068244526) (lf 118761551708356) (lf 118761551708356)) (node (lf 16175177961) (lf 122608834805830) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892722831) (lf 89619861889040) (lf 13892722831) (lf 13892722831)) (node (lf 12282290327) (lf 7084324427007554584600) (lf 12282290327) (lf 12282290327)) (node (lf 1126021967331868874) (lf 8855419045659984740416) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8255332411) (lf 8707773004689676255240) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330573015638421454868) (lf 774711499381112872) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1441222253865320480) (lf 7822203199355556839452) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852597349) (lf 860264503768612872) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 7784923156) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564815) (lf 963875884313002048) (lf 1564815) (lf 1564815)) (node (lf 61028197556295) (lf 9298023796645367906344) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 122609640030244) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 11140825126) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155655) (lf 3440943) (lf 972868785151868966) (lf 155655)) (node (lf 4362346525) (lf 1080969471201927232) (lf 4362346525) (lf 4362346525)) (node (lf 13893198023) (lf 123156577386536) (lf 13893198023) (lf 13893198023)) (node (lf 16846250187) (lf 129757338239012) (lf 16846250187) (lf 16846250187))) (node (node (lf 92919001325703) (lf 3277149) (lf 1062957271984472132) (lf 92919001325703)) (node (lf 1400875) (lf 7084234350616960499728) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 117659421818926) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255348851) (lf 1062972121162809418) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892968591) (lf 116561319460899) (lf 13892968591) (lf 13892968591)) (node (lf 1499305) (lf 9150359763266782461976) (lf 1499305) (lf 1499305)) (node (lf 53332555817045) (lf 9298239982621621616704) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 8707836055084459556872) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563877015) (lf 11274838056) (lf 14563877015) (lf 14563877015)) (node (lf 1597507) (lf 8855256896282189807644) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 12818907144) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 13153894420) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3506491) (lf 1062942977796309034) (lf 1335443)) (node (lf 15101075617) (lf 15033983072) (lf 15101075617) (lf 15101075617)) (node (lf 50033618231379) (lf 95669054717996) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177963) (lf 882798991828877354) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885902347) (lf 3342691) (lf 1044953868591235160) (lf 2885902347)) (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798002144061571222) (lf 105565330604086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781798484) (lf 630578717038575624) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 720655664502898824) (lf 954870333050617872) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 8855301930079440338968) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 131955757547606) (lf 778331) (lf 778331)) (node (lf 14020102025499227553884) (lf 76971988254732) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361547) (lf 1008913530458210348) (lf 10537361547) (lf 10537361547)) (node (lf 14295801989) (lf 7822347314543632957468) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 1004396184787566604) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 1044953867785797652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 129755526299716) (lf 13221601413)) (node (lf 1368103) (lf 1008919579315667022) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 9150449846254446313516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7449960527) (lf 1826908) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142112669538808283150) (lf 8043735258429244735504) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 123709622509781) (lf 131953878499386) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 972852292208590856) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 963859940656201752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1532061) (lf 9150548914451132366872) (lf 1532061) (lf 1532061)) (node (lf 15101272225) (lf 8265105228598277226574) (lf 15101272225) (lf 15101272225)) (node (lf 2105591) (lf 107761535320076) (lf 2105591) (lf 2105591))) (node (node (lf 10478164982626875818004) (lf 927841589735833654) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035941177349128326) (lf 6715389554328785485864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044900) (lf 122606955347988) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 14496235556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 14496268376) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 1117010366271782998) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933972254741) (lf 8855446056262632734764) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 1004411581708681284) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 3391869) (lf 1140973575) (lf 1140973575)) (node (lf 63225878437907) (lf 6346436649659320827928) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 7896134310629814681664) (lf 1794139) (lf 1794139)) (node (lf 141303956185305) (lf 129751499767816) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429905047) (lf 963859940924637212) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 7895963154052764991516) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 8855446081551400173658) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 8707836057283482812428) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 1116994973108994106) (lf 1319063) (lf 1319063)) (node (lf 1941707) (lf 7084387486198430908456) (lf 1941707) (lf 1941707)) (node (lf 1117024664621465768) (lf 122606686879780) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178789) (lf 127550328897572) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 11408916522) (lf 1106053)) (node (lf 6509830169) (lf 1135012667535679552) (lf 6509830169) (lf 6509830169)) (node (lf 1843407) (lf 8265069178910537269288) (lf 1843407) (lf 1843407)) (node (lf 1941613) (lf 122606686978086) (lf 1941613) (lf 1941613))) (node (node (lf 92919001391241) (lf 3375457) (lf 972888576361168970) (lf 92919001391241)) (node (lf 58827831877675) (lf 9297843639466133225488) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151126) (lf 138550143057966) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 1062972121699680338) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 734170311808974864) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711606441) (lf 7822203197156533583896) (lf 16711606441) (lf 16711606441)) (node (lf 51133398294557) (lf 123159127523406) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 1062924286635638792) (lf 16846315707) (lf 16846315707))) (node (node (lf 14563877001) (lf 1008898686447255592) (lf 14563877001) (lf 14563877001)) (node (lf 680003) (lf 8043645193033766928412) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 882810539452432392) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 753684) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3408193) (lf 14093533234) (lf 872488965)) (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (node (lf 102158438020455122562727954) (lf 7084369473998944649260) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980517101) (lf 1826866) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 100065222246416) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348821) (lf 123157516910646) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 630578720796672008) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909018) (lf 117657945423896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827035) (lf 131956025983066) (lf 1827035) (lf 1827035)) (node (lf 17249050861) (lf 6272640659568023879692) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698111123) (lf 1135001675037114412) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 9150539909450900865052) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 76972189696012) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 945847186716147748) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 13288308806) (lf 2617319431)) (node (lf 56628540153895) (lf 963886881576763476) (lf 56628540153895) (lf 56628540153895)) (node (lf 64327403610195) (lf 117659287601196) (lf 64327403610195) (lf 64327403610195)) (node (lf 7449731119) (lf 15838576735) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997286160605188) (lf 3277173) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 91277957943849737030778894) (lf 9298140877041540218896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709622509721) (lf 8855446063959214129210) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 74774575611912) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 1116982327987077144) (lf 1677910023) (lf 1677910023)) (node (lf 16980074653) (lf 9298140881439586730008) (lf 16980074653) (lf 16980074653)) (node (lf 942181) (lf 8265123246295321624660) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 9395994636) (lf 2056439) (lf 2056439))) (node (node (lf 10537361549) (lf 1080963977066709046) (lf 10537361549) (lf 10537361549)) (node (lf 50033081278475) (lf 7600833269868454576168) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860028456) (lf 107758515421204) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490073) (lf 950308) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541129293831) (lf 3424597) (lf 15570108508) (lf 22541129293831)) (node (lf 1384489) (lf 1008926174237950042) (lf 1384489) (lf 1384489)) (node (lf 64327672045589) (lf 100067235512366) (lf 64327672045589) (lf 64327672045589)) (node (lf 1657386792662171752) (lf 107758515617860) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301723147) (lf 3359103) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 7822176175558769311768) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 8043735284817523802176) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153058410315186392) (lf 7969876220142187741192) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 48929945346069) (lf 1008895937198424092) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581247) (lf 9297915703657241051164) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 9150666047623862812768) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 8707908114877520871436) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 12885450816) (lf 1269911) (lf 1269911)) (node (lf 15906463885) (lf 8264979106917989695528) (lf 15906463885) (lf 15906463885)) (node (lf 8255283307) (lf 778276) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 127551134302244) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 115460130095146) (lf 1597573)) (node (lf 10805813401) (lf 14228414548) (lf 10805813401) (lf 10805813401)) (node (lf 15101190289) (lf 9298113868637915480104) (lf 15101190289) (lf 15101190289)) (node (lf 62129722662957) (lf 1004418176765280294) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 756688309476966532) (lf 3490145) (lf 972892974407680082) (lf 756688309476966532)) (node (lf 102816082665643) (lf 7822122127965194256400) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311441748119) (lf 9298113871936450363438) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329415253) (lf 1062972122102333528) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1224996691971784712) (lf 774708755769425936) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 2040001) (lf 9297942723055982067736) (lf 2040001) (lf 2040001)) (node (lf 68725987057693) (lf 117661971955796) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 909804095509004300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 864785697394393132) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 113260167282716) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1062954524547579912) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 107756703334420) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 15838576690) (lf 1409392645)) (node (lf 1400995) (lf 16912769148) (lf 1400995) (lf 1400995)) (node (lf 133605361361107) (lf 102266124582956) (lf 133605361361107) (lf 133605361361107)) (node (lf 15906676909) (lf 13289119814) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624369291) (lf 3309933) (lf 13624369291) (lf 13624369291)) (node (lf 1351139264859291660) (lf 9298023783451228373008) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 53332287348761) (lf 8855446061760190873654) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 74769206771720) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 878296495538143256) (lf 14161240211) (lf 14161240211)) (node (lf 16845856939) (lf 136349643374616) (lf 16845856939) (lf 16845856939)) (node (lf 70925010313305) (lf 136354475212896) (lf 70925010313305) (lf 70925010313305)) (node (lf 1007735) (lf 8707610877302113878028) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 954870335063883822) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027664488512300269574) (lf 9150566931048665137180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 1004413776973873164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 11408850980) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 13556744266) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 1080980471888609364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995624981) (lf 136350985551916) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194319) (lf 1826932) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940485) (lf 3375481) (lf 9731940485) (lf 9731940485)) (node (lf 131403384938639) (lf 6862891440528599253016) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762026649) (lf 113262583201856) (lf 136903762026649) (lf 136903762026649)) (node (lf 66528306077785) (lf 8560054936911655288840) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268893331) (lf 774708756574732316) (lf 10268893331) (lf 10268893331)) (node (lf 12953428125) (lf 9150666008041444212760) (lf 12953428125) (lf 12953428125)) (node (lf 106994141370981130044981282) (lf 8855446078252865290324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 8707745985290935238668) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 13087752250) (lf 270359) (lf 270359)) (node (lf 12175328519691862294538) (lf 8855211866882985787432) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905372803301) (lf 122609103093780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473693) (lf 1062957271447273508) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79790579942186610048679940) (lf 3490135) (lf 15570206824) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 1080987066810892384) (lf 57727112224777) (lf 57727112224777)) (node (lf 118761551708356) (lf 105564793733166) (lf 118761551708356) (lf 118761551708356)) (node (lf 132507192107241) (lf 1004418178912763974) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 3473791) (lf 9731956875) (lf 9731956875)) (node (lf 65424633159703) (lf 9297915701458217795608) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 9298113881832055013440) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 891787499184635912) (lf 8389615707) (lf 8389615707))) (node (node (lf 48930482233353) (lf 1134996726765027356) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 9150359765465805717532) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 122606687084582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 115454224138260) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 954868685058244672) (lf 1237135) (lf 1237135)) (node (lf 15906414733) (lf 7822284270745919422504) (lf 15906414733) (lf 15906414733)) (node (lf 8255266891) (lf 122608834625572) (lf 8255266891) (lf 8255266891)) (node (lf 3326247) (lf 107763280150566) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 129753781469226) (lf 1597575)) (node (lf 10805780625) (lf 14362894422) (lf 10805780625) (lf 10805780625)) (node (lf 1974417) (lf 9298140890235679752232) (lf 1974417) (lf 1974417)) (node (lf 13429734148749317144620) (lf 1062940778773078054) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2885787659) (lf 3195235) (lf 1044953867785830488) (lf 2885787659)) (node (lf 129205167055019) (lf 92368640737296) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116164807) (lf 9150593962542034059310) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389332) (lf 14966227036) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 88520417976457) (lf 10939924496) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953395353) (lf 9150422813661565763608) (lf 12953395353) (lf 12953395353)) (node (lf 12839492372788973043740) (lf 136353669906516) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889558125) (lf 765688905285795852) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107127819) (lf 954857689941966892) (lf 6107127819) (lf 6107127819)) (node (lf 1459221259480481796) (lf 123155772080156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 122604942032908) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1044942872669356052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 115461874925636) (lf 4630683653)) (node (lf 10773348923201055662114) (lf 963883580894396494) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8929206034056162730178) (lf 7822284272944942678060) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584211051) (lf 14497079384) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944059559947) (lf 3375473) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906218125) (lf 123154966773776) (lf 15906218125) (lf 15906218125)) (node (lf 66526426865689) (lf 8043645209526441345082) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 74772964868104) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 13087473688) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953542829) (lf 8265096191712208519192) (lf 12953542829) (lf 12953542829)) (node (lf 106390194929471084095537184) (lf 138555109113976) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 909407) (lf 7231889365801174908940) (lf 909407) (lf 909407))) (node (node (lf 51129505521685) (lf 837769597188259894) (lf 51129505521685) (lf 51129505521685)) (node (lf 127008023109831) (lf 9298167905236374257692) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 1062926485121916940) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178773) (lf 13153894436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 118761349382226) (lf 11208351879)) (node (lf 127005338443943) (lf 981902379597906006) (lf 127005338443943) (lf 127005338443943)) (node (lf 51133264076869) (lf 8855392013067104190508) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040911055) (lf 122610042732594) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 3539321) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664227982) (lf 8264843990133075312664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9150593986187843240088) (lf 123158187999296) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 13872528070710259417176) (lf 115457848393736) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12282159251) (lf 10940022812) (lf 12282159251) (lf 12282159251)) (node (lf 2072749) (lf 6715371533333206204444) (lf 2072749) (lf 2072749)) (node (lf 1876163) (lf 9298239993616737894484) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 8707809035685718540300) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 981886984287633466) (lf 188431) (lf 188431)) (node (lf 15772377291) (lf 6863008542915004121128) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621465828) (lf 6376095764) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 118753430536228) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061028098951421958) (lf 3391835) (lf 1044942872669552708) (lf 9740061028098951421958)) (node (lf 15637749927) (lf 1135030259721961539) (lf 15637749927) (lf 15637749927)) (node (lf 14295908548) (lf 9150449847353957941294) (lf 14295908548) (lf 14295908548)) (node (lf 17248952557) (lf 1062958370959122502) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222795) (lf 89620667195420) (lf 11745222795) (lf 11745222795)) (node (lf 16577388711) (lf 94568200896536) (lf 16577388711) (lf 16577388711)) (node (lf 999919527894007962) (lf 9298140903429819285568) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8255266907) (lf 945830694713180168) (lf 8255266907) (lf 8255266907))) (node (node (lf 10330573015638421454856) (lf 837761900606865448) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1441222253865320480) (lf 8043564128240474112028) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047258181) (lf 122604673597448) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 11140382740) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 981890282822516800) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 113260972589096) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 122610042732580) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 127554489745446) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p33663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ee109914e87031ddc1c050eb871243aa878c58721e1460e10e8548a1fb017487e51138716444a891c52f22451b9e1ba86e685b70dd416d42e186ea0b82206c53308190a8e11b82a2854f08dc15342a5846e0a9227ec52f09f90f8e1ca83e286070dcc181443f872e10fa19dc371067509ae11a826a84cf08d4133426d846a09b2154c2370551111e1cb844688830e5c2204265846a09921e4c393079112ae29884aa895314c425444a78a62129a155c23705550f1e1c983c687870e4c1e143c587260f12222c3970889128e29884a2894b14c425245058a5e1412280c52f0a0113fe29784fe8a0714bc28143cb87260f2a8bdc39722f545c611b91708aeb15d48c150e58a624392310c2350c411f56292853f112223a43ea8369032e438c0e480e5017a049a8dcc17d236f224c3e6c8db0f9946d61448fb685bb099413585af05b946ce7e787211f911f7e3ef81e2a363051c8d7d15b07411fe646d87f8a35b05748c5819090ef226443b481b91b6206a868d0d105d546ae32c8682a3531a941d091a7908623428d2c12d2319468e3e388d0a343017c83e826885af1d8416b81fe8797019c2da83caa0fb040c07f802a87430e241d04f9b9f36113c23484651f313e6e83e845d08b23e6a83ecfa108e241f28cfc515230946761ba80fb0dcd466e0cb81c6a33306cc07b81fea32f1dbc25d85152322082444d81c70fb720e43ed5185842a46128cac1a10e06109c27945438a4a150a1d6c04507592d0e2d585e48cab12fc25d84b11685194e32a86530aed464e44988d991b623628c8c5250412145429f4cf999e633e42138cfca10316ac2f04fa99f52420422d909ca31f1d1c3a78730a31b0e2401f814522b60e828c5c531216a45f436384a8a3133794748845b1ce9461e8248f9508b641928c2c5250eee14fc890837e89e3066421384f0a307159c00f826aa30317cc04f85570526229c3ffc82b0ffd45fe8bc917c89bf14c429684dea2fb016c135517b8a5e14c421f51798b6616bc3b042eb84660baa88dc77b2235110e1cb8442a2ef167402885cb115b01f445687a5911a1e928bac3930b520f1a865c2350b56099a401d0cb100545ce07482cca2e3182c05c82a885bf0dd416f516f8afe172a8b6c2db22d7198432e8576873b0e241ce4b07897212dc69b4a8d95c62a340618b06a2d31d9c392516382ba129a862c38d0bf643148b1516780760e8a8b2c1e503de06428b1c23101520a521d1c5850745210e4468842a2c304bc01e845d21ce457e86f81448f8f22343e3515d8712070c875911722b721143e4c82b0f913bfe77f846f08ae3c0a77fceff08ba3c2a8acc5630aca1c5a8abc55b0aba1c5a85ac5b52169455625d853ea2a719141b680e90595230647388e91181454632286190ce10df63b5837ca29f14943b98540a29b1fec3f3514b8d1611a4096814505d6452640787bea28f44a43bc8760a28b1b8c3748760a28705d42348144a28302a4149480f91c2203a89fcf8702ea4102843d13f0b16161c843513f9fae160c7ec513d9f7e09c47fb42f986d60be23d1c7a310790e061b38380a27700d41cf513986ce1dcc88f9125105a44de4788802a26b3dcc1388f7ea2672244898c8e90fa944be3b985250c861014896c6732257432c42f51298e0e1c142bb4269846a09a285ac2352169449e3228672a24b191412482cca2471c3421b8500a24320d444bc899112d447e1b58381842a0e0288ec3710e26446e32987608a9314b42a4511981f6088c09350fb8aae43ec311511788e204b40a351158b02090a889c5a300aa0eea888c07b221f1fa43d1c8e30f4544360b5807ca2171c2c3b051098ef61cc2883c8b30fd54416116827704851f2e43888f10f95440e13b8240a2031c8431150ff8f1a20ea87ec55f0ab20f1a87dc8b111c2227287cc72108de1a9a878c22d007243c23e2c1b9028d1e5e42087970f8a051a87bc33503fd43d641f88b391aa22ca08fc1d1023e038a879c797119e1a9a878c2b50489214e42988e1107543be0e180cca1db214c47087e6a1d7162401f8471074543a622e812f028d439e2c58244a1cb1b2c0b384a6a1c708240f1853f0fba23c444750e1828e437e3f690dd917a1f1286dc1c3019d43660a986b121af05fc36f90d58f9e226446e46e78cb20b7a370c36b02a21acc17d86df102e23c446b409b815e038a04cc09b001e0262312c6e10dce1d82310c5ab04fe0bf4031826a8a9b18942a68620a1a717c431150d1901e238446650cf86ea0b72866c5330cc610323fbc06500551e7e3cf87f6909f223442750cb91e222fa423c8e110a51e363c688468ff723843fd50c982ba07fa434c79710d122ae2ce83b88f231e4445550c78b96154c34f48118f2e2042424c791109143161ea879b0ff9430e31190c190a62384458485b8ece19ca16cc37505b11e6e3cd885a8fe723843f950bf87220eb285ec119217722543dcc8c70f71058e0b081650055057e0b1815f005542e60ac8157005542de0748116a16b019c13550b3903e23c4472437f86ce0dfa858c085011600aa857c0c30221407e79d82b5203d42b67908fcd05663eda855c2b51ea92d1e25e84bb095e2d1a120c22d04813c4602f806303fd1136226845f1f453a9e1c4846707393a967538ea5005e00cc7884ea59d4e3adc01c8ea49d4f00c401b803d1d4d) (ReplayFast.packedGroup 6 0x1f9c12252a181d219148cc529f840a1ae494d529d81d2045294dc51725331da42a05297912a23143dc888f226e03a4322912711d209d408b5295832e1be419852938c020a92864c53121914a463b5928f86fe1c9c946c8cf105d4a2e14483309147228c43a84908f5303342e587910f514a263849287835648928fad1f50ce14a1630783f8a507150c8db817ea503037c0e951cd8ee647348dd52558eea495293fc2d905be1974154527d8e1248aa93dc58d24f3010493bc39b24eb090c939c7f1108949c685d8542a4df44dc3d9526d84421522935c37f24d31f3c0bf526781ea1012932c5171161498e38a8504a41304f40be48b18412030c8dd9209112a07743dc81148d731be40cb83690a2e1da41048525111e224440f9131119e0cc419781c703921c9c392911f013e17cc345812d0c3e22c43fd880f0fca0a4c17586b90c9a2282930c08f24bf087c09352038c86480a92ec0e924b70dfc9098114a4b3191492a5257852e433a92ad21724a7232c3385251836a140a927c727249b1f6c476524b83421c0c198524984e20442923c1c9248b475c08a5243834213d2920c2ab058148fe14382c0a47b07a40fb8190a477016c134523987b613fa91bc2b11fe548d68e68540a46716ac1345231a4260dfa917c15302fd48b60d58502a45710c427e52298c86100a913c1990a221bdc27a522587b6140a911c587056a43c4910d1070c4548261049208a43f085c0e951f38df242bc3228289117e44dc40f91f3059548760c78098a4370f6c90cc1b50e2a140a39ac757095119d61988287219d19be33a87350cdd485e10392158eea0dfa909c7bb1069484607d90cea41f1ddc1bf520d8c6a1cc2905c1c31f2148268dd9207a2660722902c77706fe44842a0520381d6100a900c8c50ce547fe0cb81c8a3fb469c35451fb8e12140a8fcc73306fd47de1bf88cb906e232a8fad1e70a851f3e3e78834a3e7077419851f1a37a02528f7c1990dee47b621384f2a3d7190c33951e98a82479e44b88c8a3cb217c3d951e38cb2433a8f0c663219d477e11084d50a91477632782cca3b716442d485e49f373e6c8c351d9822e1ef433951d78f721f5a8eac8691081474e45e8794a3a31bdc27948c191821c9a8e7c53f239b1c9c8e5c8cf112147268dd91c7a176045a8e2c2751f95470e06d81d2a383210c3f047ff8ffe1f8a8dfc8a1111d46f602b805903fd46b63cc87e0a17b42f48dd51a183c622928ccc1150ce21ef63de88caa32b0064048518b8b1246a28c0c8bd0aad45fe06a802aa2e703ac08b516d9f7e16247e751618ed2457628b853ea2ab11647c351519d523b9c1598ed4a297196416d5143866220a444d5141850e0cc289dcee70b0a3b6a88fc7250b061c9a3eac2090fa90b5e1ba82d6a23708c48c050e38a4a438a863c57d218d0b7611a82dca22f08d48d6511586ea45b2880c23522fd43e6119914aa1b312e486c50e7846a468286dc235231513c629384f0a18b00c48a150b78ede4552857c76722a13a9e01b90da91f7160c87c48f98b06440247bc205215d23d6297919891e7149c8ca48f18e0e446a477c0a9218923a61b6917286fb0d9c1be48e7845a45821d1c3890745238e1c4913a91c300fc8ae48db8bf64502455c38b1155235601e90e6918f08b488a48998eee447a08fc043023d223601f911685d308cc174423d845a08f2165c36d05950a561188294852708c414943d9871a0f62440c211216d15062928540876b0e2c1da43bb87160eea17dc36b05f50966117825884af08bc12b42cd86da0b32163c36d058d0f561c683d4859f0db416742c986da0b22121c22d048508fe116823e848b08b412242ed84660bb21bdc36706f50de61b38378873f0e241cf4839807e3a9a1cdc389073510b61c7842c876f0e2c1db43b987160ee21dec38b077910ae1c7842a89eb149c27a44038a56100a3e8c8390fa120de41c8836905320e4414480d907220323dec8390f79078e44c81e28fb322643ec48639132218a415c89911011eee44c87ba8f9f22643e7400d905600323f8c82b0fe11ec641587b08f4f20ac3d34815905620523ccc88d0f31222644688888f5f22343d7486b911a21aa462c8c71189218646388609013231c404486f91b621ba43ac8db10e9233e47488e690ff23a443f482191d22082400c8e91001228647888a08f3b23c43ce487d91e221f2438c8f110e1217e478885e903f23c440f481791e2205a45ec8bd119d221e45e888690f722f443d41a391aa068a442c8d51109215e46a88568f5723543d5465191c6194243cc8e310f11f9647087e48f1723843c5486591c221923a1c8f70e8522ee47d8742914f23cc3a148a591f21d0a451c8f50e85228647787428ca322ec32845579146155a44fc8a10aad227644f85568fcb22742ab47e3914e155a3f0c8a50aad078e3f181e28fbb1f840f147d18fca078a3cec7dd03c5068e3e881a2801b1e7400647998f3200323cac79500191e4e3c9800c8f1f1e3c006478b8f160032199c36906650cbe1b4832e86630da419844f38a4e13ca245c5290915123e294848e891b14a424644918a521242200c52b08011016295840487a70e341e943d7871a0f5a1e8c38d07a110be1c7842e8a7f149429f453b8a4a14ea29ec5250a791136233844c875b0e441d6517d846a45f28b1c53122c5)) (q (ReplayFast.packedGroup 6 0x179c69b8d3515f62bd460345e9a6a2037411180fb06aa4d4418b92ad0bd2107440c80d701b62b9457dcae90c32314a572c0af27020b4c1238317017a0dbc6b78d7117760c545a8833d04060a1c1548ccf0c124a540cb8823104e206c3ec9373039232dc28882611ace14bc9b54819862a10749a88317255a17a457280dd01f602bc9c082471ade2d441828cb726e620644008c67050e02f415b4ae5a6a2037420e85e9062e34dc07d9351015e4e041898afb060a42d42f48317255a0b4c1438353067a179c8b882a9081a18046628af50df20da43b38b6b17ca303c94a86b315c92bee2f4835515d12bd62e2907495d3107469c4ae5904214ac61145e9862e4ab49a88313017a0d545f8831515ca08242f48af715ea1da428b8afb249e0cf45744b058fe21f8a57dc61901ba2b9a2f4cae5062a0c5c5f8835526fa17a49bf833d03720a1c59c861915f517a65728209062a0c5c5f892ad050e4d4405e835516b2145c582833f0bd22c72582c315062e4ab45f8835516b22b941438b05067a4d1a9becae504120c5418b8bf1255a4d4405e835526fa2d5c5ac876f0a2e493c19e8b1c963f2d6c9278b1ea6fb0c5418b8bf1255a03ec9a880af27020c4c19e83510552156c300908120ea171459b4ae5862a0c5c5f892ad01f64d44057938106260d549be8353067a0d445718ae515c20aa42e293830ab618048409074a707186406e8ad4a6fb0c5418b8bf126a20c4c06d8ad2a6ef145c60b534784124a6c30c888f26ee2c7261dc58d0741308e32188a697e34d4406e92ad268e4df410780fb26a202bc9c08313017a308c9c1833d0552158c2ad8601210230ec5f84b6d96da30ee7e69075060a09dc8be8ee698474d4406d92ad268e4df41079351050e02f419e93890c3230ec6118b76a7132f046698c238a2e17a694a81970bd12fc63b48bd917e22db461185170c32493a9c3c6f30fc94d1e9c184c126fa1da410780fb26a202bc9c08247050e0c1440e833d0a86223c651c81f17064a5465152ada6a202bc1a89346903b13041079373255a20725c3cb87270b145c0e4538381b64d429bed37d26a202bc1aa87730ede0d4418b93471ae94df607d9351015e4e04123830526f94e0619e835124fd4dfe06e9350a6fb0d5418b937b841e34fc26085431126206c9b98cb4a6d70aa42b68237005604d49b553798a22143c6ad52078412066428592070a7d4d46189935095f72bec56a8b092287065c104929b0df2450a9bbc81f25294dd620983c6a6e705449b8c6b305f54dbe7a882b51f954db65998b07960e34929a9d353166d075e358935d11ba225c43b854303ae123a9b5d171046e141405a81af055215b401551eb8b8a47aa9b4cfc720d60ad47a6536782ce12aa941c20f25054d962848ae4a6c71bdc91a5361841e05fa855cfcf215641e29afd35f1a521304597535f896a12dc59b535d8d621b729adc151269904d609b813503fd4d6621884a2a6af125c23f5355897a347a9a9c4bb16594d4607d911926960cf41a88315060a4d4416f805b22fa158c1548011012d4d4607d82d324fe4d3e0088019012d4d363b7820f09824a0a9a5d0cf05b21984189830522f94d1e07d87850dce0cf415485630ab618049a353498a220f5a9a3d1ab04fe17929a2c371035207fa9a1c4d5217d4d060d583df0a054cfe5ad850916994cf694093110055483e10a882d241d4cee1578deca6730a24925533786624cc41bf533585121c0c0d0920f26670cc4998c821105d4cbe057932ca5c34b841cf532d8c020a9a921c70324854cae10891530eea44dc416837ea5e7030c79045e9a5e607222f3c5e70ab217a2994c3e307f14c9e0758205264b4a6c991d0bb02290986081826105bd4b06960811482df084c29281170f661ee43ce889502de150a990c04301c54c7e21884a6a63b013c12c531b8cc64c0298cc2d903ee0c0a98bc60905514c5637b8726a6274bcc0e3486190c22252988c1a503a54c2e289820f26154c3e0b384a8a61b0574254530b897a472e29f91cb0e494c261d38048a60f111c23f52358ed248d2982d07d05bd4bf697e84310e9e1402981c397072a13fa980c10705bd4bc6144915325e20cc28bfc1ef02b2055c90f928122fd4bfe0ef8116a5fb10c427f84a707c2058a97dc3e125f306cc28152f78ece081430c80c323314bd60d781fea3cb479408b524da49a0722979c7d9104d4bc64108804a49f065c37c924f03914bbe14c90cea5db1e4444e52ab880a100c2ce92ab07ad4bae21890e4a5d316d403383c8a5cf066c19752e5852e478608391e0a5c71ec442247fd8f321ff2970c5cb0f2220f296fd1cb0a7d4b763e6883106fd48963849224a5b744c40e452d9842a4812928c2a70546182c92852d7896e054c2a1848d10ea224a96ac87f11214b4e9098380a5a301d408b52cf86fe0724966c7d910694b2e0758114a59349cc1d052c790e2223c2a14811834a069c8584795829e053417588110f294b160d281a700554b0e0a8817ea5831ee43ee41818a8646dc0c052b58c8a03a44478895226e1ee44629153256a045295fc7b111714af63b5925aa5771b0c3b052b98c9e100a95bc64f05954ad61598670a567172c3c887e8a5631f9c34587e4a55f20d4956c8970a854aae3cd87e0a553017404952a78c120aaa952c4310a021d3c25352a38f16) (q (ReplayFast.packedGroup 6 0xbac9d8c80f0fcd329601e858b194a090a146cded051a36a2967c37d0f3a20b293bd22104850a361468dc908e2394a6c6c207259d0a361468c711c4932961b8836f0fde1fb43e388bd028e4ec43534c7591b2208a638c2b927490a361468e2c986736341389276851f16349f0428d9b92394c096858d00820e246be822f06e20dd434592c911aa090c1568c33049a093c1248c75051a0a3c8d64c3386e20dcc1ba8ca518e20a24619541d82665072a10c58d00820912a0fc58d278b01049e2541d8d1a10baa0dd3d1114909466be822f06e20dd412982510fc61e2c2f5809d055550660ba807ca82f0c6427254158b1a01041cf54138be6188aa08c83711bd503e45e88b4a777010c9dd540d85da502e40a87e2a81308341bf5407906e0dfaa02c77106fd500e274842ea77b1a2c9de52bd84224af29e1c5a927854ef617593bd10254ff635291a3028d4fee1d090f50c3d4fbe138824297cb013c1388be4a7cb0a0c1b9836f031e1bb419253e1808235f413992c9118d4ed634286a4a6930ad41204e0b8be623e26d1c0a109d20f5a6c7c23f1b07441c30f4d7d9b060fcc6be93fd1bda382c1378277276935f69fe8d8f1afa37b42c082410fce1fbc3f588470f5e22cc6d18d8f1b0635f46f693fd0b0236a41f28e3b1c86434c2f893489b4739341f88d829b1f363c6c14d97856238926c7c3991bda382c9f08d8f1b45360e6c18d971b524f8670582ad27de37b41578e249b2f35f46f693fd0b0209146be8ded27fa16043f78843073e38c26c1ce311b0635f46cb53b5a702361a6cbcded27fa16049da8ded27fa16041224d839afa382c7188d83270209bc6f693fd0b024f7c1cf4d839afa38c470582ad27de37b49fe8581073e4f846c182b107ea365a9f0c8450fe235f46f693fd04ee231a6d1ce0b055a4fbc6f68da305624fea6c7c3f707da4f849fd4d7d9c164f946f68033007201046c783f31af9500605083d4a7ff16742e4513981ea44e29fece491c160dcc1ba827f21954fee70582ad27de38c47268e2507ee0abc6d453f98e424f1a9fbd275073d4fd601a83a10f4601ea9f9d3b504814fc642787e0909b43cc42653ef86e20dcc1ba93c9854a4f2415153ed82661e2a86ad0d502f94fae420868b117a1a929f4c471234945be020916f04854f9e028807ca7cb09f49c0516f8fd21e448b753e3813e03229f0c75506e21d7c1b98375055a4f842b1860d04da006415153e186e20dd415682b1054a38929efc8450fe2231a9eec37106ea4f6e30580b905554f6601988c6a7af4e2447d53d5919a23ea976d2ed0b954f4e097868908594f3e2be93cea567160495988c6a21f443c12051778afa1b5c8bb53d18a5603d40f1478f90921e3a9cbc12d272d4f3e34593b8a79b05d436b8b36a79716d4033826ca793158c00c826ca78f161c122910721a54d26050934901994ede2c68041276d4b3696681c6a75f02849d753c5a59209121dac59d07694f0e24993c180ba0f229dfc0a90bf60f5a9dec84307414eee02e812101254ee636b84690d494ede12293b58fde4ece421839ea76306e438c8364a75f1fbc3d780cc8d4322f435046e18eca1b829d6c0bd247d4eae11e93a9a73a03229d3c80d11754e961b8837527314e8e1b8837525254e868d18144a73f027c066539d8f561faa9cdc591217d4e6605782a2a72f051486f88c6a72b16749c9c05107754e4601e814521be090a8b7c59d22dd4e3e24985a907914e36346813308594e2e12286a5271322f43f653858d161a929c1c59107594e061b9837526ff016c132537d8c8a19c257dc4b915f54dee1b486f91141205e40b882ca6d71dd49a8c21124b54d2e41b88baa4e701041cd927304814d1e11b823505b54bbe37c8726a57300ac83e92eea55b00f411e51cba19e0b7c14d825f0aed334e110815d0a921d1c2544cb98f7e0512633c0f52571308e0ae819097e31d1c3ab868297cb01f4887824297c7013c01a807d17771e8c1ce47f783fe04d43fb4b87836a1c542804b778ed2472a5b6c0f701f200aa5adc78123052d160d381a5163f0224041802a963b065c37c832e95eb1b241814ae58ed214242a048198f0215223eac213259517a635d815505f515d6144929483af088c1b780fb06aa4d4418b85e9219e0b649a5875d0ea2196411a8353067a0c4c18a830507ea0b742ba80190036018c2f381ff07e60fa40c981b70b2a13f48b58425087610dc40c8ae50faa1dbc57a8b5926a62d145a0869b03ad2bd63b78247017a083c9bd84c1103a150c8998b868fab2d5c5e08d751972334c9aa85170ed205443ea4ae59032088c07d85e9219e0c541a8831305b20dbc18282dd00324d441a9841d062e0cf400d875d00c607fc0db875107d213f42ba823506aa19641fa85e707e616548b5843b09c610dc2128247017a1dcc5728af515fe2d6c57186190412145c58f4af586aa088c18b80fb0bd2433c32c82d9048e0d4c1a88313062a0c149a8836f05ba00642f383f307d21d4419e801b0eba018c0ff81b709fa10942ba823507ea16548b5843b086e1074271881915ca1dcc0c98661017a083c9aa937b0a862244898938516da18645bb4ae58ee62bd410784c1103a150c449887515f62b945f14afb82a61ac42474af5a6a62bb4572c5c520d1206607d85e9219e0d441899351083a0c5c1aa865907ea) (ReplayFast.packedGroup 6 0x4bd2740c643288d19d60c981f10ce938e60cc8e389cfb08240e34e7984262b9271cc2090391388e3b7935c9c431a2c1754e1b8a5a14bc6968b9d0a2e34ca70cc76f041e4b1c57d4e1782ea2b6a70ac12f28053846097812d1cb9383e68b84b71a35368e0e18d77807a43841214871a7f62eaa26fc87111ad0ff63b792068017372c7118da31c72002c7088e790afe0e8442088bd1aee385c73e83fd1c321a248c686a502d6137a6d1c00b1aee11fa6d0c4e9285e368a005cd771c2e38e40fd8e231c3615f434483f31b420f941f88e151c4217c400540f38a5a14c40798d81863a136a6bbce3907fa3864a398e110afe39e4a398e110a62383c73e852d1c461a2c6c0918c87fb35dc70883fd1b9535de6bb8dca9cfb04b47074d779cf215fc71c83a1108222f46bb4e798082379a6bbce0f1b964f3c71143fd895a1d2c296853103da07d43ac852f0b72386c1fe8e1507da36840e981c317362e7c5ce84b50dde51d21fec3cb1aee386c71184ad0e961d642dc86d70dde0ff2732c12d0d1643449e74e5b845a23548a688da9c7338e471a8e5b007a160471c8449079614b4298852f08e2119c8c48e231d3211048bd8e650252006c2b286851cf20bac177826b04de45bc36784da9cf34ecc4094e5b9c7237d42388e089c7338e4224855d22f6396a71cce391cb7396c74f845d1d15396e23784571d2138e622485310a5e399c2204e13909e1fba6c9c46f08c63a626c0c16b28c646a26bdc1751659137e36784de879714c42998e390796383256ec45d0d49148e40782330fca0bb42f5943487ff05ac04b41fb8b3a167c2cb81fb1cf235ec1ff948b1c26228c6c085231b95228e0c7804528e1148e2ce859f1d0207ec73c8d7b07fe2b742cd85990a96154c29885230a5e00c4a3c91050fce1fbc3f688650f8e22f4451945b1b25228e097845d085a051421786a50d4e054c36a86f7114535ee2ce859f1b9635ec2388e809af716742cf8e811b9600fc2df9478969b00fc1d0883b101e04b4175937323192b7629885331af60f2c6bb45bf8a96154c8d483a10b7e49d2547d389048507ee72d859d0b3e3a0436b84ad0eb216e43a586ef0b2e07ec2978b4d0a5a2d4c73e8add151d07ee0fd81ed03220c64184945922fa384a72dcdcb0b3a167c74086d7291a152c2a986a5119a203c2cb81751b0251647098e5b291204b4a1d5491807a0512a47c8b30c3952362ce859f1d02118473e4e77808246a26c9c5310a66385c1e58e769b0314c42998d9307963602a45c5310a660f0a9ecc27727b1522613e917ca8f314c42999478a90f0fdc6fa5485815e0a9a9fbc7a710a136de02093f69b4f369ca278db6a17b084c85e54839d0e13a4747469f8e421a7a715c2b5055e38aaa40c6d70afa46a2a3fc13305d9171e2e3883ca8fb211c96451038b02440aa3dc601055151e62cf859d1bce0f2c6fb5477831e138aa3acba30a1634daa39c5310a5e516e23a945a9ccf004c85f41c18076070408780c68f3703ac1098539a4e2045a005c4e9071a368c42c879b10d21f84005842e87ff14c4299859f0b3a38441e58e6687fb14b429885230a5e14cc6898d371a6234a41ff83fd0a7214dc27684eb090e12148d04e798a6214cc70c83cb1cf151c613e943c9d0314c42998e2307963a0273ec5310a66167c2ce8e1b079639f2a37c6010c7551b63b984ad23e951ae8f38670a50b02f494254698b0200e4122541d89d250722e3c7910b8d1e5e3cb839ca8cf464c36f54658d161a9aa31c6cf09c5518642983a2a8bf16141cd545d89d21c84699545b888245ec009855d217d516629885332871515e8798840a8ab03343d690dd0291514e23a83ac9c170acc70554518ad6111a5d8c52d0a5e2ec46aa850b1ab5513e2978533267f02e430583e2a4b74374420839ca18700fc86190eaa347006407140f38a5a14c426e40ef81de03cc3c54723a51a1c8a5a7c5310a5e14cc1e183c50ac600641f14b4b84e22f8a59dc14515c7468c3534add8a5e2d34285836115c52a3e296852f15ba07b40fa85330a124cfc59d876f03a602f406d8353151e2cac10980eb24b52b7656e944f1696145c5a7544f8a1614445aa50c3a186211295bc0f5256d51363178422a89718bc3414879898a21e441e51ad825e1a248d654498eea190c1089201a4020dfaa23c773237651168f386728f571eac3c954438eea0dea900d201106551069468724a87f443c0404b078d9e14b429884c1160d50f602d8096a8770bbc175543980ba0f12a1bc77d23054fee5d88ba98a122ea2947c76b0dee4a3a9b2c58527f542de29285130d3642dc8c986dc95bb2b749b28adea2171dec8855149825a1a2c0a2914905d94ee62be93b8a86b0c9c154543380aa095aa18c2b511a950be2aa842ea85b43743d6542ba1c243c2435c86b102550a63f890f0a84f1c2427e5425854e158c13453b1a7620bb2a11c2c1068a0aaa9b3c0a101914c760c6818703fd4b2605091d58be20f528afc59f2639430e3e481449cc3457c8784d978d964d9a652c0a10be2430c1ea4c71a3aa0e82619c04118750a3e3bb8540851b36a46f68e310b1a010414684491afa31c46e48481194a0a3c73093e518653296729812d057e35f43458ca504e609c472493e51b0d31c62248e4d18e2163402092c91b2e0912146c28d1c614f862c5868b0486)))) (q (q (ReplayFast.packedGroup 6 0x563e3cf88d290ef21dc41a417d827a143c0be5577aaee12aa8dcd1b903b6465e09e9196a63308dc11a9318ab1b12f457f558b933626642bb558990c620d2ac3c5a50bc510ee21d8692ab0b084c2a15583840e0df4a08853cab0315942b5866482fb080c0be837eaaff04f4106851906fa05f641888350f9a1f640be557da87612aa86ac1510d664352abdc42510ea2bea5b9d53116e555e63a887492ae555deaac84a8aaeb10cc25355738c5e1cc2ab8c151237155be2b68664aadb109457d4437886e0f6c27e41c78bfa18ea0bec1c702f955ae9bd86f911ca1c92ab4c52923de1bdcab3c87f114d554e2d285de8cb7197c32d51b78996554a29ec7650d361b720bdc515027a14f48db817aaacb313c62b84b11899558e62b8aff097e3132ab0c7510eae10cc3494165894e128c0b283c6aabf0e5c1c984a2935b12dc6274937926a24dc2bb49ab935626b42bb49a7934a269c2bb51b9897a083c09e91b9232155761d7930eaab71c0c0d084f2aab310cc2725557846e08d4a66555582c612a2aa9c43322c531e663c8c80aaa31a6c392554f82ba132c98f552f895254bc251554d81660a9aaa5c1ef095531e663f869b18f155260a99502a5bf4b7c977553f89c654fc2725547854e02cc09355458ed24a0aaa1c12f1aed550623a84aaaa7f10c46cb530b841e42dc34d87372615072e09e81ca8f571eac06650d5a1aa1b72a9ec4c12a771dbc2a1553982ce0c0aa9bc4ad261d123e0aa848ea9bb537493f53f780d60a1203dc051272a4fdc03d553583ca1402a99cd3b097e3472a98c517230954be0b08444aa5b0544941548d82a25232a95c50309fa06bc221481d8ede2072a94c6b10921549e3b98542aa4b1dcc29d5181a3021a9aa91c79303fd54862ce92b2aa3f01041d0551d8982338aa1fc033287d435e359815121ad546e38d88a0aa33139421884e2877b168c1de55178036024a9f9c04127e550ce2d19432aa2b21fc417551387ca140aa88c039273a4f8a001c03900064e769ce8240aa1f06649269314a7631a2c9d850ed8dda179a0e6d0ed07ad072e0e581d50399071e0ed81c6aa1b04b4862550b88e2507a427c3c702060b6212bc5a300aa213c12b55098ee2540aa83c06304d5541620e84e2aa0708349355501874a1652a77c0ad29dd53fe02c84aa9abb107469a4b4196822d5c6ae84bd1add53f60da833aa9f7019c13454eb80c653aaa7ccd3b098234d2a6ec0ff29b9205e3b8820d102d53861bf94110dbd238e02788e2968353845a884bb1681538626084bf1aad1e4e0f894e105b1068e0d18792a6a74d549a94e23886211da6acce231ab10ff626083fca9ef1acc0a891a0a9eb18840ff54f380b6016418154f18ede083c2608542a347003c8d154ef839e038aa76d0f5074553ae17e826aa45f12e491754e9831e060c25454e7842a4abaa64c01129914fd602893f4a9cb12e48894817a6e6205c1bf54e389ca11d46cb4ec580623b12427c7f5109e444aa70c335016a49faa6fc3350551536610694d8a9bb02bc16c54dba372150aa6cc4c1255d535e0fb8126a55f1ddc9578380a9ab1c0c8df54678042038a067d4670a85032e35986de8007033c00180ca91c700d447154d380ba45d2471c07b0f46238aa68c0fb299f086406d8126a99b03ec16c54cb85a61992a64c0190125531e0f281f1024d531601f84710d16462aa61c1532505530602e83c6a97f203c17654bd8d1604b417654bb88261992204c409287552e60a38009019952de10c8126a96b04b471054b391ae1b72a58c2d3054952be0d2813880ef00cc03b52e18afe4b826c7c5871b1d50ae01c942a9cc300e473054ad89a6206295cd3472571472e8b591ca8303083c0c0511b8566446a2dfc0410b7d1a7e2c1869ea95700ec1cf50b78eca42da9b1c50926c549ce2c69272a72f00f49cb516f8afe45baa54d36f20e94c2e3b4930aa2ff079c8bf52598eea496292ec21124b944069c09100968f1194a4d49498412252232ac655168d38e62858e389c3312d470c534980724d22a53c03d0485385622b8e14a2170dc48855431845a50c2a52c03b07414f461b693d0a6f3142c9bc535589824d52a51c211253948161099204a3df143c8f744f18a1e13c2892c36d22490a4e1598292a20700cc881515f84ea457a669c4cf19a54cbe103837ca537082494d51678712459a46dc23111b5235611688d4857b0af49974e1d89a62d6a005c00b1c3952861898364a93f06a419d549d8afe238a9e2c58d08da4f12149c09f0be60a4aa4dc5890741526693f82a2a61f1b2c98754978b4a169c3b05495845a524e3c587e70479473628b91cca16f12ec85b548d8d660be2a45c43103561402a3cc217032151c63ab87510d26194aa31c0650789516e0f781e703a551661418098a87716b41e3543580c207faa17c0eb0801500e69c93fb9a4212f459c53b3843203e40ff52f586160c6c13352c7825a35da93ac59f04ad01de138910f00ed481e6be82711b0d46a6106817c9293142c29f4947928e25242bb4a83840e08441068a829c471b3c9b64d63896a388a433c88510cd299e53384b714f12d4e25e85151f492d1e5a38b53168e12cc6b1465b8cb615da8c4c6190ece19c2882c0eb0c861012870c2270f0e1522868c0af05513a7e3a487510e613a463bc86ee9d17087c47a8b1f0a5e) (ReplayFast.packedGroup 6 0x113c7d14ed39da63b241398f08ac3b3c847b981c31f91586e7a89077208a3e4481a88e120dd58667908fbf1f7a3dcc7e788e11f91585e2838b68a3fb47f41cf561588d6507a7d9cfe704ea3eca7edcfdb1ef611747f556138b123fbab08c58b20f145de0ba9176ac034714b008ee4a2db16142bf8feca10716042c3858d21053c0e2d782689deb41e42388f929ddb09cc9594ec1a2da162c2c690489d773bb475d8ebd08b23b02776ceed08e2116c7814eed9dea1174776541784e2505ab07c2b11f01583680c82b120d5582e83684711f195826824904108d23e1ab03d1c51dca580476151c5ac0e47147d5560784ee09c47ff53f59f824fd47df560582ea3e3ab01d18708ba11c481f560184ee09cc76855ff8d121a9aafecee71d860ac476a4b1b96662bfc5918b1b161a4cd459855fba5b22c8aafccee11ff657de1388fc6abeb0fd474f55f38b8a34da501c8a51406337aaf8cd3529ce33828fbd5a919c5280e3ba8a0323ee3112af7cbf3181249545b155ed8b4a57ae2c785e2abd312c469255e3a08a507c7e54077809e01daae8cee11f8e09dc83455c989ca136c0ae84aaab832c8c25e8cd8ab7f34942598b32ab4f302c60384b5180555dea9c8324927b24f4ae8557197e6539c603555599be34dc69a8b9f040e1714af355419816301c2608aecaa233004603851516c553e66058c010976301a814c2af2051505e0279110859f0b3c74f53e185a656729d5c5f120294446019911104854d5601f847123153fe6028804f1ff14ac618d9416a4430ad491052af813e0abc9d5526b807a3aea930c587048547d62c29086a3cf41ac80c906d20d23d3482693691f8e3e34818857b046217cc01b838b0b3a4ac4122516f9f9640741589074a02740441588fbe96af3f04158901295bf2b7c5ab4cfd8ee65112661c4e52a82138a5c8c199032e330a412c82510124ada5abd5c117211f7646287dc966f0a2495b4a07966e56fc68f84b31a51280e106820715b50b3e189841d059e1984331955701f60fd49308b5701165304501831b004a1d5cae889f106c22b7c5034a03863618d4167955722d60d2431c862f06c22d5c09280fb07ea498420e860f14052e4e8269069208245bc7e34a03860e021403580fb062618f413e94cd24fe548c010814b1726280c6718cdf269a2c8a501cadf06f220cc4628c4514064d4ca734b57859e03ec1fa926107ce555c317841d0216531ca6b8cfd16ad39f60cc850b1cf92d5e3a885030cc618d4137875706360a14169955501762d5c8b58397002e12acae884e320aa419c82f84e914452d5e1a486390cc617f43ab82a924fe5554abb935f09c6465a167c31906c218d431c862f083a0c4c30784132ade0c6c5ab82ce927b28c4ae4893ca32f3d348348fc720321604a885155a6a64d545994cfd8636569a660d04127e63f1a65bc4a926bd32a609693e0988b1dd43384b93860e55840b44b53a2aa3e2a5a8d1e70cdd281e9578a26940735bc65b8b512b8e0544a7c926a859f18f46718a03060e337c59195c10ede47d41674a03abc22c8a452c77323e910de09e8b52859f1dbc107852506921c643a8863d18fa32a45028a07140631145c9957119820db43598151232e065c14488a5059e33f421b8ceaaae332a45c9957119e557862608cdeaa7b00e49594b5795be54f456f863d2bc2578c41a88330eee225c46285430ce22d5aa9ec63d0ee2501441a88332bd2225c462953d0ce22cd2af4c63d2bc61dc41bf8833118a19c469a466d8eea19b221bc4370cb5579e3ba866d2bcb232c90a55e3993e35bc92c8bbcaa230abca8855e195be0de25abd4f916ad577e6628d2d2672322aaeecb9f09822b6aaedcc5309822bfa068c29901a20b0256fd5c1041a081c56f55d989ca10d427155d78dee066428884f2aba312b4ae855d583de07dc05d90b8aba706ac90f42598d3612ec2898b7680ab015412c515d8eca13048ae50b3a1664a52457c7c9115d34163b88d04aba335649af535da8224d72549c20d04062a4aae7c6f7197d2e3e2848b8eab9b08542a140cf8ede1ac425a80cea9c31acca7053f38b1a4fca1dec0550779572e0218092a21f443c03e535582d64d4c9aa84bf1a35326e25b8c9a9933130425c8c98a8ff1a2ca3f4d058eca341296fc51725bd57262608a24ab8f1dbc3b88d00a9c31dc4a7055c581f201a2ae1c435094d570610a8209041e2b62001c1c3000556fe25f84b91a2d2cde5968b2f09622cdaadec605055556ee28585151a3156e6987935eab6f1644aa955b58432036409355b38b5a0f0aa6bc1e729ad5556033943aa6db2e542858cfea6bf4d7c9b64d59aabe55525c8cb2504062e4232ac65526a63562ad8c237058156be3b887751a7556b666d8ce309623362ad5c4b5190d56a625a8cdaab4f163caa9556f8ace55baad2c0ad015607faad1c04701c5548e3af875d05a60b54a9150f78ebe1d74ac8954d21ed568600780110211567e03083c6ab3b181415354e9a98253a2acdc0b503fd5666256930d2b2f34ec25a8d26ab2b15cc22251978692465c0cb8cc0a6ab4d5469b557f846e27fca7e89d2a9ab0acc97750b3a1664bba8c0c4bf2afd25260a5830291bb06640f148a58a4a53544a442cf8d660db407a93d11016237445282cf01961b7437e870104a615f48c055938dee3332ac8c6050549)) (q (ReplayFast.packedGroup 6 0x162c01c88db229a0912b42c6c709514c5e19b9316acf759ec16d56838ac6156c2f2538b8b164e2ab40cb6300ea2b6a989c19726264a5286cc20b00ea4362a7ad4f50dcd03fe00c80ff04d61b9a348c6910d1e1d82b3fc6c30ec21a44255567d88d611c47bd567b81fe0aa2a2cc18f28b1567e8ba85a92b3e019c37356798b5609aab3bc18f04fa0262b3ac27f16854d763b8935d06fd59ce10280c30391477607a91dcace3193c12488e8acdf163c2ef566b8d7e1af42bb565f8c8619c2918c2112461590e35884b90dbd582618e83190bcd54a636084c90ddd50de1088075246348c408b48af915e051a9a1c153097254a23e7c7cf24294ca63b99584a24b1de439848038b8a1db4074912710064492040c73d0ce501fe36084a880030204000807e834f011c9cd41a5863208740d284cf081e15243a3965f034e06aca1b8cd32c12107420d835d184653a4b1e85632c82011499441a5ac1210749a1821d2ca2106c207835d03a60d4c1a381a70546069418c901f2c8506961f8821d2c12074c0d281ab2cd6110426a8480acd7106c207860f06a611fcb35566d9a3a190c684566bac8e34746848cd92cd3190c0a155b3878656ccb33c5b10ec15996a4b85deacc745940e9566183e2074ab2fd6092cbb08740e9565ba5d20b7c33195b2aca31e0426c8548a6875944b04841b043a074c8b281a90356069c0d294c709b2133c26a84412686198c32e835306ba0c6415496452c862d4c1f8901eac8730f462b8c55179a2aa4b218c4aa6870874b0481d32ca245940d381a903e2433cb2d835d22e20aa42ad860126860fe2b2dc21d2c12074c0f890cf05be069c0d4800f06ba0c6418482a90ac609aab2cd347005641f402d82deaca30874b28818f0a915946b04821d03a607c420e81a7035606a43a482df219e016c207827d012a0114b289171055218041fc565185765942b2bc23505c159561088c44aca70e541c883f8aca30a6c994564984220dfa9d3c52b06da193c9d382cca1bf437c09f560b842248c408856098632592279fcf3f2c165822b27c6431889592e9188118933726644cd802aac93106c10e964b21c215243c0840f07e65922b26c5652b3d59262409648ac97106c26c84d5081e0fcc18a964981b65914b23d46b208641cc2388f8eac8b342468f8ab91a3a336460096438b8a5122b20c5590ac618eab1fc30904d558f602e8094aa1f0814061950eac771d443a28682a66f175c2e8912883ab0a243ba864503aa0b2c0ec81dd266d07564029137104220b419881d52429494e95b8c6710c6202a0a4c5d30bb244a20a1c77524a60dea002c149000a050ab1cc5a90bc558de2c785630bfe45142f05493845a09c40279492ac5709fc876520ba4163d42781c2d31e05585e3b987691a0d57b660e95e9984214445b555c78a2a585aacccf512aeb0abc80e54ab8b0a52aa99ac2152669532e30294caa2db16348b651f58c1e47d2682c76f1a092a4e1058a92aaab1b0caba54ff8eda571a933c64f24cd52c630294b0968f00d45a353498b0e4d22a7dc709245946de36191b6a81b16d4a7d53418e224d0297ec03d29291fde1c987f6a15b08cca064feda6064bf23cac1510f2934a602e94fe9a2f345c7f68d37095e34a267eccfd2a4d19de33b95ec94cf34d4697850b174129863b7853e859f0b3c74f494f8026006c04b494b9296299c4a7494ba15a252c25c8a60a15b130425a8946859f18bc167501fa15a586480f82af1ea547de02e8096a05309cc80042cf859e3a7a7f6cd17097657a27dcc5a50b22178a68bcd1b1a3e12d468b4f3fac1211942338f94934f15dc49b89a7096e2682791cf23056a0acc7dc4f239e7e0ac47914fa3a0d63e4c83a90371cca41e27b7c7f91061280e7f690291edd199600a801d012d0b3e20987570cca58ccb158a03261a0c541b0841d059e57b4748860f1f4618f43ab95a72aaa56648fb9635842a31127d1ca03059e0c541b0841d0c1e3e8cab84a0386c20d54501563380ba50ea501c41d0eae58ac16795ed1d220c94332860f29e650ec987935f140558c60c181feac5f3f1c83482731ff558b66788b8d0a1633bab15c665031e0d541b084ad0c1e1074501562982fe1f3c1bc4f0380b63c0ab01c1ef0a012216442883e9b6f16346db51fd8386051c00480c6a30f162401f847123f92d4eb018b53230d54967a882731e6151aea358f9508d63e1aa35c46f08da4122332d5790cc940263b9946b2a493ece07d81269da73b4c7d9827704e24022b13c5af04cd1ffe2fd87ff11b547a63b991e90ce158962598c18a99716bca6546658cca3a7ab11cc3d25b2314ab10cbf325b2301ab0fc58100a24442b0cd0ad0562407aafad07526a73b9c13b8fcc9cc304b4730509d89024552332c41d0eae0b3caf686651d220d841aa909d07e21994307848126a557be10f94d703214d4e31e8fa32aaa4d4c10f8c232b5a08546229596a13b0b3c307863d2bdd311662292148ebb085484e46658cca12b416795f506aa10743ae560188d60e827d1cfa3063a280e56f8a029f4757c431e95551f46539c84ec20917151d76af683f12ae25804b0c4665895a57d41aa836129ae531c2d785fd0c1e1d443ae87490eae1074209866505ae080410f8a038c7a280caf84fa38c7a2294aaa4c4591963112228c45108c64272227c46908c2) (q (ReplayFast.packedGroup 6 0x19ca259c93f0966286ab97ca5914a55cb6075892692a312ec4a8572b862e27c2966d2cd2c9129263228a48ae5309c476c57278dee1dac392572587260e5c92757238186363280cd0191f8d5836b068fc6a03340641578f4cae4307d43b04c7180821634638941cae3f18cc2f15653862a27c2afbc85325914a8ea2b839a87b3003442e83d8a22308b401c80a125452c1611685870be22c141224479872211e286ac0330b0e360c120505f8f0249b222dcfc7072241042c68ee1072657dc137904d00a20e5c82f831b060e0c4c18c911124f628cc4e289f1127e116422d877104224352afbc01f0abe159c4c48fc72bee09dc7fd906904d60c2c5a140558b460152b0cc60f2c314a0e0ae9282804b00940eb89f0a607038c80f51d984164b42523c76d01d6190c2e291d8948302f48ff494387260e5c29285290a56291c4a18a41099e493a941c393072e133c252526382a612dc94151d7872a0e5c4eb9263144527668eb8e3892db18649774025924227c41a9802485af407c4cd4029841653da012c9f12ca602f4012801701c6258401489d905ae25b24f1c391072e11da4b6c35914750b5eb8a833f12da0b5a4ecc2b926050b5e10282d723fe278c99389d885af08143eb91310f72224494d92cb148d00a6b298025002e038c189833f0ae200a42b6841b05720d6498181b70e2e0b5c4c4565392c20d54b2997152e3e106c3198029003e009400b8a3b1336284c51380c3264d5c7e1aa96530abe15b41a8863a85af007c2af8567002e14b41138787012a178cb03826b29d60b5a981c395072e4c0c27e81f10ea2433a16bc2ff05ad5c7632188a494e31ae494d4971a01e3d141578fbc92db25b4288851714e125b64b8850912d95c6e3c587a100f9493e0ae84a4a49b1b04aaf47ff844252b23e9c1970df20da43b3864301d614ac28c91ff249e49343e98615103e217c4508697252a48a488285a10ffd59461109650ae331b04266955eae2f0e541cb9426ae2b198c1c98395020e1032b89c2892e195c460d59302ae1b1f5493792b694b3130425b970d14b21b04527570f87260e5c0a8815313915c3625684b72abe293a866c107219927264e48d97149d3d5e2ac85650ba23d5a33ac6f90ce94ef609693bca68b085c9a2551daa3a2c8ab85cb8b19ca57b68a18cbaa6634cc499755c7ab8e57b2a1dd31b28760b7ab84c467283d5c1e3b084f72e055c162098ed6ae071a442225701aa622d8ab7fc49308fd5bf680f8bccadf7145c1049234adf3590420994c0adef02dc1f156f58c120cdc15556f389ee11fa2ffc5fd0bfe1d829b0c4c102a24d82548d531152133ce5d68cf31aae54c46af55c38bfa1804908516d88ce49ea841c6c12b853f5e841916d1fae15ec7ea47cb82a612dc0bf87cb09195bc6300947b054a02cc16f56efa2b600128d8c03f08da46c2b76c0fb05bd13460ae86c109a2129a8a7c199229d5bae104850b0a8154ee109953aadd318bcb73c77b235546be8d78004adcb2f34554807515fd54e63659538ac97101c76b50c18aca15742ef48dd84d6432c02f90ce8c47096c16f440381d6081c1b3852b242a512441a88dd1066231441a88630f761dd4108965f0c8603ac2bd8403022a17c406180bf0c464304b4652d58422030cb255213a426044a8a7c2090a16453c96a84f2adc700440219240adc30abc9db56df88d6529212ac80f045e1a2c09687e50f16095471052bb8a624aea0ecc5650aba17920d7c431170d04660d7843909fd044e08981d9023102063b688311066236446280810dbd5b761b581510fa15b6e23184611f295b663b581990a223632b6bc0eb26d5479607591e5220913d62a092d509e94cce90b819726650cbe39b832ea25f03ac89756d584ea1b7a5a8cb512375566e15180b32b3551163b9944526514ad63b992b526514b762e2827a8d1b083496e413382661a32b69c581047d176e2ea85db0aed5b4697180c6ad9f15a42b085deab2b04dcaca92c4ac2715fcb0945e18ac6156c2f056cd8ac6156c2ef5657846e595a811c3750f0619643b04f578ca61a0a791cf2320463f5c1578f56ad97101ca6956c98b0e360c9a44a8b841a084454542318462027c3c556c78a6214ccb5e4a8f8b162a3caff56c5825e1174b61c689085d5b063c2868296ef145c1048b76ad7f4ca4890921490ff1434479487390fe21cab5ec5a907855ae60d996b88163010c058524da49a1c92946c725251a5012b5dd40711d94f062d493c0a823504436d56b9835e00aa931c1b524c55ade38687110aed5ad63bd9572ad671fc49a456b18a4e149469656af8b4e1b0c2bb56adad3238cab55c1c310b25aa6443851c808f011c85f56a780765a44429839ead4b14ac29380a90bf60f62b51c18f012d220eb4988832d295a863bf969f8d821bbab4ec46f1b9d5a6e420839aad2314ac2939690ad3311ac2388ddead2b149c2929694ad2f09bc6db442b8a4e14a4344842a90cf149c294868908aa5a5c433842aad2f149c292872108aa146a058c0b100555a56390851aad2714ac29385f107a10ed6295852907695a4605083d2ad1f070c28e4883908e220a1dbc051076d1a3634682eaad1b17c41eb568b89a201fab44c51724091ffe11887fe9daf019c76b56878bae17442bb4f119e2209b28a6c4d521c13b5e2da83c69d633b2c77d8eb11dae) (ReplayFast.packedGroup 6 0x27f2210c96d091225644ad896b12ca10844bb44898912277c4df89db13ca27a41b586bb0ece55a2244c5610ade2624307863b0912273c5398a8108422952244c2052c9e12241a88a0c8913065c1b482050a561be43b392ef11d6239443181e3114212248824989846e407cad889a3135e264c4cf84218d7610824b6c23712ce08144b6901f2b6226824b6ca650ac215bc307863b2c9e0d444fe49618eae55f24a3d01f2b62562a4a2c7490a92250e00e8561046a005426984d52aa6024c49fd607050a2612493c64328d9248630795b092231444b934907817a56c2476c20b00ea05e2197c32f05f10e5e3b3896c836b06d41cb48d78cba0b8244ec20f097a150a44cc5c510511cae3b5837a8e531cac399872890ff124c9744829842a201e32180288fb7132403f44dfac86137c9a147cf9a722e7c2888d2c8deb1634b09461f9f1a5b6c7c7456784e64e5a2afc8d5007a437a29cc7570e921bba26cc0450129116e3b5944106f5116600b870f0e265a1a229c50f0a3214546b5444b8412081c1028ab4872f08dc38a833a872b081c102891c8727145c393439198262d945fb9531182d00a63ba9200804b0974ae24017802e00a443f972a803f08343e791a8802f14e41c98029003e0e442b383971312289c2698a1b004a005c13a8277061609ac7d68faf08b23ed200bc44b02d6005c29c801f012e0e441cb8eba804b14e4225816b002e007c04b855f0ace009433385e3072a107437a43959d960e441ca83971e023bec7798f0908a631c4775444b889624fc1c9802909b2289a225c93f10fe594a1c9c61f04de112c22d82830725187e225845b003e005c4148096804b009429cc31b005110663bf91aa804b28bc29c89890c3e007c3ed856704d6009401489c5124210648ce8a13136603d43278249059a201c89b881b105a17a444c8a1f2e32289a012c01f0ace09ac0148017004a27c44e289b30646092404b8ed08a73187c014972b0896005c00f810b012a116c0148391072e14e451384d31d76286a43fc44b29cd187e30f8829863a00a230fc61f083e28ba3edc30b00511bd649080751311192e41983788c3f24844c48075127d15c615c93168a732484108844b0eee150c29c889514261ee4b8a8881136514e607585388adb030c1448f3a872700a4367844b07220e4c5c9444d86ce066496743878ed214fa014c3870052275a1c3c34914761134890850d070d11368908a330d360e441cb8fa8870f00a48eb41e18dea1bcc44e41a18d661b72014c947143600a432581a1083a0e4c1cb83871b2e106c0d285710ada0c9cb8887170a5a28cc0f087650df20da434d844d004a27c41b78787081e187cab787610d5629a446b88a10a4e288a226c6f9089a08441068910889b1a6c3b2844b06fe4a34418850d11b2113429e41a183422582325ca27128e286c51981e107220e5c34d85131f51187e4dc8a49136910867ce887310fd0e1e0d2841d13c507860148a3a834300a451d89470342146450d41a18342251c82f894503c2081cb2941e1a0be07844a181a1128e28f44e48a330eca1f6c4db80251052190c323864b280e251c0d08a57004a241c51987650df2065c2258387113623b429f8725223e4bbc5298695113e108445989272e46187a414c7650df20da445d8837265d1f6e37c819706d20e441ca864f1176229c3ed88cf03924a1497741e1a0be06844e48a330eca1be40cb8369128e0e1cb8a8413082226dc4938a57040a03a432290e303c222ecab587db101a20a434c81c92336454c1668b1d013e00dc095829104aa32e282fc1a1139228cc3b286f9032e0da44a382032e1e417c4db8479147a438c20980e9124d438e22590e3081e294a23cc52b08f1417e4a3970f0406112cb8a8025147a4614997852b14a620d40f1841d2e5906861c8839716a500a6b8b89471436417c511924d14660da4381841d2506106c0d0850f00521c0c2938369145e287c3b686430d62559c4795283a0be4a0c4f181a512c1278e4a3844b003e005c27089e2a507417c1b48a230e06493420d81a10053149c5198393072e365c941893f145e24844e2876d0c8603ac014524d9426103c82f51c7841a48524e4ca33128e0e4c1cb89c8a33f1d5c255505fa0be289a890c9471435417e4a38a1b06c225842258355233e27c27cec427091d272635886b3139126e6321864f137111361c983970d621acc2264a7b859e5bb2534c44b0dba1acc4e24a63841e536a52fc77d23bd296643288cd2bfd293e3b8940893c7024c22d484d8afa213445549cd84264ad24b4c213238d25463b49649224256124a6c2892285251e1c8839708fd12cea0f8ec888f3193ca0d444d94be365c4e6444b87220e5c256844b2e4a113423c847714b111e622684ad08965c949268950889b12b41c98397089612940f3955f0e8e1524b92924d0722253453d84bf08ee5cba225c479095a112c226905f144d11362269737143d11e650f84af095a5ce2226c397095a11e2225c4ad0ae2157c2b685672e6a12cc4a38a6308962d6c4f18a69097e293a225c4ad07220e5c23b84b312d215b42b3855f0ae2251c1c88397149e04f42268f9d08963e62259c4ad13c612cab9ad735143d5ce64f18a1aae6f28cc2588a1aae6b12dc49f4951897a254252cca59128903f607e840cae671dac91857318eea))))) (q (q (q (ReplayFast.packedGroup 6 0xbc05e8359046a08dc6339267256e477405493bf10ba1e7c3d88055019a471433e901e85eb0d641b682f5140229143b5852b0c9e4974b248835105a20bc3dd8863226e233c4408c67256e59c4035898f10aa27841a58909036a26943788a6f0566228498a84ed13c5215611a937b0d6629e42ee828485eb0d643b482f529ce0e0496c925d106a20b428487bb10c644dc440802f14221e9e6339267256e4774b3893bf10ba21543d3884927ce12dc88942f584260d644f982f513a60d2c0da899713fe2b949b1888f112a44dc3dc92b705661f5217ac3590c9e27943b482130a4a03a41b68235046e27f4504831b13020924b388ff31fea0ca417a49fd86b2193c4f287690a4a0db435988bb06ba203459b8996861f0d641b682352a720c3c4fe8a09096a1ac48df953aa55f030cb89528f883628aa946d1f312354a168f989e0a5073c040c8524d8356470a903c58f0c7501960329434a4031444a8751fd81864d428ebc21901b6472e85c81d2a39302e430582a6a38708648e151b9820a00aa8cec1df02fd09661098258a2ff1424602516b83324744a8a932ea2bb017426c514784264722894d3f1077110be097842ea24315a42d585a9223f01a401545cfab8a00aa2e6c4c70a92079c98f454b8b9e152c2e64f57806250622d6c5ad2ccd005e00b8f56a22b005c98250f9802e56522edc0170bb502c600b80b0a1ef005cb5b50e7802e5aba871c0172d71437e00b9658a173005c9624149802e0522858c017266d42b600b966aa107005cb43507d802e5752408c0171021196e00b865a9d17005c745505f802e51c258fc017163d2d1600b8b44a047005c95c4b6d802e2db27ffc01723953ebe00b933c9f5b005c8b54fa9802e45fa7cec01721cd194e00b86529e77005c88a4f0d802e451a784c0172251057e00b815e9e03005c85c4163802e058a753c017216100ae00b802a8aef005c2bb432f906220b440d881f065d23e6390854c8f5b3a9c39087ad0f6222f445c86a70aaa23e2732c3ff089208d4b0385611cca0eb47df4e659f9e59f41ffc3ff1cc93bce01d96d10741399677982351efd0ffe11a960704de007400a83ff2d4658ba1ffc2352c0e09bc1ac801d002a3c041248e65007a09cc81a907707fe43e2732cfcb1f7a39947e74f0186b208d411b8fab1ffe3fd47f99003007a1a2c09693cf0dae3aec4668289297d3bee80e82731fe53bce7b982731f213bae1a6836312b53b2e01e8ebb8d164e2a758c351123928c61aa89ae926f15cc2b0856f0ad2264c1848936943b28c451284b51439272e1ac8289137e3aec1a381b5067a25644e58eb113813aee4df834913a1242e096868b215923fe47f89052db2242a758c2070a225b64159928e99730834b144c719afa002c0ff4b9383e65c8251dc209147505ee25e817a901309bc4044025810a0092545c6452e610e7601d839c94e71c243984a6b842a5afa517d523145d29a6264908294cb1ddcae64a5da40e37b2311c6590c45296e2c496de94af08545454a5584224852529c52d204529463bb96168ae302bc2b84a4d802e0b0c1ac907c94930daca7b4a3d806e47f251dc76925bd05ee101817a8f2b08cc3ca4a3380724aba517c60521ed289e3b791b8944709dcb0f445188d21142510c20322b926ae3b880ca934f0d4c4cb49a1802e08d4a9c89a1134a15cc2b0856f0ad2269c25a89aa943f18bc80f4a1b8b0a187250bcfb71fe609c404a8ed49013007411a80152c0e063c04842f5901620240f182f50e85284e4e9819712b92526292835906da08d43bb8381106a20b40f189491141275614489d493ef257428b8a0093e327dc28b89f093ef25ac284896e93e3144453749e58de21bdc37c957e93c720b489b883506da03a410888e905ee078a4edc76b2c924cbc48949d78066524a4e7c3071381272613889c59daa26e6184809093570c744d549498d5625224dbd3230a8126d601d939e9367081c94849b1862a02424cfc95b0186246a4c4c5610ad2178a490c0bd12410d664d88235046e53341ac496d8b8a19ca4a5c5730ac215bc11a85692a720c24185894a92cf0574b454965855a008c11b80152605251e242892889130384ad84359936212241ac8947084525861ae8912865718ec80f42f386560bc417991a0928f08d411b914a928b1dacb24494381d648c248fc51725b119b633688cb2885242611b949e91e73ac478648eb8b8a00a2472ca5112ca267c4fb8a5b01865b62439c64324a91f4e108964e8913041c331965686b326c411a82372aae4d1c98d914b05b20d64244801d0ea248b40fb87490ae6009c11a80152306250c22281a512c2024c27086ed127d122611b85730ac215bc2b4848886b308dc2b985610ade15a41ac848987ce0fa44a343599362555c48f89b1268e1d2411b823505b207a4aab914b0ea207c42a484ad0a061d5c98c894506760d644af89c30d76288450b89d51f3a143c43988f2884315cc2b0856f0ad2562a1acc9b12aae4d1c11a931b046e452c16c80e503d21d5c98c89450ac200543a4875103e242fc00e81f70a9215cc0138503088a2584256833b0c7a28fc526896714ba143c1ac842107f218e44d080c31e9d0d664b38205136208d411b914b14ca242416c81f1268e1d4419d89dd263628fc07295570046005405e80e3055a1f4c535936b06b2) (ReplayFast.packedGroup 6 0x14941ac80e906da0d741a8834512ba27944e98a13061e2c7417989c08e3b26642b0856f0e3218ec3b38359046e186416b92a08d570d6448a8249123115d6208805489d7084c1058a01034a24ea243c4b92a910d3e31d8964869b24d403a897a8687084c102896e819b0d6441988c5151628dc28b80cc86570cac53b43418426045217bc0e9228d02a6288916a80ab02a402a85350cce108a17ac431094907561ac891d05ee244c94d8895118a42bc7588916819b185430c8645042603a43b9852506da20d441688970f7644dc9948541022e04548a982cd0e3a00bc13a809f0b3e228436987a881530bd40ea8359019a03a402a80a90c8a0d044ae89772caa4dac3078619017a56c44ab434186ba0bd40ea8359019a03a402a86670ac215bc11b863b0842407c05e936b13d90bd60ea80a900aa0bd4195c35914fa25bc1ab8341250a269217ac1d500aa02a417a834106ae015400e8015034a024c870866706b215842b4832b0bc620244c8897b23e625fa195c561046a15a414283210bbd0bd61a886670ac2008c2b78237002a038c195895683ab02a40ea835b12bd0b5e05e901e83ab0334054895f0e320d6407480550c8a009c00e8023046e00541b182f52caa4dac30780bd05ad0336054805506b2244c491892d019a24c41ad834f06c60bd448d89170512075492986f10e060f34916892a819b033417bc35906ae0d049468916819b0d64322891d06ba245c30c8c45034a083448740a986b2015432280a90686248c496891b069a245c24389310ece03340cb835901ea14ac11a8395123a0dfc41a882d27a244dc9bd814b059a1aac17b83031231121e1af8916869b065c1ac864523e60a2449892b70efa201489b8821117e0cc439986f10ce2183c398434380aa02a41a1820506b203a41a681150f6644dc8a9835913aa10821a6c027003a008c00a80c313350d0e1a889ed00aa0d6407486452caa24849b540a981520d0c1a68a368687009c00e8023002a266c02a80a906860d6407480c326d60d2419e8a0c868706e41ac8023046e0054498834d0686038c48b891d2c324962054c1b500aa121c1a280a8890f0d6402a864501d24bdc1a2842081531d9c1ac892b122e1bdc2888619118242ba02ad28f145602a402a848709d60d144f044eb89d615d41a8834513a515d696c85170a1615d44f489df0ef618c45394575836a0d3453a44eb92b63bac0da833f12ee25744f892d8890f121c02a80a914564a3c2ba87a712be084c1ac84eb0b42030c94e87b9112a20cc94d8381141a274c385957e89d7142c27592d9132d1e9e1ac80e9134a27844b78a0123fa1d8c3b58a7d0e1655ca2bac48700aa02a494783590aea26944f0896f018606d41a18205253a29bc53e87b5033227c43cfd1312ce515d601180a9002a038c2438055046e084c2ba895712b606d41a1896b12ee58649b1457584260d642ba85a101864a743dc889525361e7c1aa89e88f3f06d41a18a748b4326540da89a28aeb13ac19e899489d7084c1ac80c313b24a72243c05501524a3c489892d123606d4495850b067a4b6448e405581524a3c1ac836d00aa13ac4898923125a08240cb80cd0a5603d448e94e707024b6441a85170a16145443181e3126224ac4928c6724ce121c38483cd245624a2275c05506a213ac02a82ad015228ac2d0879f0c6615d23cfc22b12ba241494f8a0c8b430d7c02a457586b21ddc483925c89d74a3c512419b86a22802066c3771d61015601180a9002a038c515928f06b213ac0cd80cd00aa26944b78289104a15d202ac35904560154144895712024a7a02ac35922864adc02a880a89d702a494783591226248c49689170412065c1449253256e0f344058805112e218c9e8882124ce4a2c39986f10e0615042a1892b0a2a121c27e8925086224a20cdc0a9251e0d640cd8a45134a25bc144820501864adc937929c83370d64074802301520054071928f033613ac4b189f3133a1ddc8fe44eb86b213ac4ab89970eee539c1c092d924ba268441a882d0a1603044c987bb10c644dc3d3888089d70d64144970d256e030c89b920f12b9066e1ac8355019a25dc95789ae819b0d6411b89630ada2672054c353015101561ac864f0df21da4109852501d20db444b87bb10c639e4ac287d522e6319c933802f00a203340cd84851176203402a419ba2260eec2d093a6819b0e3405083590456214442587b1001a215c066819b277e209494540a994564a3c1ac80a9124624b448e852b0c9e1ddca73838125b220d4416886318ce499c1e684eb1262144c2848925125606ac0da84ff123610c44a3937a89d70d641a7836329f6246c48b9335125502a61ac80a905ea13ac53e8a45069e0d8c4f089a50512494c95b83cd100a53ec410933914dd13ae1ac82370eee497405e84eb14960d8c50f899c89d70d643bb925d070220d43dd8881005e20b489b886325b2539c0dc864f18ce499c95b91dd01421e7c27580558f4e01523cfc051071a0e0441b8777042614941ac80e906da08ac45d848522262144425800d10ae4efc0ce894913c6270a17ac35913e628341a7836313a6265c1449253256e0f3440294fb10424ce44ff40a985ea28944f6876903720d6411a94e707024b6492e8835105a142405e87bb10c644dc44080551486271c0d5921f2a72250425b8a3e80ab)) (q (ReplayFast.packedGroup 6 0x92480141c9825a03141ac8023045608d400a868b05da204c40a87c70392038c0dc813f000a08e42378fc883933c84798823b04961f8a0dac903121a06d41a388fe838b066c08880c506b203c4137801d046a08dc00a816b00ea024476a8ed91d863b44145823b05620abc1258ee71d523ba475c83ef12160e3476e419b82220d6407880e9019a01541fd8237120226bc4ca85a1068e0cf42938957069e265cb6c851103321dac4ed844d017e03049668835105e20ac467922723a22444477845d0d12403c3ca9148822303141ac80f1019a09bc0118237002a0c9c088819b03720d94071856d038a0c541a641c586b203140cd8111002a06e4066832706ca09bc00e8235038a09244d88ed0838b08dc1ac80f10336008c08880150372038c2b680cd064e0d94182899283370444062835901e209bc00e8235046e00540e2819b03920a247f98ed5049202441848315138107261958956833703140788111033607161ac823700ea07141248271236a24da0e2c359046a08dc7f98ff51f560a240e2419b822203141ac826f003a08d411b801503363fcc7fa8fab1da20a24048816b038b071449b419b822203141ac826f003a08dc00a824903363edc7618289012205ac49b419b818a03c41088379039220d2088c0c506b203c407480cd055a0d441ae834f033625dc4ae89db106220d441687f90f7644dc13c8111017a56c4307863312e61914af382cd0b7209cc732427986b208d48e280750b7224cc1848959049209e47fa81c5a0063dfc171855e833703c41a8835d069e0d640748055032e066c1c981c5017a491c20789f6838b066cad8860f06a20e4c4f280f100aa18cc50291cd081e28020cdc0f106a20d741a780c504de15842b4819b2b62183c0e286f925221464b8f83fe856f1914af341c5833656c407880cd00aa13ac3198a80833703c40668055033613ac2088a80833702f41ac80f101d24af2078c0cd126203c4758834506ba1dac4ed891b122620d441782070fb2233c187860f2b6202f416b91fe81e303c4066893106b2008c11b8015122e0a2448d81b5068e0cf4495891301c6247437b85112c3226ca078c0c504de007411a8237002a03c2066c35f019a03141378359003a08d411b801506920d844ab895b05123fcc7db824904e227144ac40cd83720d7c1aa8349072a03340cb8a131236066c3dc864a819b03141378359003a08d411b801506be0d24066891712360a24078cff31f6e272435540cd8e320d7c1aa8349019a1eec01181b9002a038c062826f06b2007411a823701d2066c2b681c501e23eac124893702d601d40488ec281e30d7c38c80f1105a44dc1ac80e9046a072416388e90522191491189a90c5e40020e4c35901d21eec1388116838b3c849248f3083370d6407480230372005407180c5046a26544cf92f311ee09c479840cd86b220d406680e901e21ea41bc89d281e30de41a140cd906a209c1ac8917123a03c448d40c586b2066c066893106aa0d241b0835f123a246c4898917040e065c0628827106a03c68fc928a818b1f641ac82f101da03c40ef80cd033624c41aa835f122e0d8448983491236065c144891d040e008c00a80e311fa26141158237060e0de448c882f065e200417182e5018a3c7c0e481c51e860adc01e91d311f50316066819b12620d2448d835f122e0d84489819706b20d5448e820706f220b440f928b0e024ce44958985060e246417881df065e0b8c07680f1051223f402a83fb045608dc06283d907b64052178c0cd033624c41aa835f122e0d8448983491236065c1ac8289123a081c4c2836d0f520c641838379121e24644168151226e078c39f82ca819b15d40cd835901d2261402a8023002a03341aa834906c2038c178842112ae256c144873b2c9220b489b881f05964ce439c896b2516064c912473b86c21dc418d8974884315d42108985033615d4066835506920d84011801501c60bc41a78379106a030c1ac87bb29450bc61a7835901d20db411a82370686284c4ae89d301860a243d48da51e7a3cbc0f182f1139d0d3e108820512b903360cd80cd04220814506835312ed03362ba819b135e01542b0856f019a27a40da8347067a0d3c53a8977033226bc0618527141a0d64074836d0e7623dc1bc88350fb2078c0e481c51c72143c0b68a7d11ca254c3c191de8e7729d44bb89af01861ed48988e39082a29f2066c575033626bc4c280550e76065c4bb83530822283402a8a81019a485239dc35901d21ea43d385250e7629f4978841515011e9e1ac836d03c61e9c18389d08f530d64144880b104e0b2c39c928a8aeb066c02a835d06be0e4c4bb84eb0aea2a023d3c1510632254a275d217019b0d64322840f14fa0334902439386a20d7c50643439462265a195c35d134d0b5e02a851705ad0c3e37c805507260b5e207892c8337066c4c241d583e207a40e9419b80aa0d64208840f033624bc496864503aa085462292d90c32145c4b0891683371c640cd8213042208141a1832b09d5066e1ac80e90e3215842b78237033629dc3b4830f0c7626a438e897306a6281416b925c8e3b030c992430f86ba0d444b9891f1409066e3b3871d0336225c512929b0a820d64322871906ba0d444ae89db019b0334b2a419b906a48540cd8835242a0d64074864510160b348a988270ece) (q (ReplayFast.packedGroup 6 0xf2e42388651b410e5692d814483db2cc45998509167103ce9c493d88017002c07981ed09010c8e2d585e2849f34e41788b3883f7070c8d841f5a8a20f8a005c00b01e614b4298852f03ea09f4451805b031e138c4a7847f088e1594185826a83eb07ec0f6c3f30ea61d2c0f681f503a60c8c1f8873083f707ec1278dcb1c5e392c2bf8e5701e611241cd8841117a21143e4868b111a1a9c0dc8719064507ee127800b048e0f2c6c880511bea392c13b803303f614b429888c725661fbc36787a5221a138a127c00b01e614c429786ed049e09fc2d58b4303b2164423f8447003658fa1c9d4751a610d3e2848b68869b00fc8d74343807e1e5a191c52d0a5e1f3c70d850b0a122e920dfc0392715002e0df800b01e612041918e0d1be2362c13880f308923b046f892791c690c8e0c7824e837f0fc40df424f8a5a14c437684e2837f093c0df800b2d8e374a004d68d00125b0a145c58b28c9093e6f881bf01e61124127828b0646162c6e8951f06861a2c6e643438b16515a191c1bf1bc90a2e0df8de5037e1c846f1424f9bc603cc1c5822d0e961d4c398852f0b0e093c23a8de51b8a376439085a30d1234cc6ec84e91bae513c1f6828b1b8d093e3a587530e623794390824f1bb90a2e14585f321f5093e296853103ea14bc1918d611aca142c1788bb3049e2d22191c52d03ea14bc69c8d33096e142c59c8ba5049f0fcc90f424d896a34aa0dfc1bf1c12379c7038583045e1c841268343049e37eca278de9169e37dc1c585a30fc243ec42182b321d6367c1f68df4849f38241a1822f1c0e0c8c12743438d1637ca191c5310a66165c2d183c31bed093e1c6824d1c12160c3f293d4849b17c42f98dfb289e37a20dfc1bf0b0e162c75141bf9cae002c07984490a5a14c40df8425025e1a2423d847f0dda138c0b588e729221efc3e3886511a2385421788fb1d0e0fb414541bf837e3832115c68b018906fe01e800b01e6112429685310a5e06fc240847f04561bb4271826f04e207640b5818f088e364409490c2837f1d2c3a987310646394439081bf11f61554345922307e636c20dfce2f007a234c3f8824505620ab446887c7119a203c3908271045a03cc224812d0d1652d40a39491049e09340df834d0f1602741a1434d8a5a14c41c58a6d0f9629fa1a1c52f0a661f9429185eb0be20f8c714432381e600f422482430fda22f419187211d1e398c23a812d0d163a5c9c88b070d490c8e07984490d4e1a2c717422b81e6112493c82431cea39cc72c87ed0e421a2c879400b80160c8c725822b01e611246f88e3504e649e2191c3f31c9608ac07984491be236b41398dcb038635dc0968e2e85e312dc69540f38e961d4c07982f10e6103ce079832306862ec2191c52d0a5e114c19185070a1a2efa191c52f0a5a114c5dc851317690bc6191834d08de0bc21a6cde508da0fc473a43238c1e03cc296852f0a660d0c5d8862f06462eac5d38bad0c8658d41aa962c864703cc1a18bb10c5e183c296852f0a660d3428582091a8235443218c452c5a1dcc29785311a9a0d3c46488970a8612dc25a8b3d0646354a1a7c52f0a66350432187730ce10d3630780f306862ec4296862f1aae14cc2968d430c860d5492a8cf0868703cc296852f06862ea45d543438a5a14bc28b85111a9d0c3e07586430c324662178c30f05e10cbe01e8eec85cb162473b40f381e60b92195cd8109b90c3e6f2845508d63764a398dd085cb0b946c98de505e311846ee42e585e20b946e58e57037205ac00287c711a2437442081f503da074c18790eb11f60cac73683f71d2d0cae29685311a2d0bc66e5874b0eb21bbc36781b905e2118c195832f1c1200f40a390dd10820d0c61d8e7486871d2c3ac86ef03ea07b40e980df27350cbe195846303ea07b40e981b9061e0cbc0a390c5007e00f46bf93831be90cbe86e87c71082234487586a50d3e162ca438e06865714c4297812908823842187c6850d121a2c8bd8e5c85e33a646ff8e5f08de162c01e812d0d164ff2172c353037214b429886551d3237746ff8e5f08de162c01e812d028e35dc3df826f101e0c941778e2085c722543dc834085af143469c42c7958e144c567428b858e0a2ca278e2b1c0e0acc6f4428ba9060ad414542c79b82367c6dc82b109d2369a145cdfb09d237f213cc0190129092e0a98a6284771e947ab422b8afa160470441c9897646420e2c20d102e53840a882470b724fdca8441b58b8a19b20cdc6bb091d0446313862d0aed02460088019016a02440c4963081e303c458784c1192903c625d84bd16290336a06930e818b1624235872128ae0e8a02ac841107a22f43c890c6804703141ac80f1019a08d4088802306a20d141ae89e91206274c4ad876b265e20b489b8055137e09247fa8fab11d2400c7bf858b0c9a19244854055846a54e4184830b13ba24e44f38153097201d4a8140238222071402a8023067a0c5449c4055818a09bc00e8235046e005450b40238336033402a85610ade08dc01180bd203e104431d4023833608ec1ac828b038a044406681b504560724011423b818a0d64137801d046a00547fa8fbd04925ca44dc89ca804707140cd8111018a0d640118235002a3c4c07183471efe24e41248309139508ae0e28111018a008c00a822b068e038c7aa422b86b208d449c8309137e) (ReplayFast.packedGroup 6 0x28de01f8f72946304b46d14a25964a57846814a1f9e8a0ad481b4a178b0e5842435cfbd1f8a21ac7e74a139db23ba44358ede942340cc839886b20c12836b028ee28c4307dc31082de941302d4a6f4a05841a5382500c471218527fe365935e8c1b18342bb433b86760d924fec0b5055127de21a84a493e72c4c64c8c9e93e32fbc37c8c2093db1db436f47138ede1d946b8458d8b1216348fa8ff08e1f0cec387871293d3163cb3796410e5e1cb43cb49e781ee3eba4f2ce9f0c9526862d496848c9319244d049e38eb607e425449e1825a4ec2435d47f10d64e324efd5d9027110de5768c0716c610dc600496392c61ea24eed0ad0ddd276e49d94c893b31deca2549d58a2e2e3a4e9c5ff0c75272630489c88e2b1c54a7e499989c6266427249d1a65a1804aa68090939f18d431486c48137026c0578347054505a600c8168939707fc180c3010b45272619b82a4938f1a4422149c5831a074a4e1c1eb03fa049a4e0d24d0e2d26fe0318264891b138c24649b98432074a4d9c6b32b0525ae3c4896a936354ac21f49af80be09aa41cc019107126a68c78e90934f569c5f98c0d2e02301a4d2c4ad2b71268e336826a93431c3c2bb4839801e20e24cfd2bb0d8e15da4cecab129ce2afa4cdc7652401266624a847e932f45549b44995a5de4c5465f42598426096439b90b6858f0b1c28385091595264e1078a86931f144c91a497f8d2211fa389c7130aed1b268b883f8887743dc21d46c58d921b142bb49778c0e168a4bac4bf0a7925ceb7882da82d300840b4494985860d641ba860105a625224b7c2c306b20dd4154816312c525ae19b85a292cb0cd405a947a92c70cd40ff44418882337a375c72d0e5e168a372c6e50dd6168a0e3c2cf038d0426059810892c3070cb77495fadfe138a0a3cae3028d257668d95bb1731256e0618b8a92b316dc7844949929218ea41cc01b21bd1e8e26492e8800305d441c87a30001255e193947a92a7085c86448e5968e1b5c472883c929342b432540558dae119402a8b46928f09f491d49418312060c3c1493b830a062c0ff49398cda09b249bd0b903fd12369af960c8917224c447887510fa122c246873703b613ca49acf090e610f2e7e18fc91f8a0f2c7904933a0e2416c7a983cb20c524c649587ee8a03438c280492fa61a23ba496d0f709f924ae01b87c70f5e52e2494c31d0131249619a82c0803b0a0c00e49238eaa140a490cb5720a124767e4901b056241c248dc5632845246605090ee922f162ca534915916623e2489d10711f1243601c939d1219243e0b184a4921b00e49b3490990f6130a483c2b509d114be15a852e920b1b040b24903856a17c4b6441cd8be20732480c2cf06c923fe6018c07096e2bb247ec80f28fd23c60e9836487c7181c1f144fb89f62e4a44fc0a1038600dca2a484ba85a001200ec8f1003a02643ed842300b6015c373884b07e20fcc00c831d068a5a0c9204869a1ee140a425c01d01320c741f983f111e2016c02b801d01321f6c21186e700325a0c153901f07ca0164a69818f109623bc3df48578e1206da3edc41b2ca2179a3dfd06b26d23d3482a90671f8e41b401c93f88aaf0dc422c85a2803b107c2f386ed00390f2e09781c3006e0f2c3df8146803b23c400e804500b6006c20f8fb9222a16442f18563270604941f283f107e61f6c2ab85e68fb7049400c82c105560dc419a86aa8aaf042c00e805b003644542b18019054e534c02c87db203e15942ab8ded1b5239342748e3a8aaf006c355864d08f613ec22344e9814214ba004cfcf1f863f347d58fc91f8a08bc2c185f1071a13a4344889f0aae215c434800891ef0f8427f48f1808a025cb04841f09b123be62b8c4f096a314a0d8c5170a122e720d6c1b1035a00aa082c59111de01141f28413081a041404a48ef8cae561a425d68500fe212a472c7910a9523260d590f8911b040407b84229103087c07d81fe90ab01d4105926914a921468738d58909716442f248258b1e58e23efc77d0a91168628c85a08e531a6c28c87288e4f132c975406380c6017c0ff46e188e200f4a4d8841117a20ec407812d0d16204c14586e105d50bb613b927a80a7162401d868b071604b423890eb07de203441d88410406462c0dd880f117a52d417686a702a21be43b287272166233c11880530fbd204e2c691a4901b11c4446915b2935202e25f9208901302d40ff48058df22dda400cfcf0fef41dc13b8ee880cb0b4cade400b801601922d6c00b0b59024600580908bff002c2ff47e980165c1a3f0c00b2e051f2e00593448c4b002c31247b580164c723d4c00b2b351e9e005967e8f2f002cb324795801653d23c1c00b2b491a4600586908ec3002cad9475980163c423a9c00b23e11d2e00596368e7f002c9d9473b8016525a380c00b22151aee00587f6826b002c09a46ab801646f234fc00b11e119b600591788cab002c880464d80164512325c00b1e191926005911c8b47002c3b041ff801607fa2d0c7652aa115d62ba85a1182612dc60845a1897a58922bacaef15e212bc579456f8f021334b4f400b8016391a2b6d2e321d5157e137927a8a6700ec8c54531a75251a2297d0f10a5b00e49d445238aca15742f144eb8fd21e449ff448fab7e12bc25e8b2e8883336c25b8b22884300cc5f243ef8b124fa21ecca591c29)))) (q (q (ReplayFast.packedGroup 6 0x546424b81b7185d08e61a1809903ae0c149bf83f1269e4cb43628ae32a82355c11c89309bcb3f3c8108f552dc24122571cf511f9655d47264a7d9f5a0b7a4e0cf47006e3e1a11cce57047225c601d8f209263379470a426184c2408a2ffd34f064a2d5c0228ae3083a35821a1c343013217fc19288a3aa7254121a1c32506e602642ff85c705fe228c7258343055a18dc840943d005a591c4988e4c8687228c19282ff06e6171cb20923b2b8618ec20e855d0f1239644e0841d11460c94256806b287a54fc01696471d82353453e8b0f1bce0e7c095883b0686203c0dc89710f9e41ca72cc05b079237a6b7f84e48a633d1c7c38fbf006e14c2498cde9276e16047a38f872086070c4984de99e423dcc7df8fc9038637a24a5c94b1ee5395e7fb82731f7d39464068fbc9c9b41149db8fca9c5f3f3c790894b91c23ef2243c771090d1b1680c8dd685bb4e0402d937f01f60b72315c2630aed17fe2e385e70bfe107404c45ff8bfe0c944a5862b0c6e38bc02286650d8a2b3a717c32505de27fe7608e4c9297252c2ff49a596ae26924a5d35f064a252c31b862b0d8a0aec9879577019a478476b45ff93fe0c9417785c70132042c59e82ff0bfe0b3c7174b3dac5e3f1c8369031167a3e322ffc78906e60bbc2ff863b0af2164c726cfc720da40c47c690411e7e00f49de49ff81320c944a5837313fe273e4e78e4b859e1baa4ffc32513fe171c3c4832506e617fc31d935f0aba0c941b9930f2aee033472589c19e06168c19b89c09c9748448f096329c2b3854723cfcf1c6b1a2c7de4e2f86e60d2437582ff2c5e5bc48cb45c7883e02622bfc57f0b8e0e82715cb0f1ba538a67148f211bde3efc6f58fbd1f823dcc0298fce9c53386c81d90451fee3d1c2ce82732a79388605090149c3737949db4e15961e379c6f284671f9e52047e54e1180664fba2abc77f0aad092e25b824a889b081c2264e0d841a37ca0e3c41f038d203601f880c83431dc40d04e09a68e4452703cdff1ffd29a66ff8f3a8e271db438948f784124582082c105003906ce0d988f691030dd444041c98ede0722088ce070221259615d896482c305845344e07883e008a6ffd557004537f62ae84448cdb091c3364dfb8b66168a6fbc205259937d61c6911088f30db423c444d8a4e11326f9c64518891e561ba87949be31db48f5474b842e598a2fec5fd0e9524c66f48fbf1e8e24c41224de9a83e0d0c0968fbc92e30bbca5a89709bcf3dcc7c082af1e2537965878db72a4a0abc77d4de3802246526eecfbf208e0ad47a34dd99ee63e4c15a8f12872b00fc1ca460d883e008c3064091816602426ebcf3f1891374e824902b1f7e3b2c7c34279802209e26e8c83b0741373634884a6996f12b465b4dcb997258826e3d34f129e025c27186ab1a5254640db4dc582ba4c343ad8b76999b4c546664653aac2194a6e0cd39173e337c9988dc08e471dac3914dc1973e4a546624db999c612ec66c4db182c6129a306c6530c1936b63bd85390d05092664682491965369e05a82aa9b473b8c7fe82711f9136861a8832480d3058c2498068988f04d43f04c2f824a04740ff499f933e168a584cc2f103a311a581d0b10c99005e3bf801695ab2c0c57e8b092a622b526cfc6592c4d364e03182689b233dcc1398f7e98934104a0f8fc6986f310c8c28c4881eb315c6188c4b184e316461b86b30eca03d412486f9274d362e9a786550e1651ea6c0cc4d2b1a314a6bfcc4d18a612ec62b480b8406202a391c72306fd35de3b8837a9ae304d422249ad95fe26b4629492f895a24ba6b2c44909c9358627186cb19852ece61e8c3117662bfa0d6d0b90359355eaed8c569aa7091c133866d9afa19b257ad46315e9353661e94e718a52bd6a068af50785340e61e918518a531a662c8c3d16e25b646284b05871a2c12624cc6b160631a462e918116e9033606695389887310c6238afd18924c2c61f493baa9a24ea65fc5030f9f1f3c0d88ba50a1634ca65ccc0d180e145c5b14c95a1c613fa491c1f3124530ee9bb8b6482bf07bc05d815e982300ecb68839c82d305a40ff498b87fe262a5f2c5171731279e3b491ce8e7f1cfc4f34bb9965a33646558bb382a232e25d8cc1b15ee12dc6104bab86720d940d59156975309248ee4b938a2a144c5b749c193820d925c7cb4f0aed2dde3d396850aed2d5e02291f6969f1b1c2db49f782c227da5a4c6f525452cf601e8ca8966354947904b2f862e0d92589d13d1db52c3e7a38fbf055e4042583c50717712bc691b8faa95df0ac415a8f4095c7057c78083249397258c0c189ca959f50f456741ad835a0d9249dc2a7016a24ec9a74a0d941a419a38ac71506c92b3e9a7815f06052a0630482a480a723840294a7f8c12168a53eca7d1646337caa28ce494fb32e4a738b328ec31dfc377875b0ec129e679482b31f7512be6018c01095e301a53bc2a302d21ea253acc2129ce2ff23b0c77f0dde5a843b04a6f9b52393415a8dec9397025c9a786ab066a0a8a3b0c74f0ec10c06180837313920cd44e54a6da6be269476b953886030dcc15287a90c120c02531cf07214a3f8c511908a94b3132c61144a1a026411a24ecfc71dc241a4511904c88fb1274250847c949703fc152432f8b3e0cba522c3cb1ee528fe15693a3147d290e7e38db7208128fe712933b1b51) (ReplayFast.packedGroup 6 0x364e3368d929ce742847ef82b51ec539b62d4840c9ccb338ca738d369cc7198c731494d980e2f745f48c0d129a2d8a731c10705c1397e55f80c3173d397693d8ec291bb16ac46e4e4b95da301c25e8c009c8f00640db80629c57037c0154e1b867a075c9cc4395800e0e52709c5910645383e7738ec3056a3aa203cc03500f1374e59a8619167135be03a820b148d242642086d712111aa6a8384a88d47186469c454f8d52153c3514d67906623146b746bf8d7e359a6e3c063246516ce85a950700fd128e97490e5216a128c25285b32a0d35be30c866e914b19144524d6b8b2258e26b3c6bd02212896a8e8a249a4b48541bf94ff1add2c1e2298513160d11e6101847898cb319468d463b8ad618ea668cce30b8a33820dacd091a3e300468e8cd90c8606d2667cce519be142466e4ccd9a4a34ac2848d2298cb461466c4c398a0e144c69949599d3e25621cbc82f119e20b440f8c3918ca0e5c667924b1acd0e5e30c839719993196668924b1ad530e6632924b18710cbe36b832e98c31f3c48e405980b2048404c4c4f9ba6025ca0f8a3695e32bc48004bb383a2073c0ff4b77a2b2168a5b9cbcd18ae171462a4b5789f6311a3dec7bd2cbd25de9708fca8c07180c4bb4b3d9c1e2cb2567c2ad159d1eb623787ac8c0f180c30386e49383171c4e04ae384e6400a519cebb1fe9025e76080968e6b1cd45bb4a1f92663e4a4ffcc4f15fe12e462b49e38e724a424e5c07f135926964f1899e92e3384c88940f5a84203d411e494f8ef22772315c29b0c5519968f091712199171e02089708a6330345f48c07100a2d8a274c5630ab6178a172c517171508e62d196ed2de906fe28a8513174903d601c803d1e29016611c81bf01ea0c5c18585c705820d7c1ae8345050e016404c84ad00d610746e08a5129ce14c4af68b8a812f374ca0f83a11f9e4fac7de4059837e08e41608287068a0d741af82ad01ea0c5c36782e516ae0414022853901324d3c4a78097287a042c86f82ab00b24f6c2ad807f075a112420e87bf1b82269422092d90cca3f2c7a884e920b119962bd86651e423dcc3d68fce8ccb392c70d456d83863e4a19ad21906c906fe11c80f506160c5c04c934f037e2d5c0828045012e50f4332894f16da0cd4035856d095a2eca2b6c09700b20264332894f16da50f429c807f2dda04942b6841d135915b671f89cb23cd0cd602c901f14de526419a8c2e837f03d43678239037e1bb4172cec11e7e0b946e9941f1e423f347e78fbd27d6459a172cec11bb242ac6ee90eb108222f49c28a1f1f7906fe9a7866501ea0c5c18586cf047201ac7eb8595037e12b41728bb28813017420442e58d9e407c6ec90ab14de377498b847121d61b94420959d117a4ed47d641bf9e7e0b942b68dd3283e391c0df456d9e7e37648558ddd26aa154c2b649a5a0ea3e4c7e6832f2001251e3a787450ddd228e8148fcc8d274da46ec8469215517fe62e8b7318c115b66ec8ddd007e37648558ddd0afe462c8c3868b0c3240da298ccb50ada34e220bd1c907f10c063a886930cb503d604c80f5134a0c041b78353067a0e0c20e934f129e011404b86ab036e371ca8c874f07ca13f2180c0990cca17fa07ac9a5269e0264519823901ea3684a118563128e228a07ac9a50132042c9a785c70bce28cc11c8301060a0d5419e8ae3203e14c422484e5082e03d45e643018132042c9a785c70bce0c944ff82250a8a0474b2385312b3a0c024ffc09902164d3c2e385e709c613943659539089253cca128530934b026408585c70bce28cc11c89ff167a0ab46d0834505820bbc9ed8fa3083a26947e38f4d09d2415259ec9ff008a0264332894f16da2d5c2e385e7146608e40928b3d06de272c80f91e721c2355a59ec0990b8e179c022943d064a0bbc59e841d134927fe04c810b269e171c2f38a3304723cfc2988ae305de03344ff8d978902281a571c325067a36841514531a03e14c2567d1c9203d28ce04c81d7064a2b3c0228a32959f253c9a78dff21be1d5c5674a338472171c2f38595013228cc20e80991bfe138c272953904c65c146cb84331f5a15dc908860b07f128ce04c841d05de27fc2098a6c8adb54b459c453397ee539c6094531abc615b47a39011013e14c211cce5d0472164c1d642398132042c57182390d9e14cc37682ad05763cfc2b68e2a8a6714cc04c8ae302160ab415d8a332c8e15b272ec449047202640858ae3055a1b3c15d856d07e2374a72cd3850d4a1a24817456da83e3c847e78fb71ee600ec2b693e28a6708e4185809915c60aec16e41bf837e3c847e785331f7d06fe9db8f47037e412272bd6db0c3e11a48394e4b8b3e09cc19792b31c5300e47894e1b9efe400c7658ff495c70fc411c85c715c6163c04c81c70bc61afcb20841d1b161bb46eb84811b01362e51f86ea95c708e41f8809915c60c2c3bc8d8b269e0b3cb76932d021628cc38c86cf1bca386c8c38f729b1702646c582dc95c708e41858099062e4d3c1f885c72c825be420e83e722fa2b8c996947b2dda48641a38539095a1f3cab88e159ffa41bc1398fc895c71b3c3078e2894673d1c7df9011126228ca31dc55d0c7524c672b9044868708a451742e59f96411483b90350d160b9211cc5c70bce0d0c1a88099083a0d0c04c823907e24d3c4a784e509c60dbc19e835308fe)) (q (ReplayFast.packedGroup 6 0x40d20b9c05300b20c6c029805904fa09bc02e83070626572c156860f084205cc2248c490a7644741978cb3191a094c4bb41739e7e31244eb8b2d1a3e443468e8c8519b205cc36b82b6865f41148248fbf065e3e1a04bcf3f1bae27046f289d7012e1b5c88a4421857610826b4c3850f1132aeae38c3a95eb138ca8c8fe293af3dcca0f8f86909f09fc1914637aa722bd2210d1e10841040eb2d8103020e0f12210d10b1dae156442740538c6e1084376858f0c1e0afc15d962b0bbe16a415680531f0e40447a38fbf1db63fdc81d902b013e0e2c09689d6884318dc2c782ad0c1e0afc655882506461082655c31b0b1e59d42ef85a90c1e10862108053193744fc76d4c999f9e400c1388ee8962b131c98349f3a1ce4c3249fc9f3193224fc58a4c9993e6326464d44219d82014c7df8edb08423fda5d3d23d05bd18de1a886369727145c7714acd972630ea564cacd15912c466b48d7295a309740154acd95a2143456649dda216503229dcfab283e3fda171c2e30a7512ce2598ef0927f12d42608b108c6f2e9c20e893f174e18dc15d82bf13ba0124b288221081e0f9cb23907d09aa59124eec3190c6f2e9c20e82bf055a183c31b89dd1956014c6a89607220d32ae840910693bb18dc15d82bf055a183c4ee4a31a2023b040298f871f7e28c481549dd850a09bc6a8805320223e1c7df8edb20763d1c815809f0716014409692fc9297134c4ee46378c6e0aec15f82ad0c1e4784885894b1d1e4204029d009276e3c846f58def1f7a3dcc0298fc092970a14123825b04de0aec16182bf055a0c6c655844907ce440480490df129640447c38fbf1cb640f24a5d273129532aeb238caaa23b402436b8f91222b3f2ca85904493bb1e044ee5111a76e42027cccd1f1802171468e4cab99b22cb468f881719553e5e7cb938d1f313a6674c826aa20f2bb45f98c091c1a2f72877c035007e3ada5d3c2bb174d403e8078ce49a33346469050819f7e411413b8edaa0133f3c9db9048974f0afc5d34d51a20e50325d3c35f127e0d748048ba7298e354425682ad0c1e37cca6692110b5e18dc1f3886921dd403e66f900f171540265d38d5113860634a6394d711020c6418489bf2c0e0d7c1ae8dca9be757c456f908120112e9e6a88df3174d44367e793f320912e9e2569647174d442e8f08ed714d2593416c4df388923544156835f06ba3a94885842323c2025c3678adf0c1e37cc23f95190f9d442e1a2835d06be135c265831906121e2421189a723c2581c133805f0cda0f6c8ac5107860e4f2a880cf2124e63d1a877c7cf21bf42bc85950d99d723b6c76c880d1dd135461ae90d8958f35045638cef0fa6354286cc48121be0ab4877831b21b2581c21b50d98a720c6c18590b521b24404a6b9685091e375a880c31b06164bd490890d8a1df437c24090eea1f3539c66c50ef855a45546eb50df863248f492f863906ba0c2486390d9a1b2108c1f3805ea1b34784211493f846a24fa863d6071b9525de2e3927312ed430e52690cea1673f249f99042a15f3f2483782771dc542863b290d89adf30345628b391a2a35bc69e508b8dae302a842d1391a294206af894e7114a31da02fd40d04ca589c02f840ca013337c6459259173d37ce6f98c7719c2337c51290089be74b6469a8df31915402632290088e271c4c3b487731ae9040608091b8a0fb41f40c8504d95063112814c3bf169d406e3228142a01f28ec65d4bad8176058a5d3cd1b19b234745358ab8952f2eb45c68a970fa62e9a7ffc081238d3fc637a858b0b0242127f7ccf71abe35143e98aca9fc7552c27f487790ee4d0a557cb1900ea2aba465c8cb242930ee61d8c129a33142468c4fbb965a300403a8ab89f5f057425387471f5d19be2e2866e9f6b17148934bbf835613fa5dacbbf0a1a2ed242ac15110a93ebe3a78757133d3e8e10992969d9f3b3c7f782751f69232e465866e9e870c7402c4e638e9e1d5c3ad899e975f0c2402c4b859cc642d48664b7d975e2eb45c28b7d152e200c5b2485784ce19b438582471afa099c13289bf0cda006400d88569e83301c5f48c0d22862d8a30ec5550c391726027859f0b913cf628c8b6a8e3b084c38e4e5f92b64b6472f4e879d0e2f324a8cbf3181a301c4a88a9e9e77272480f4be18b0e10824d9cbf318162f846068b6313663002798d4ed0a99202605988089e5f38c46db8dec9e53523c3f54f1f8026519a78ac0df01aa3c02788ca8325213c365c68cef0a2233da50dc46b0e42286a784cc3118ae538461e4f07842253820a4c14922111fa624a87e89e070f34866495b92b62ac220bd485082d1a8635088b49df717cc6c14aa3899225fc9834a1b94360e8a329c41f0046194a550cdb71e412a767c98f8105663c4a548ca9d15422a445514a7fa74a29fc8684111969e0442776c5f326c9057e0fb815e9dd72f2ca738bd4943743d450d4d698a2235a21a7c517069d22b62608d308b9322b42e44ed1980e2fcc5b18c050a164b62601cc0b15da12e46014dcd934215dc8738dcc9b07161c6c182449d971a4421f4e098b222d0a354d30f0d512cf632c8e08891f123c59e49138b0e244c1204eb18be24352751c0bb20fa447a74cc01b1c8d3a5e2078e8f953e2fcc5ff87d318113a1e54f80c316c539e630487169cef302430c8c0c9ceb300457684bf1815) (q (ReplayFast.packedGroup 6 0x12b420f8315016d2c7e5b18ba30b8a2e82577c1f1031e087c07c80dd024d2ad687c8d1a81f3063c07c4a798152087c7458d70947f0fc485f901f0ab6282207cc31d062a02a407c83f3083e0c6420e8413095a591c44c853281f30c7420e821f024e03ec51f8319062a03e407b9425083e179c4c6d607131928fe20f80a90632179c18a821f024e03ec07c830904ca12b4b038eeb0a66407c1f89646943b287428a851316f116362c690869133336468d8d1f1a3a22646844067846a019c0154a1d98d614645ba41adab8a06b2501cd39138b539c6724991973e539c5c5498d895a55c2255cd7309552606a63921e92f7532c2d148e781a6035c78041f59cee2f3203cc035177601e2054c0a909020c6418a841f09ae179c25684d5015205ac0fa4489956a301a1ffc50b18a107d605b82b6826f1624a2b40b791ce55c2058c137016e13e40fa40a98152036c4c080890152020c20f808f01620fc422491d7046e122480f83ff12f5260605480db2bde02a4a6389c492ab285c491cfcd0af63f2a47ac8f51ed51c465c3917105521c4427e48f59fce42a4483909491df0dbca639119137d239e55a94e719a102a61f980a9031e13542568319083e5824184831524be03e407d82652c0e55c23d6c5830f590fde5018a7915de280a054c21f01520e4e91e83f3024d02d684c90a71f4e239c7f040b18b223802054c41f2c120c2418a831d08f610940478183089202c4218843501520d7c1a480b5065f0ffc4c240b582d60e4c0448b6d163e02d4197439387ee35f205ac08f043e107c8648783016a0fc480f8b731f9640d47c8920b1ea241d4096942a865f05ac197906f1f9240cc9cb8f8e8153023c0548b1f01122db4047821f222e020c0b58393219231c41fbcded1c5a37242b38e488727034c1c940a987fe25544c0898d015226421c9c1ad016a0b761f882c08163107cb048309063a11ec0c1844902d61074058871906be0d24491839305ba08d450e85ae87271d343aa8e3f0e6223bc1fb8a3e85bb023c224816b083e23d41c982dd0b5f16bc83442dd811e0b722d7cffb1f8e40c42b38f8c87270e4c59290771f9640d42d78f909247023c224816b065e569c7d28fdf213e4e5c83d432f811e385416ed37f22fa0b74440856313f902c620f9609062a0c7423d808f01060cbc1b88e3f06ca569c50e8d230f9e248c21c83eb27ba02c4160432f883e58241848315063a023c0c18449065e38341ff8cb89c1b060c23d831d062a0c2420f9609065e23d43e7432f88f6419c50e808f0112020c10f95a71c1a0cbc70a4e0dab4e06b444082651c2916be145812d11a21f1ca48432fa2fa16bc19782dc91eb087c21c88f5163d3806b1c81049a4735f470082731d352c96ad38ab5abe634d21c9c393096a2e6c2858d2294af19a4a8d499394ae264a4beca5712fa082c55a4a21a08e41e481b880d1f2527562888517183925f652b8993164925e63b48542909327549b646b995ce2d745ea8bd912f225f45ed8bc90d7228823e0c8490f8136c6acc8fca99eb008421a8db099df3f2c93d9044971b412493d8fce84b7096c98d4ab38c52267a550cd4703862a847a3499b99ea33dc5598cef13362e324c9c213132537ee820927b1f8d37ae6f590429be7397476d4d419a823efc7c392c72055350693d8d411f9d37ae93d8fc89b4f478c4d782da98bb063c02c4c29985241ca3fbc7f71e5930fe61f94e718b9351e6f389d69a8349ec7288f7295b33a644b94a8395062b6262fc5250a5214ac6a34acd959a3cf46104bad975a01fa5e1c3f10c6718cc0294bbd8df2564a155c2672c4e45646fd41698556369c059816882130b440844bb78f4a001c03e430f8ece0c3a0bec77102f92ed615c8e1a94fb37fc53e4a6f8b16384232fc65f20511c4e29a87128ad328fc53740178ad2005a16ac60505a92ebe1838bae960f01ac7524a2b8046107c51542f386d20bca034c00f00d125be4b782a693a30e2c894492f925e355a25fd3a313a105f625f817c90e321c45838bb4812f025c4389379018635046aa93271a9d18fe31f86410fc92c465888bbd178614245db4c29a0863e3c406903296032c046148c3f1c1a317a5d6c1ef03ee2eb26b6cf1b1eda11747ae4b119622145c2858d6c98b7317c62d8c3f0c8641326f4cf2104ee3aa216ac2d52a9937967d690ce9ae71d1c7314ad185322b42659cb9f173612dc56d4ca987e2014a26cc05b09b1187e72b861f20da11bc833405fa16a433402f4c498d121a2c8174bb9a0da3e347e38ca920612b268308f8f08ba41ca163cfa52146117484b4097858e2b22029c053012e0a0c0b9d60900b1025e029817300b2063c15682bf0576025a210c5450f1105ce15f826f02e60ab43079647084128c6009951693833fc437a8fd90afa3f524bbcf2124f63d1a29dcfc124e640ea210ca3121650cbe9c0826505a204d4811424986363d0a0b9c05302e6063c02c831b02e6014c0c781b509260164256806b060e0c4c6f484c716a62ee20dac4e3081e50e20b9c1730812014a0b9c05302e609243078f3f08261204047831d062a06d2124c05300b209f40b996ed00a6016418d860f083a4274189835d1be505ce0b9831d02e6014c1568319061258f485a8f3f005a1084624853b20120cbca0f8fcb0b3e1b5c12492e0856f41147c8907707de) (ReplayFast.packedGroup 6 0x126c271421f8106107c10f8ae68b9f3bd4823447985fe25ea1ffc083083e042c271935f016e1a3a130cfc920e2415c4838f4e843f2f645e48bc717b62d745e28bd7179e1db435986f9032e054423c41ad8c56087c1304123a81a18da012c76f004901eea6b94c704321cfca5b40698c120a9a012c77318d90006189831b004a01ec20f89e9004a01ec03494c729ae107400081ad07fe048c9b4848107c33cfc61f412380f601a401294c729ae00041ff8049035a107cb67841d04fe048c1fc83e1137202e43ad43ff835a1074041841f0b220f942ef89b9231e47ec2d48cc326d20ffa000c07b00d21074a6b802504de020c20f810b0b9e12b48aa935f1aae11244d08dd90bbe16446ee80011cb9173e03d806908261074a6380250b9e1e9c9b48083137212042ff47a7810613941fc89b908fe546499f875ba03e0ffa2e7c41f083a35a413f85912b6e1e5c4dc96ed1392407c38a83fe835b12b420e8083083e45549af8481134216442ef4123883a020c27284e308fe10d424985ce80d3020c091841d01ae009403d827f083e0fccb6796cd1d3e01a4b7684e522aa5214b068b748247009406b807b04fe09bc041841f07e6046c091841d2d9e01a40d68737a2aa290a012c41f19520c6c03d841d068a107cb6780dd29ae09fc160875b004a03469ed83f8804b163406e804901061074a6b94c701a2009484e826f02161cda012c08313be00ac33680248eb7107c041859107ca177c2d385a9196e330c3df45ff986e310c50e85fe8eb31cbc3968ab287ff340c62983ff16e11cde39b8db7200a505c77747379fa63ec44718ec68a7b1cdc29e46db99c22e8469796d91a7919b618d895f25611276b2389c1093901ee03d89c104de042c14284131dae19b2366d357256101ee1f8807a835b0c6c04192b109c611fc249849703591a3e8528b6d1ec906b60d681fe80f70c4c142970512aa01ec137810b07e619b6b23849d99de37cc9fa927b144640ea1d5cc57186230f440b8afe844b1b04748407b850a0c6c03d8fb304ba097c11283ab093a19b480f936926ea020c9af915505a603eca5b94d7046a32dc3a3874f0e6254041b2829f134919b604180f6893b09bc142831b00f63ecc11283ab01f652dc7528083083e12b495884e30892353480f90ab1bb20b4c24e964b0932124c336896b06c919b638c853b879624cc54782b51e951276169808309c603eca5b94d7046a107ca80849d06ca1e2414f8337133d12761a4918f22e2330c1fc43ab80f60a1412f825d26ea01ec7d982250636107c1af878905820a6c07d94d7298e0a1411a8083021614ec24e9155196e4d7c6b989f70b2a0eac568453b85a60c6c11a92b109c6277c3d38ad11c0e0eac024421f8d2204e203dc41d00f503f6256968513fd01ee03d82851aa20c6c1838ea5046a020c20f810b043e0c9c1a3834915be1e2429d901f295242ac5678955050e272449c866d001e006415393e10ad603f42d186cd0db61a3c4879155144a1b5c2188379162220b496c91371a964adc64f46db890609bc9588495089221ac509824314461f9c82588fd205914ee12380831aae314c56a94e71611087e04193c9203e03de6ab8d4c80f70a1418394c7055a0d74160835f068a0a1c9ed807b044a049c3ac80f7123501ee1428d5106363a94a6b826f0106042c03d868f22aa4d7c17a87cf043d01ee041831b1d4a531c137810b095a4ac42718449090601ec23a84ff1b82280c4c887cf2286284203dc53b19de01ec6f9468f94c641547a689071f8d12be7ef8f63120e423a24fd1fb2c8221a2034c1230236120423f81350236020c069802b00d2541210fcee320de41cc7c79177209d07e6398918f12b1023e04783f8816b3cfc57740a9891e2ad2047ca7307c61cc2044c49f0b621a3c3664083816a036c04181f9043e02240c8808f083e1d6c2b49609063a2dcc7244089831e12ba041c41f2c1212bc0c1808f0112020c05a80a9185e2d144648561075a2d4c4c544af895e1b6a3adc35d01691b6e4c080b4895f036c05a43938e6e1b6a07cc58724424d2205ac41f2c1203e405a841f11ce023c0908e490ad20c745b940f981f2107cb0440f98726023c04480f9016a38fc3aa874d03e61d6c0548bbb07e242fc209841d07ca1564281873129d21f3c69184ae872702d406e89c2816b03e4054821f18a202d49c18392816b02a4628831901f2087c0b5841f11ce0224090811d03060eb40ff84130aba158487e8a79249e31ac51f831d016931ae07c88e718a202a420983ad21fa15840c1811d0aba29e4927821f03fe022404190e30ab2107418c8309062a0d7c1358c6b095e1f3c70a4c6bac5e55c25b6cb6d1fc102d65b995650169314620f960917770c6407c80a902d6107c18e8b79856e3cfc7cc4b7598a630f46bf94e691cf107cb0488e690e72dc462a8c3d10e6312a2d6c5ad07912bbe66c92d91a35239e18a841d01f20c6457780a9043e06445ba9607046a239a5bad5112c412c9668d895d16492db64839090964b4b6466c4aef81f257ba491c587124523d68c989ec910334c42e28d2e81f30c7407c450581425a3207cc0f9083e32a40c780f901ba087c09380f70152107426d89c3030e2bbc440841f0632179c08582c12dea2c941af8d691b26581cb7a83452b7a4f6c2d184950a0a32ac47a4b258632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfcb20848129123cfc98d8c4d1f3212fc6d843e1812e2f0c08880b507e20d0e04c94c904fa0c6c189931b265a120407b915520310bfe20880979786044405a83f10046108c1f386270c5a19fc33c8249012e59dc0c784e309ca11fc4bf87be812f09245d78023012e05ac18a83190312120413c82ff068e574c0e9947b03e2478c62382ab1f5e3e6c68b85ae85ff0d94115d2191e7e2c9204bc24901325324189848122aa025c1a3947b20320f8204bc481294217fc90c8f3f012e419a088c3f504560d8411580b507e204440c78a312992151c0e981ab03e259dc04c8bc3035249fca3d831304de183c20d863b2c8e2c5458082ed85da351a115c40f016a0fc41f3822b0222063c04c826f29922f0c17f82c3069251ecb238d4705d241247df903d20222c3c72d42ff816a0fc420d8111031e0264189826f29922f0c307932d2c8e351c43982ed961e0ba693d8e2f1f9108ae20d80b502222f0c20783e70c760fc40c7809906260c6c518860f2c8e08ac62d94a1243218da115cb1524325282088c3f1083604440b5831d06321aa2088c40f21c2106c5e180b507e2026451894c9063608ac31d96410222530410e918303a61d1c0f781a9035612a4a3d844708ee281c362422b816a0fc431a80230fbe079c3148099063609bc2078f3f045610243ac943884571df439a8d971bf5044630784811e7e59b438740b7877e12a205ac3f5004602d405b867f0cf208ac088826f06320c6c95884e308920fc417483e70c5e189c316899912fe2bd42bb899f22b20d1c3e78dea85d30c643364111845602dc33c867f022202d45e184ad07ce0fc431784111dae0bb418282e885db55c484090af100207ec23c88e10c550ba618a831706a60e0c19e899915ea0aac5bb8ad88457106c05b4109954e2a9455581c5150902de08880b51786008c084842307ce0fc405b826f06320c6c18992b10cda138c02489c1089211fc36695d91bd604046a0840d03720d0c55040b787e20f9c21184ad00be0c1418580b72c3504260888247178604241378319060e0c6c18983f1081e3b5c4e09647093a35041d580c312ed04265e180b5022215141f885470c1e3a9402489c10456591c2078e8f210242bc40083a11076210440788bd03f61a2c9c286a70d9e1c6423c875b07fe042447094cb1bcd07ee81a8ed904ee3ef2084d64129d60c9417782ff0b46274c5d5806303fe23c40848f9d064e351c09482e903f63d12115cbc3016a04441f889c11d4a151c29a8315060a0c5c1a98355067a59041f3840f04d6099c00c801b058651ec72382ed09ce379c5879647074208ac42090af110e14740e18de92415044605a86bf0cfe19e435c831906360fc420d92b109c619b44bf81108d731afc05a8bc3095a1e9cb0395712c0e19e43338315062e0d4c1aa833d12e6253435c47bf89262e3a3d3c41b0d7f0a1435f470f952e347492a8cd88c6f2b1c7f78637152d1afe05a84ad0d7e05ac18e831507e21d6c05b96470e1d1d6e0b584d52c8e3e64387d0771f223d44837904512c2296a35fc0b50d7e0fc44c69647062e1394271847f08620d4c1aa87cf2c0e37aa35fcbc30d7e581c3078e968d7f581c18b835306aa103c11583fe8c573dcc7c882771d7102d635f86790cfe02d418a8319061218ac85a831d00460fc420d86270c5a12046e28d171e7e2ad235fc0b506320c740b583f10d5312045bc462b816a0c6418e83f11e7e581c5c68cef211637ea05acbc307e202d22dfc2af1da902d675286a9016a199c35f862b062e0d4c79f85bf1d0e4274ae8462b8cfe18ac19282ef0e1e574439fc41114d91c3eaa08bb88d7f2704752866704de0c1c18d8313050a1afc79f8a43171a35042df8cef0dae030c56146bf848e0eaa354c41b016916fe7aa8f211ea23d1c7a686d70b7e15fa05ac6a907e2120405a831722aa574452140b587e2120435f9647016a313468d8cd915722cb46008ab50a6e01d496a90d88d7f1204137831b0e6d1aa630783f121c2103c24096471a3a336468487d3157118de4cd85110dee3c42315c6bf0ddd11e67908ea904ee3d421ffd6e516e63b921c2cc051802143c5b142edadca2dcc479422b981a302454f8bff1d0e2bb45b18203061d087ea6b812701f61ea20d6cdc129ce5c2a091c7210a9e503c86940cdabba2e8a032c0650002087c18282ed0826020c20e8a6d083e06b409180cd045506b6a6b94c70826020c20e8a6d060a000420f80fb1bfe18dca5b8ed704c603342ca81ad059e0d243649210835b0d943c4870f066e11e2066c41f083a02dc041810b07ca0ffca71868e80cb0d7c1a2835d0002087c18282ed0826020c20e8a6d0582535c032812327b603346b083f8819b03341c240658002087c18282ed29ae531c16095b1083a107c1af8789068a0d74209808314da0a6431b80650c5601242ca81ac8c57104c20e862a8c6f5bb43ab83028c57535c04182ff1dae098c66186a9070b57444d342ed8826020c20e8a6d083e0fcc115c0b71f963e4481a907520ee4114837803d0455087e209800101063684192822306a6075c19e835505da23bca6b96070f52407c10f42ed8002020c192838506aa0cf40eb83531b42104c20e83e907e62ed431595fd094245bc48e964705da00d47e68fbd04563f3a315c0831aae087cb0395d1216a0aac4cc8af48937) (ReplayFast.packedGroup 6 0x407a21dc56508751d560d58a2b25124a1c1ed840f082234f43a88755177e046469a87690826109421889731582349c2068213075e268c10b92d71669268e51592810d7603540e9497383d24a04080486b8a2e4a6c43591431122183c143913114820b0249dc34519751cde04b8682870f083c25e83868e5f0a94154862110110c3e5e68205061e2f345ff9265081e301a396c76d0ece34fa2c9c203040a081c54342bd9ada0af47ca84571ec10af622a846f1e3108ae22a8ebc838f3f6c0e38f7d08ae3f720e3c45508de3dda0d6c41d057606b4a3781c7057a27520d6c1c7049206b404181c700b209bc2c984810e6d071e15d93a3046e08aca3781c70e5a1cbc4e7834928f65bc400c8001134508ae15d81ad04551bae1fa81268c03020c47842bd8106016413e8a7a835b10740d6893b057a0b4c1ba80830c0208dc31a89d30dd524ee0d68a7b057906b615d82bd06ea12b4300920728de164c0d683f51276000485791192ae124ee7e4904301065a5c02c41ad87ce0fd430082bd138612b40418287127648644fe85030ea225cc4789119035924ee4e187ce857b270c30089df05764e8ca3792932392164c90c841d057a24ec13787cf13cf410c6db8fc8857b180415380192c82481c9d182bd0002088c13490c693bf18e44eac3492525274e6b990ad09c5270e30082bb1412470a4d3c237170e4f6c64a45b1850e4cca252c0fb1c0d0f1e25384a50b620f1a4d2c26f00b1267e041831300b1238e22e88e2931b26344cdc76f0ee2337a4c6cd370eee338a3dfc21324e21efa016c02d01c63a9204ad5cb00860c6404a41cd88a20b1a07cc0a1269207342f882b505fe144407c498b808a02524c0c41100391e3e266807e8d8701443c7939488771b0c21d497f8dee14244f3410986260c1c18c810892f7058c255497784664fb24b5d5531cda177a37ecfc91e9e0ad483842e78dfa0b9c97349658106107c6e98afe92c7258c236846720cd258e7c6845f1f1d116e5de845a85ab02cc16a49618106008c78a495f992e356c6af89cd159525660f781f312c524e6041841f12722baa4a6c68b16912506321963492732fec5fc8bf5041e5c7248dc68915b9243e3ba83670d664d2c52a48fd86aa0c92479cac3157612d455f48f184fa0162473c27f1c25137e344812f21ba22f4aff81450d4a1d9426f48e3806209dc54748e1975e5222464c6312c79000e15a800285030a0402dc05b115f010c04a44eb80b602521cac58104ee13ac8814079872a01e2442c9411bc504168ae810490e7010ca778279023e1d4a031c0632cf10af630082bd2a8d21ae37c96fa9023484c52a47df97ce539c5f747bf822a0d044be47a7809e09c4176475fac4e432c3414759a1a21d623add6471a811d6650481d28e9b103c99f4735910a0e8217fc039275e0bfa387c03900663aa216ad31705aa168a366cc4b187a2aa43e98c548d7f4e7c95f94128b671e148d5455da106251a21bc22b012d099e25484a50e8e1d3c28187e0845715642c785930d7e08ac1338635083a10dc36680fb07ce020c2ae86cd06360c2c29c89471b961c3c13585b30036120405484431f351c3e1708ed312ca32fa366c31b25ea431a21bc41d082618d4133822b0d7e163c21b86cd000110de041832514da57446e542678ab2163c11583050626075c13386bf0b26581c21b46cd8b2638fc041841d213908ae31a8593090218dc18986bf29420f9c20e822a886f43840418481086d1afe04b83f50432158435f81d28d8b360461f46bfa98e020c40880588d732bbc68c8d1a8d53370496c970a89df4c6cacf432d9f7a5ca47fa424b854a407a0d1c19923d9033e0a981a30ed213041078543112621d49a188d91c321ac4a6180cf0496358c85b80710afa4ffc09788ae8347130403a9544828f1a2c096814682ff083425c935c8263016477040a78eda1ac425c864501d2082c1b681530a52471c9958831106a20b43e6887503c622840bf8afb014e13bc098832d00da01c40d1467f8bba54a233cc4b52a7519b669a918519c11956041808500b118ee02c91188c6f020c02c42958be60a522fec5fd240d18c6041862d85060162313d5e5151517fe20f8ce08b9b41249398fce8b5f2b3461d44bf897e2dac6108c190862275225fc4bf0a2e142c60d8431183d12fe5b38b6f08620d3a24ec41f153d11de1f290cc87c30064008809580b2020c04a43438dd21a042f34301886217342a4874f2a690bfe01c824085db00cc88741eb9586030c5d1409787e20bb433e858f012e1d7c0fe874d03d6014c17f88250bc6179c1f396410dda1524206944c85ff09bc79742ed87ea0fc404b8bc305da39246be85691bda09cc5e642ed812e15a41378e311bda591c93940979786025c33e82ed0bfa19dc2f392070e5a1932176cbc3012e19f418d89e8812f0fd404b41118026006c04a40b5862a0c4c04c4097822202d40118097289a0bb4b3b818f01320c6c95884e30cbe18d43148d730aee1bac219830085db02d41f8809705da0444a268baf05fe05ac18e831904f20d8439684810e5e0d2432a947b26363cfc2d78c4d29f2379c70a8b31038618bc5be42ff86860bb63188052812f044405a83f11786025c17f9677031e0264a64826f06360c4c958931b08924cb417680f685ff025c5e180b507e22ebc1f0831d0632)) (q (ReplayFast.packedGroup 6 0x3613983f1001a3b6a139cb991dce09cc20e841b081e0d840d28ab91a3a34246908b2d0c3203ac3b3820b189a045c1ab87b919b220cc1bf42739dc6346c5cc82730a120d846904273973209cc690851f0576221c76d913b2d3509ce77382731a3a18641ae8c4c84e7346c20f84111572342410991730f7220cc1c0835319b100365cc8d891b0a183c1fa83e71dc63aa476e803b073a028441d88451082304442388870216003468d821304e6147c1eb83d30ed215442fa85f707f645cc3cd84230f66199c33e88a11dca1b4c2bf42739a360fd475483e71dba0284771860f0a123484a26835b0c5e0fec66c8d1d07aa17d4b1a400d9732286450a853508360694290851d1a3a2cb43b38273029a053c00642bb87e20fcc1b18ee71d523b0c15a8c4c84e73b9c6c48d8507ce10742078edd1572342427680eb04161f74b2f4091812209cc15d8fcb22de137c137960700b2063cb17834d2e1224c21a6c27301220aec8b784df04de581c02c818f2c5e05ac1f983e51c2a2cc482c8463113d0aee13982bb07e2411215dc26f2c0e01640418e15057608bc15f887285771bd4137960700b2063cb1784df08ce09cc7e5803d074221143d88091203a2cc46d8920b136909ceb03826f00b209cc0b584df05762cc42998931138238540e1834c84e714cc26f82bb166200dc048827304de581c02c816b1c2a070c1f8901f10964e7a299c4df04de581c02c818f0a6658ba15dc4df04de581c02c818f2c5e0aec299c4631c2909ce7f982731f6d0aee117826f2c0e0164041888509be05ac1f98931138246341a6812d03724c84156941f1f790246117826f2c0e01640418091057221ca048c22f04de581c02c818f2c5e137c2998469010602440b58b31006e15a42c090350576255c8a445818ad23f2c598826f2c0e01640c7962f09be14cc234816b0b0241d22b4c4df166200dc137960700b2063cb17853308d205ac36b857d0b26228c2b48fbd270a04b49d04593845e14cc26f8b31006e09bcb03805902d6063cb1784690106024415d947b064e45247de82731fe9160673090348ad309cc15a8a328a673f3c571907689bf36447c8442f87b610321f7c12914010dd63908f9486e751f43f3437188d63e521b7cb73163e030c74389df03d50b562c3858120e90a460748340851b1a348d442518b262a4c541422f845e394a118c283020908be6f68dc9007a35f42c582311c9209cc46387ed117a38b4345822f04a21a92117cdc9045e09462378e42845f1b3c6e48d7d1bda08c47248273007a231c3f3880f05aa38f471694b5297a1a2c09683ef1c7e0a3423a87ed117a1fc42cf858b045e0dcc1ba836f05164e4438c816b064a07144fc8c790fc609441488e2485ab35f46f682311c9209cc6e4803d118e1fbc3e387e710ca1a2422e8a8f085e43a42888e42846338b46f68dc90b32245c3f688bd0fde1f1c3f38865101e1fcc6be83ef1c7e4f946c3804f0b72162c01e8d79025a1a2ca5a82311c7a117454782d5085e4e34874891b27221d940cf84df040614cc0769432846335f41f78e3f27ca361c0278ded1b92166448b87e7051a16442c5803d06e20dd423a81a7217e36a42b4800f1bea4e3c71d8e3727b60e2c1188e2487df37b46e4858b06e60dbc23483ef1c92166448b87ef0fda1f1c45e8e2d025a4e149c890c50d9e05ac6c3828306491666146826f020a29721f7cded1b9200f46be8273118e1fb445e93cf1c590b1620f8736851b0a3405e8dc91c6237b42b493c51c8504fe096813e8467531c4dc40a38b061a2c018813721d64d5438f871b1076211441e87c90145019620f85e700c903be01f8471026d028e40683ef0406203ca5e8197296a1a2c096823308e200fc1c490c501de0cc42f987e5014614cc2cc8a488147012c051878a81df1acc1b58151025a08cc01f83891046209c410881b11b2078c4538b4d019603bc2cc86690bda0b1432846a188d205d4018838e8a9b15f433586d50d421532495c31d16710cae249832a91bf10c43e746a98f9e1aa245bc92b116d0f0ea9480170785048e2c181228aeb0fe4208933e887710ec2bb4533adba237c06544518aea14ca0e6c1cd08a211bc22b909a826f04dca4d49e5ad022a524efc5c515810bf617e89be92db53c444988d909821dbc40e86b32daa4d6a460d1890c321d9c460488191023012166c645059915763b6896c87271ccc1c9432384de0c8c75c810513ed0c8e4fe826f1b923e3c4ef8f91226a08d42d58b4306461b8c376867d13ca3e4c7ca861f0e42157423d8d208abb09bc376877f0b5608d497a830b0cb2369c32686910c1215724efc9df1ee527f62c889f79ee63e444efc26f04ee09cc75c8f7f09d7011427543eb9ee6268c7ca858b28a63e2c1d68f8f08920fcc789803904862a3c3f3872110ca3e4c1f58f89283a3e124d1c26f18b925de01e891727222edc3f7438f825a1a2c59d41f383e6268a16ac38f12ed03e62c380f883fb07f416a495983e225620d1c50f034515ce0098cf4887715cc21d406980d249424eac77d14e50e1e289838693270114954415782ae52ba05bc6c7016d0c06263830092fb25f429a8992820b18c408249d38c6251620d6c41f0359273e1358565046a15646f2826486532a8c24042f386520bca4e1c3811a491fa63f489c6934707945ab49739b16) (q (ReplayFast.packedGroup 6 0x21c1a6429d9ace2512131c51704e502a6642829d06be0a74054808304c6107468d8b2d0eee03ec04180592b6a502441a88971a424a6c5cc429d8152300420f8d1d0106098c20e829d042a083459f429d883e098c90a8833118a107462683770106346c20988991a12539c3218829095a123c8c485b90d823a4469040a9855e3214131841d057a03ec1bb80830002022c47881252dda0b6432e8901053a25bc05442bd868e03ec15e94dd0f2626e215ec0fb0c02533a157c35f04c6107418d835d06ee020c56f841f055e485441a889722aa299468d42af968233ca136c41f0c6200042f342698c3247a2131ccd903ae32120fecb6518262fdc48f8c1683f3161c93b41cd9f8e41ac7a6906701f241520afcac905fa3e2c22a8f94812b09a40e6844f1f2900763be801d07e21cc43858a5f1d3e29cc1f9841b06c20d5420e871906be0c64b0481fc803b1df41f887310e0e0fcc00e815f06be025420e802306aa09b44a588fd004624d474f918f0e6207e4123825f1392098a0fcc023050a264c0fc426d87e20d243be8095083a3a7c8c7873114e60fcc00e841b02be0d7c1b083550e3242fc1d681fd00220c6c1429317048e098e4b983aa83fb25540fe40fd88ea192a00ec41b0efa0d7c04a841d00461c6407e840f07e60f941f8801d0e62463c74f893506921c1c38285ab0baa14cc4e489732dca3b0c76e8ee70e1e4f1a07ec5b902be0d7c20e836106aa094404a877d2d9a18bcaa9874f0e1603f40f38549095a0fcc39789731e1103f61f9809502be0d7c20e83550bbe16a42d5877d0c5e1c2c3a7955321825b342dc836104a214cc4e4897301fa3c220afc30b06be025420d840f07e60f941f8877d0e62463c74f841d004624d40af83070bcd057e20e80230efa0c2c13681e702ce518c2a484e10b6e0e9c13189c902bd09b6183809906060ffc1318f3a84573bfc7ca822b1d7d071e0e382bd055e0ad439d4269839a0b1c7ca84551f41025631a835f0b22106c3be87310e163a7c53983a9074a156c2bc855906c20d5420e8719012a07f478f91a321a2192c8618269012230041c28ac883fb1bc413681fd0646024426c880108de42ba0fed6fd262e45c4010864b03f909b61368bd1182a2fac5b28bf70b62407a136c323012213647528479100242bc0e1814703f50256183809483fb2b2417e81c7057a3e4c07c8f88812b10741b085590b220ea431a8e9f06be0e940fe8095231e1df4539826d0a760c64518453ba03e192c18c831b0126264cab18d2909c2479a136c5590b2218d41d281fd083a0d841d48e9f06be025480f8355050a0c64123831b0755025678f91a3218609b404a828483fb09bc1af877d0e621c2c74f918f14e60d5438c857113924c5c0fe9171060e008416f864b048e0c6413e831b1d4a0eac8558dd905fa14ea39dcf83204e115c81242fd9592115c2379064845f08bc17e472f845e1cba032c22f00c91c9611789da8e3708bc4044267845e099a2fec22f0bf91c4e117887280c708bc0314001845e00022d6c22f0b59087e117821e80f708bc03d46f5845e29da155c22f055505a611781688dcb08bc3f446d5845e3732369c22f1d950ca611783288d9308bc6e346bb845e271a303c22f0c0d1aae1178bb28c0708bc3014239845e08e234fc22f16051a4611789e88d1b08bc3724651845e26fa326c22f12a5002e117800a8c9708bc3f04625845e1892324c22f0f6918ee11787a88c5f08bc3cb45f5845e1e0a2f6c22f0d21168e11787528b3308bc39d4135845e04d22c9c22f0d5514c6117869e893708bc3254453845e168a1abc22f0ef61c2439d433fa63e10c4b01421b80ba22ba0ffc87126f2114c6aa85171a9d06be0ff8353035d07fe0ff8a9f035e302c6048c0d09121c4c2928b1f1972499494d888f1122233c10d8be906d21be497787250da2295a10dc33f179907fe0d78c0b1812303424487130a4a020caa081ff163e23dc44781d717ba191419e8c0d17d214c4368937a83ff06bc244821b181a020c576820f2a8239dc4bf924d180906be0d780832a8255c20d7cbf3181630342448a9f2d12536458f8aed035e02f490285092ba630120d7c48903fe2fa4b108c0d0a12144c6028c01035e569c4a841ff845e302c60684890b022c7c0ff8bf329b22bb40418a9f240a4af4ab8850901ca569c60281ab12a507fe2448c0d0b022c7c60481ff17ba47cc10dc357179907fe2448c0d0b022c7c0ff808301b618ea0ffc489181a160458f821b153e108c1ab822f020e12241098c0d0b022c7c37c898516e639dc9b1898f180a30041ed81ab177e4a0486681ff001610c435d83c91f52126c60180d52c823d9a2c0c51704124a6c89991fe86e311b41b8457f888608bcac086908aa3154462a4569a1a21b222a8c0c3174114ceb3d8a7c8a430f6c866451f841a4b0a276ccd117e5137e117864c87ab1d3c32443639e5a3ad41388f3886b705440cb852b01d6078a139c8912262223c40f827323fd0d361178217126d0aee26486c1263d09ce9d69294801b09cc690800d05762e4c68d42bb85763b9c00682731a42107420d840f15723474684820522e618643dc8c4d10664cbc1a88cd884e71c641a682731dc50d3615d8ee71d520fcc76d945f108222f476c8ec305163ba2139c27300190aee00683f51dc63aa4139c1c31d71) (ReplayFast.packedGroup 6 0x234447d8456892b0f6409781a70d12011c20d841f0046174c2ec86810cf611841f2892d0cfa11bc0a4842d10da1f243e780310f89118623a8e6709290f662ec85d3083e008c27d867d083e008c0d381490bb2174c1f2892d1f163e4ca2e8f88834f3e5402385d907b2069c85f800f0026118222bd06308ae0f9449944618bb2177433e85d304de107c011866721563f3c340867b0836104424a84e509b645d40ae84ab0bd6435428d43d987ca3f3c23a8449008e0a0c33e826f0cce0fcc26790ab08c23ac47ad404785060f640238eb887b30a0c77440478cfa0a0c29283ed0bb2011c23a8ee708921c842c18edf1dba1a241ec4525850619f4773866705063aa433e826f1c1e3ba447c852511725acc75b45258cce0a0c75481c30cfa383c23788b711f113ee23a90bf00261a0433d84958dca1aec3258869092a13ea28dcf9320c600c428d44619e563c747b88ea508c23d7a28dc15f1f2641e42308fcc899f070c50b954320c9131648b87eb116611847a59063056a23e2230c9170fde1f1c3f38865151e5b1428890e888ab532402195cb29de047c2c9444f95fe315c618881d18a5076e2c49600830302bc990416f84261dbc03a84c119fa4d340c0874103be076c0b743e388220f8a215c54704510d6607487be81470b0c1ac8fac8017002c05144078016243a1f7c00b14ad0bce00582f287a7002c8d043d180165b721e3c00b26f50f1600592c083c7002c0f143bd80161e721dbc00b0fa10ed60058742875b002c45d43858016229a1b2c00b11410d361a68a371f7d0d36020803d1f0d021ea2d82170322074c0f880868607139479f400d9f760032180c4ad1396355a17ec3f922e2407a16cc44b1cbe4b646728ab125361c7444881dd25b507ae20f81eb1a722afc5cf8cdf18a6030c3b5935101d60b1e2088d0e83d7107c0f5851718b22b1467280c30eee4d4407584111a2907ae3ae818b0f9e107c5d28b71152a2e2c1be94e7106a1eec16382d9022e01ac0f5877f063a32cc33f89e483d702f4256802303d6033425a8b9b22ca4c247f642d9883e2a540758280858f107c54a87d5050310445cb41bf9a722afc5cf8cdf18a61dac8fe81dd2e45062e0c58d39173e146468d418b837e2f946904185878e0f12056c6ab06c902ae05580ad0e4902c618087470e8a0cfa01dc1ab2cb9002e01d80b11b7600ec0588d9b05b236fc0058e5508de220c1f28db481630fcc005ce552d5a0614058803507a60b6472a818b05fa0edc1638865050210ac1f4800b21d60ef4746884510fe1fc470f8e0504e2245a17ec185016200d472a85891ba10a0616c8e551cf60f4473f418b85b239542308dde830b00ec16c8e551b6639c40c58e6e816300ec16c8e55016236cc7388e6f030a062e44183e91cd106160588e6f2d3a3952058ce552d320d340588ddf05b23a7401f83ad089d02c61a6830305b2395422a803f07a2366402181851d42062c74a80b11cfe23242af8e0483170b6472a803f07a20c0c0c28ea10502387c021818b1cfe101c1da418b8606008c29385252d964f0c02e93c108fe325404984cf1a9d06160218e55007e0f4401182d905fa0e1474a8e7f00ba024c0b58185031617d41f7802a88c30f446f0445585b2378472a85892d2a221cb4d434d9caa00ec6dd846b07a601046ce4303869a0c0c0908d88869b38cc72a834d2d3200d472a83d3075a0f44227c3e91d090f462c483d0858f0b1c203d0ff21d5002e72a85890742210444383ad2d2a3a247428e7b00163a4a1e9ce550b1200ec16c8dbf1b760f4639a9694877b0b6472a8e951bb63a0c01f847107590ede23885290a4a2d1c0ba8878875b5184b4943039b5600ee1d683031caa0d341db803b0b060e8442088872d2a377a1dbce55069a0eb4181803b0b060e8442088872d2a21143f894311c050c0e1d6834d1caa0edc1de83e51bf23a146ea9695060650c21dece55069a0ef41db8e69075a0d3416c8e550a5614a473787212d2a221c45a8e0b1c4e0f443a689d507b635242188d4487a35ac41ed852b0a4a317c2188d42877b39ac4338e6e876f0eb472a834d0a564b2442c88872d2a380c29592c9285221721dac52b0a520ef21d6ce451caa11ac237834d1caa1c842c18e3307ca14ac6e18dd5056a32921a6c2d91c9d02c616c8e5505fa3a8423285290a4a526c41d88410f1a21ec16384c51b3205ac316400b8926101c1e28c5f0162151c00542fd88ca0d3216cc3f105fa0b646e742fd85fa39542c496a707ea36aa17ec2d907ce375216cc3f107ce0bf41fa8e550a4e14941d682d91cd211c41db434d8a5214941a642d99caa0fd417e83e707e20eb416c857d076a115416c857d075a0ed422743ad8a56149c6d98db521d620ec40788472d4a0f4c1e88da5013a17ac1548327297a36ba16cc461075a36cc6da8dbd0b1e19f48758dbb1076210442388872d4a0b646d2871928dd0eb623085270a4a0eb473483b7a1d63a141db884088c311c422ac46f1cdd0eb622785890759113e29385252d225aac73743b783865aa21dac471075b5a4442994a4875735cc9ac4385a93643fc1da434d9212526a17ec2fd1ca90c0e3f8888a85fb0ab46f783f11c8a585471942d98a4e149428d42c78a5614a41db42bd8df2573a157c09f1c410a2e39084610515023652a95892209021e0418023011a)))) (q (q (ReplayFast.packedGroup 6 0xcf410f40678626267c08d95fd062e107c2f3916f203e020c06980db01ae10741f483f3163e123448e84a109065274244883b0a1614543c688811f324e5408c84311242509c03383ec82370c4c4cf82230dd6107408d8317133e088c20f85e71b620c141aa88ef07db02440d741ed83da301c8bf8c0c83db01d40f6408980ba0222107c17508d20fb2029c5a907c500965d7824900d6014c6ab8aff18a630c462b820f004a435c9b08b730f9a0c4c41883811879152635686f30d2a1d941b294b28a43148421140a38146433a29dc4cd16b514ce02090ee887b00fc01e8ec486af158c2ad83e283e7085c52c4157887a055a07ec15d09964a9206ad1590b31002637680470b222d0c8ed83e30cf61a0429d874f083626041f283f107e600241608287066e035485f84e52b92004c07e83572ba63d040d9c18b1b4503561608337074e11d40f98119036603520f9c35f22b1002602381d92d0616445a1867b0d0214ec00489c9066e14ca004c3f3008e0fc44c08ea50b220f8c2cb8b430cce0f940f990bf089211d4004901f143e3bec9d58d8283e716440238b4303b229a48ed83e30cf61a0429d874f0836104420f8013074e568427284db2b9211140f983150c9a0d5c38a453b8c4a16641f1452d8ef229ca295c7710ed635d2294c41f000235aa26ccec31dd23aec76c43c384623d4479085290c6e136490e80911e260f0c7a645299e420fc47a9826f1eaa3d3c7a2868b1e26149e9eb891687870f0c7aa440b8a5a4d220c2c40b030914965628abf156254c454a40a580960294a4a44518432472a1f1c5e5008e177a1eac8511ab21b8c2f042abab4e55c2154cfcf283e412207fc2ab01fe011c32c841f00460f5207fc2ab0cb2137c33e801705821824155841f0046196407f877f210617b423d40ff863a0c5c15585d70efe196420f80230c42137c2e880470616369c30486d5210617b4371855705521a7c87b80ff0cfa005c1ae845104d6003c85f83e307f1114602c82df03d2025440c845103fe368a155c659083e1dfc39b41d58cfa106c02386ed09c613940ea86e723c638241fc85752de6522a11dc65103560aaa003d3910fde001c11d451b89d6024226ed399043d0f56185877f0bae174426f8da707aa182415444cfa03e313a24ec21104162bf2247d0b10c49116630c9290861f30246068a9f16c63a1c18743c586d2065c1e24419835a48421f6c57d04ee25da1e1c6d7007a245c95987ed0aa622f49dc433b9d86383c75481ad0b7d0cd6023828485a7273c0484079866a01e420f863105a600042f3831702360fa416783c3083a0ceca6e92190dda3cfc24086b88677107c318800107d90cd606e80798b4a18c420f80012bd618c420f80010bce0f0c367863102161bb479f8c4f1bba383c9b48dd902ea01e2169c2d30c620002169c41f0b4a18c427482d329a252ea169c41f0b4a57ac167841d0c62106416981d7067602f41f480dd066a3184634433b83ae0b4c1678751298e0b0419d4419883e0fb627485a5297501ee06d807a8787107c31880011f710cae24b84dc81ab2cf4953401781aa106c3bf83f50d063a7c18d877f07ea2fc437784ad2356005c20f80bd243a0cac97a9606865712745ee8c07181a03a41098341217625e206ac3ed0efe107c011867b01aa0cac8a584df0dc6116453f432b87ea174402384df0e9e0f0c18589ae81ab0fd43bf841f0046175c2e883ed0cf624d420d83f306561bb426f86e308b243dc20c80df01aa3564240824925ea011c3698f9b180257e424783150d7110660118935165d0fb61f983ed055a1b3c79f8c4e87db1bb41fa801701c2106c20c963b224a0c6c18b92f50122372a1e1c77f083e008c32c91ab219e155c53f432b87da1bb420883f50efe0f0c1f686ed07e6106c19583f50b2a1dfc20f802320be1a0a1f6c41107e61dfc20f80230ec217442eb867b22ea5af426f86e302ca43dc00d83290c950aa652582a88293107c6cf83250f0a1cda044c0570819011e18c85dd07da149418c85dd07da011c20d935f0a3617642e9867d083e008c333826f04fe0a0c75286810cf6149c183847b086615dc0a485eb0c12285c229824301121fbc3d285291aae363c1ae84ce8a5337647078ff91ead149e80f82c11aad146e1f683190bba146c292c41b22a9146e02384fb87e612021f6c51b008e3e3433e906b0cce09bc7e3803d07da4da427d43eda0d63f1c7c6866707da415483385f120da161c48b87211e51146e023826f148505261418f730cfa3f347618175063205247e78fc90e422ce20a4c67d083e008c0a444fba0da244c83344cf9ea641c47738f930386385a22bcd050dbd011e023826f08ae279a262d0790562408222bc4c52d2e115a262c67d08ae0a0c3338ec31f9a3f3c01a84959436155406244619d863f347e7803511f243d40ed4457808e19f4823804704de410c7df85870cce41243908f87122e1fb43f588bd1166187447d43d98fda155487941a7806649aa023c047050609bc33381a707e60f941ec8ec91d5e240c77c43d98cfa1bf4137866720ae17c486a8fc8834f19f4838804787e6069c1ec846f008e00c433e841f004617642e9826f0cce1a0433d8461098a3f1402381a707b2106c20f80230ba61764340867b08c219f42ee84950906138c0b5812f0d1211bc01881450f8e) (ReplayFast.packedGroup 6 0x34d4af885fb07ae14dcb7540fb87ea06b4033843705b20abc6d886370c1e070407d91e1219e049c1f8863d0402050c1df8cd683830fd40d68067086e0b641578db10c6e0cec307940d060216f413b8479215e3f047db8051013e0fc4587949d107621143c687b107720704b2783bf8c1e13b420e83bf124e337a180c60f060110de1578067035a183ca66809118120c065f9901b17b90abe1f890ed0bce209415742d98c6e535c041841d08263b5c1808d4c83d7238c7a540538b22014a0dfc1eb037e588c16c92d917150efe1df8633086e0abc41280910b6a50344a489dc855f025c3198437077e0f9c1fa810b010606b420e8637298e535c24b80911382420423c95d1215e08d422f82af1de6127c0dc87cf0c52253a24bc5fd109e19dc3718973060257e21dfc633086e302424b860f17e60efcb348bfe877f30241f3860f081e301c10a8c450c8a2f7486691e12636040c1df8948892f034c04b446d8f9200fc09f903308da0012003c58702ea001c930449587d210320e5c5190186072a244c51709111236106887728090a3e103850b051d1056672877118b2592420a883100d6125440d8c0d092e2ce424680e503be03ac0748d15191e195c31182df196a091c9b84415882a2ce424bc41b0131105667287712c9220d43dd8211022e33943b880eb1a2a195c20a8d39049a12ec690815d01d6345405b80e9191e03946728c592c9220b440f92d5174a51e407e87cb1a66332c38188e103a112566728c5900d601d459c848d01d6345420a8d39049a4b640ae947903d512363b884951a72069424644958ee209340ae9479091b47f45d2409981322b140698d3929b2339204ccd39098227141898d390982303403a816b021602647704461ada650849568f9e86071124181444fa31a2c4a20bc41f00461b8c2ab439f88760d5a044c0930112108a19cc41d1aad0bee97f934c84eb09d417d42e18b8a23ac1bf873d28210b6e20e809685a7301c60180b118090b469979515244d05ee0bd81df228d0a760ef817a84871adc21641db84de0b4a0eac1a519bd03f60d580fc83a303940ee914105c10426072927e8103139c28240358dda16e425680350bce1a44136960906260c1c04082511e1212b42dc86ed13a600d42f3869104da582418983070102074408481da83a31bb401a85e704de1a4438c81d1203e10d41f9858d069a591c25083a1234e0752084c26f29420c9c08486190539042683c8fcd1dce3e4c81b858b00662784121408184de06e41b0808103b60a740848a8915863ffc558429d9a7e339465a8a051671076e59a8ce11a76281465841098c320a7483c8fcd1f2640dc67186990d364b1a040c109093a315c62a8c3d0102113a0e8c6ed006a09b4b1581d106ae16441f2801d08464c6caa6896a83ab49ec71a86a683a31bb401a86911d3e09b4b15835703a2151c2a2872f066e1cc20e8c4232636105a01ac0470012107c4e984ad006a07442d88eda83a3274c333867d008e00d40e88533083e12b40ea85b11dd10756a858f8f03b620fc45988f91f2507462308fc8806b0024376835713a612b419c80351412074400481d52086274cb238fc91b4649ea0eac6ed06ae12b44e98009067200d4504867d03a207547df902b2092411c589868b0a4e3e1a0eac9d30a661bb41ab84ad00120ce401a8a0905b60746168841f0f2a19241c18547045207440ea42db8cfa00242c682db073e20ec3f989d306720b0c277848d2006414c64c9432891b199c24a42db8dda0d5c25689d300120ce401a8a090cfa41e47e68ee708d630cc42287f105b60b44537900085b719f4004841f0f2a19241c18547045206e451040358cfa19ec33385b905b61284afe8247006a247421a84951f9a3e4c2cb9036886b13147e743398cfa00242c689d30b6e591c21a883b0f1a106c19c4435abfa128401a83a0867316dc33e901f123a274cafe86ed008e076400484ad067210d41b081d1039e1b245789571140609c464c87211f9910d602396470cfa247480f8681083e3c7c8d1923308222bc48ba8921222607ac55a848314e64c1a19cc67d0b6e407c3408047001219ec3768383062a1394246899908fe120c22984350926546424b89210bea444c57886c90672073c0db45b78cfa00243768357082d16c6b7287db083e5b9418a8d4c8a5318c4294416f8b8a05ba295c76d1f6908be0f7822e834f1dd429540418082069a2d4c67b1f7115ce0f28958816b034c05a4027804e15ca058c4c701611696760875a87ff01641ff4599962a12022cbc6e129890e2e1c586c28b1f0acc35f44bf897e16ba1f7c66b07dd16261bb89c28af3565c69a45758c6e1c4a2afc42508f515664f18c4489131c7494d81dd0f3e2242187c05f263509a6069835306aa0d4418742098412145c30c82690e725bea234c0af2b45113e1bf92150a5510ee302860909bd0fb62ca843a86e70aa44eb83731f9a507c823437387da507c46a903d06e63d1a1f6cf211f863efcafb9166844718c40238928843f0f74206411f823e046c7b9411f807a38a208dc0371e4104661088118801f0064007811f0caa53bc2c941198ed65aecb9340d782c600ac08083c1233e1032069c35100cf0c5c0418067083a107c189830500b2179c5b98bcd1f963b94138844e80cf019c5da80830626016403382ad0446)) (q (ReplayFast.packedGroup 6 0x5dc1f983e507e2000c16189230dfa383c9b790ab1bb211bc05484751cb203cc1e5407980f601e400a84ad083a000c06980011dd501ee00a841f012901e603c8015083e01ec04ac26f21da05dc1f983e50006042c85784c510021b3c191846f0f5a048c7a4407b800603641f994c7050e00541f283f1083a042c03d835f094a0d1404a84ff08ea16bc1304095983a2fb460f914316d101ee1af83f307ca0fc408582610006036420e800109ce57a41a7850b16dd01e61f982dc802b0fcc001841f00f6005404e80790b2200042748343012a535c36a409581a6020c20e809d000600041198adf068601ec9cd801300f216e420f86bb012a02a468e86450052110467e8cf0813b13141f88947224a000c03d83f307ca107408594c704c226e428181fe802b00542b090be80f7000c224807b046a0274142832e813b107c000898880f7034c1f9841d0006107c04e82391d5e01ec47380011e6a3c9c138962080f7027400183f304723abc03d840b098a034c1f8841d010626a419581751e350cae59c8adb1646247c599423980f6027420584c502ee0fcc1f8841d0006020c000847b047226a446f832a84730fcc001847b098a12bc04e840b0dc614a41f580030002107c29186e90dc6239c0bb83f307e2107404188ff06c61c84127852d088e008411c835f2c3226b203dc00300f50cae12788ff0e421fda04ec00300f6102c262841d0006020c20f8001095e0cac1e988e7066e13bc0018001083e14a420583a5074e05dc08583d5013a14bc7648feb1ef63f442c186a0866f000c000841f09d2148c2628529095e137c20583a5074e0fcc1f2871909ee0eac19b8bac89ef000c000841f11ce020c20e84ef9b4623fa1e9c4c5095e0cac0018001098a0fc44d480d3083a0f4c6e544af80f214e219bc3370e2d0cae26283a507e60f941f8841d0006107ca6384af109e0cac4a38cbe895f000c1f994d70002102c26283f1083a020c25789a9012223fc24186c1097e129a257d6ed00060fcca6b817707e2107404184df0dc614a437484a91966070c25789ad13925862257c10b058208e404e852f1ee5102e26286cf089205dc1f983e507e2000c20f810b095e239c28084ef1e0a423c7398fdf200e0284138840a89df13dc27745019d5a3d647928f631e663da458385f104e21c849b481f8895f042c00183f107ca0fcc0bb84c50d9e112434784ef095e1c842a788d30fe213dc75693d91e4913de390854f11a61fc446887af0f8e28f48788f7889df424c7f289071ed113161f8800300020192136c41d0106107c604893929ce2bcc607820d2c9d05de26284a504da034c20f8c09082610740418aed02ee2fcc622864317fd05de10681771271131613683f307ca0fc4001810b1e1e3acc7668efd0b16383c486426d87e2000cafa84a507e60fc4001841f1c2609b47958eb304e23cda136c3f100063b9c2528233083e384c1f8826d1fd209c4805423387e6000c119426d894a107c6b58e1304da43b41f9841d0006020cafc94d700fe32cc0e19134894b000c00044518c86191464943eba9ae12a206cc2192b6a0364b3043e3a636508a1e9c003215d0efe2c89674867307c452686508657463c7488591077d0a4e2c883e2846f1e34a724121825a04820d6c587048904d66bb883111b20682092c59b07a5048604f87fd052503fe2f180ff07c504769018861237502e604c8d39095a539a001c1210006078431b831b0172020c19c80030242022a05cc121004a000c16080d3083a407c6a6408b804a407a042cdfd217d000e20e863701164ac409080b90c6e022c1e180850c6206b44aa83e504de042c22483a507d6098452280031265022e05c83e50c6e021420e81ad04de048404181cd08f60c6c8aa4085824218dc13781ad01720f94041841d024a08dc08e81351d4e1c6c19581cd07860274042808b08a20924041810b019a5874130852f0ad90cae23a832a817318dc042808b024204740928631082606b411b83f9098a02e499f870d09ee1c444d385950949131620983f901724cfc01581350a010b4e29e85a084f30b4c73a41118222168c13c81b6893f0d5c152449d8082091224bc70925f511ae10592ca88bf24f4660443dac1e3dca21bcdd91c1e05d49b443f58422081c54c43e781d6190c896922887af10f47ba43bf846a16ac1f1884f2af21a7a1d6c35f00690cee33d841f00461a7a181c4ad10a90c06972842285d31ef48b942db8c86230216ccd8d03ba582c0358c22857f0f341d7942e812f1f3443a88d9091a48bc0288096855f084c4db4201891229c20f0c0250581070639987390ce5025e3b583672c864d0c0bf86b10afa4ffc2ce869511521e443c687e503c222ac32383ac80cf0afc15c81730cce0fcc2c682ad2c8e0d344eb82a900ce0914a8587eb208624548234067855a3f347db8eed1f7d0096012841f012d009604b81ad01060b6c033826f07ea0fc4000802506362c3c6f3830305d1050e400908108d642ba093c34d13820bbc4009081074207ec41d880f296a18aa033c067012d03ee02e85ac80cf107c65480d3035a107c1fa8066818f120479f80a880cf0fc403382d9086d019e1578db1161e171c085808300ce18dc07d833b18122cd4670827708f242bc1068fb7293a0de404f883b108a20d442387b107ce107444b80c71f86) (q (ReplayFast.packedGroup 6 0x34741048d2f0162349c20e8153158215440ff81150f6e21d40c983c5198d072e5d08c55040610742078ac11a2203ac2a89245039505b65d082030a2206643b5932f000220d456087bb01d637dc8b9816d08990b3e106876b06fe20d45d088972536103c69a42bd8ed600045609351057a03ac68842bd841a1dac38c837706fe20d43ec8ba10db6103c69a851723fe486c663428582da05da136d00120061c847fe4265adfe1202131cc391a3101a690c806915024be2130c21325a645ca07dcce301f634da127c77b14e508e620f80230876420a095c04d02561e2a11ac471001508ce0ba85c880ab015430c88e4820b011c0829120844b06ac15d8fed03ce4a02104c20904331074560420998aa14440cc81b9040a59cc2a887d70f7204540ffc0eb03af103c68841938162477c69394ad170e2cd4ab68d3a81fb2a5455e80fd157105de05e810d03a6064c0f1414f8df216820a1d31b0845048e02391aa81f7247c5d140f3804a011cb7340dd804a011cb1d83e92459036e10282111715031e07480eb190502a6229849901f502567dc853880f305340a7879880cb339400acd3f049a539a001c37f106a000c96c94e729b2062c58884ad067e4d7a001cabf1a1e32bc662835b173d0006012800106be129416780150006036c03c8065012a02a426f80c70586272448e40a980f2000c252806500021de404a8355059e005420e8225090229cc3698f9b15dd01e6000918f00f2020c20e835515be129400a8003083e019404a9125015212040638f3f0e1216e468e86272c59036e252800106be0d5400a841d0006020c03280951e7e120436240a980020254748400180f202a41a8817701b603741a280f30246050c00180010106107456f8c0b29b221ac5694177824603cc06e80db010612940bb8af68287020c0a18cd529b22c820bbd4d91815050e0a1891f1711050e04194d9123e2b5a079c0f3024702a41a88ce5024601e4041841d01520d4456f80db10d62e2a091c0a906a224ea079c0db01e6247c03c80dd06362d8a079c0dd00f203cc18d8b6e81e7037406d8079002a107404194e725b212b4285831b176216bc7118c1e81bb036c09192d9024602a4079800301ba531ca6b80db083e075c52880790106107456f818b0f9e539c1bf84ad106a4a9444b8cb32536093a091c0f303ae036c03c812305ca3392091c0db083e03cc0eb8a5100f2020c20e8adf0a8202a407981d700f233945c58025068a32ec03c8083083a075c56f80a904c6036a079c0db00f21074041841f01e61dcc09180d315be050c2c494e725b220cc462817729b20b84337852b0e422c5a0bbc41d0106033448f8d3e82871dcc20e808315be05dc2a08893112a236446280830286107467184c10b8a115c39e855c82ef020c20e8adf04de107c2098a25171613b428b845119f9050e585852b1651048e03c841d0246062c06d80f300f20c5c1858142824701e418b80db01e60c2c09181438ee6020c20e8adf0a82223c89b92d9194e31dc5d4841319ad048e041841d002a048c28b85091716539c2568cb31c462e72091ccb519ca323c209908481e7036c091831701e5048e06d841f00f2048c182814302ee338448f94d9178105de68394d91ae9050e041841f15c22d6448f8b26824709bc05480831b41036e069841d19be129420e8c0701b601e4041841d15be048c20e8003188a232c31e8645191610649a941238c1e02a406e8079083a0d1491f8dc081531074054841f1a6a02a403c80d3083a048c209841d028502a606980a88287020c56f8cdf083a31143218d0e815302a403c8083083a2b7c0798143082607fc0bb8941172d07fe4a08d1482ef145c2ac4143971630f41048ce481e7107c03c85ff1a7a107c07941238d46314a06dc41f1ab902a620e841f0152036c30c8d3500f2107c67080f3a5b2145c5d040db95d201e400a841d0106339496c8a0303161f3c2568e23049d02a662c8c3d00f22dc420e932f106a225c94d8c5280f30864001812306c20d4c0a180a906ba086420e80030106107c1a3800100f2137406d80f32c3236020a1c3470826000ca68814301520d7410c8015000613740bb81ff00022f1480d8bca83ff12b401284a11f9a258c93d4177883e000460441438152000c000826c8247036c7d940a984de02a4079c02504320054001841301b649340e9848107f2019430396f6815300941ae826f04320054001834701b6019436780f301520b0c26e84ce81e70094926841306ba036c1a9834706c2005420e946b2c46005420e8083083e048c0a180f316a9050e04195fa8247107420f812325b2294425e889d1122233c50189950c323382091c015083a020c20f80f32806280a079c0f3057a33a416d8d0081e71dac395845b072e0a1c54e84711e45036604880352bf102ee69a84bd0cd9027644680ba812b025418b841d095a0c6cab84095802a000c01286ed0286000c376809d012a57d204ec2cf0d1a1bb4384830b04de1de4167801500060d7c194802100364c5cb03921104c90256167868d0dda0c5c38c84ad002a107400180a905860d7c4e48c3f202620044a681fa80f301e4775407b86ae014c25540799812186453a401580f20ab400a84ad02ee0fcc1f8841d01a6131403d86fd2156586439089c9224a280a03dc015098a1b3c03c82ad006a) (ReplayFast.packedGroup 6 0x2e438c8003019e106c023866714560cd41238ed704be097406684ad22aa4d7c65b81652a02034c01381f70866028c0578e2a81a752a470790ab279a3762066c37729ce399465788171665031e043821106ee02e438c8003019e1dac0639351017a0d1c012831b010e0ddc00180b90e32033c18c841b019a4d0412540cd8ed60dec416881f106a225c1bb95df1636539c57288ac8173106c001831b010e0ddc20f80b906c22b1469f8d3929ce12b420a40b9808e0094b1d808706ee107c88481be80cb033469f40038636021c1bb8047004a107c1af8bf100062b1469f8211280a20b440f80d3017a0d741608345050e332c9258d33083634e405c92d900ca2ce4aa7818a81a700941af831b1a7e021c20f8ac50422501441a87bb008e2fc4b1d94a3191e294c18c80cd81722ce2001c41b00060c6c043837706ba264418c80cc8007021c3b58025008e2fc4b1d835f06360ddc1b3841f0372081c20d841106320cac18383450005021e0698313010e2e2c20f8ab101b6339406e8c3d0836337c435893a81bb034c1898087055a033e20f841b037d021e208835d083e034c1898ab119ae03ac20d8cdf01b60c6c6718ce50eca30f412c8cd9010e333c66e9299055e223c448881f119e0d1c65d94d52495021e1898c3d010e0d1c65d40878356107c06983131562335c075841b19be06e4672831b19c600943338087068202f490f8b23019e53c466d888f291644dc3a28b37024631da043c41b0626107c66f831b19c62ac43dc88952a7612b4a8e80dd010d036e109820b01b6337c0d28b2281a70c4c1af831b19c6107c55880f318ee30f40698b230836337c4c695e1026a0d62069cc3d083603cc63b841f156203a418d8ce319be084c0698db92a7622543dc8115026b0d844ad40d381e631dc18d841f1562337c4c6841119ae193c1b68ce301a656a466d953b0d62223c1b286f12d69034e0798c77083e337c2088cd7099646dc06980bd010e256a069c0251d3e107c558877b0faa5c343d982870512217c65d8c670e161c041e6920d0d8e183205dc2631a5a0b5c68d4097804a2fc2041c0971a3a020c69a80d3017634ec25d95f0817702ec5d080831a6a034c6708381106a225c04b8d1d063a0d8459a83871a7902ee0418d3501a633841c08835112e025c68e8515039202ec16d8d3a81a7020c69a80971a3a034c5d08317062a34ec5138b3481a7034c56080831a6a025c68e83611a7a0c5c12c8d3a8107020c18b8ce1026a069459a820d06c234f41be8831103621d43e680971a3a092418d830b181232c40a8814b16b612b437684cd0a3e349c2f4819b048e09c422e8ece8297069459a91a9095a2d6a09ac083062e338404b8d1d1742081c1bc88310f9a0c6c18e830b18122cd4658813d02a223b410c40839a76009404b8d1d02963384ad7813506c20d244ea835f174234bc5c88c550a1e05f4b918b3501062b0209acd3b029633846bb882f119e025c68e8d3d026a0d741a28ba1029e331a09acd3b012e347469e869b20723e54096814b19c235dc41888d9145228b462a816d068e06946638b350df254cc10689750e4604d435786ad0c26186ca0582ea82db34ec04b8d1d1a7a1a6c7ca814b19c235dc41788cf10622364ad78ba1027a146439482d30b422cd44b284ad09620e4c18c822115820dbc16c8d268297025c68e831506aa0d441a98b35039634f204bc16d062a025c6978171174205b40a58d35166a05dc05e83fd062e34ea0bbc1771582025c0b8814b14ce06442a88f4e83230d440b6417781a605b20b8c35302db05b40a58d35012e34bc69e850925b233820b6c36100022b040a58d3519c21ddc04b8d2f1742299c0cc9723044d052e0a5817117420644670816d1a7a56bc20e8ac1081e344407591fd044d05b60c88ce102e22e8404b8d2f02da4cbc59a883509aa20ac2af95d682e307fc0a58d3b032233840d28b35041a501441a87bb02e245cc0eb4171829634ec0c88ce1034a2cd41069405106a0874ad78367032605c42078d1101d605dc9a84193881e069459a80751812052c69d819119c20834a028835043a56bc1b38d1101d64d44142828d02a20c1c658419186a6025c1a88d2f174208241aa8d3c8297134c70e80971a5e59448708b3519c2052c69e816d82da0b3c688414b89a600742404097840202c469380971a7a0d54384801d14be052c012912482972cd46708d3b149e20c4abd847e812f07fc1018ba1040a08042078d1101d6064c67083670ed6592441a882d0f76025c11084d526a245cc2a8806b068a331c0cb83bd0296064204bc1ff0406064c670876b2c9220d43dd836717420814100840f1a2203ac0588d27089228a45168a2b166a025c0a982bd0d9e52b40f1943722e602fc06081e5032e06540de8c0900da1e2c8918cc7107622a490c839d0a960f941ef85db20fd064e100914d03262cd2101c1ff040202c46938361034a387469e8353012f34ec3b28b35041628a45168ce12c92121c418883700ea025a100c1ff0216108c1018d3d03fe34d45148a2d0eaa486c5d08201198d080e101835519c1089e1af8c54840734d4a738203044e34f41ed94270862349c2bc84b705b70c7459a4227840607fc69a82130eee0dfc41a889725361d545d0420383fe042c21141ff80022b020c9cba104061e1c11383510396))))) (q (q (q (ReplayFast.packedGroup 6 0x588a042c315042e074c0d4831d131a574c667837b105a207c41a87bb0002021462995df198a196433a4085aba6539c2848215095a04d43a5841100d645cc6864049862a0c744c68319061212b462e80ad2ba6037c05d8ccf03e60dec0008ccd106221d4024808508fe10940cd8caf0a1232b2024c049074e02ea042c217015a4c44ae981d3062a0c6462e8187095a0d1c18e898d061202140f980df199e33341bd8001106220b440d881f02ae00946a695711cca539c1fb91510d6232bc0aa827482af12b410b8a2f0ae6539c33a8cc481bf009437e8d02810b009485f80bb010a156c6818c651412071a056c3150632061c10b8347063a0c2405681cf01be097409c81d50872055c26d41d5862a061c1a380ad01ca02f4256831d131a08949a881d5199e0b8a12ecc5d095a0ce406c825c86c70844465435b92d24ca2043c08718190d66104875d173d01a68e48068869f00942d94343804a1d7a10fc3e5219a064a0f1c17703c6087a1a0c36d01d20eda19dc58d2c8e1694227810a80171c8400543379672303403a816485fb0ab417e40418a6601041eb4335a07e2d4c9e94273848a1f9c42382730e42144481093bf20b909ce12287eb11664f1ca09901484671b5c7ca8f0b1fd600f41198395201a503484640d7804a1d748c28a6117fa2d841398be6801712cc821800b2065008e84090af0e423cc200ac02301ad0006000801480f7008c03d41438002050a197c00107e9044600081108603000418041bf800206fa044c00101110cae01183ec8653000423442fb80021492175c0010a410606000818085cb008c24742e18002115204dc00101350b76000842a801b000400642db80460eaa16cc0011f7509460008250805b000401642d78002257a169c02312f50b3e0008992858f000436642bf80462eb215ec00107fd0abe000897c851f00045184289804627ca140c0011add0406011810084c7000478f425f80022a4212ec00112a1092e00091a28453008c751422780023a3a112c0011339086e01185568433008c94142098002112a103c0012dc9081601190f68407008c85c42018002168a0ffc0232105078e011865a83af0004a6441cb8046417a0e4c001264106f60118fec8363000454641958046126a0b1c02302c5038e00080e2832700042114191800208a2049c001012500ae011802a82fb000454d4177804615da0b8c001157105b60008ab082cb0004562415b80022a7a0a7c0011511052e0008aa8826b000455e412380022ab208ac001156d008e000802281e700947e680f3208d042e7c08f731f260ac44eb4109860e32d207ed0d10c0a29fa056c0a3015903ce61988450f9249ec137802520f240dc096949102d60164773935304e205d42cb40d781ae0f7425540ab800202ac07140dd812255c2069c5630792087a066c0030105031e1c491c12955028e01291092c76009488485711d3e1dec5398003083e008c85880a306c2106c1f980272c8e23f446e8315075a3b44240895d1b45028e1af8574804f106c013408780022a7c5b18c0709122f32013c027000600041828bf31562337c06d8309164601d4051808681730d5c39740999a7e026459c40a3a9e222543dc82fa810f0c2c6714027800600041bb802701460c24128841b180e2afc5998075010e1ee4419837f06162632051c309004e000c000841b180e2afc59980750822343c075973306c234e2043d173058d009ea7384ad004e028c18494e70a6a1cfa013c0c702b602e40008777042a14d41bf94e7063a20d4256889728f201ac04388f31286104401340878172031c0ad94e7095a51e40008777002a4b64284831d0a6a000c98780870436574c2088d0c818f00043bb80150a6a000c18592d929ce1424256935f22aa10449758d0d157a07b44a140b980021ddc00a891f00062a5405c831113ca250c14040b980021ddc00a891f0a6a0ddc07d92d929ce12d40c581b1095a4bac5cd4015802a2b12043c15d00020fec21180250eee12b496c80b9010e00544a1806b28f2062c0d882f5263e567c5f840b9a5b200045618ac50976247c28480fc810f042c1fd842301d612b410880b901460dfc41a882d10c644dc0439541286e2c34b3892672aba2c62043c025095a021c1d7918f261902e608583fb084612b41088377002a02e40ae837f12864b6448f882d00d61424289913728f22e745cc8dcb16f61c9cb388b828173042c1fd8423002a12b405c810b0046250c96c891f03da144c4f282251f7502e607584ad0422042caa0915506fe250c96c9437105a07b4586913725d659c455740a3804a0cec6d6408782ba03ac256821106fe250c41a806b112e218ca3c9267080232345bd83cd09760a3c642927d1911009e6898d0f0cf2342a00ac003181a104468a801501d650dc4954015842234fc1bf8835112e218c00a84110836345469c80652b0a12b412684bb02ba3484aa7843105ea1d3c15f84fc802b106c69c92d90836019469c82630f9e00540f9806b0822250c68a40158836005469c40038006009c18c831b18ae021c20f8aa90422501441a889715fe53c420d8c52804f104418d8087083e106c0138ac3157e536418c8a88804f021c1bb80b90e32000c06783470632031c04380b90ed6000c20f802700d6532413e81092461009e01281230e8e0c1c04383770636) (ReplayFast.packedGroup 6 0x33a006c0030012006c0118001077e11241f280a30836003401284ad08ea55c452280672bea353415a847880cf000400d8009077e04d41f2847509fa000c0138023064a011c6cf89d90015002605180030036009c01183250002019c32c86e7174e07c40fb806900120e9c23a8139167901a61af80352dd1002603380030036009c0118325014619645d384ad008e106c00680250012302c2d783910dfa41cc5e6869b068a035c610400980ce000c00d802700460c94051865900122e9a033c0030036009c01183250002106c034801100260e9c1d480b509b612b40c38067012202e2033c0030036009c0118325008e0004006802506ae076403d9423088a0a9c033871480d301a401080b5001212b405cc0030046106cab840098002002404840b58146000400d841b001a000c01280b506ae0a4c02985a728460a9c80f892f2bf22f32034c001017200ac06c80b52736112400d80a30006009c0118325247a45940068ea506ae014c2c8828903b205ac20d80250cce0aac1f2847b19320c8c1968da30452111c0968069028a0ab43e190dd11661fb447c88d51f99036605180030036009c0118325001a00942568187031a1c6c0f0901f01b22f3205cc0030046106c05c84ad01ba002400040b98006006c0138023064a056400c80a3000202d4149923d020902d600180a30036009c0118325008e000420d800d004a199c09a809701220f9460582ab039a120c8b196b512aa12fc37e823320dd028e001801b004e008c1928001083613ac0c7898b0462017404b8091261a0aaa033c025049d008e1a880b5062a000400d841b001a000c01280230116383c19e838300ce1a4c9b482d926be0e9432980b902ad019e00d841b09ca11d41d281cb0012055a011c00306a202d418a8001004e006c20d82071aae3b84011800902920362000c01b0836000c00080a3062a02d407382071aae019a073c0a3016a0c543c28001004e006c0068003004a022c6ee8e0f067a0e0c8558dd908e20b64073865901720d3a073c9c90dea18ecac8847d08a5028e001801b004e0c940238001083606fc00080250ef6039c07d8a73014503ee001877b004e0d0c0068097012214c45e68349054a022a051c0030036009c19280470002106c01a80a281cf1dec001801b004e0c94023800108360094b74803514e6028e79f848116490006013801b00060d4419280470001002e20d800d03c20a1c1a286a880030ab400d841b001a000c0f0835f050e00041a280fb1b82039c4eb82a9014612040798c5d0015039e25d825905f5028e0c58aee810f003401286671ce60752033cedb1d863b846b2941e8047000c5e6401b862e1dfc00d80230589016e8928155128d008e00d8003083614e4256957100361d4432c81f30121006e33d86ed0006175c2e880ff0822006c482841b0046003420b831d061607841ae843b02d1008e00185d70ba203fc006802509be272480f815f08f6313200dc01b0efe17b40ff800d004a1b8c30183f88037175c3bf85ed03fe006c00682230ba2000c36780250dc61bb426f82390c06081408f8023087e112402d4023801a0afc1d3952e8037003411185d70ba21044001877f0d9e00948ba96bd00361b040ca84530436081401185ed088a39e4224811f00b70b0480f84d9063a081a011d6bd0ba21bb448240019a7e33943b88000802f039c08b400d8006003462e800d0006016c051805907c2005c0e4831508360fcc79f848103fa019c0484017800600340238058801b106c0438047002e008c1f980031e7e0032043c3f3002e3cfc2088023014602f468481711732346c9938d20802f005c011841b09ca0c5425683f32c8e2ad2011c41b004613ec01a82b900060ab425683f3089219ec0518025004e23741a8810b055255c404380f30e42368a10ac16d19ca338c66d90a11645021e6728d390eee0002011c0170046000c10a841b002e008c05180030f0a0d3c09a80271b42354c1a98091010d0856013832483e7000c3bf830b1aa507560ea909e8047106c0f983f3008e0c540518023019d07ce02383150146000c6e54023855a01040128667210242bcafa880106e2008a0ead0891e0a0e547ef41d3aab2138a056c26f0462146a03ec72108de02b203cc3d1077a457c03c87f4809f013c017c5f3013e00bc03e971b0f421fec3f282e70529073ea229527038f1cf447a41af8a1648120aac155095a0d541af8d4c82ab0c6c0aa41a9a962050cac841558ef2055418e836106aa06441af8349095a1de4376830b0336215c06e419b8326050c85a866482ab055437680a306be0d244ec95910115055632c82e502a905a60c88168830b4b44604400d80b20032055c043015501860fb806081b7084406d4157804a5b020aac025235504d6012963a814b00cc05240df8bce0af205dc71f0a990186030818481370ae404d40ad8b0e43c41ec9222810b0d740d2804703260c6418a831d061258241b08789015a024485a8085068e1992056c08303ea2fcc0ad81af06c5021618c8309042e08bc328823b03e21f2a024c1030cc9011e02381a506ba0c641b08085009215d4031c96128f1011e1a381a5004a085c0dc816b008e0d74184831d06c20d5c04280ad0eb2073c2ba83f300c60ceca3585a5021604b419640ad810a06e41f98c28810b0c5401280850dfa)) (q (ReplayFast.packedGroup 6 0xef42be8199028d027e04c8d3f010601fc322816514aa20b489b88e91062236440d932b0eea03a40b58337041628e41838cb503420544a468253080e1a7414682f30bf2242a04cc16b013101fe0b5833700fe0c6c69f407f810601fc67280291a723ffc04f80e71749027e04185c102ca01fc6728a551062236440d87cd00da05ac19b8075013e202c1838cb50d66068417c937328ca563c93a409f82a2042203fc16b06260cda014c029062e01fa04ed1e10019026618d833680ff00a4672831b0132539c9fd84ad167200a419b807e81330c74014406587f200be1ed800c805314d469f8029013a12b412684bb0132439469084311a6600bc0428ba4805332d469f81650106084c014826f12da17144018b39039e323c256824d09760574690806500d6436c523931b1a2901960ae8165010651e45d2802f1a664c7c17a8757075e42d4980912f1a2900a669f8535181a00a4647806519ca050c123881d063e2ce2032c53500ca013e18c8c0c8053303469f80830ee605941098535147228d432280e9013e339406e9231005253649a88c45265620b42dd85c1056644dc40f804f0599027e69f8535013e12b418f8098813f020c32286b306d61dcc0b28213147228d4a9d81cf139a2294449888f0b76170446c83650dba17bc34390fa813b05940418d3f2a76226c41b82130702073c67285c5061a3032017c08302ca142c458802e80f30c5459c402f82ca020c3b996eb113620dc447887d0a1614d451c8a3518b200bc647809d001a198c08392571996485c9218ce5079a0c4c187402f8ee65bac44a88c50f72223c40f913711360664285821306da19140748341059a454c14882f7252e4df4a23804d0b3e027c060857b00f200ba04ec535013a096c006409d8332142c041877302ca084c6068159013a13d20acc0830ee65bac44a88c5147228d439c86ff0df60704338857b0b7a43ea04ec083229e109404e86cb02b2059c2534159981a059404187732dd6226c41b850b02b234fc0b7838116720c54672415982ca020c26484d11a422ce419b817a813b0f3429a8103219a003203fc15902c2020c3b9853502ca082c96c8381102248c41308831017a077c0748d150f9a323c0bc81c3174a516c03f80b72aaa0f0424083a5074e05dc101802b07ba0a8404e415981061dcc0b582f11a56539c9318ce506420cda073c36103aa34fc1a9836119ca103c073414d841a0dfc41887cd233a48c2073c36103aa05640f981a5043a020c0b2820d06fe20cc462882d226e20d443187bb1062206c43a8367037228e451a80e71a2a09bc0759173011a201c901965f26a201c403683af0b8216ec2f8858f050a028495b81f104ae34ac1c59373029a32d4a9b801e83e706941b08b3883e312e40a9817f15f646b400f41d5863607520ecc025001107561b08353061606940418ce5181a059465a8b3906062d6a0e5ceb91dc63b0c03e8ea8837f1b3c8c341a99dd23ae48758eda800300040d4419b8002066a0c2c0010309069e000821e832b00040fa40838002020a04ec001013902560008094828700040a1419380020cba0c6c0010afd062e0008d1c830f0004180417580023022044c001011105ce000817282d3000462a415f800209a20acc001034d055e00082ea829300046b5414580020b5a09cc00111cd04d600082c681bf000406f410580023e6207fc00109d903ee0008b7281e7000421040e780020a0206ec0010b110366000822681af000427440cf8002582205cc00114a102d600095528147000467c40978002178a043c00118f901ee0008cea80d3000465040678002341a023c1f927e617c481e403f9e9a3d447548f21041e3d52018cfcb07e63d4483b802500123e4403e906e804f3ba43908ee280470004876400b80023f3c11888e707e60f9464c800b1ea9006e00085e6801b00040c9400ba0ba03e48394009800a3e4c2e780f2800b3e4c83883f31ea6070c7e68005001211bc83c4009800657d47e682d500363e4a002c0011f26000c773803120f200140ba906b21da09bc48b87ef0f5e00d41f983e5055a3d4c838891920b5001683880011f2641e4237859100063b9c427900104e2245c3f787c7000a070c1f98f5280073e4c0068059000641ac004907500160b3c828826f11e23f34800803d0046231ca9084b112e1008e7c9800d1f9a00f4478900100b2000c835800920ea002c167905104de40dc46395210ace08dc3f3400b801a0164137800a801309bc1188fcd22da411a001c00304620022001c00d00b209bc7c990751f9a00f49ef80031f9a0b54006805904de3e4c1f9907920e23d4c23781c300374b1c81b400d801a006c004906a80370034823816b1f26119c7e68813206d0036056823120ea063c18e906b20f21b5c18c8c0a80173f346db90468013000c42287f1208e274c7e68f93007e41d44d188c68007411c7c990eb20f10006000801b00120efc01380031b3e27640518023064a011c20d800b001a062c857400d801600342568001003600241df80270006367c4ec8023064a011c4d9400d8002006c00483bf004e000c6cf89d9012e42d40518023064a011c20d930d1a2e57442d780868017000400d8009077e009c0018d9f13b204d40518023064a011c00691652a26002c01380030012367c000801b077e27640118325008e) (q (ReplayFast.packedGroup 6 0xecc882401780de005a01fc5ef0dee1bec87d403d884e122a015cf03244d008621882bb03de13fa00ec01d00420d7c0009647189900863be836106aa0074207802b06be0084131803d011d00ae207801d06aa00ac31c803d8c1e000409a402d8002037a015c77d13aa3a7c23f85ed0b310066288870306d2556c92186890d4a23343fd88650c7e1f9446d92952626208409782430709003e390803d0a4e15540fc4001804a01fc007818f005a009401580090002022c1938dd9089205ac752914921550006015800f005a1354012901f001a132c15680010092015415280190166034a016c02b005a00946ec90ab08de1bf2016c18b0056003c0b580250012376430b808b031e3a9404690aa805700b4006802b015e003c156803f020e4c6c331805b092a057443f86ab04c602643888062813328243244063853e06dc324403f855a0094004803f00c6062c30c802d0056003c256939906920512031c00f00560ab4265802d001a016ca42856b015e01541f9847f2436111c009809a80b7041c33181030929015602482a2807f0fccb23402d87e6591c00784d5004a002405e840f0316016c0b88d0906aa5b5c66c402b82d60ab40128009087a0fcc250843521d62114007802b08e211b40dc80ab123a1c84053402b804a002421e83f3094210d42388585069a003c0b5802b09ae006c13790eb108a1fc448b891d0e420e3c7de402b804a002421e83f3094211c42c2834d02d6062c0468619037e43ac42287f1003609bc48b8fbc801f00fc1f98f3f007e0fcc1a68025001205ac0078fbf1f0e161c2409049011a40aa007c2ad005a06240c1803f0086003c2fa802b0252038c0dc8025001205ac1cc8585069a0e8442288410f9222f40a08f731f1a3e3c7ca828b1f0900b601f83f3005a0ab401f8025001248f4031824b2c1a57f421a84a11e7e01548b7816b061202645f18af10b5609fc1354099801205ac13789cf15e244d45a582351f7901562dc8055024e076a016c03f00c60ab4012800902d602bc194802d23ea3cfc04f85b90186026434584810316023430c8b491f0d027e0b5803f00c60ab419480cf056d02360c58619071d00fe012800900b61c64012800926d242ac2c1808d1bba00fc36b94a90462383c04586a11bb100fe01f8025001242ac2c1816b0e323764349854f11a2022c3e3812d071e524408d408d804a0024855936908ca171c2c183a1108222f438c946501173ef415a8f4480ff002401f805b809e1864041403f86920d5403f802506c20ab474f83f3203e42ac00e81910116016c01294a90dfa3764237807f004a00fc00e81052562265a045c39f0e5d01fe012808d06c20ab40129647069201fc2b890d1030244940458fcf209249ec13796831001022e01282ad069201fc8c780fd0efa4e6406e836100fe0ab401f8181008200941a490d10ad6156c2b191710ae244949cc80092c8e062c30b826304961c641e484830116111424991fb0f2659d404c868b026e3efc7c38edb2082083c8224099813e40aa045c08b18921a9a045c8cd11a2219442183a1066a3e1a03fc025055a0d8401f8263011600241a69013123a10d406286850d12110c03f408b855a0d8401f964704c60094004848301160d34809891d086a0e8c062883b0aa61a14344878d00fe03bc22284970391022e1568361007e591c131802500120d34809891d086a042c06286850d1201fc2228493092e58340e48d7b2bf901fe7e282b1202d00fe01280090892463c1a4807f0906022c01f809901ce404c48e84350a660e8c062883b0aa61e3413280efabfa4e4c49040e7855a03f49cc877d04ca0376332800c813300fc012808d86920bf201fc3f3004a01fc0458349089200241b08719055a407c8558e0f1bb245c40468031013211d44d4803f26d210dc36b81b08133291415a81ea811b0d2474f918f055a026404680530c42199425484c7001902661a482ad224a0c6c185801d03362722046c2ad093d022e1a482ad011a007400682cf0cca0b840eb82a3011502360128349055a0b8417e407f80fe13ec046407f80fe0262061c8011719029e077868b013f3ef40fd927a811b01fc046809982aa138a046c07f004a0d241569369001a4d7c80f80491502449203fc0250efa1cc4383870513aa0d241b082ad003a15a480f82630b3101e614d88d6809f020c03f8b39011a34fc03c85c5009d01e603c8ce502ca020c0148d392892103c68a408d80fe24aa03cc07900ff02640b2809f00fe31640418ce5174a030cb6b80a680ff037418d80dd04de0594041809f19ca2954418881b00fe082c69f84b901ce32d4a469373048e042464782572636023468a410982ca020c3ba864501d24cac17983451995039e18380dd82ca020c04f8ce514aa20d43dd820b02d60cdc8b980a79a2a00a42078d38813f01fc256802921c234e204cc02901ce34e203fc07f0132020c18b872d02ca082c0418313062e0c146068d3f196a171486b409980fe05940418ce50eea053203fc16b066e01fc1898ce480ff01fc0b2806d147228d4041877514aa20c443a88d9013234fc04f80dd1a5605fc2468153014e2becb2186890806213206ec09f1a42026469f808300fe059452a882d1062236440d877501d20db4038816b066e082c0148d3901620c1c6998cb503420544a4689ab051a) (ReplayFast.packedGroup 6 0x1b049ac8e23067e05244a34029863a01c200bc01700430d7c0008c3c802f0194041801702da01fc05c803b00920d6401088490a7e22543dc888f10fa01c45f99297005200bc1d7803709ae00f45c58c770056335a01ec0eb23b22c8a01bc07f009200844249066805f012403f8021109205b400b802f211201c45f984d71646016403a8ef6805f2fcc03f803b00920d640b680b90042212429f888f10be441494b801700e200bc3d18cd7263631da017cbf300fe00ec024835902da02e401088490a7e223c42f910500524a5c43e8cd7171631dcaeb842509464c6a014c02900fd005e0b6807f017200ec02483590042212429f88950f72223c42f807117e6000401b8067141e282c5ca802f19fe33dc02f8b2b002e33ec4b383af0622441485a931b19d9005e44a87b9002e2314447887d034613c401e81c10df617dc2e185bd007e274201bc03700cb008466e403780922e2c0b6807f017200ec02483590042212429f88950f722244898888f10fa217c0388bf30002489caeb83cd084a00dc26880a3252e33648f78429188227ec63d806519ce01bc65e880508ba466a037c31100dd00de03f80b9007601241ac8021109214fc447887d244e0e340b680710d9e01cc0c58b2d13ea00dc4bf407380fe02e401d804906b20084424853f02da22543dc8bf300be2c8a037c297170901963ea879b1d0244141e780c10715017e03a817b053a0612024c03b0372008403f80b900e22fcc000816d010627ac4f780db187a00a46678cdd26521bdc4478895252e207c43e87b918ee005c00683fb0cc6041c024861100de019427a91d10286027492b83cd2802017c1438cbb10ba0bbc1998815026501be0b68083217a01d418e8b2280cb07740cf819d06b601cc3d5404982da01fc06d897e804301fc01d8bf3000200840b68075187a2c8c02482130172020c2a1929718ee2244898888f103e00a44f789eb00de01cc5c58065030e32ea032c5171476466c8a18b1d02421602017c0b900ce04546408fa3265100860108b8b007605b403f80b90426150c44a87b9022602f401781ab028600340ab92392ba621fc098402f80fe05b410980b90a8622543dc811701d231da010c16d009e00ec104807100fe02e42a188950f72045c074811317e60004032802f001a02e41048543111e207c0418c3d18ee170c2de866302ae01ec66c921b004232ec97486f903a101ee4f781b9068a32ec8079143010e2012032c07f0a2e01c405c803b0412150c44a87b9022e03a43cd800100f6335c28b82090a8622543dc811701d2077c0728113112621bc43a83db085e0ebc0418c3d19fa2d4439e86410922336c032808d00423362046c0830c2a27bc28b817b164613441a28425197611cc8a180878d2e446a032c0bd0732019203dc63d288e01ec331808680cb0094032407f8076337a01fc4270a0e46ec44a87b9002e2314447887d0ee645cc3ea811d2cbe01cc050803f034613cc0ce87aa80e3020c671803b19be00ec4cd8071055e289407f8543038e33f2038cce3007602141ac816d01fe006c5f9808319be01fc2568db92b5205748db8309194e200c63b800d004a02dc0838071216a54040f1407f839e020a01dc03b063a0074027808d19b2338c34d80ff01061d9c0b6803b17e6103c66b807f1be20ebc4618cd311b2336cad686b10db1023601d81a5010600745f9808d2ca2477c07f876302da013c5c58ce30a22337420780b119ae336c32183e71be21ac41e688bf24320f1c65d408d80761ffc00d80ff20dd00ee01d8bf302da022e03a8b22807702340458083003a00040b6804f13d6036c61e8767011e2e2c0d28e1d0a7603841a5840f00b200ec66d8eaf1976335c6ca86f90c8645cc8f282e90f660ec42c2861106ca1ad4063408f81060074027876702da036c4f5808d01160e2404785850c220264288851919ba33641cd840f016220ec66b8cdb0c8645cc8f283b10f661f9442f86b524060f1c1e692191975026604696510106023c04c8cd900b22c8c09e8ebe8133007402780830c22023404585850ece05b406d89eb07121e0436785350892134c8ef839b081e01647828d951076210466b887b0c8645cc8f284c30f7212141d893870769023e00e804f0ece05b406d82e9081e335a046c08317e6103c0b680db19c6291c66b408b8132023404583f308921b3c000811f09b1022e045808d0132023c1f2821d03ca1e0400e809f014e16a49cd80130d763b8427f8ee31d72118c78640a78116023404c809f07ca1e0437789470d7a26c41158cd8813f026404781e70f1e05242b74099811a3b6a047c08b103102361248bf3015a03fc00d90448117317400e8bf31dc600ec263808a807700740278cd90a1a146466e8b8b000230f4070803a8117135426980ff042901fe32191052256216a038c09117e501b65768bff08d6056a031c1ab254a079c94081bc80a31b441b2401f84220dfc41888d910ea1f3425c8153245e590c0bf848d15f6007c02880710b760ee43e090e880b71be4999405581d6190c3ba821106ce20d441688330f76218c4629173080a597c036859d0c2a184497685cb0de622a41b2878d0d6a0eea024c0e12ba500de3088615237622444679131111e21f442f8e7d1c721bdcaeb9227006e04ec05f916912361a24466884710ca1f943c591d5085a)))) (q (q (ReplayFast.packedGroup 6 0x24cb238028802b075c147801900160c4c13e8249004a00841ae82dd004e00542ca802b09c200f404980570b2600fc1f48049068a20e403c81b70cc20caa024c09b0a6a0064000802108c21fbc44480251fae0d140db84e700060d34b238deb04e6147201fc2c107f21d3430584f905a500f613e802500860b041fc83450e9a182c9ed832b0cc22d3a015c019001600840138015004a112493d84490002000c2e6802b208500ee821968f1e8d00d681d94331fed0056012827d04921394a3b800d089216541fd931b0cbe00a400681d7051e058c00a810103a6078a014c00100860b041a293db06e5009e00c800b03ae000401084610fde22243f38865062609f41248025277610240da82c106be120c24980f3015218241f1800d07f214d43a68b5309ce49ec8218f472d1e3e5a010c019019e0a0c005401984de00640b980908033009c12389a5031e09bc0108017000202b4035835d1e7e375c00c82a90dae313a013c26f004200040b489a50312063c00b806b06120c740148b71242e20c43fc881b004e033c048402782d209bc123911725ba318c2f48c3480430c544d2401fa1e21fbc3e387e7101e00e4a5e813f032e0cc494a85ef2445006613d8f6f00270de4a2181928017057c5768013002e006400f815b181a05d4106921510662314367840f1306261c0058bfe803f056c00f835d0051007e5b18013009e006400b8175003e51242078bfe803f05d457680170032302c8e38835003e185430889871306218c3dd85350eea0d9c334802104f2103c0a6854900da2ffc08680bf2555008641788cf105a0d9c37b80511221007e20780d88033004c6e5835d004a004c0ca800880270d8400e802506aa000400b801306be1de45398bd516e22f4c0d7817c80270d545768c0b002e00040ba8013098229ac1af817c8027000400e835f17a900460138c77002600445ee83191619004e0098019003a323a00cc03f0091004e01f816b006a322c106812300b2007c37b8013265e1444168883502324a441c685f11056160c00c803b00410066224803f007a1dd40008c2d137600641a28c7280771bdc01e8643080e014c637401f80b200f4091877506ce016c02a91c7106220b441988d9118a017c01d86b102fe007cb2183ef2cbd017e0008c2b06ba2dfa02dcc89024600f4997805900b620c446c882d0eea0d9c207803b0d6205fcb2183ef0fa6320a02dc03f1919016601e8123007e00446428013265e460441989bb137a2314207800b1921004e0098b7a80ab00fc0008c2d06ba2e02029c011060e2f72024c16b006a322a01dc0b1190d00d601d8034807f004418d8bdc80170154005403b8076009c1af8048807700ec1af803e807753641af803a806b013c091801117ba0c4c0088bdd063200d201fc001185900d629a8053127e03c4256803f18fe01a401a821300c6327428486f708b20d746164053807e31fc5358068807f009c01f804906ba00d201fc03f006a53641ae803a80930004612403f80220c645ee403d802203345ee403b80022be201acb7b004e5a2463b402780220c4c5ee401184de009c1a88010804f0004613401182462f740138075161a0c7400b801119162f740418c8d0b8a512401040278022322c00e8c8f002e08440098b7b265e20d43dd91730043103c641401380020d7461340118106005c000801102465a240138c268023005c0088c8516f60d841c088350246323c44b85132375004600b844902460044535802116f5004600b8123123e14d4006802514d64b642858c8f191214b41ed8c8d24fa56aa005c64310b5001e0128007000a004400e8001046200d400580cf000a31643908a0d15fd00460038001004a00d41f283f30022006c029829304de169c49781cc80230fcc0128007000208c401a831b029202540028011001648f410381ca80230f94206800c800f001c01e8035027216442dc808300221ba41af831d0636035c04b8149012a005c1a2835d01aa094400982db007652b40f4840f05be189c4038c828077013c0418cb30c4e247c0d38c8a80271ba409c8231002606cc72540138b2242fc0098149006a04e440c840f03ca079c0f483e504ce0b7c0c684fe804f0d7c02740118106001c01e85b90636052400b8011238e20cc462802702b651245ff847715162f72013c231027200d4afc4011800e08c409c8035063657e418e8aec800f0fcc0f0828704623a9400d830706be033c1ae8345004a09bc01e8035027216e4027803b000e033c0128591016a0d5c1498035217e281c00889a10c42508a003c009089246cc136802717c2001c1ba8a0c807b0c5c189801a806b009401a83f3068a008c183835f0626033c1ae86ed05820a1c25685b90077013c01e803b029e2c647838b22807b020c6718ba300b6332201dc04f007a32ec5c58ca7252a31d401d403d9aee0714651882c80771acc06589ed13561d940334037800200be8868721216500ae390801d009d00a6042802c80430084000835d02d10086010800106ba052a010c085002e008401484ad0a6a00ac40880bd00b200041ae8ea52bb61362015c01725b214d4031836103d900a629a808500020d744d64021810a14d4000835d1b01005e0148021002e570403f4021805200ac0b6802100762fcc02c808b199e3b8a015c029002e12b4038803b0882) (ReplayFast.packedGroup 5 0x6a2006c00d0017000400580051799002e002800b06a2005c1ae80010006285c009882d103e003c1f9849d0fde1f1c42181a904ee004400ac0151bae3cfca0f89d7055254348154015800a008a007c0090002000c1608287001e005479f941f13ae0aa464d902b003e3d1a00ac0050016000450b80031d4a09143f78843035209dc011801180023932007c00b001b002401382770029002e002800b001e00440708351068a0c2418e858d0002000c020800d048100460078005001600041ae8351068a0c2418e80f50b1a00363f78843000a005c002800b02d605d40008003288606a4418882d10360032007c3f3000e0014005800305820a1c1af835d06a20d141848ea505aa005c007829900220064010822104320e9c30f8c008043001485a81a6803300140058003174e1d24936814280230014005831d061212b4008801702ea097c53587df16d627c4999401189aa26ca007c28700224f6c00082410fde1ebc3f38847000a05d4322800b02d6000c9958013105a44dc16582c9256e00840768077003100363d38367000a302c176943f009601341089371077a2f7c0cb8b5e800b0764001826f000a010493087ef10865054137800d000b00141f9800f004f000c0e58ee8801f0fcc0074005804a0012007c025000a003c00ac0070061003e1f2800f1f1e161c000826f006608f43f38847101e08b47a790732066390482b868b297a04b41c6890d12060bfc0508505014a2c1405d863f021e06ec0958028801f0f9413780150002003c82e80f91ea90056000826f004e03e400a40298e060492013c0031d4a3e5478d93f91e2d008607480ed0191006675991d51d55003600090491f0e003c82140038032003418c8001179a00840068319031200640428001004a0b54001823f0fce211c013804507ca0fcc1e18201124a00540408110804f0c640c78f3f09023002006c01900160004010802504920c4c00682d5047e1f9c01483e507e6009a014c001000603dc000801d005e3162006c00d0032002c000802500420f941f982d5047e1f9c013c27d004a006400183c3007200541c685f101f202847fe8f8f2066095483940159f12415c03e905c801b00640008025001a0fa4001834d006e011a006c0190042002c13e800d002a0b0c01282c1068a034200ac00108c21f9c3f98db70069003600a80190042002c0068481081e14d4147800108c21fbc444827d004a4eec02e94c10126158c2b283452dc650ec0308f3f088a49ec273803b1f0d003600581d7000209f4124800d2636009c014804307d202243ab845e80530fec000802507c60f7479f8372804f00341fd802500ba)) (q (ReplayFast.packedGroup 2 0x407b801d00063162005c35f009e00940048003800646ca003c0031f9500167618003804a00242c3800100060014003849d0fde1f1c4218015035100160058001000644441f980050012003400380230002000c79f941f13ae40ac7a38c9b1cc1003600080031d4a002400581ad0fde210c006801104ee) (q (ReplayFast.packedGroup 1 0x4002801a8003000c0008007001a001600180010492001418e800880070c64001400b801600b2006c00b01f50026005820680070c6c00580250012) (ReplayFast.packedGroup 0 0x418a800106260c5c00540018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33663 : (runProg 6 (evenMask 217) (s33663,get4 s33663 0) p33663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h88 h90 h92 h94 h100 h102 h104 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33663 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R (R Z7318 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z758,Z4538,Z758,Z758⟩,⟨(R Z1999 u40 40),(R (R Z5270 u36 36) u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2733 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3739,(R (R Z7765 u110 110) u122 122),(R Z167 u36 36)⟩,⟨Z1006,Z4726,Z1006,Z1006⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z5463,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R u104 Z2902 104),(R Z6600 u122 122),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3911,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1377 92),Z4945,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2344 u110 110),Z5747,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3139 63),Z6871,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z591 u28 28),Z4210,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5100,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2545 49),Z5968,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3296 127),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R (R (R Z7410 u24 24) u88 88) u122 122),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),(R (R Z4570 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2076 104),Z5309,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2777 u38 38),Z6288,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R Z7844 u110 110),(R u1 Z201 1)⟩,⟨Z1065,Z4780,Z1065,Z1065⟩,⟨Z2231,Z5506,Z2231,Z2231⟩,⟨(R Z2987 u26 26),Z6703,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4012 u36 36) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u92 Z1438 92),Z5001,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2374 u38 38),(R (R Z5773 u36 36) u100 100),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3194,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4290,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1736 u36 36),(R (R Z5154 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2608 49),Z6040,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3351,(R Z7158 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R (R Z7526 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z887,Z4628,Z887,Z887⟩,⟨Z2131,Z5367,Z2131,Z2131⟩,⟨(R u63 Z2811 63),(R (R (R Z6385 u24 24) u88 88) u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3827,Z258,Z258⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4865 u36 36) u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2261,Z5660,Z2261,Z2261⟩,⟨(R u127 Z3050 127),(R (R Z6747 u74 74) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z481,Z4090,Z481,Z481⟩,⟨(R u94 Z1529 94),Z5039,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2478 u40 40),Z5818,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3245 63),Z6943,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z686,Z4426,Z686,Z686⟩,⟨Z1809,Z5190,Z1809,Z1809⟩,⟨Z2658,Z6096,Z2658,Z2658⟩,⟨Z3413,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u65 Z127 65)⟩,⟨Z960,Z4678,Z960,Z960⟩,⟨Z2148,Z5402,Z2148,Z2148⟩,⟨(R u127 Z2850 127),(R Z6438 u89 89),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3866,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1181,Z4918,Z1181,Z1181⟩,⟨(R Z2292 u100 100),(R (R Z5714 u36 36) u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3105,(R (R Z6801 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4152 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5062,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2529 113),Z5856,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R Z7026 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4498,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1906 102),(R (R Z5237 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2695,(R Z6163 u74 74),Z2695,Z2695⟩,⟨Z3464,(R Z7284 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R Z7392 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4546,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2009 104),(R (R Z5274 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2744 113),(R (R Z6232 u82 82) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z178,Z3747,(R Z7787 u110 110),Z178⟩,⟨Z1025,(R (R Z4741 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2209,(R (R Z5468 u36 36) u100 100),Z2209,Z2209⟩,⟨(R u49 Z2920 49),(R Z6659 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z3951,Z349,Z349⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4951,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2351,(R (R Z5761 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R Z6878 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4216 u36 36) u100 100),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3316,(R (R (R Z7087 u24 24) u74 74) u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z7486,(R u65 Z32 65)⟩,⟨Z810,(R (R Z4577 u36 36) u100 100),Z810,Z810⟩,⟨Z2090,Z5320,Z2090,Z2090⟩,⟨(R u102 Z2787 102),Z6320,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R Z7849 u110 110),(R u1 Z213 1)⟩,⟨Z1074,(R (R Z4789 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2240,Z5605,Z2240,Z2240⟩,⟨(R Z2991 u26 26),(R (R Z6717 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z406,Z4026,Z406,Z406⟩,⟨Z1464,Z5010,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5777 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3202 u30 30),(R Z6914 u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),Z4302,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1757 102),Z5173,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2623 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3373,(R (R (R Z7169 u74 74) u110 110) u122 122),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3644,(R (R (R Z7530 u24 24) u88 88) u122 122),(R (R Z87 u74 74) u82 82)⟩,⟨Z922,Z4640,Z922,Z922⟩,⟨Z2136,Z5372,Z2136,Z2136⟩,⟨(R u63 Z2821 63),(R (R Z6390 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3831,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1151 u24 24),Z4885,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2271,(R (R Z5670 u36 36) u100 100),Z2271,Z2271⟩,⟨(R u127 Z3062 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4100,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5046,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2503 u110 110),Z5827,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3250 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4444,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1815 u100 100),Z5196,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2670 u36 36),(R (R (R Z6114 u24 24) u74 74) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3420,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3703,(R (R Z7558 u24 24) u88 88),Z139⟩,⟨Z966,Z4688,Z966,Z966⟩,⟨Z2152,Z5413,Z2152,Z2152⟩,⟨Z2860,Z6539,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1256 u26 26),Z4925,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2300,Z5728,Z2300,Z2300⟩,⟨(R u92 Z3115 92),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z562,Z4168,Z562,Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5068,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z5864,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R Z7030 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4510,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5248 u36 36) u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2699 u100 100),(R Z6176 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3489,(R (R Z7288 u82 82) u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R (R Z7401 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R (R Z4558 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5292,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2755,Z6256,Z2755,Z2755⟩⟩,⟨⟨Z188,Z3759,Z7809,Z188⟩,⟨Z1038,Z4751,Z1038,Z1038⟩,⟨Z2214,Z5486,Z2214,Z2214⟩,⟨(R u113 Z2955 113),(R Z6672 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3976,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u92 Z1430 92),Z4960,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2358,(R (R Z5765 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R (R Z6884 u74 74) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z613 u74 74),Z4250,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5144,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z5992,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R (R (R Z7496 u24 24) u88 88) u89 89),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4582 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2110,(R (R Z5342 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2794,(R (R Z6362 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1083,(R (R Z4849 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2245,(R (R Z5614 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u63 Z3024 63),Z6728,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4046,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1471 u30 30),(R (R Z5016 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5781 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3224 u110 110) u122 122),(R (R Z6918 u24 24) u88 88),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4330 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1782,Z5177,Z1782,Z1782⟩,⟨(R u113 Z2634 113),(R Z6052 u89 89),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,(R Z7183 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R (R Z7537 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z934,Z4654,Z934,Z934⟩,⟨Z2140,(R (R Z5377 u36 36) u100 100),Z2140,Z2140⟩,⟨Z2829,(R (R Z6396 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨Z276,Z3848,Z276,Z276⟩,⟨Z1167,Z4900,Z1167,Z1167⟩,⟨Z2278,Z5704,Z2278,Z2278⟩,⟨Z3073,(R (R Z6765 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),Z4116,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5051,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2514 49),Z5844,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4466,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1892 u38 38),Z5201,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2678,(R Z6132 u74 74),Z2678,Z2678⟩,⟨Z3445,(R (R (R Z7223 u82 82) u89 89) u110 110),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z152,Z3716,(R (R (R Z7562 u24 24) u88 88) u110 110),Z152⟩,⟨Z973,Z4696,Z973,Z973⟩,⟨Z2156,Z5436,Z2156,Z2156⟩,⟨(R (R Z2883 u24 24) u40 40),Z6563,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3881,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1355,Z4931,Z1355,Z1355⟩,⟨Z2317,Z5734,Z2317,Z2317⟩,⟨Z3124,(R Z6844 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z574,Z4176,Z574,Z574⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5078 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),Z5870,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7036 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4516 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5256,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2706 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R (R Z7292 u82 82) u122 122),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R (R Z7406 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z4563 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2066 104),Z5299,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2768,Z6276,Z2768,Z2768⟩⟩,⟨⟨(R Z192 u100 100),Z3763,Z7834,(R Z192 u100 100)⟩,⟨Z1052,Z4765,Z1052,Z1052⟩,⟨Z2223,Z5495,Z2223,Z2223⟩,⟨Z2976,(R Z6688 u122 122),Z2976,Z2976⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3998,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z4981 u36 36) u100 100),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2367,(R (R Z5769 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3177,(R Z6895 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4274 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1712,(R (R Z5150 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z6023,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R Z7131 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),(R u1 Z41 1)⟩,⟨Z876,(R (R Z4587 u36 36) u100 100),Z876,Z876⟩,⟨Z2116,Z5359,Z2116,Z2116⟩,⟨(R u102 Z2799 102),(R (R Z6368 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1110 94),(R (R Z4861 u36 36) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2252,Z5650,Z2252,Z2252⟩,⟨(R u63 Z3036 63),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4074,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u94 Z1483 94),(R (R Z5020 u36 36) u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2467,(R (R Z5785 u36 36) u100 100),Z2467,Z2467⟩,⟨(R u63 Z3238 63),(R Z6931 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,Z4360,Z671,Z671⟩,⟨(R Z1788 u36 36),Z5186,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z6080,Z2647,Z2647⟩,⟨Z3395,(R Z7192 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R (R Z7543 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z941,Z4668,Z941,Z941⟩,⟨Z2144,(R (R Z5381 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u127 Z2841 127),(R Z6412 u89 89),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨(R Z1176 u88 88),Z4910,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2287,(R (R Z5710 u36 36) u100 100),Z2287,Z2287⟩,⟨Z3092,(R (R (R Z6793 u24 24) u88 88) u89 89),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z543 79),Z4138,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1541 94),Z5055,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2525 113),Z5848,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),Z7011,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4484,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1897,Z5206,Z1897,Z1897⟩,⟨Z2686,(R Z6148 u74 74),Z2686,Z2686⟩,⟨Z3456,(R (R Z7256 u82 82) u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3726,(R (R (R Z7566 u24 24) u88 88) u122 122),(R Z163 u36 36)⟩,⟨(R (R Z992 u24 24) u28 28),Z4714,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R (R Z2184 u74 74) u110 110),Z5457,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u104 Z2888 104),Z6584,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1364 u28 28),Z4937,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,Z5740,Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R Z6859 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z586 u28 28),Z4189,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5087,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2541,(R (R Z5899 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R (R Z7048 u74 74) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4527,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5264,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u49 Z2718 49),(R Z6203 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3510,(R (R Z7311 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R (R (R Z7319 u24 24) u88 88) u122 122),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z4541,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2001 u40 40),(R (R Z5271 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2738 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z172,Z3742,Z7766,Z172⟩,⟨(R u92 Z1016 92),Z4733,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2189,(R (R Z5465 u36 36) u100 100),Z2189,Z2189⟩,⟨(R Z2907 u88 88),Z6611,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3927,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1393 u89 89),Z4948,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2345 u110 110),Z5748,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3140 63),(R Z6873 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4213 u36 36) u100 100),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u94 (R u92 Z1644 92) 94),(R (R Z5117 u36 36) u100 100),(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u49 Z2546 49),Z5970,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),(R Z7080 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7451,(R u65 Z29 65)⟩,⟨(R u79 Z792 79),(R (R Z4572 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5310,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2778 u38 38),(R Z6292 u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3771,(R (R Z7845 u110 110) u122 122),(R u1 Z206 1)⟩,⟨Z1070,Z4783,Z1070,Z1070⟩,⟨Z2236,(R (R Z5588 u36 36) u100 100),Z2236,Z2236⟩,⟨(R Z2988 u26 26),(R Z6712 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u104 Z394 104),Z4018,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u92 Z1439 92),(R (R Z5002 u36 36) u100 100),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2401,(R (R Z5774 u36 36) u100 100),Z2401,Z2401⟩,⟨(R Z3199 u30 30),(R Z6907 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z643,Z4294,Z643,Z643⟩,⟨(R Z1737 u38 38),(R (R Z5155 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2610 49),Z6042,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R (R Z7159 u74 74) u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u65 Z62 65)⟩,⟨(R Z888 u26 26),Z4630,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2133,Z5369,Z2133,Z2133⟩,⟨(R u63 Z2814 63),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,Z3828,Z261,Z261⟩,⟨Z1129,(R (R Z4866 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2263 u36 36),(R (R Z5667 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3056 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4092,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 Z1530 94),Z5043,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2479 u40 40),Z5819,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3247 63),(R Z6945 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,(R (R Z4430 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1812 u100 100),Z5192,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2660,(R (R Z6103 u74 74) u82 82),Z2660,Z2660⟩,⟨Z3415,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R (R Z7555 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z961,Z4680,Z961,Z961⟩,⟨Z2149,Z5406,Z2149,Z2149⟩,⟨(R u127 Z2852 127),(R Z6444 u89 89),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z294,Z3868,Z294,Z294⟩,⟨Z1247,Z4919,Z1247,Z1247⟩,⟨(R Z2293 u100 100),(R (R Z5715 u36 36) u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u92 Z3106 92),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z555 79),Z4158,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1546 94),(R (R Z5063 u36 36) u100 100),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2530 113),Z5858,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z7027 u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),Z4500,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z5241,Z1923,Z1923⟩,⟨(R Z2696 u100 100),(R Z6164 u74 74),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3465,(R Z7285 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3542,(R Z7393 u110 110),(R u1 Z15 1)⟩,⟨(R u15 Z763 15),Z4549,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2010 104),(R (R Z5275 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2745 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z179,Z3749,Z7789,Z179⟩,⟨Z1027,Z4747,Z1027,Z1027⟩,⟨Z2210,(R (R Z5469 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u49 Z2921 49),(R Z6660 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z3955,Z353,Z353⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4955,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2352,(R (R Z5762 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R (R Z6880 u110 110) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z609,Z4226,Z609,Z609⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5138 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R (R (R Z7089 u24 24) u74 74) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R (R Z7491 u24 24) u88 88) u89 89),(R u65 Z34 65)⟩,⟨Z811,(R (R Z4578 u36 36) u100 100),Z811,Z811⟩,⟨Z2104,Z5322,Z2104,Z2104⟩,⟨(R u102 Z2789 102),Z6344,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,Z4797,Z1075,Z1075⟩,⟨Z2241,(R (R Z5610 u36 36) u100 100),Z2241,Z2241⟩,⟨Z3018,Z6723,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),Z4030,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1465,Z5011,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5778 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3203 u30 30),(R Z6915 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),Z4306,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1758,Z5174,Z1758,Z1758⟩,⟨(R u113 Z2624 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R (R Z7533 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z924,Z4646,Z924,Z924⟩,⟨Z2137,(R (R Z5374 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u63 Z2823 63),(R (R Z6392 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3832,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1153 u24 24),Z4888,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2272,(R (R Z5671 u36 36) u100 100),Z2272,Z2272⟩,⟨(R u127 Z3063 127),(R Z6761 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,⟨(R u94 Z1534 94),Z5047,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2509 49),Z5833,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4450,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1817,Z5197,Z1817,Z1817⟩,⟨(R Z2671 u36 36),(R (R (R Z6116 u24 24) u74 74) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3432,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3704,(R (R Z7559 u24 24) u88 88),Z141⟩,⟨Z967,Z4690,Z967,Z967⟩,⟨Z2153,Z5414,Z2153,Z2153⟩,⟨Z2870,Z6547,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),Z4926,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2303,Z5729,Z2303,Z2303⟩,⟨(R u92 Z3116 92),(R Z6815 u89 89),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z565,Z4170,Z565,Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5069,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z5865,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z7031 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4513 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1956 102),Z5251,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2700,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2700,Z2700⟩,⟨Z3491,(R (R (R Z7289 u82 82) u110 110) u122 122),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R (R Z7402 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R (R Z4560 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5294,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2762,Z6260,Z2762,Z2762⟩⟩,⟨⟨(R Z189 u100 100),Z3760,(R Z7811 u122 122),(R Z189 u100 100)⟩,⟨Z1046,Z4757,Z1046,Z1046⟩,⟨Z2217,Z5487,Z2217,Z2217⟩,⟨(R (R Z2961 u89 89) u122 122),(R Z6675 u110 110),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3978,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4962,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2360,(R (R Z5766 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u127 Z3165 127),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,Z4262,Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5145,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),Z5996,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R (R (R (R Z7497 u24 24) u88 88) u89 89) u110 110),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4584 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2112,Z5345,Z2112,Z2112⟩,⟨(R u102 Z2795 102),(R (R Z6363 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1086,Z4852,Z1086,Z1086⟩,⟨Z2246,(R (R Z5615 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u63 Z3025 63),Z6729,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4050,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1473,(R (R Z5017 u36 36) u100 100),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z6927,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4332 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,Z5182,Z1785,Z1785⟩,⟨(R u113 Z2635 113),Z6063,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,(R (R Z7184 u82 82) u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R (R (R Z7538 u24 24) u88 88) u122 122),(R u1 Z101 1)⟩,⟨Z935,Z4660,Z935,Z935⟩,⟨Z2141,(R (R Z5378 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u127 Z2834 127),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3849,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1168,Z4904,Z1168,Z1168⟩,⟨Z2280,Z5705,Z2280,Z2280⟩,⟨Z3079,(R Z6775 u110 110),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z519 15),Z4118,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5052,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2515 49),Z5845,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4470,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R Z1893 u38 38),Z5203,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2680,(R Z6136 u74 74),Z2680,Z2680⟩,⟨Z3451,(R Z7252 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z153,Z3718,(R (R (R (R Z7563 u24 24) u88 88) u110 110) u122 122),Z153⟩,⟨Z974,Z4698,Z974,Z974⟩,⟨Z2157,(R (R Z5444 u36 36) u100 100),Z2157,Z2157⟩,⟨(R (R Z2884 u24 24) u40 40),Z6564,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1356,Z4933,Z1356,Z1356⟩,⟨Z2318,Z5735,Z2318,Z2318⟩,⟨(R u63 Z3125 63),Z6845,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z578,Z4178,Z578,Z578⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5081,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z5871,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4522,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5258 u36 36) u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2707 49),(R (R Z6184 u82 82) u89 89),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R (R Z7293 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z787 79),(R (R Z4564 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5302,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2771,(R Z6280 u110 110),Z2771,Z2771⟩⟩,⟨⟨(R Z193 u100 100),Z3764,(R Z7836 u122 122),(R Z193 u100 100)⟩,⟨Z1053,Z4768,Z1053,Z1053⟩,⟨Z2224,Z5497,Z2224,Z2224⟩,⟨Z2977,(R Z6690 u110 110),Z2977,Z2977⟩⟩,⟨⟨(R u104 Z383 104),Z4002,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z4992 u36 36) u100 100),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R Z2369 u38 38),(R (R Z5770 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3182,(R (R Z6897 u74 74) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4276 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5151 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),(R Z6031 u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R Z7132 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R (R Z7522 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z877,(R (R Z4588 u36 36) u100 100),Z877,Z877⟩,⟨Z2121,Z5361,Z2121,Z2121⟩,⟨Z2801,(R (R Z6370 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z244,Z3820,Z244,Z244⟩,⟨(R u94 Z1111 94),(R (R Z4862 u36 36) u100 100),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2254,(R (R Z5653 u36 36) u100 100),Z2254,Z2254⟩,⟨(R u63 Z3037 63),(R Z6738 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z460,Z4078,Z460,Z460⟩,⟨(R Z1499 u89 89),Z5035,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2475 u40 40),(R (R Z5786 u36 36) u100 100),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3239 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z676,Z4361,Z676,Z676⟩,⟨(R Z1789 u36 36),Z5187,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,(R Z6087 u110 110),Z2652,Z2652⟩,⟨Z3397,(R Z7199 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R (R Z7544 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z948,Z4670,Z948,Z948⟩,⟨Z2145,Z5390,Z2145,Z2145⟩,⟨(R u127 Z2846 127),(R Z6416 u89 89),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3861,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1177 u88 88),(R (R Z4911 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2289 u100 100),(R (R Z5711 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3093 u28 28),(R (R Z6796 u24 24) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z544 79),Z4142,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1542 94),Z5056,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2526 113),Z5849,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z7015 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4486,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1899 102),Z5207,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2688,(R Z6151 u74 74),Z2688,Z2688⟩,⟨Z3458,(R (R Z7279 u82 82) u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3729,(R (R Z7623 u89 89) u110 110),(R Z164 u36 36)⟩,⟨(R (R Z995 u24 24) u28 28),Z4716,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z5458,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u104 Z2891 104),(R Z6587 u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1366 u28 28),Z4940,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2340,Z5742,Z2340,Z2340⟩,⟨(R u63 Z3136 63),Z6860,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z587,Z4190,Z587,Z587⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R Z5092 u36 36) u100 100),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2542 49),Z5918,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7049 u74 74) u82 82) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4529,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,Z5265,Z1977,Z1977⟩,⟨(R u49 Z2719 49),(R Z6204 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R (R Z7315 u24 24) u88 88),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,Z7357,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4542,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2002 u40 40),(R (R Z5272 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2739 113),(R Z6227 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z173,Z3745,(R Z7767 u122 122),Z173⟩,⟨(R (R Z1019 u82 82) u88 88),Z4735,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2197,(R (R Z5466 u36 36) u100 100),Z2197,Z2197⟩,⟨Z2912,(R Z6615 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3931,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4949,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2347,Z5749,Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R Z6874 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z600,(R (R Z4214 u36 36) u100 100),Z600,Z600⟩,⟨(R u94 (R u92 Z1645 92) 94),Z5120,(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u49 Z2547 49),(R (R Z5973 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z7477,(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R (R Z4574 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2083,Z5316,Z2083,Z2083⟩,⟨(R Z2779 u38 38),(R (R Z6294 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3773,Z7846,(R u1 Z207 1)⟩,⟨Z1071,Z4786,Z1071,Z1071⟩,⟨Z2237,Z5591,Z2237,Z2237⟩,⟨(R Z2989 u26 26),(R Z6713 u74 74),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u104 Z397 104),Z4022,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u92 Z1445 92),Z5008,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5775 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3200 u30 30),(R Z6912 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),Z4298,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1755 102),(R (R Z5156 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2621 113),Z6043,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R (R Z7163 u74 74) u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R (R Z7528 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z889 u26 26),Z4634,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2134,Z5370,Z2134,Z2134⟩,⟨(R u63 Z2815 63),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z264,Z3829,Z264,Z264⟩,⟨Z1148,(R (R Z4867 u36 36) u100 100),Z1148,Z1148⟩,⟨(R Z2264 u36 36),(R (R Z5668 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3057 127),(R Z6754 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4096,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5044,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u104 Z2497 104),Z5822,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3248 127),(R (R (R Z6946 u24 24) u88 88) u89 89),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4432 u36 36) u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1813 u100 100),Z5193,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,(R Z6108 u74 74),Z2665,Z2665⟩,⟨Z3417,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,(R (R (R Z7556 u24 24) u88 88) u122 122),(R u65 Z129 65)⟩,⟨Z964,Z4682,Z964,Z964⟩,⟨Z2150,Z5408,Z2150,Z2150⟩,⟨Z2855,(R (R Z6448 u89 89) u122 122),Z2855,Z2855⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1248,Z4920,Z1248,Z1248⟩,⟨(R Z2294 u100 100),(R (R Z5716 u36 36) u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u92 Z3107 92),(R (R Z6803 u24 24) u88 88),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u79 Z556 79),Z4162,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1550 94),Z5066,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2531 113),Z5859,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z7028,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4502,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5243,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2697 u100 100),(R (R Z6168 u74 74) u122 122),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3467,(R (R Z7286 u82 82) u122 122),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R (R Z7394 u110 110) u122 122),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4550,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2029,(R (R Z5276 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2750,(R (R Z6240 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z181,Z3756,(R (R Z7793 u110 110) u122 122),Z181⟩,⟨Z1031,Z4749,Z1031,Z1031⟩,⟨Z2211,(R (R Z5471 u36 36) u100 100),Z2211,Z2211⟩,⟨(R u49 Z2932 49),Z6667,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z354,Z3971,Z354,Z354⟩,⟨(R u92 Z1425 92),(R (R Z4956 u36 36) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2354,(R (R Z5763 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R Z6882 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u92 Z610 92),Z4234,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5141,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R Z5978 u89 89),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R (R (R Z7090 u24 24) u74 74) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R (R Z7492 u24 24) u88 88) u89 89),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4579 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2107,Z5325,Z2107,Z2107⟩,⟨(R u102 Z2791 102),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,(R (R Z4803 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2242,(R (R Z5612 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u63 Z3019 63),Z6726,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4034,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1467,(R (R Z5014 u36 36) u100 100),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5779 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3212 94),(R (R Z6916 u82 82) u122 122),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4308,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u100 100),Z5175,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2632 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3376,(R Z7178 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R (R Z7534 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z925,Z4650,Z925,Z925⟩,⟨Z2138,(R (R Z5375 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u63 Z2824 63),(R (R Z6394 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3842,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1154 u24 24),Z4894,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2274,Z5698,Z2274,Z2274⟩,⟨Z3068,(R Z6762 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z513 15),Z4108,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1535 94),Z5049,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2510 49),Z5838,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R (R Z6954 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4452,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1871,(R (R Z5198 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2672 u36 36),(R (R Z6120 u74 74) u89 89),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3434,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3706,(R (R (R Z7560 u24 24) u88 88) u122 122),Z146⟩,⟨Z969,Z4691,Z969,Z969⟩,⟨Z2154,Z5415,Z2154,Z2154⟩,⟨(R Z2881 u24 24),Z6552,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),Z3879,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1260 u26 26),(R (R Z4927 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2304,Z5731,Z2304,Z2304⟩,⟨(R u92 Z3117 92),Z6842,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z567,Z4172,Z567,Z567⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5071,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z5868,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R (R Z7033 u110 110) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4514 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1957 102),Z5253,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2701 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3493,(R Z7290 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R (R Z7403 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R (R Z4561 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2064 104),Z5295,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2764,Z6264,Z2764,Z2764⟩⟩,⟨⟨(R Z190 u100 100),Z3761,(R Z7812 u110 110),(R Z190 u100 100)⟩,⟨Z1048,(R (R Z4758 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2218,Z5492,Z2218,Z2218⟩,⟨Z2966,Z6683,Z2966,Z2966⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3982,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4964,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2361,(R (R Z5767 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u127 Z3166 127),(R Z6891 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4266,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5147,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6013 u110 110),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3323,(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R (R (R Z7498 u24 24) u88 88) u89 89),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4585 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2113,Z5350,Z2113,Z2113⟩,⟨(R u102 Z2796 102),(R (R Z6364 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3814,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z4855,Z1095,Z1095⟩,⟨Z2248,(R (R Z5616 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u63 Z3030 63),(R Z6730 u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1481 94),(R (R Z5018 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2454,(R (R Z5783 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u63 Z3234 63),(R Z6928 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4340,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1786 u36 36),Z5183,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),Z6071,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,(R (R Z7187 u82 82) u122 122),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R (R Z7541 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z937,Z4662,Z937,Z937⟩,⟨Z2142,(R (R Z5379 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u127 Z2837 127),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3854,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1171,Z4905,Z1171,Z1171⟩,⟨Z2281,Z5707,Z2281,Z2281⟩,⟨Z3082,(R (R Z6779 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),Z4122,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5053,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2518 49),Z5846,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4474 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1894 u38 38),Z5204,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2682,(R Z6139 u74 74),Z2682,Z2682⟩,⟨Z3452,(R Z7254 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3719,(R (R Z7564 u24 24) u88 88),Z158⟩,⟨Z980,Z4706,Z980,Z980⟩,⟨Z2164,Z5447,Z2164,Z2164⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6568 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1357,Z4934,Z1357,Z1357⟩,⟨Z2319,Z5736,Z2319,Z2319⟩,⟨(R u63 Z3126 63),(R Z6847 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z580,Z4182,Z580,Z580⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5084,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),Z5872,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3273 63),(R (R Z7043 u74 74) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4525,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5260,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2712 49),(R Z6196 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3505,(R (R (R Z7307 u24 24) u88 88) u89 89),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R (R Z7408 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z788 79),(R (R Z4566 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5303,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2774 u38 38),Z6284,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z194,Z3765,(R (R Z7839 u110 110) u122 122),Z194⟩,⟨Z1063,Z4773,Z1063,Z1063⟩,⟨Z2225,Z5501,Z2225,Z2225⟩,⟨Z2979,(R Z6695 u110 110),Z2979,Z2979⟩⟩,⟨⟨(R u104 Z386 104),Z4006,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4999,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R Z2370 u38 38),(R (R Z5771 u36 36) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3185,(R Z6899 u74 74),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z631 15),Z4282,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5152 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R Z6035 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R (R Z7133 u74 74) u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R (R Z7523 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z885 u26 26),Z4624,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2122,(R (R Z5363 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2806,(R (R Z6378 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1112,(R (R Z4863 u36 36) u100 100),Z1112,Z1112⟩,⟨Z2255,Z5657,Z2255,Z2255⟩,⟨(R u127 Z3045 127),(R Z6742 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R (R Z4082 u36 36) u100 100),Z472,Z472⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5037,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R Z2476 u40 40),(R (R Z5787 u36 36) u100 100),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3241 63),(R Z6933 u89 89),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z680,Z4363,Z680,Z680⟩,⟨Z1791,Z5188,Z1791,Z1791⟩,⟨Z2654,Z6091,Z2654,Z2654⟩,⟨Z3399,(R (R (R (R Z7202 u24 24) u82 82) u88 88) u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R (R (R Z7545 u24 24) u88 88) u122 122),(R u65 Z118 65)⟩,⟨Z949,Z4674,Z949,Z949⟩,⟨Z2146,Z5399,Z2146,Z2146⟩,⟨(R u127 Z2847 127),(R Z6428 u89 89),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3863,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1179 u88 88),Z4916,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2290 u100 100),(R (R Z5712 u36 36) u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R Z3094 u28 28),(R (R Z6798 u24 24) u88 88),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z545 79),Z4146,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5057,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2527 113),Z5850,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R Z7023 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4490,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1900 102),(R (R Z5212 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2691,(R Z6152 u74 74),Z2691,Z2691⟩,⟨Z3460,(R (R Z7282 u82 82) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3733,Z7754,(R Z165 u36 36)⟩,⟨(R u92 Z1004 92),Z4718,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5461,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u104 Z2897 104),(R Z6588 u110 110),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3895,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 Z1375 92),Z4941,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2342 u110 110),Z5744,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3137 63),Z6861,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z588 u28 28),Z4191,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5095,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2543 49),Z5954,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R (R (R Z7052 u74 74) u82 82) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4530,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1989,Z5267,Z1989,Z1989⟩,⟨(R u113 Z2727 113),(R Z6212 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R Z7388 u110 110),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4543,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2004 104),(R (R Z5273 u36 36) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2743 113),(R Z6228 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z175,Z3746,(R Z7768 u122 122),Z175⟩,⟨Z1023,Z4740,Z1023,Z1023⟩,⟨Z2198,(R (R Z5467 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u49 Z2917 49),Z6624,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3946,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4950,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2349,Z5751,Z2349,Z2349⟩,⟨(R u127 Z3152 127),Z6876,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u92 Z601 92),(R (R Z4215 u36 36) u100 100),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨Z1659,Z5124,Z1659,Z1659⟩,⟨(R u49 Z2548 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7484 u110 110),(R u65 Z31 65)⟩,⟨(R u79 Z794 79),(R (R Z4576 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2084,(R (R Z5317 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u102 Z2782 102),Z6311,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3774,(R Z7847 u122 122),(R u1 Z211 1)⟩,⟨Z1072,Z4788,Z1072,Z1072⟩,⟨Z2238,(R (R Z5598 u36 36) u100 100),Z2238,Z2238⟩,⟨(R Z2990 u26 26),(R Z6714 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z400 u88 88),Z4024,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1447,Z5009,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5776 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3201 u30 30),(R (R Z6913 u82 82) u110 110),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),Z4300,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1756 102),Z5165,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2622 113),Z6044,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,(R Z7164 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R (R Z7529 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z917,Z4636,Z917,Z917⟩,⟨Z2135,Z5371,Z2135,Z2135⟩,⟨(R u63 Z2820 63),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3830,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1150 u24 24),Z4884,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2269,(R (R Z5669 u36 36) u100 100),Z2269,Z2269⟩,⟨(R u127 Z3061 127),(R Z6759 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4098,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5045,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u104 Z2498 104),Z5824,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3249 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4438,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1814 u100 100),Z5195,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2668 u36 36),(R Z6112 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3418,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u65 Z130 65)⟩,⟨Z965,Z4686,Z965,Z965⟩,⟨Z2151,Z5412,Z2151,Z2151⟩,⟨Z2859,Z6536,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z3874,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1254,Z4921,Z1254,Z1254⟩,⟨Z2295,Z5726,Z2295,Z2295⟩,⟨Z3114,(R (R Z6804 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z557 79),Z4166,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5067,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z5863,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z7029,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4506,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5247,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2698 u100 100),(R Z6172 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3488,(R (R Z7287 u82 82) u110 110),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R (R (R Z7398 u24 24) u88 88) u89 89),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4551,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5288,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2753,(R Z6244 u89 89),Z2753,Z2753⟩⟩,⟨⟨Z184,Z3758,(R Z7808 u110 110),Z184⟩,⟨Z1032,Z4750,Z1032,Z1032⟩,⟨Z2212,(R (R Z5472 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u113 Z2952 113),Z6668,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,Z3974,Z364,Z364⟩,⟨(R u92 Z1429 92),Z4959,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2355,(R (R Z5764 u36 36) u100 100),Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R Z6883 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u92 Z611 92),Z4238,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5143,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),Z5990,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3319,(R (R (R (R Z7091 u24 24) u74 74) u88 88) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R (R (R Z7495 u24 24) u88 88) u89 89),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4580 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2108,Z5341,Z2108,Z2108⟩,⟨(R u102 Z2793 102),(R (R (R Z6352 u24 24) u88 88) u89 89),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R (R Z4828 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2243,(R (R Z5613 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u63 Z3023 63),(R Z6727 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4038,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1470 u30 30),(R (R Z5015 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5780 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3218 94),Z6917,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4310,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z5176,Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R Z6051 u89 89),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,(R Z7182 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u1 Z91 1)⟩,⟨Z926,Z4652,Z926,Z926⟩,⟨Z2139,(R (R Z5376 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u63 Z2826 63),(R (R Z6395 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3847,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1155,Z4897,Z1155,Z1155⟩,⟨Z2275,Z5702,Z2275,Z2275⟩,⟨Z3071,(R (R Z6763 u82 82) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z517 15),Z4114,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1536 94),Z5050,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2511 49),Z5843,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4458,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1886,Z5200,Z1886,Z1886⟩,⟨(R Z2673 u36 36),(R Z6131 u74 74),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3437,(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z147,Z3710,(R (R (R Z7561 u24 24) u88 88) u110 110),Z147⟩,⟨Z970,Z4694,Z970,Z970⟩,⟨Z2155,(R (R Z5433 u36 36) u100 100),Z2155,Z2155⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6555 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,Z4930,Z1341,Z1341⟩,⟨Z2314,Z5733,Z2314,Z2314⟩,⟨(R Z3118 u122 122),Z6843,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z569,Z4174,Z569,Z569⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5072,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),Z5869,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z7034,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4515 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),Z5254,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2705 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,(R (R Z7291 u82 82) u122 122),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R (R Z7405 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z785 79),(R (R Z4562 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2065 104),Z5297,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2766,Z6272,Z2766,Z2766⟩⟩,⟨⟨(R Z191 u100 100),Z3762,(R Z7833 u110 110),(R Z191 u100 100)⟩,⟨Z1051,Z4761,Z1051,Z1051⟩,⟨Z2219,Z5493,Z2219,Z2219⟩,⟨Z2971,Z6684,Z2971,Z2971⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3986,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4965,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2364,(R (R Z5768 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3175,(R Z6893 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4270,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5149 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6022,Z2594,Z2594⟩,⟨Z3324,(R (R Z7097 u74 74) u89 89),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R (R (R Z7499 u24 24) u88 88) u89 89),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4586 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2115,(R (R Z5353 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u102 Z2798 102),(R (R Z6366 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3816,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4858,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2249,Z5647,Z2249,Z2249⟩,⟨(R u63 Z3035 63),(R (R Z6731 u74 74) u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1482 94),(R (R Z5019 u36 36) u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2466,(R (R Z5784 u36 36) u100 100),Z2466,Z2466⟩,⟨(R u63 Z3237 63),Z6930,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,Z4344,Z669,Z669⟩,⟨(R Z1787 u36 36),Z5185,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,Z6072,Z2645,Z2645⟩,⟨Z3394,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u65 Z115 65)⟩,⟨Z940,Z4664,Z940,Z940⟩,⟨Z2143,(R (R Z5380 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u127 Z2840 127),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3858,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1174,Z4909,Z1174,Z1174⟩,⟨Z2284,(R (R Z5709 u36 36) u100 100),Z2284,Z2284⟩,⟨Z3085,Z6790,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z539 79),Z4126,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1540 94),Z5054,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2524 49),Z5847,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z6999,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4476 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1896 u38 38),Z5205,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2684,(R Z6140 u74 74),Z2684,Z2684⟩,⟨Z3455,(R Z7255 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z162,Z3722,(R (R (R Z7565 u24 24) u88 88) u122 122),Z162⟩,⟨Z986,Z4710,Z986,Z986⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5454 u36 36) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2886,Z6580,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),Z3884,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1361,Z4936,Z1361,Z1361⟩,⟨Z2338,Z5737,Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R Z6852 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z583,Z4186,Z583,Z583⟩,⟨Z1606,Z5086,Z1606,Z1606⟩,⟨(R u113 Z2540 113),Z5890,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),(R (R Z7047 u74 74) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4526,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1969 102),Z5261,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2717 49),(R Z6200 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3506,(R (R Z7310 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R (R Z7409 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),(R (R Z4568 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5306,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2776 u38 38),Z6287,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R Z7843 u110 110),(R u1 Z200 1)⟩,⟨Z1064,(R (R Z4774 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2229,Z5504,Z2229,Z2229⟩,⟨Z2986,(R (R Z6700 u110 110) u122 122),Z2986,Z2986⟩⟩,⟨⟨Z390,(R (R Z4010 u36 36) u100 100),Z390,Z390⟩,⟨(R u92 Z1437 92),Z5000,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R Z2373 u38 38),(R (R Z5772 u36 36) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3188,(R Z6902 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z633 15),Z4286,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5153 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R Z6036 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R Z7134 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R (R Z7525 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z886 u26 26),Z4626,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2130,Z5366,Z2130,Z2130⟩,⟨(R u63 Z2808 63),(R (R Z6382 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z249,Z3826,Z249,Z249⟩,⟨(R u94 Z1122 94),(R (R Z4864 u36 36) u100 100),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2258,Z5658,Z2258,Z2258⟩,⟨(R u127 Z3049 127),(R (R Z6744 u74 74) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4084 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 Z1528 94),Z5038,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2477,(R (R Z5788 u36 36) u100 100),Z2477,Z2477⟩,⟨(R u63 Z3244 63),Z6936,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z684,Z4422,Z684,Z684⟩,⟨Z1808,Z5189,Z1808,Z1808⟩,⟨Z2656,Z6095,Z2656,Z2656⟩,⟨Z3412,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R (R Z7552 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z950,Z4676,Z950,Z950⟩,⟨Z2147,Z5400,Z2147,Z2147⟩,⟨(R u127 Z2849 127),(R Z6432 u89 89),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3864,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1180 u88 88),Z4917,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2291,(R (R Z5713 u36 36) u100 100),Z2291,Z2291⟩,⟨(R Z3096 u28 28),(R (R Z6800 u24 24) u88 88),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4150 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5060,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2528 113),Z5851,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),Z7025,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4494,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1905 102),Z5235,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2694 u100 100),(R (R Z6155 u74 74) u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3462,(R (R Z7283 u82 82) u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3735,(R Z7763 u110 110),(R Z166 u36 36)⟩,⟨(R u92 Z1005 92),Z4719,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z5462,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u104 Z2899 104),Z6595,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3903,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1376 92),(R (R Z4942 u36 36) u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2343 u110 110),Z5746,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3138 63),(R Z6870 u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z590 u28 28),Z4206,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5097,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),(R Z5964 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4534,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1990,(R (R Z5269 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u113 Z2731 113),(R Z6216 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,(R (R Z7317 u24 24) u88 88),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33663 ok33663)
