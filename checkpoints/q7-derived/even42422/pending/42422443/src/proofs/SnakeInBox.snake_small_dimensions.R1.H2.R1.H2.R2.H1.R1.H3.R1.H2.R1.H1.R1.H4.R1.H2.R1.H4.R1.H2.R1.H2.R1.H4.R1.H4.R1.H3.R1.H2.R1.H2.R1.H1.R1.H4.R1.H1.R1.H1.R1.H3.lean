import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297933718055750565916) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 936853734980976648) (lf 1384489) (lf 1384489)) (node (lf 50033618214931) (lf 846758097832804364) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445145505848) (lf 990907373722501202) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476885643) (lf 136350717116456) (lf 11476885643) (lf 11476885643)) (node (lf 11611226276) (lf 860288694903832612) (lf 11611226276) (lf 11611226276)) (node (lf 66526426882133) (lf 7748461254658811691028) (lf 66526426882133) (lf 66526426882133)) (lf 17249018049)) (node (node (lf 117108525670533) (lf 136351119769646) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639145) (lf 1004410481391730744) (lf 12416639145) (lf 12416639145)) (node (lf 9445746397716005191840) (lf 972867686445547556) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227973)) (node (node (lf 990895282651873428) (lf 123159530176596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9445602264933595545760) (lf 120959097700444) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314408036) (lf 972875383026942002) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 122606955347980) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089990970954113170) (lf 91266444738572) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 9298289549712696230074)) (node (node (lf 9731956875) (lf 95669054717996) (lf 9731956875) (lf 9731956875)) (node (lf 7583686701) (lf 122606553235492) (lf 7583686701) (lf 7583686701)) (node (lf 121510733439131) (lf 882786897804951572) (lf 121510733439131) (lf 121510733439131)) (lf 3211529)) (node (node (lf 14563860629) (lf 138550948364346) (lf 14563860629) (lf 14563860629)) (node (lf 102816351084699) (lf 909834889686761540) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 7674674288259443916838) (lf 1876069) (lf 1876069)) (lf 3162451)) (node (node (lf 1826959) (lf 138555109113976) (lf 1826959) (lf 1826959)) (node (lf 126458200178887) (lf 6936642379230459625480) (lf 126458200178887) (lf 126458200178887)) (node (lf 8855513644349823500462) (lf 8117477220718175928376) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 6420241635954756255760))) (node (node (node (lf 2617319431) (lf 7600833269868454576168) (lf 2617319431) (lf 2617319431)) (node (lf 102816082665643) (lf 122610311200780) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241820741) (lf 936852081955274764) (lf 6241820741) (lf 6241820741)) (lf 139104999932092)) (node (node (lf 114908697059465) (lf 105564659515436) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583834129) (lf 990896932522786854) (lf 7583834129) (lf 7583834129)) (node (lf 12839492372788973043740) (lf 7674593222366639472676) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3522845)) (node (node (lf 972878685320429716) (lf 131955623329876) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11658630518499585654812) (lf 1004423676470984774) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7047274567) (lf 891803992664358950) (lf 7047274567) (lf 7047274567)) (lf 3490145)) (node (node (lf 15101075617) (lf 8265123247394833252438) (lf 15101075617) (lf 15101075617)) (node (lf 13960298692) (lf 8117315064743311228936) (lf 13960298692) (lf 13960298692)) (node (lf 942131) (lf 882808888037507132) (lf 942131) (lf 942131)) (lf 117657408552976))) (node (node (node (lf 1188959098322862084) (lf 117659019165736) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 1004417076045676564) (lf 24741897609229) (lf 24741897609229)) (node (lf 972894631594852500) (lf 6789140490831622602772) (lf 972894631594852500) (lf 972894631594852500)) (lf 1958079)) (node (node (lf 12013723795) (lf 105564793733166) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1004423674591936554) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 828752498637864996) (lf 794719) (lf 794719)) (lf 3244337)) (node (node (lf 8043618171440365453450) (lf 131954281152576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898615964) (lf 1004423677142073424) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 13282196222757368004648) (lf 7231970447087142141994) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195245)) (node (node (lf 30239724199943) (lf 122604673400840) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192783) (lf 846751503984590856) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130791) (lf 891820485607211076) (lf 16712130791) (lf 16712130791)) (lf 9150512881256066826256)))) (node (node (node (node (lf 155655) (lf 105563585773596) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 1004423672310235144) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470512451469814947858) (lf 765702099425329164) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 1153058410315055288)) (node (node (lf 24740957921293) (lf 7896161319033439420456) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468903) (lf 891817740586237988) (lf 3154468903) (lf 3154468903)) (node (lf 14564384981) (lf 828743702544842772) (lf 14564384981) (lf 14564384981)) (lf 9482761497348356702400)) (node (node (lf 5838921751) (lf 9298113871936450363438) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 972882535221231672) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 90167202086948) (lf 876645) (lf 876645)) (lf 3162439)) (node (node (lf 1319063) (lf 119861129461846) (lf 1319063) (lf 1319063)) (node (lf 178127595274309) (lf 12818677864) (lf 178127595274309) (lf 178127595274309)) (node (lf 13429788191944845590572) (lf 7453331383668640809016) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506559))) (node (node (node (lf 2483134469) (lf 7896134290838605381660) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 122608163454988) (lf 57728185999369) (lf 57728185999369)) (node (lf 5973385299) (lf 93465736462348) (lf 5973385299) (lf 5973385299)) (lf 8658067565)) (node (node (lf 11745222795) (lf 100067101294636) (lf 11745222795) (lf 11745222795)) (node (lf 4362461201) (lf 1004403883113906214) (lf 4362461201) (lf 4362461201)) (node (lf 9224371956933029675162) (lf 7969939277134040809492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178765)) (node (node (lf 10805747849) (lf 117660629778496) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150619963546) (lf 1004418178778546244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 828753598149492774) (lf 7047258149) (lf 7047258149)) (lf 3293523)) (node (node (lf 6509830173) (lf 9150593980134220103758) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442438) (lf 6789140484234552836104) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129722695761) (lf 936849884542795832) (lf 62129722695761) (lf 62129722695761)) (lf 94567664025616))) (node (node (node (lf 9597689991) (lf 8855211866882985787432) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 14966161420) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510599237843) (lf 107759119400972) (lf 121510599237843) (lf 121510599237843)) (lf 2105591)) (node (node (lf 114358941237384) (lf 117659287601196) (lf 114358941237384) (lf 114358941237384)) (node (lf 63225878470707) (lf 105014501408806) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980353243) (lf 747687705076613156) (lf 16980353243) (lf 16980353243)) (lf 3195173)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 122608834936902) (lf 103916399599773) (lf 103916399599773)) (node (lf 6912794663) (lf 936839988938145830) (lf 6912794663) (lf 6912794663)) (lf 3195235)) (node (node (lf 10773348923201055662084) (lf 9298239996915272777818) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1695823) (lf 765686710423339016) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 909830485801779260) (lf 16846315699) (lf 16846315699)) (lf 8855256889685120040976))) (node (node (node (lf 9731907719) (lf 138549740404776) (lf 9731907719) (lf 9731907719)) (node (lf 4094009381) (lf 990896931314827284) (lf 4094009381) (lf 4094009381)) (node (lf 48934106587207) (lf 6789149498030877360148) (lf 48934106587207) (lf 48934106587207)) (lf 8658067553)) (node (node (lf 14161436819) (lf 117659421818926) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 122606955888682) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 846766897147379748) (lf 1843423) (lf 1843423)) (lf 3391803)) (node (node (lf 51131384569869) (lf 8855392024062220468288) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 122609506025552) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 882798992701292586) (lf 7315742795) (lf 7315742795)) (lf 3342701)) (node (node (lf 10847144907794660253702) (lf 860278797419986952) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1513271052884099088) (lf 882780301003620360) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880247) (lf 8117513256112264724548) (lf 16577880247) (lf 16577880247)) (lf 8855419019271705673744)))) (node (node (node (node (lf 1138821) (lf 131951865233436) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 122604674187272) (lf 31338833174537) (lf 31338833174537)) (node (lf 118211795902611) (lf 972867685371379724) (lf 118211795902611) (lf 118211795902611)) (lf 8389615675)) (node (node (lf 9887652997285959254020) (lf 9150539916047970631720) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 1004417077119418404) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711885013) (lf 7674692292762348781588) (lf 16711885013) (lf 16711885013)) (lf 3219847)) (node (node (lf 1761431) (lf 105565330604086) (lf 1761431) (lf 1761431)) (node (lf 33539064487979) (lf 105015709368376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1594336947366314084) (lf 7969759143044550311974) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3195211)) (node (node (lf 1269911) (lf 138552827412566) (lf 1269911) (lf 1269911)) (node (lf 1459221260487139332) (lf 747672307484426248) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7449731119) (lf 7674728341350577111096) (lf 7449731119) (lf 7449731119)) (lf 6346436645261274316816))) (node (node (node (lf 4630814725) (lf 8265105201110486532124) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 122608834625548) (lf 101716168319113) (lf 101716168319113)) (node (lf 5704933445) (lf 909828284765110284) (lf 5704933445) (lf 5704933445)) (lf 8389369917)) (node (node (lf 13892968591) (lf 119858310889516) (lf 13892968591) (lf 13892968591)) (node (lf 3020234769) (lf 1004411579695415334) (lf 3020234769) (lf 3020234769)) (node (lf 53332555817045) (lf 990873288862040084) (lf 53332555817045) (lf 53332555817045)) (lf 3293453)) (node (node (lf 14563844233) (lf 1687630) (lf 14563844233) (lf 14563844233)) (node (lf 35738222026781) (lf 122608700686404) (lf 35738222026781) (lf 35738222026781)) (node (lf 827461) (lf 7969840207837843128358) (lf 827461) (lf 827461)) (lf 3293529)) (node (node (lf 10805813393) (lf 8855419056655101018196) (lf 10805813393) (lf 10805813393)) (node (lf 1486246156383641610) (lf 738665112927502344) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 140753663541456) (lf 945857083797553208) (lf 140753663541456) (lf 140753663541456)) (lf 95667175669776))) (node (node (node (lf 11208351879) (lf 95668786282536) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 1004393986301149204) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510330785941) (lf 972891874627551244) (lf 121510330785941) (lf 121510330785941)) (lf 2056439)) (node (node (lf 1204243) (lf 138550008840236) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 882810541734133802) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709890928797) (lf 765702103586127908) (lf 123709890928797) (lf 123709890928797)) (lf 3326245)) (node (node (lf 10537361547) (lf 123157785346106) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472877) (lf 1004421477716131914) (lf 139101174472877) (lf 139101174472877)) (node (lf 16577781927) (lf 972868786225610790) (lf 16577781927) (lf 16577781927)) (lf 3342691)) (node (node (lf 125905692598437) (lf 9298276029010826690656) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644900102929432590) (lf 7674674271766769500168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389599317) (lf 7969939299124273365052) (lf 8389599317) (lf 8389599317)) (lf 9298023783451228373008))) (node (node (node (lf 11342520453) (lf 7822284270745919422504) (lf 11342520453) (lf 11342520453)) (node (lf 7315365933) (lf 105013293449236) (lf 7315365933) (lf 7315365933)) (node (lf 119311441748167) (lf 7748380189865518874644) (lf 119311441748167) (lf 119311441748167)) (lf 8657969249)) (node (node (lf 10182981046450943836164) (lf 105564793733166) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 1004418177570586674) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800657) (lf 891802893421166628) (lf 53332555800657) (lf 53332555800657)) (lf 3350935)) (node (node (lf 121508719730843) (lf 9298276011418640646208) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564847) (lf 122609640210514) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 93465736970282) (lf 16040943819) (lf 16040943819)) (lf 3277173)) (node (node (lf 127005338443943) (lf 1004400582565707784) (lf 127005338443943) (lf 127005338443943)) (node (lf 16175079633) (lf 8117513223126915891208) (lf 16175079633) (lf 16175079633)) (node (lf 9150697582724241866934) (lf 972885278900027460) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 9298275985030361579536)))) (node (node (node (node (lf 1204363) (lf 9150449837458353291292) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 122606552645644) (lf 2751766537) (lf 2751766537)) (node (lf 1089990970954121427) (lf 846767993437601804) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16980599003)) (node (node (lf 5301739535) (lf 9150593959243499175976) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 1004423674189283364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278219) (lf 846758100785922068) (lf 51133398278219) (lf 51133398278219)) (lf 3318163)) (node (node (lf 14429642887) (lf 105565599039546) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 972882535489667132) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 801732000116785190) (lf 1925351) (lf 1925351)) (lf 3359055)) (node (node (lf 1237135) (lf 131956428636256) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 74774038544392) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 882806689014251576) (lf 16175194287) (lf 16175194287)) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 94569274638376) (lf 11074183301) (lf 11074183301)) (node (lf 101166412497032) (lf 115461539381260) (lf 101166412497032) (lf 101166412497032)) (node (lf 6241853525) (lf 990893079265738764) (lf 6241853525) (lf 6241853525)) (lf 140754468946140)) (node (node (lf 44531361882121) (lf 8855256905078282829868) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583670289) (lf 945860936248999974) (lf 7583670289) (lf 7583670289)) (node (lf 68725987057749) (lf 6936723459416915230756) (lf 68725987057749) (lf 68725987057749)) (lf 3227925)) (node (node (lf 14564139169) (lf 1835104) (lf 14564139169) (lf 14564139169)) (node (lf 35738221912093) (lf 1004413780866187334) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369535652) (lf 7748515307749944885286) (lf 15369535652) (lf 15369535652)) (lf 3375457)) (node (node (lf 1581217) (lf 9150593983432754987092) (lf 1581217) (lf 1581217)) (node (lf 14027415749) (lf 6936723444023752441864) (lf 14027415749) (lf 14027415749)) (node (lf 140753663541456) (lf 972878681830260792) (lf 140753663541456) (lf 140753663541456)) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 100066832859176) (lf 13356032135) (lf 13356032135)) (node (lf 3020251173) (lf 882810540257738772) (lf 3020251173) (lf 3020251173)) (node (lf 119311307415701) (lf 118754504278028) (lf 119311307415701) (lf 119311307415701)) (lf 2023663)) (node (node (lf 10134659219) (lf 8855446056262632734764) (lf 10134659219) (lf 10134659219)) (node (lf 133053122240658) (lf 1004417077522071594) (lf 133053122240658) (lf 133053122240658)) (node (lf 14832803997) (lf 7453313358275015016484) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 14698111123) (lf 116561118134336) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730668) (lf 111063493083210) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 66528037642281) (lf 6936804527508742930474) (lf 66528037642281) (lf 66528037642281)) (lf 3260777)) (node (node (lf 1026915284316102788) (lf 122608834625599) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8781650092566125297806) (lf 7453331357280361742344) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 972880880853516348) (lf 8121147479) (lf 8121147479)) (lf 123154966773776))) (node (node (node (lf 2885787659) (lf 116559507521576) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 860280998322323492) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061472918) (lf 765693307493105684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249050849)) (node (node (lf 14295408787) (lf 116559910174766) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136297) (lf 1004423675128807474) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471083827036192) (lf 936838889426518052) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3522881)) (node (node (lf 846764701413228692) (lf 123159127523406) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557171361) (lf 118760074444888) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772246187) (lf 846774593460338738) (lf 15772246187) (lf 15772246187)) (lf 3449251)) (node (node (lf 1035927981531660455) (lf 891817738707189768) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1728595) (lf 74774039298056) (lf 1728595) (lf 1728595)) (node (lf 8121032793) (lf 990902975675990090) (lf 8121032793) (lf 8121032793)) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 90117) (lf 95667980976156) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 1004417075240370184) (lf 2751782949) (lf 2751782949)) (node (lf 63228026183699) (lf 81370839941132) (lf 63228026183699) (lf 63228026183699)) (node (lf 140754200477912) (lf 990910672257384536) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 13624369291) (lf 138549740404776) (lf 13624369291) (lf 13624369291)) (node (lf 12617883818) (lf 1004403882979688484) (lf 12617883818) (lf 12617883818)) (node (lf 66526963769431) (lf 7969822183543728963604) (lf 66526963769431) (lf 66526963769431)) (lf 17248952545)) (node (node (lf 954848892909928580) (lf 138550143057966) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 1004411580903374904) (lf 16711622839) (lf 16711622839)) (node (lf 9445746397716005126304) (lf 972867686713983012) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260741)) (node (node (lf 990895282853224596) (lf 131955623329876) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1153027620231151776) (lf 122610311299164) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 110016824881924623630630956) (lf 990889781536456754) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (node (lf 3825541129) (lf 122607492284428) (lf 3825541129) (lf 3825541129)) (node (lf 1744981) (lf 91266713174028) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 9731956871) (lf 7084333445201925619756) (lf 9731956871) (lf 9731956871)) (node (lf 4362461225) (lf 860285396503117862) (lf 4362461225) (lf 4362461225)) (node (lf 121510733373595) (lf 882786898073387028) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 12416376969) (lf 1572928) (lf 12416376969) (lf 12416376969)) (node (lf 7010609527555859234970) (lf 1004413780731969604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 7969822193439333613606) (lf 7315726437) (lf 7315726437)) (lf 3195219)) (node (node (lf 8191210140627507527822) (lf 8043735292514105196622) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 117661570228358) (lf 666607518621007880) (lf 117661570228358) (lf 117661570228358)) (node (lf 1974385) (lf 909828286778523704) (lf 1974385) (lf 1974385)) (lf 94567664025616))) (node (node (node (lf 4764803079) (lf 7822194198753371848744) (lf 4764803079) (lf 4764803079)) (node (lf 96218878664843) (lf 12818645004) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995510293) (lf 972880879511109644) (lf 51132995510293) (lf 51132995510293)) (lf 140754468700348)) (node (node (lf 114909770817673) (lf 8855301941074556616748) (lf 114909770817673) (lf 114909770817673)) (node (lf 11216124825265393434640) (lf 1004423674323501094) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12839492374438441811996) (lf 7748380198661611896868) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3359007)) (node (node (lf 972878684649324680) (lf 138552693194836) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115557187757) (lf 108864469794886) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047274535) (lf 909818391173873702) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 1351717) (lf 8855446079352376918102) (lf 1351717) (lf 1351717)) (node (lf 14765654218) (lf 747672311913824264) (lf 14765654218) (lf 14765654218)) (node (lf 7986896979) (lf 882808888305942588) (lf 7986896979) (lf 7986896979)) (lf 123154966773776))) (node (node (node (lf 9740061023700435124228) (lf 119858042454056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 1004418175557320724) (lf 59926403964965) (lf 59926403964965)) (node (lf 990909030104334484) (lf 6936714443421567451156) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445859000902036996286)) (node (node (lf 14161207443) (lf 1425454) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 105014769811498) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 7674692301558441803812) (lf 778331) (lf 778331)) (lf 3162419)) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 114362027933776) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044840) (lf 7674692304856976687146) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3244397)) (node (node (lf 56628540203047) (lf 1004384089891045384) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 7748515291257270468616) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130775) (lf 909834884116725828) (lf 16712130775) (lf 16712130775)) (lf 8265096187314162008080)))) (node (node (node (node (lf 155659) (lf 1277980) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 105012488110088) (lf 3825541159) (lf 3825541159)) (node (lf 12470512453668838203410) (lf 828752495148040204) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 140754200232120)) (node (node (lf 80999653353768227677749252) (lf 8043735271623384268840) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 1004411579561197604) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101272279) (lf 7231970434992514236436) (lf 15101272279) (lf 15101272279)) (lf 3162371)) (node (node (lf 1237139) (lf 9298140893534214635566) (lf 1237139) (lf 1237139)) (node (lf 16711622825) (lf 1004421476508172344) (lf 16711622825) (lf 16711622825)) (node (lf 876647) (lf 6789167522324991524902) (lf 876647) (lf 876647)) (lf 3211591)) (node (node (lf 1319055) (lf 123159664394326) (lf 1319055) (lf 1319055)) (node (lf 178126521409540) (lf 14966161512) (lf 178126521409540) (lf 178126521409540)) (node (lf 13429788193594314358828) (lf 7969840217733447778360) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 9150539909450900865052) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 107764957872140) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132995625029) (lf 97863514603532) (lf 51132995625029) (lf 51132995625029)) (lf 8658067549)) (node (node (lf 13892706443) (lf 105564659515436) (lf 13892706443) (lf 13892706443)) (node (lf 7583834159) (lf 882810541465698342) (lf 7583834159) (lf 7583834159)) (node (lf 9224371956933029609626) (lf 945837292588253204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195149)) (node (node (lf 12416458901) (lf 119859653066816) (lf 12416458901) (lf 12416458901)) (node (lf 9224227823600260169882) (lf 1004421477313478724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 893029) (lf 7231970444888118886438) (lf 893029) (lf 893029)) (lf 3424599)) (node (node (lf 6509830161) (lf 9150666037728258162766) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 6936714436824497684488) (lf 1663051) (lf 1663051)) (node (lf 7584194665) (lf 936849884811231288) (lf 7584194665) (lf 7584194665)) (lf 8855211853688846254096))) (node (node (node (lf 10134560903) (lf 9297933724652820332584) (lf 10134560903) (lf 10134560903)) (node (lf 129205167055019) (lf 860277698713649172) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311307530437) (lf 107759387836428) (lf 119311307530437) (lf 119311307530437)) (lf 2105583)) (node (node (lf 114359947894926) (lf 123156845821996) (lf 114359947894926) (lf 114359947894926)) (node (lf 1378164161762451474) (lf 122606687453222) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 14832853149) (lf 747687705345048612) (lf 14832853149) (lf 14832853149)) (lf 3227941)) (node (node (lf 3959660571) (lf 105565330604086) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021037) (lf 1004417079669555274) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911047) (lf 936839989206581286) (lf 16040911047) (lf 16040911047)) (lf 3228003)) (node (node (lf 1315106069458231300) (lf 9298276025712291807322) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 44535523139655) (lf 801715507442368520) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 909830486070214716) (lf 16309182643) (lf 16309182643)) (lf 105562780467216))) (node (node (node (lf 11342520455) (lf 100066832859176) (lf 11342520455) (lf 11342520455)) (node (lf 3020201997) (lf 1004423673115541524) (lf 3020201997) (lf 3020201997)) (node (lf 103367511432038939215151174) (lf 6936723450620822208532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8658067521)) (node (node (lf 7748434236364146507923) (lf 123156980039726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 882810542271004722) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 882795693897973796) (lf 1827035) (lf 1827035)) (lf 3506491)) (node (node (lf 85837127663781805736280084) (lf 9298113881832055013440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 972892981051457618) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 7969930282029413957674) (lf 7315742763) (lf 7315742763)) (lf 3285391)) (node (node (lf 10847144912192706764806) (lf 1004393985495842824) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15101206735) (lf 891787500258377736) (lf 15101206735) (lf 15101206735)) (node (lf 16577781975) (lf 945863680867319876) (lf 16577781975) (lf 16577781975)) (lf 9150593946049359642640)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 105013292728332) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410819158163) (lf 90166933094412) (lf 120410819158163) (lf 120410819158163)) (lf 8255332443)) (node (node (lf 9887652997286160605188) (lf 9298113868637915480104) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 855780147877691534) (lf 1004418176631062564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711950553) (lf 7748479269057321205780) (lf 16711950553) (lf 16711950553)) (lf 3252619)) (node (node (lf 12282159251) (lf 1490998) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 122607895412792) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 765703203097755686) (lf 1892581) (lf 1892581)) (lf 3244363)) (node (node (lf 1269903) (lf 123159932829786) (lf 1269903) (lf 1269903)) (node (lf 15369674949) (lf 828737101985054728) (lf 15369674949) (lf 15369674949)) (node (lf 16175194347) (lf 7748515317645549535288) (lf 16175194347) (lf 16175194347)) (lf 6420223621556246741008))) (node (node (node (lf 10000343173) (lf 9298140883638609985564) (lf 10000343173) (lf 10000343173)) (node (lf 101166412513444) (lf 111063492804620) (lf 101166412513444) (lf 101166412513444)) (node (lf 46734814781461) (lf 936849882931986444) (lf 46734814781461) (lf 46734814781461)) (lf 68726792364093)) (node (node (lf 7600842263877932630150) (lf 123156845821996) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583670313) (lf 1004413778718703654) (lf 7583670313) (lf 7583670313)) (node (lf 68725987057755) (lf 81371109064724) (lf 68725987057755) (lf 68725987057755)) (lf 3326221)) (node (node (lf 14564139157) (lf 1736788) (lf 14564139157) (lf 14564139157)) (node (lf 68723839311931) (lf 107764958199876) (lf 68723839311931) (lf 68723839311931)) (node (lf 827429) (lf 846767996390572070) (lf 827429) (lf 827429)) (lf 3391835)) (node (node (lf 12953329821) (lf 9150566961834990714964) (lf 12953329821) (lf 12953329821)) (node (lf 1486246157188947978) (lf 6272640657369000624136) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 17181843694) (lf 945857084065988664) (lf 17181843694) (lf 17181843694)) (lf 7822203192758487072784))) (node (node (node (lf 13355835527) (lf 7822203205952626606120) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204810) (lf 1004396185324437524) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 117112149942421) (lf 114356457701388) (lf 117112149942421) (lf 117112149942421)) (lf 2056431)) (node (node (lf 3422724115) (lf 8855392013067104190508) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 1004410480452206634) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101304989) (lf 765702103854563364) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 12550643867) (lf 131953878499386) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472861) (lf 1004423676739420234) (lf 139101174472861) (lf 139101174472861)) (node (lf 15503777959) (lf 990883184466690086) (lf 15503777959) (lf 15503777959)) (lf 3178857)) (node (node (lf 125905424130181) (lf 9298276037806919712880) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912858300615) (lf 7969822176946659196936) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936103172049240148) (lf 945859282820808764) (lf 13724936103172049240148) (lf 13724936103172049240148)) (lf 113259361976336))) (node (node (node (lf 11342585993) (lf 8855301938875533361192) (lf 11342585993) (lf 11342585993)) (node (lf 7315234829) (lf 122605479493652) (lf 7315234829) (lf 7315234829)) (node (lf 9076798002144061571270) (lf 7969741118750436147220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8657838145)) (node (node (lf 1243039678052057092) (lf 7822284274044454305838) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1515577) (lf 972882534818578482) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095537232) (lf 909817291662245924) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3375425)) (node (node (lf 103914654638229) (lf 116562057658446) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 122609640243282) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 6936804531906789441586) (lf 16040943787) (lf 16040943787)) (lf 3309941)) (node (node (lf 100616656707719) (lf 1004403881100640264) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101206673) (lf 972852293282758664) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 990899677141106756) (lf 2039929) (lf 2039929)) (lf 6346436651858344083484)))) (node (node (node (node (lf 80273610948740) (lf 113260167282716) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046766629) (lf 105014500835340) (lf 7046766629) (lf 7046766629)) (node (lf 981902380739747986) (lf 882796790993436684) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980598971)) (node (node (lf 5301723147) (lf 9298167911833444024360) (lf 5301723147) (lf 5301723147)) (node (lf 3154485289) (lf 105014367158308) (lf 3154485289) (lf 3154485289)) (node (lf 67626206978123) (lf 846758101054357524) (lf 67626206978123) (lf 67626206978123)) (lf 3326211)) (node (node (lf 14429905047) (lf 1523770) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 122608163815484) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 6936804525309719674918) (lf 1990887) (lf 1990887)) (lf 3457359)) (node (node (lf 1564823) (lf 136354475212896) (lf 1564823) (lf 1564823)) (node (lf 56630687948871) (lf 6051198663690790535176) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943791) (lf 7969885253729721565240) (lf 16040943791) (lf 16040943791)) (lf 7822176171160722800656))) (node (node (node (lf 13221666949) (lf 6862963506918730334248) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 122609640030220) (lf 1400875) (lf 1400875)) (node (lf 5973385285) (lf 101162049536012) (lf 5973385285) (lf 5973385285)) (lf 140754468946108)) (node (node (lf 5435957261) (lf 7084387488397454164012) (lf 5435957261) (lf 5435957261)) (node (lf 4362412049) (lf 1004418176765280294) (lf 4362412049) (lf 4362412049)) (node (lf 53332555767837) (lf 7231871364596804927524) (lf 53332555767837) (lf 53332555767837)) (lf 3277077)) (node (node (lf 14564139145) (lf 1966192) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311917) (lf 1004417079401119814) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 7969876236634862157862) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 1843361) (lf 9150666041026793046100) (lf 1843361) (lf 1843361)) (node (lf 14832771275) (lf 7231871349203642138632) (lf 14832771275) (lf 14832771275)) (node (lf 17181843664) (lf 990893080071340088) (lf 17181843664) (lf 17181843664)) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 105564391079976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094009387) (lf 1004410478975811604) (lf 4094009387) (lf 4094009387)) (node (lf 121510330671253) (lf 120953259130892) (lf 121510330671253) (lf 121510330671253)) (lf 2023647)) (node (node (lf 10403094675) (lf 9298239971626505338924) (lf 10403094675) (lf 10403094675)) (node (lf 133053390676114) (lf 1004418177033715754) (lf 133053390676114) (lf 133053390676114)) (node (lf 16980353181) (lf 7969822192339821985828) (lf 16980353181) (lf 16980353181)) (lf 3162411)) (node (node (lf 12550627467) (lf 117660629778496) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730652) (lf 122609103372362) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044900) (lf 7453313361573549899818) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309929)) (node (node (lf 125355601207428) (lf 122610042732607) (lf 125355601207428) (lf 125355601207428)) (node (lf 8781650092566125265038) (lf 7674692286165279014920) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 990895279094595644) (lf 8121147447) (lf 8121147447)) (lf 131951059927056))) (node (node (node (lf 5033271307) (lf 117659019165736) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 1004396186398179364) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798001593970114710) (lf 7231952420594004721684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050817)) (node (node (lf 10537312389) (lf 117659421818926) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 105015306682418) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890961617) (lf 936838889694953508) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 990879889489084564) (lf 131955220676686) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197728441) (lf 122610042863704) (lf 141300197728441) (lf 141300197728441)) (node (lf 1126030764498567338) (lf 882803390747803698) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3187075)) (node (node (lf 1035923583082487942) (lf 1004411577682149384) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 50033618231379) (lf 738671705165299724) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121032761) (lf 972891875701358672) (lf 8121032761) (lf 8121032761)) (lf 94568469331996))))) (node (node (node (node (node (lf 155653) (lf 9150368772665060474908) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 1004418174752014344) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668972429395) (lf 81371108376588) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 140754200477880) (lf 990910672525819992) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13624500363) (lf 7822347321140702724136) (lf 13624500363) (lf 13624500363)) (node (lf 12617883812) (lf 882810541331480612) (lf 12617883812) (lf 12617883812)) (node (lf 66526963769429) (lf 8117396136133673811988) (lf 66526963769429) (lf 66526963769429)) (lf 17248952513)) (node (node (lf 1237015) (lf 9150512897748741242926) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 1004413779926663224) (lf 12953526441) (lf 12953526441)) (node (lf 9445746397715736690848) (lf 990882084955062308) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293509)) (node (node (lf 86441664369572614215221262) (lf 136353669906516) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 120959097733212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429734148749317144620) (lf 97863783481394) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (node (lf 7046897705) (lf 105015708942348) (lf 7046897705) (lf 7046897705)) (node (lf 51133264076883) (lf 846770192460890124) (lf 51133264076883) (lf 51133264076883)) (lf 8389615725)) (node (node (lf 11745239183) (lf 95669054717996) (lf 11745239183) (lf 11745239183)) (node (lf 3154452497) (lf 1004400584578973734) (lf 3154452497) (lf 3154452497)) (node (lf 120410684874907) (lf 909808495569223700) (lf 120410684874907) (lf 120410684874907)) (lf 3293449)) (node (node (lf 14563860617) (lf 113262583201856) (lf 14563860617) (lf 14563860617)) (node (lf 9224227824150620029098) (lf 1004417079266902084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 860261) (lf 8117396146029278461990) (lf 860261) (lf 860261)) (lf 3227987)) (node (node (lf 2214830097) (lf 8265096221399022469198) (lf 2214830097) (lf 2214830097)) (node (lf 126457663250566) (lf 666607518889443336) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856946281) (lf 909828287046959160) (lf 62129856946281) (lf 62129856946281)) (lf 6862963493724590800912))) (node (node (node (lf 4764917767) (lf 8043555127638289121320) (lf 4764917767) (lf 4764917767)) (node (lf 129204361732267) (lf 14966128652) (lf 129204361732267) (lf 129204361732267)) (node (lf 6241820693) (lf 103361072824332) (lf 6241820693) (lf 6241820693)) (lf 115457138689183988937637950)) (node (node (lf 87970662170760) (lf 9298023798844391161900) (lf 87970662170760) (lf 87970662170760)) (node (lf 1466419) (lf 105014501376038) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 7969741127546529169444) (lf 15101305051) (lf 15101305051)) (lf 3490079)) (node (node (lf 972878685320429704) (lf 119861129461846) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115557187741) (lf 122608834904134) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449927719) (lf 909818391442309158) (lf 7449927719) (lf 7449927719)) (lf 3539297)) (node (node (lf 1315075283132653572) (lf 9298167937122211463254) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 14765605060) (lf 747672312182259720) (lf 14765605060) (lf 14765605060)) (node (lf 7718199347) (lf 891816087292264508) (lf 7718199347) (lf 7718199347)) (lf 131951059927056))) (node (node (node (lf 1188972292462395396) (lf 123156577386536) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59927477723179) (lf 972882532805312532) (lf 59927477723179) (lf 59927477723179)) (node (lf 990910679573102740) (lf 738671709728833556) (lf 990910679573102740) (lf 990910679573102740)) (lf 2105473)) (node (node (lf 12013756563) (lf 113261375242286) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 122606955855914) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 7969840206738331500580) (lf 778327) (lf 778327)) (lf 3424567)) (node (node (lf 33537050976269) (lf 138551351017536) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 122609505992784) (lf 532543) (lf 532543)) (node (lf 13282196226605860028456) (lf 846770195413827626) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3260781)) (node (node (lf 56628003266567) (lf 860277697908342792) (lf 56628003266567) (lf 56628003266567)) (node (lf 62127843434513) (lf 8117450172732132589576) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130743) (lf 936856481880997956) (lf 16712130743) (lf 16712130743)) (lf 8855391997673941401616)))) (node (node (node (node (lf 1161938600137375748) (lf 117658213859356) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 2751782921) (lf 122604674154504) (lf 2751782921) (lf 2751782921)) (node (lf 120410953392339) (lf 846766893925957644) (lf 120410953392339) (lf 120410953392339)) (lf 2056315)) (node (node (lf 9887652990688889487364) (lf 8265096200508301541416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 909832139095752740) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711885015) (lf 7305757411287486660628) (lf 16711885015) (lf 16711885015)) (lf 3187075)) (node (node (lf 1237127) (lf 9150593962542034059310) (lf 1237127) (lf 1237127)) (node (lf 1116998273120780456) (lf 1004423675531460664) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942183) (lf 7231889380094826070054) (lf 942183) (lf 942183)) (lf 3260743)) (node (node (lf 1564833) (lf 131955757547606) (lf 1564833) (lf 1564833)) (node (lf 178127595151364) (lf 666607512983797768) (lf 178127595151364) (lf 178127595151364)) (node (lf 1957999) (lf 846777891995222072) (lf 1957999) (lf 1957999)) (lf 6346382602065745772560))) (node (node (node (lf 2483200005) (lf 9298113862040845713436) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 122608700391436) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241820755) (lf 846777889042399244) (lf 6241820755) (lf 6241820755)) (lf 8389501021)) (node (node (lf 11745222791) (lf 1409068) (lf 11745222791) (lf 11745222791)) (node (lf 7583686673) (lf 1004410480183771174) (lf 7583686673) (lf 7583686673)) (node (lf 9224371956382669815962) (lf 8117540251321749930004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 14563942549) (lf 131954281152576) (lf 14563942549) (lf 14563942549)) (node (lf 1548349) (lf 1004423676336767044) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 7305757421183091310630) (lf 7315693637) (lf 7315693637)) (lf 3490135)) (node (node (lf 6510092321) (lf 9150548947436481200212) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 7674584199774221926408) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194641) (lf 7969939296925250109496) (lf 7584194641) (lf 7584194641)) (lf 9297933711458680799248))) (node (node (node (lf 11208302727) (lf 95668786282536) (lf 11208302727) (lf 11208302727)) (node (lf 837765199746654346) (lf 1004392886789505044) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311307530389) (lf 108858631045132) (lf 119311307530389) (lf 119311307530389)) (lf 2105567)) (node (node (lf 936836693155233928) (lf 131952938975276) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1378164162030886930) (lf 1004403883382341674) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 15101305045) (lf 6936741473815424745508) (lf 15101305045) (lf 15101305045)) (lf 3260709)) (node (node (lf 6107144219) (lf 136351656640566) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 1004418179181199434) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 945847188192903206) (lf 16040911015) (lf 16040911015)) (lf 3260771)) (node (node (lf 1315106069726666756) (lf 9150666047623862812768) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 61028331806791) (lf 6936804508817045258248) (lf 61028331806791) (lf 61028331806791)) (node (lf 1126035163082014898) (lf 936852083566051388) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 7822284257551779889168))) (node (node (node (lf 9731907717) (lf 102265856147496) (lf 9731907717) (lf 9731907717)) (node (lf 7315234853) (lf 105013293416468) (lf 7315234853) (lf 7315234853)) (node (lf 103367511432038939215151126) (lf 7231871355800711905300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8658034801)) (node (node (lf 1220629) (lf 131953073193006) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1004410480989077554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 882795694166409252) (lf 1827031) (lf 1827031)) (lf 3522875)) (node (node (lf 103914386186389) (lf 9298140903429819285568) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 1004421478253002834) (lf 1564859) (lf 1564859)) (node (lf 7449960523) (lf 936842188229836842) (lf 7449960523) (lf 7449960523)) (lf 3482023)) (node (node (lf 100617059377319) (lf 860280996443275272) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174948559) (lf 909801898767892488) (lf 16174948559) (lf 16174948559)) (node (lf 16577781943) (lf 8117540277710028996676) (lf 16577781943) (lf 16577781943)) (lf 9150666003643397701648)))) (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 122605478772748) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 90167201529868) (lf 120410953375891) (lf 120410953375891)) (lf 8255135803)) (node (node (lf 1171471) (lf 8265105207707556298792) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 972882533879054372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1117015867454570708) (lf 7969840197942238478356) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3285391)) (node (node (lf 14429642899) (lf 116560447045686) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 882810542942093372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 765703203366191142) (lf 1925349) (lf 1925349)) (lf 3260747)) (node (node (lf 1564827) (lf 136354072559706) (lf 1564827) (lf 1564827)) (node (lf 14295801989) (lf 846751500762972168) (lf 14295801989) (lf 14295801989)) (node (lf 16175194343) (lf 7969876246530466807864) (lf 16175194343) (lf 16175194343)) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 9298239962830412316700) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 122609103093772) (lf 92919873962120) (lf 92919873962120)) (node (lf 5704933397) (lf 945857082320945164) (lf 5704933397) (lf 5704933397)) (lf 114852675792889672121417788)) (node (node (lf 1187857) (lf 131952938975276) (lf 1187857) (lf 1187857)) (node (lf 4362444817) (lf 936853736994242598) (lf 4362444817) (lf 4362444817)) (node (lf 53332555816989) (lf 6567788577942053109796) (lf 53332555816989) (lf 53332555816989)) (lf 3457297)) (node (node (lf 12416458889) (lf 1753174) (lf 12416458889) (lf 12416458889)) (node (lf 33539064438813) (lf 122608700719172) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 846767996659007526) (lf 6778560549) (lf 6778560549)) (lf 3244381)) (node (node (lf 15100813469) (lf 9298140914424935563348) (lf 15100813469) (lf 15100813469)) (node (lf 14698504331) (lf 6567788562548890320904) (lf 14698504331) (lf 14698504331)) (node (lf 16175186128) (lf 8117540271112959230008) (lf 16175186128) (lf 16175186128)) (lf 8855220860888101011472))) (node (node (node (lf 11208417415) (lf 8855220874082240544808) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422538) (lf 1004400583371014164) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510599237829) (lf 115455700910092) (lf 121510599237829) (lf 121510599237829)) (lf 2056415)) (node (node (lf 5570207763) (lf 9298113870836938735660) (lf 5570207763) (lf 5570207763)) (node (lf 102266796662930) (lf 891817740988891178) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103322218653) (lf 801730900605157412) (lf 139103322218653) (lf 139103322218653)) (lf 3211559)) (node (node (lf 14698127515) (lf 9150566947541339553850) (lf 14698127515) (lf 14698127515)) (node (lf 139100905906333) (lf 111063493050442) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642343) (lf 990883184735125542) (lf 66528037642343) (lf 66528037642343)) (lf 3211625)) (node (node (lf 94569275629700) (lf 122605479125012) (lf 94569275629700) (lf 94569275629700)) (node (lf 131405666967755) (lf 828737105206640648) (lf 131405666967755) (lf 131405666967755)) (node (lf 1675405039730720852) (lf 8117540273311982485564) (lf 1675405039730720852) (lf 1675405039730720852)) (lf 116557896908816))) (node (node (node (lf 756683911430455428) (lf 9298023796645367906344) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124849165) (lf 860278799299035172) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191327264458147414166) (lf 747678908983590932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249050873)) (node (node (lf 10182981046450943836164) (lf 8855301942174068244526) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 1004421476105519154) (lf 35737953558569) (lf 35737953558569)) (node (lf 106390194929471084095537184) (lf 909817291930681380) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3408193)) (node (node (lf 121506840682645) (lf 117661569302606) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575929) (lf 990910678095855704) (lf 4362575929) (lf 4362575929)) (node (lf 16846250187) (lf 7969822200036403380274) (lf 16846250187) (lf 16846250187)) (lf 3252619)) (node (node (lf 100617059360903) (lf 882810539452432392) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948497) (lf 990866691792273416) (lf 16174948497) (lf 16174948497)) (node (lf 8121147497) (lf 990899677409542212) (lf 8121147497) (lf 8121147497)) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 122606686879756) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089988771796639890) (lf 891803990382395404) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16846315707)) (node (node (lf 5301723143) (lf 9150666016837537234984) (lf 5301723143) (lf 5301723143)) (node (lf 4362461229) (lf 122606553202724) (lf 4362461229) (lf 4362461229)) (node (lf 104576584825608357357961242) (lf 7748515297854340235284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935)) (node (node (lf 10134659209) (lf 116560715481146) (lf 10134659209) (lf 10134659209)) (node (lf 138001394393259) (lf 891820491177246788) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 7231952430489609371686) (lf 1990891) (lf 1990891)) (lf 3490127)) (node (node (lf 1826967) (lf 138553498501216) (lf 1826967) (lf 1826967)) (node (lf 1468229558850871302) (lf 6124985639985762959368) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040911023) (lf 7748542339243313807416) (lf 16040911023) (lf 16040911023)) (lf 8855193839290336739344))) (node (node (node (lf 13221798021) (lf 7084324435803647606824) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783114616842) (lf 118760074313740) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933972254741) (lf 101162317971468) (lf 48933972254741) (lf 48933972254741)) (lf 1153060609606779068)) (node (node (lf 5435957257) (lf 102266124582956) (lf 5435957257) (lf 5435957257)) (node (lf 7583834153) (lf 972882534013272102) (lf 7583834153) (lf 7583834153)) (node (lf 68725987057693) (lf 7305658340891777351716) (lf 68725987057693) (lf 68725987057693)) (lf 3293461)) (node (node (lf 828750302433935496) (lf 2031736) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723839311901) (lf 1004418178912763974) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 882796793409601574) (lf 7449944167) (lf 7449944167)) (lf 3440993)) (node (node (lf 12953329809) (lf 9298239993616737894484) (lf 12953329809) (lf 12953329809)) (node (lf 14832722117) (lf 7453232278088559411208) (lf 14832722117) (lf 14832722117)) (node (lf 1990771) (lf 990893080339775544) (lf 1990771) (lf 1990771)) (lf 1179664))) (node (node (node (lf 1122313) (lf 1376296) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 1004411578487455764) (lf 3020251149) (lf 3020251149)) (node (lf 990910679573217476) (lf 7248609292) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023615)) (node (node (lf 12013707411) (lf 100067235512366) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322962) (lf 972882534281707562) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9298167940976811344028) (lf 8117396144929766834212) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3195179)) (node (node (lf 14698111115) (lf 119859653066816) (lf 14698111115) (lf 14698111115)) (node (lf 9298023808194401632412) (lf 1004418179583852624) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108807751488355205487820840) (lf 7969822195638356869162) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342697)) (node (node (lf 125355869642884) (lf 118760074371160) (lf 125355869642884) (lf 125355869642884)) (node (lf 8781650092016033906830) (lf 8117414143935113560072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 990895279363031100) (lf 7986667575) (lf 7986667575)) (lf 136349106503696))) (node (node (node (lf 5033517067) (lf 123156577386536) (lf 5033517067) (lf 5033517067)) (node (lf 103915460059301) (lf 860285396368900132) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777753) (lf 7453313349478921994260) (lf 1777753) (lf 1777753)) (lf 17249018097)) (node (node (lf 14295474325) (lf 123156980039726) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719529) (lf 122607492726834) (lf 106115288719529) (lf 106115288719529)) (node (lf 141302345441489) (lf 945846088681275428) (lf 141302345441489) (lf 141302345441489)) (lf 3178821)) (node (node (lf 8117414157133615939732) (lf 136353267253326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 118760074477656) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68727060930667) (lf 936846586276347954) (lf 68727060930667) (lf 68727060930667)) (lf 3219847)) (node (node (lf 1035927981128999046) (lf 909832137216704520) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 63228026200147) (lf 747678904554258444) (lf 63228026200147) (lf 63228026200147)) (node (lf 8120901689) (lf 8117540285406610391122) (lf 8120901689) (lf 8120901689)) (lf 94568469331996))))) (node (node (node (node (node (lf 90119) (lf 102265050841116) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 1004421473286946824) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470404365078758055954) (lf 747687700647411724) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 136905708208312) (lf 120953527664732) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 909820593553129611) (lf 9150512894450206359592) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1433647) (lf 1004410480049553444) (lf 1433647) (lf 1433647)) (node (lf 1549304248486510676) (lf 828743702276407316) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 17248821441)) (node (node (lf 5838659603) (lf 8855392014166615818286) (lf 5838659603) (lf 5838659603)) (node (lf 136902151184553) (lf 1004418177973239864) (lf 136902151184553) (lf 136902151184553)) (node (lf 843877) (lf 990882085223497764) (lf 843877) (lf 843877)) (lf 3342661)) (node (node (lf 1319067) (lf 138552693194836) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 122610311331932) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314407980) (lf 7231970454783723536440) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3441023))) (node (node (node (lf 1409392645) (lf 138548935098396) (lf 1409392645) (lf 1409392645)) (node (lf 7046766601) (lf 122607894986764) (lf 7046766601) (lf 7046766601)) (node (lf 48933972369477) (lf 93465468026892) (lf 48933972369477) (lf 48933972369477)) (lf 8389615709)) (node (node (lf 13892722831) (lf 8855220876281263800364) (lf 13892722831) (lf 13892722831)) (node (lf 7583686697) (lf 860288695038050342) (lf 7583686697) (lf 7583686697)) (node (lf 8191345281055680184474) (lf 936830093601931284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326217)) (node (node (lf 14564139159) (lf 116561118134336) (lf 14564139159) (lf 14564139159)) (node (lf 9224227824150620029082) (lf 945863686705791044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 828753597881057318) (lf 7047258181) (lf 7047258181)) (lf 3277139)) (node (node (lf 4362346525) (lf 8265105228598277226574) (lf 4362346525) (lf 4362346525)) (node (lf 126458200121478) (lf 6125057697579801018376) (lf 126458200121478) (lf 126458200121478)) (node (lf 70926084186217) (lf 7969930289725995352120) (lf 70926084186217) (lf 70926084186217)) (lf 7084324422609508073488))) (node (node (node (lf 4765048839) (lf 8264916056523206393896) (lf 4765048839) (lf 4765048839)) (node (lf 102815948431499) (lf 12818677772) (lf 102815948431499) (lf 102815948431499)) (node (lf 5704818709) (lf 103361341259788) (lf 5704818709) (lf 5704818709)) (lf 2105595)) (node (node (lf 936836693155233928) (lf 116559775957036) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 32439284424723) (lf 122606687420454) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832853205) (lf 8117315080136474017828) (lf 14832853205) (lf 14832853205)) (lf 3178789)) (node (node (lf 972878685320413320) (lf 131956428636256) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 139101174472891) (lf 108864469827654) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986798631) (lf 7969930279830390702118) (lf 7986798631) (lf 7986798631)) (lf 3162467)) (node (node (lf 1315106069726691365) (lf 9298167939321234718810) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 14765654212) (lf 6936741458422261956616) (lf 14765654212) (lf 14765654212)) (node (lf 16577880243) (lf 891816087560699964) (lf 16577880243) (lf 16577880243)) (lf 138548129792016))) (node (node (node (lf 1188972292932182020) (lf 131952670539816) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 59926403964941) (lf 1004421474092253204) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 6272640663966070390804) (lf 1761367) (lf 1761367)) (lf 8658067577)) (node (node (lf 14161240211) (lf 116559910174766) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 105014769844266) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 846766896878944292) (lf 778319) (lf 778319)) (lf 3506487)) (node (node (lf 51129237020685) (lf 9150512907644345892928) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 114362027966544) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 846770195682263082) (lf 1925227) (lf 1925227)) (lf 3309933)) (node (node (lf 56628540137479) (lf 1004392885984198664) (lf 56628540137479) (lf 56628540137479)) (node (lf 62128917192721) (lf 882780300735184904) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880279) (lf 7969939303522319876164) (lf 16577880279) (lf 16577880279)) (lf 8855401004873196158992)))) (node (node (node (node (lf 1106053) (lf 119857237147676) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 105012488142856) (lf 7046766631) (lf 7046766631)) (node (lf 133605092925651) (lf 936838887815544844) (lf 133605092925651) (lf 133605092925651)) (lf 8389615707)) (node (node (lf 9887652997286160605194) (lf 8855392010868080934952) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 131403384971407) (lf 1004413778584485924) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101272277) (lf 7453331363877431509012) (lf 15101272277) (lf 15101272277)) (lf 3195139)) (node (node (lf 1499287) (lf 9298276001523035996206) (lf 1499287) (lf 1499287)) (node (lf 1531963) (lf 105015709335608) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 7305676356389798494246) (lf 942187) (lf 942187)) (lf 3162443)) (node (node (lf 1826977) (lf 136353804124246) (lf 1826977) (lf 1826977)) (node (lf 1459221260487139332) (lf 738665108095467528) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7584211023) (lf 846777892263657528) (lf 7584211023) (lf 7584211023)) (lf 85771570872336))) (node (node (node (lf 4630683653) (lf 8043744272225569259548) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 108864469516300) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995624981) (lf 882806686598234124) (lf 51132995624981) (lf 51132995624981)) (lf 8389500989)) (node (node (lf 13892706439) (lf 116559775957036) (lf 13892706439) (lf 13892706439)) (node (lf 4362444841) (lf 891817740720455718) (lf 4362444841) (lf 4362444841)) (node (lf 1810525) (lf 972858890352525332) (lf 1810525) (lf 1810525)) (lf 3260685)) (node (node (lf 12416360585) (lf 138551351017536) (lf 12416360585) (lf 12416360585)) (node (lf 35738222026797) (lf 107764958167108) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 7674692302657953431590) (lf 7315693605) (lf 7315693605)) (lf 3277145)) (node (node (lf 1319069) (lf 8265123246295321624660) (lf 1319069) (lf 1319069)) (node (lf 58829174300683) (lf 738665112659066888) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584161873) (lf 8117513249515194957880) (lf 7584161873) (lf 7584161873)) (lf 7084333429808762830864))) (node (node (node (lf 13355786375) (lf 7084333443002902364200) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064430763) (lf 860278798225293332) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121510330785989) (lf 108858899480588) (lf 121510330785989) (lf 121510330785989)) (lf 2105535)) (node (node (lf 114359947894920) (lf 136350985551916) (lf 114359947894920) (lf 114359947894920)) (node (lf 102816619585683) (lf 1004406082405629994) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103322218709) (lf 7674611236765148987428) (lf 139103322218709) (lf 139103322218709)) (lf 3309861)) (node (node (lf 10537361555) (lf 105565599039546) (lf 10537361555) (lf 10537361555)) (node (lf 106115557073053) (lf 972888583004946506) (lf 106115557073053) (lf 106115557073053)) (node (lf 16577781959) (lf 972868785957175334) (lf 16577781959) (lf 16577781959)) (lf 3309923)) (node (node (lf 95119098552453) (lf 9298240000213807661152) (lf 95119098552453) (lf 95119098552453)) (node (lf 100949364644900102929465358) (lf 7231952413996934955016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389599347) (lf 936852083834486844) (lf 8389599347) (lf 8389599347)) (lf 8855301925681393827856))) (node (node (node (lf 92918464454789) (lf 105564391079976) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094009357) (lf 122605479460884) (lf 4094009357) (lf 4094009357)) (node (lf 103367511432038939215052822) (lf 7305658332095684329492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8658034785)) (node (node (lf 1243008891726479364) (lf 138550143057966) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 1004411580500721714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 891802893152731172) (lf 1827023) (lf 1827023)) (lf 3309885)) (node (node (lf 121506572230805) (lf 9150593972437638709312) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 1004423677276291154) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 990885383489945642) (lf 7181262891) (lf 7181262891)) (lf 3178869)) (node (node (lf 96218610196615) (lf 1004396184519131144) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027448465) (lf 936823496532164616) (lf 14027448465) (lf 14027448465)) (node (lf 16577650871) (lf 972885278631592004) (lf 16577650871) (lf 16577650871)) (lf 9298239956233342550032)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 105014366601228) (lf 3825541157) (lf 3825541157)) (node (lf 133605092909203) (lf 828753594659684364) (lf 133605092909203) (lf 133605092909203)) (lf 16980599019)) (node (node (lf 3154255887) (lf 9150548923247225389096) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 1004421475165995044) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 8117414150532183326740) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 12282159239) (lf 138550679928886) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 1004413780195098684) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 7231925408891845099558) (lf 1990885) (lf 1990885)) (lf 3293515)) (node (node (lf 1826971) (lf 138553095848026) (lf 1826971) (lf 1826971)) (node (lf 125358554259588) (lf 74773770108936) (lf 125358554259588) (lf 125358554259588)) (node (lf 16175194319) (lf 8117450199120411656248) (lf 16175194319) (lf 16175194319)) (lf 7084306408210998558736))) (node (node (node (lf 13221568645) (lf 6420241649148895789096) (lf 13221568645) (lf 13221568645)) (node (lf 101166412513416) (lf 122609505796108) (lf 101166412513416) (lf 101166412513416)) (node (lf 51133264076869) (lf 972878680487821324) (lf 51133264076869) (lf 51133264076869)) (lf 139105067049149)) (node (node (lf 1140957193) (lf 138550008840236) (lf 1140957193) (lf 1140957193)) (node (lf 7583834157) (lf 1004417077253636134) (lf 7583834157) (lf 7583834157)) (node (lf 68725718605853) (lf 6789149506826970382372) (lf 68725718605853) (lf 68725718605853)) (lf 3178773)) (node (node (lf 14563942537) (lf 1785946) (lf 14563942537) (lf 14563942537)) (node (lf 68723570860061) (lf 909835989198389318) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369543845) (lf 7305793449980110340134) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 1319057) (lf 8855446078252865290324) (lf 1319057) (lf 1319057)) (node (lf 1053962173398212746) (lf 6789149491433807593480) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140753663541456) (lf 972878681561825336) (lf 140753663541456) (lf 140753663541456)) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 9150368779262130241576) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 1004403881905946644) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 118754235842572) (lf 121510599237781) (lf 121510599237781)) (lf 2056383)) (node (node (lf 5570453523) (lf 8855419034664868462636) (lf 5570453523) (lf 5570453523)) (node (lf 133053390700723) (lf 1004413778987139114) (lf 133053390700723) (lf 133053390700723)) (node (lf 16980353237) (lf 801730900873592868) (lf 16980353237) (lf 16980353237)) (lf 3227943)) (node (node (lf 12550627475) (lf 113262583201856) (lf 12550627475) (lf 12550627475)) (node (lf 864795044787617948) (lf 122609103339594) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66527500754985) (lf 91266713714726) (lf 66527500754985) (lf 66527500754985)) (lf 3228009)) (node (node (lf 125355869667493) (lf 122606687084582) (lf 125355869667493) (lf 125355869667493)) (node (lf 131405666967751) (lf 7231970428395444469768) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675407238753976404) (lf 972880880585080892) (lf 1675407238753976404) (lf 1675407238753976404)) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 113260972589096) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 1004393987374891044) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798002144061571222) (lf 747678909252026388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249050865)) (node (node (lf 10537312403) (lf 113261375242286) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023607) (lf 990896933328093234) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 7969930278730879074340) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3506497)) (node (node (lf 121508719730837) (lf 119860592590926) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 1004423677678944344) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 828760195219259442) (lf 16846250155) (lf 16846250155)) (lf 3424633)) (node (node (lf 819750800968704134) (lf 1004410478170505224) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1080987069898670224) (lf 990866692060708872) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8658034793) (lf 107759388131396) (lf 8658034793) (lf 8658034793)) (lf 92369446043676)))) (node (node (node (node (lf 872488965) (lf 119857237147676) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 105014769303564) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970819895442) (lf 972868784883023884) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 16846119099)) (node (node (lf 5301985295) (lf 9298239969427482083368) (lf 5301985295) (lf 5301985295)) (node (lf 3154485265) (lf 105014367191076) (lf 3154485265) (lf 3154485265)) (node (lf 121510733439179) (lf 7969876226739257507860) (lf 121510733439179) (lf 121510733439179)) (lf 3178761)) (node (node (lf 12416376981) (lf 131953878499386) (lf 12416376981) (lf 12416376981)) (node (lf 138001394393243) (lf 1004411581708681284) (lf 138001394393243) (lf 138001394393243)) (node (lf 133056612319460) (lf 7453313359374526644262) (lf 133056612319460) (lf 133056612319460)) (lf 3211601)) (node (node (lf 1564815) (lf 138554572243056) (lf 1564815) (lf 1564815)) (node (lf 1468229559387742214) (lf 6789068426640514777096) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040714415) (lf 7969903268128231079992) (lf 16040714415) (lf 16040714415)) (lf 9297915697060171284496))) (node (node (node (lf 1105927) (lf 94569274638376) (lf 1105927) (lf 1105927)) (node (lf 10994736881380184383498) (lf 122610042732556) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5973385237) (lf 882808885621522444) (lf 5973385237) (lf 5973385237)) (lf 1153060609606779068)) (node (node (lf 82209907356971112272592904) (lf 8855274919476792344620) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7583637521) (lf 1004421475300212774) (lf 7583637521) (lf 7583637521)) (node (lf 68725718556701) (lf 7453232293481722200100) (lf 68725718556701) (lf 68725718556701)) (lf 3326229)) (node (node (lf 972865490509791368) (lf 2064508) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570745373) (lf 1004421477447696454) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986815079) (lf 882796793678037030) (lf 7986815079) (lf 7986815079)) (lf 3473761)) (node (node (lf 15100813457) (lf 9298276022413756923988) (lf 15100813457) (lf 15100813457)) (node (lf 14832771269) (lf 7969741112153366380552) (lf 14832771269) (lf 14832771269)) (node (lf 942163) (lf 101162318364728) (lf 942163) (lf 942163)) (lf 116557896908816))) (node (node (node (lf 9740061023700435124228) (lf 116559507521576) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7315234859) (lf 1004413777510744084) (lf 7315234859) (lf 7315234859)) (node (lf 990910679573217428) (lf 6125057704176870785044) (lf 990910679573217428) (lf 990910679573217428)) (lf 1958111)) (node (node (lf 14161191059) (lf 102266258800686) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1004421475568648234) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 828752498369429540) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 14698373275) (lf 123158187999296) (lf 14698373275) (lf 14698373275)) (node (lf 1135011022429847708) (lf 1004421478118785104) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 13282160193960349040680) (lf 828755796904312874) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178861)) (node (node (lf 1368103) (lf 105012487356424) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 846751503716155400) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 103361341620284) (lf 16712130803) (lf 16712130803)) (lf 138548129792016))) (node (node (node (lf 11476787339) (lf 131952670539816) (lf 11476787339) (lf 11476787339)) (node (lf 103365704237220) (lf 1004400584444756004) (lf 103365704237220) (lf 103365704237220)) (node (lf 53332287348821) (lf 7674674278363839266836) (lf 53332287348821) (lf 53332287348821)) (lf 17249018081)) (node (node (lf 14295408773) (lf 131953073193006) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 860290895269298232) (lf 12953526455) (lf 12953526455)) (node (lf 8302034753247350751392) (lf 8117540260117842952228) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195205)) (node (node (lf 990895282853224602) (lf 117661971955796) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1153027620231151800) (lf 122610042896472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792478765) (lf 8117540267814424346674) (lf 68726792478765) (lf 68726792478765)) (lf 3391869)) (node (node (lf 1035927981531652230) (lf 1004413776705437704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 63228026216531) (lf 828743699054886924) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621024345) (lf 972892975212986450) (lf 70926621024345) (lf 70926621024345)) (lf 8855211860285916020764))))))
set_option maxRecDepth 524288 in
private def p25221 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3c16d4e7b80563ab4745827b1b1539e628b842308623a1a387cdb90252148434c8cdb0a6e365473986fd0d1a1c3c6cf80851aba30dc01582671cfd39ce74d838c8e1f15a40948077002a1484387874707620f243698d9b0a821442369c51307491a6609481c30a721b4c34c4e2b8a221d563af877b0e8d1b4e2b48e2a8d3304a46cf8c37010a35742b581c30a7239e42908e731cf61b2a094c6d30eaa336c34c8d95006e006c34a821b02511a562df85c11b5a03a46ba41298eaa336c0948c83005a14840e586cd0d2a1dc436586930ec61a646ca8db91d823a8e31684450bad04a6369875519b61a646ca8037003603446dc85210a2a03746ba85c11d921b1c34686e3059a0c3c7518d5d04aa3b0c0948d229d871b4c3aa8cdb0d32365401b801b01ba35d42e085211b723b24363868d01be36b4761842d1b6a1d1c2a185110ad20ef46cf412996122c2c14581289d473a8c3aa823b05013a8e3aa8cdb0da61a646ca8db9006e006c06e8d7501a217042908ec90d8e1a3437182cd061e3a8c16582df0e8e1b6c28a851304a635742b585110a86348c61b81ff00f20a1c11e4ea38a2a095c1318ea29d933b1461b4ec78436336a762c02904f20732761c6cb0d9a1a4c34a87630ee2175c3168ec19b6a0efc1de8c371b4e367c75fc2791d7b16a475dc5690b091a663aa8cdb0062148475d803319061a647334ebb8eaa336c01886d30a42006c75d86998e0a1a64367821b03951d5636980351b72006c3aa85ab0a6e36546dc8521186e095c0158ebb0e021a4c3b185870b0a18bc2b58eb19b1609f46ae47558da600d400d8c371d621d5275dce670722320c21880df1b593ae62b582670b093ade31785868eab14dc6ca802b01a200d42908eb71906037c6d6843107221d5437f4eb78a6e365401584471d6b399c35dc7030d2a1aec0794eb3806a0752758c5ab1b713a960d781409d3f1c0c34a86bb01e11d5634887551d3e0752751c2531ab93a7e100822d0abe150c69146d38da63a7c3698cdb005230da74fc5371b2a3a6e0158c368da730dc7528d5d1d3601346918ea31b2a3a7c66d8db9009e366c2a0803f002e003c290838d0dfa1a34384839d079209cc2908db9071a1c0434987630e6a145475685691b3e0edc24b86d31b1618bc2c385a91b4e0eec6da844102d21302369c6fd0d1a1b4c28a827d04a20a1c0f48eaf84020752756c521071a1bf434687471b72144475585c10c5e35d47458d8a9d570e342c48ea98e023a9e3ba87629d4b3a6c0268d231d4636546dc856b0a42097c61b8079071a1bf434686db1cdd3a7e0268d230a423a7a751c5210a6e336c74fc20903953a6e0278d9b007e005c74f8d951d363a8629b8cda9d3f1b3c34c87050d8e1a3438485410a42145c1cf838f08ce108c218841d1b593a6e6dc804d1a4608242908e9a9d3b18bc2eb4e9b8d921a443aa804f1b363a662a08e978b56157a740ce810db53a5610d81c89d270f241e98d9b1d231504021839c825304a406c4e8d858a14842898b090b8214e428885410a86366c691805907523a340fe8e8f8bde046c1764e8d845a2f4c05b827301193a2e28b831705b53a261338db89d0f36b4742c49f083d3a0e3878e818ef61bf273fcdb90ad614dc6ca8db71cfb0e343808e7b8d261d8c73a4e779b360f4c1d24e738a6e336c01481cc9c5736e429b8cdb1cf236dc290851300ee39cc6d385a91cee161471583b09cf309e461b4e77802a0f241e583a51b3539ce6dc85690a6e336c290851700ee00647398c83186e09e473b83bf1b6a18b4723875f0d1a1c3c1d984970932107c6d64e779b7215a4290845b08a636d46d6862d0932391c71583b29ce739cc61b4e758b561612739c02d1b7201dc13c8e630d960efc3498db50d5a059c0484e718e1e1dec3634e6f851208f2736c02b04c239ae29a81c89cd304a408e81a29ccf14c401784470721399621a80d501e9398e29981cc9cc317bc08d84769cbf06a40c284f50d861e1439c4e5d892e127c6d685bf01aa102a72dc0f51cb31b3472bc76b0d7539561df8da69ca70244728c70f0ef61aa2727c167012539360c58189053219641774e4b8b320a622c5c4e90a09161e2c585090b0d392609585bb823e068a2dac5b50c9616ea723c5690b11036e6c7822b1a69036606d80d90345391611581d49c871b8c3bd876e9c7738ec36943d98b3e0f62720c371052d190e277859f07b9190632086470c851b660018e2c8d3b1a7436c4e299c521b6a71fc77b0e1d38f634687089c771dec3a94e398ef61b6a388c70b0e2138de31785889c6b04440d147278d2a1c9a719c0010a820e72718c6910ea91c2e348870a9c5f14dc0ee4e2d8ad20ec2715c70f1c531dec3af46d58efa1b52149c37105251c5e34c87168dbb1b543be86dc9c4f1dec3694e258a861582711c0df089a040a35ac73f0eda1ad208cc1150232006a710c1170226006a70fc10d0216006a1c1c36b0705387602c81fc9c37037416c4e198c9e192c12182969c2f09b413582591851385668182731821359e139825d1acd384e2d785ad1b7d38460c4819102fd383e0d7810f028938360c5819302fd382e327864702a60c9a5fdc0dd00352e6e327864d00a201540d14b8f84560a125c6cb8f171a007c0118bfa971b2e3c5cd802917192e3e0108027005a2e3a704c1ad06ed) (q (ReplayFast.packedGroup 6 0x13842794ca9835a32a21c0c36b07010e160e083849e03194c7804ed789da3b5a7a5c1bd1d8539fe2e58e7e9d8b14bc76244d1836a1342369c04f0da5392e1b88e4a9c8b00e4722429586e20a521eec4ef07b90f6e27783da85df0dbc17742f186de0bc2195c36d06550c961b6832486470db4191447b89da11ea23cc4ed08f111de276847685d70dbc17542ed86de0bb270cc0a91c3111ce276847288eb13b423a437f86d60dfa1bec36b06f914062748500895b13ac25644a989d612a2253c4eb094d12ae27584aa89ff13a427f450389d2140a794c3031e513b060d98ec09cc313b47304e8f86de3a3a7a4c0cd00a207ea14bc1f703fa153414b4f4782da068a7a2c02f071d3d0e0888f0d027d1b9e373872d8e861cb2372c7790dc93d062cc85b29e7f09041914f3d836e033279dc15302f107e60fb81f9001e144c0ed4f398baa0e3c79bc7050ee53cd60698bf09e6706cc1c14f3183720e0a797c6bd0ee53cb60288f2b03f50ea602c855307513cae05680a900353ca61b785e5021e0bb2654c4e10ce613d264fc2b105661f3a64ecc9f085210fc21d8c9c993f32a421a8431193d32a665484471bcd31ce7948d3b088e31ca794c43f087631b2638cf2918e2111c69c4f29886a10c46364f2786e202947254f25888e10d46f54f2382ba02840d14f2183521d140b586c18df61b0278fc1b7027913e627084f8912b121424088949e3b00dc1cb4f1b89da13a424a4d3198e634c40b28c1e9e3316542c9851e9e2f0dbc08782ea8eef1cf43bc87769e2b13840d484bb09e93c4e32486510c712fc601780f317e20e3a785c5cb1e153c460a881789e1f19dc31d4f0d89da387477f85eb08f13c2e074841c864f0db41934f09830e064409e4f07831e067409e4f0581be107a781cefd1dfd109654c8a93084a2a5a780c64b0c7d3bfe02681fc883313ac27684189dfb15442a686629df706bc09e43818cf60e0277cc54100863bde2b080651deb1d6c352c7370d493bce0db81449de3043c177432986da0ca2777c36d0c360ca2776c15302fd3bae2bc808504a50a661b882989dd30dac0d9837c984b30a4612825f188d30a6138825b1851359e1378d669dcf149c2b04ee58f261e5c155879c9dc70a54770c59d0b36147a243c469090d08fe03c823e9d03099c74043858d0e0e1276fc527071d3b7671c86a89db7089c1068c209db32f141078bf89daf044423b4ed580560e42769c187032204fa1c8c52d07213a06296856b00f200ac11f8e8107211c1639b87049da3061c0c881449d9f14dc01e81da9d9b035401684351cc63b2e72c80f28d7b1cdc35e4bf18e0e1afe37886be97cb2fc42188be48c43146428d86209c3b154c70e4ec98d0e07041c14ec3814a032a760c3530cd719ec1c143778cd60dda756c1bd07053a86296838c9d3701e434c4e378a5638da749c5c1087e034c746c0f305963a2e06786b68dc713bc27683a88a0b1a1c282407d80fa08f2067c77b0dc50326067818b01913a2601c81da9d0f0a9c15e87ae8a0b13a40e085049d0b06dc05380c6828f14ac6764143828606240a34e7f81d21082171c36905c50186012838d00c239e61f486fe9ce700941c642d38036388416982ec9cbb04440a24e5586d60e126bac1bd019d0f6627780b107b11df637b87418e861d023b1c10f03720bfc0a244d189d2134428047558b9603a416c4183814a06f406241818302061c0c146db8a221d542c446a18a52072a349c549008e0e7a346c0810a320954305c1570035160e03186c907d31df435041299b6e04a45e9860b19b6088434683e91b3e14846dc856904da072436586930ec61b6c2d585828e13010c03246db82522f4c3058cdb04421a3429086db1b7209b40e486cb0d261ab41f48d9f186e18b46da807b011a02e472a46db8c1614e2348c6ff00861a4435080648d2b0ab42af460b82522f4c29b8d950d1a0fa46cf85211b720e3438086930ec615a42d5858504e630da303c60b0c92181a346c02500463a846ca43e982522f4c29083e91b2a14dc66d8db904420ef41dc8db5186e369c31682790b5207242c384c19d4e1b2a1f4c6db02522f4c28a83871aea1bf4346870907d213041db8e93078d13061f48e731aea1c0434987350d2a320c24b8db51b7218b42608167186d1a5624b8e730db635d437f86910d421bf43468721070e397429c8e7901a21a5406f840b1b5939e60948bd30072006c73bc03f00c93976094871f844e2f4a1f4ce731aea1bfc348871f0dfa1a34390838707d2125c24f8e5d1b5a320c2df840b01a2131c26585390072040a1f4c6db02522f4c28a83b707760f246dc8da7186e02e42d483e89ce7111c2208431190636d46d680df1cf135d6290838c8db7148473b8d951ce61b6c6dc470f8442072236dc7010d261ab437e868d0e8e1c2436d812917a639dc61b801f010a35747448077003215ac34c870f1b4e35d47498e8c9cef04a45e98c37003e02146ae8e8900ee006400a85210a2614dc66d8db9044215ac0e486c70d961a3434987470d5a1d8c34c8da71cf636d473f8dad0b7e14442a08e769cff145c2278e849cf718b42c44699803e02e404641298252365429b8cdb0d3236e2094c129186d1c3e28b8e7e82531c3c2e08d750a1e143409480770032148428b8e731b721bf434686db1cf635741338e7f847e) (ReplayFast.packedGroup 6 0x2aae47182ab12751b9e76581ca80cf0dbc033836b122221641b886e6954f0db41b782d705aa2a8e28b801303b5218601d83968dcf0a8c46e42e588fa04fa033caab14ea2a9c1728abd00ce04bc527843f0dce14a456246e7954e019c0978a4f08de2aac53a802d01e6395c36681cb155629d410d8ac488df0db41b780d101a60b54551406793d22b145558a7500460dac1b882210d42216c42686cf0d4a0aa403342e5954e0bcc5558a75201e17cc23e8133027612345278ac513d200b429482211df221842ee810905ca1b9c237500d90be0bd44934aa7954e2aac53a821710b92aae7678aab201e193c32e900d149e111c301849112654046327865d0c09403e1b7836b127a0c3455382f705f2216a806c36f06d62b14806893d061a17ec553500d8c9e1974805c6050266180a804c36f06e2401e02681f68e970d9c308874a92f3062c0c981788fb3248c199891a8fa740143e9897907ca1f623e9c3e707c21f4a802c7db12f60f8c4cc5003901624fc19b891a882f146c1d2841708f5400633e85b28b8f17242e34fbb80363cac7dd41c5805a07127ffc111027d3ff632486590b653fee0d58099079e13e27fcc1b906f93fde05080a300353fd60a8814f1f4b01b47d24ff3836a14027f7c34f07052e6e3258b9b05310b962ee810905c90c1e1838fee9fe30cfc19b88be9fdf1a0472a4fed9fda089c10c8cde9fdb2f5410d8ba89fd70f844114fe984e609b46094fe784e609b46054fe5987a09ac6704fe39a1209ac62e4e159c2a09b41358c589fc30d9c308858f0e953f7e08d847a8c6b183c31a4fdd829e05e2071c0e701c6068a7edc36d02a6068a4e6c153065126ae2478396935326a44e687ed07c626aa4d4cfdb07ce0f944d44fdb8fd60f843f04fc58b3e02c41ed46f582123f12374c6e90de93bbe1a68eee92fb1f741f1897c9fb30edc1e24fd7815a07d414c4fd581f203fc00d4fc7881a11da0f5c04103d51cfe2cf8fc68aef15dc12943cf879e1c6e38d873e9fa70d247764fd181ba0b527e7c11b08f13f36088847889a3123c26840978132025c48246358cd218d27e5cf2b05313f260cc8e409f8f02c414c4fc58bba0b8a7e1c3b502ba12aa731ce63028a050c07f8e1e9cc701ac0388e1f1cc6006a7e0c15903453efe244847892ab184430789549f7b0bf472a8fb98c92192c7dc4fbb848639023a3ce310e8d3ee60f6829903320bba7dbc55300b20e9a74dc0b11d353ed61c68fb3811a3ec635987069f5f38c437f404b8066012c00d4fad8142032a7d4c1d503ae004428a82509883091c7d4473b988209cc6e747338e661cea7bccf79071d3eae39c84f89f530b3c00d431582960c527d3c14f02a2006a18ac33706293e96034801a8cd706f43354fa382aa05fa777c1531ddd3e862c48f9f8d661da27cec6770b65171e2e386629f371a141c14f99807207727cbc5611f2b38c43644f9389c60f127c8c64b05311bde37b874109f13e3e25e866909ed3e3633d8f309f170904323864b0652064c7b143158c220c5271ac4ed1c693e2634185029f0f03ec07b801a8de31bc43a74f858e9a1cac2374f839e563902080c10102f53e0671887609eff0fd42da459b85260a642cd82529efb14d401883891ef7072c7bcc6d10e0d3dde03981b71ede3dd60cc813c9c433884177409f813e0f427b9c6851ebb06e47ae4f619ec211ea7b8c0a51edf01cc7b6c1b701893dae08782ec9ed30fc42da4f678d0e07047ae4f65814a3d8e1208e409ec31d541954f5f9e3a0edc1e04f5d860a39527adc25505013d660db80ca9eaf01340fd46358c6a13da281c1b50a053d562978f5384f23b147a8c4c10b113d3e0d780fd02f53d3605380ca9e7f04ec72a461f82be187c2554f23814a3902778c03503b53a8e0528ea29dc71df427b4edf809601d2751c5991c813a6e2cf8e409d0f083c5d7476b8332051231ac6350ed61cea1c2c36b0709140e26985029cf71c1434d4e6381f2050272fc74b0e71012e024804b0345393e347869a9c9b06e472a4e098ea2144264fc59905291bb63768744985303a42e582da8f17003c00b810285a70dbc169478989c2397a3c3c36f1de11e161b88ee28f0709bc6144781804e393a3bfc52b1d451dee2958e7a8ef30db479f4775855e327a3b8c4eb1e451db60128ede8adf0afc743437786ca0dda03ec56f00f91d0e1338e9a8e6f0634726471d805a398a27bc4e109ed0b961b482e485c30da417046fb86ca38221e7c4e7079d1be637d86f88ddb1bec37641858e860612378c7430e390036378800c8da31bc436846b38de21aca353c6f10d4d1a3e39b868e8e631cdc39846b18e6e1ac2394c7370e511c6e3b6871a8e571de4395476b8f021dfa399c7810e651ba63c086e88e971e143a546978f0a1a5a38cc7850e311d463b587708e5f1dac39747358eea1cd2389c7750e251b863ba86e08d5b1dd435646c58ef61b12272c77b09c91c863bd87208c8b1e2c322474f8f1219123a6c7870c891d2e3c186448a231d3428847498e9614423a3c7490a211b163a385108d871d44288469b8e9e14420c2c6c503091a5e3618184801b1a6c006468f8d2e0032345c68f00191396345800c89c70edc1e983c686270d9c189431586ce0c5224ec4e3093911ae272846a88db1394236446f89ca11ba1e8c4e707a113d627084f489e7))) (q (ReplayFast.packedGroup 6 0x418a3e4ca0117121f240fc852f00ce27f48048201038e0dbc1b8804d03fe14ec36386c52086170457d4a0180ce07e412b8259140127f64fe8b889403416457149fd948607e450580230a5e09e43e489fd16aa01ec50086c70d9e1b2c71f86b10e0a3a9c1d980910d32162425b8b6317020efc1c68b2e94033b140fc49fd83f2290c13c852f1416008c81e8ae313fa08640e449fd80f21b3c35890148f9315ac2b48ae3207a2d520fcc06703f21f2454d8a4320a6007c50547c99402019c3e4905313fa15ac2b4906693fb019c3e4905306de0dc402681ff0a3607e450b80271496413453e8a0100ba40fc291906d0ebe27962e086c48f9307e43e489e5003e285a3e4c1f91466280403390310a6e1f24010801f142628bc81a8541144a08a474c87571d4e27e6836856b0ad227f23e4c06703f228cc4ef903113f20e1c5008661033e193c0c680c50b6641cc2d58f810eae3a9c83685690f911c461e586d90e2238ca500c1f9153e019c8298a00946728cc012801f145528ce4fa802b13bd2806523801f141d158e14f82b511e907e60fc82011cee019c8188661033e193c0c68a7920a603142d98563165e2d0c5058b891486010c05b82730f8a16b45b183b916aa1aae03d808d0d560fa403145638cc2193c03385b3033e063482980c5045608042b18a890ad615a44fe85ab0f9127f650f903d14651f2603390530f8a02dc05d89f514020ee44fe45638cc2193c2d9819f031a0314033903106e22ccc5a38a0f1622291c2a08043016e018c35186a70d5a1d742b185af16ce0ee45ac807b011a0a843d8456386de0dac2b187cf05ee1f22544ca8920db148c03385ab0b0a095c12f827320b2287a830c5ab04e616127c0c5411d33148c74b4a8980ce414c10090310ece1d843588e311d322a2429185ab04e63b94033903113f22b5405b903d011a01ec59b4e998a463a645174ee58a82157a544c7670d621d7c71c807904ce08f4046836b0b560aa44964a798cc2193c1b8836b1536285c54f8523151229e42b58267050216cc2d588a7118616141548a8d9dca1d9a544ca9b0b5607e41008a9b00ce40c4544905904ae40f454685690a4615047c050519c62157a7c0c55f1f021612772c6b1208107e603381f92012279454d8661033e193c0c69061018a16cc77241f980ce0dc41b781f89dcb0dc41b582271dc939de1c3806706de0dc473b9009009a414c10081ff20a22a6c29d906d071939de1c3806720de415473b8a0b207e0e3437f8e3120e6157c2d58a0e9cef41bc033836f06e241c48379075070e415473986ff1c621c1c353907900ce0dbc1b8907b0abe14ec73b81fea0f7019c81885ab168d41e68379075070e415473986ff1c621c1c353837106d6010c2a080630abe41de15682c111e141d6033838720aa39cc38386a720622d0c021907500c602dc521507580ce41ce1b7837120e308040fc506f870e019c818905115362a244f28541044e39cc836c6ff1c62157c2d58a9e95cf019c12b905904b22b9a835cb6b20d30354079506794f240f4546506584ae096482c8ad0a0c72b4481e8b20a0c302dc50b505f804a0e3c73c8062a0bb2af40e4505b862222ea82cc36d06de0dc4817c24f205e093282ad055165e14b45c450578d4a1c2282ac5230a4e2cca829c22d2011414682885290a4e2a12828cb2f0a6a2a6a827c837055220f2826c36d06de037416e504b888e3cd2555caab1245412630290478bf624f2822c26d0391410e1b6836f06e20b5c16a851b002e07fa820c079011940fe818836f06e214ec2a081ff009a27e2348c0230d2139b67368a46a07b0db41b8903b8af2021412a50398d9238c474b46a180461a823a3c7470ac140de2b586c4a06b08ac74450338a4a40ca386c39f08121c9c3864f978a523e5c3504ab581a62ad2819c5c1204d40c61b783710aa601640ff45fda06217f42fd8b78a0632c242fc8b0ea05f146400a81fea05b1b1c36786cb1c7e1ac475383b1011a0f942c2502580f640927bccf79039940ae2d48584874f013c1d3502980f60242813c5f9087e1752812c6cf0d620242811c36d06de408607485cb05b93a3672c808c959300f4562c537072d2ae601e839688cf0bdc2334a758b82034c74682f908cf03cc79785d480cf19843278371158a019c2338ac90b6616ac55c446780ce1984327837106d623843dd82ad0b6624b2033c46700ce01cc11b4a1b925a0aa447649e980e61f12233ca1b1592119c53a80670cc2067c327818d046227a40628ac50b6602dc2d587c4a03f148c73a501d8662248280dc77b1f3e024280cc0790121405e03c9015816e0232807c3110ad608fa72cc6ad0d952b063508abd8d9e1c141c64ab991da0aa43e24aaf82f20594403c809100e0ccc409446f8bf224f2233c0670386119c11a42c985921b12233c467084611bc5624a4f8d9238c43658ea70a5209b42d58aae88df403c0338201025e293c237802d156b03cc72c86a0955f1614285855c88cf2b14807806704020c2c49e901513d2008c35086c70d9e38f435e8ac500ce0c2c49e901513d217e455e8133149e11bc0798445086a2b0455c8467092a13ec55a446788ce11c4557854100860e7a55acac9158a19843278ab50b6216a449d5015827617e455e46e7805a1b9a809c5411dcd403e03381c30465395e327865d0c11) (q (ReplayFast.packedGroup 6 0x29bc5c586b904ce2a745c18ae70ef620b40bf8833069e39042d9862d11aa0fec4b689c90556242a46ac96b137a0aac48448338c5a10b446a482d928a130c5378b8b0d722a745c18ae70ef600e440686550c9a065c27584ef105a2c6c081801901ba0edc195851506b63d740ed482d8c6605a441683fb10651dee57280fd0ef62c6c319816910251dee07e842304ce15ac326877b0ebe1d9c71c8705047e3b541878b3106b63d747674ae7953a19543268638953b130c5378b8b128a2b94133856b101a2a740bb8ae70c4614ac1de858916621d9c21887051da92b9e4a28ae50ad613a427684eb09de1374211845b08ae2cc45bd852d1daa11a42df86fd168a1b1429d83a0953b2e2c4a28ae504ce15ac58d8a9d15ce108c22d8b311daa3aa471b4ae7928a2b9413380790ad613a427584dd077a058c598802b01221acc3b48e36953b1954326863a8d732a740148b8b04f214bc4a28ae500f215ac35c86a90d661ac471c87690d9e08f42c282a70391251627584ef0e6b02142bc83b68d7300a42618a6f171609e482086b916621cd450680b907722d9239ac80d0262251235cc43100f215ac01482790a5e3b5437e87071c721b44573823c89872e2c01380d501da3ad474f8b31086a03c435c8735077a197c326818f032e13bc5c1817b0c5a130c1dc8b65103716c440d4e9f804e03542198e9f1da93ad60b38b83004e035421a8eb4928b25145bd4eb5877a3ad45984f2f9d162dc204ec4e5007e0e8a04dc09b013a13924e2c7510ba525162348944931b13b42758e7e928b2d14418c4ed09d613bc1d083a30a3200541db482f81e63cbc2eb480d901a3e245988a45105e108c5c5901507762d5c7ef8ed50e0e1acc01584e909de3e047f5480d905e13a42768b83101a29bc4a2898d106227060b38a44931b20bc0cb8f4e928b20bc0cb8f4f128a2e0a406cb8309da13ac07e880d1319251627684eb101b251425a880c931b03f45c186550c9a13a427684eb138220c425b8639138920be32f864d09d213b42758ff3205a2e0c41789c120623a2c5b8849908562d5c59883b9131940c62228a6e905f13b45c184b109d612ec417818f032e05ec745842d16e140b67c48b311fe6111c5378e8b16e2109c5bd90151fbe04c40d084e9031e13bc06283f6a02b197c326898c9f13197c32683bf131b2d942d8898d1f113fce276897e9fd709cc54f4fdf8cbe19342d946a38d5a1a8a7c4c4e909da262a4c6c4ed09de3e24276898c9f130f844ba4f81816a0fda74ec28903d13a6627684eb0b7a16fc51d8e9781be1082511c4ed09d6034406a80d31476288c2e584209d1713b427580df083528962af8a2500c539de51883a9143939b602783a289ab19e426a8ff29cb715a4519c52d146538ce1f88f889c5b06e41848e5490373fac40d46098cfa18225c4c30105dd2e1606985c101e63a2c1664b819f5e157a5b3c2271d2d2d8e292902696b30c3c1294b55808e07a25a3c50f08152d0e03d856920592b5613a8ad4966f396c7624b1d881200241cf4b119c5640aa573c2a503912b8e13a81cc95ab059472d81cc9583094428c81fa957b148c4fa8f9503912a7e03d808c951301ec71649fd93fa05943b986bd1cc908fe2b58267047d29f617381fc83d7150c0f54a799d963b12525c5ef1fbd1b8601881cc8daf091c0ad8322858707a416186e10dad291e29985c103960b2c06786c694872b44144806683c3019c1b6837103c6078436184e50ace01dc12a4a25855a07a250fc56b0b11285e03386570c9e0dbc1b8862f0c7623bc36d81e3122d284e3a88764941f14c479a4a018932102a34ec69d0e0d119e5008467142d277e50787670b11119e1b6836f05aa0b5c28e8371003209542de80d113f2415403389df142628ac50f8289088e00bc1b7837106d6237423388e093bf27e4509836d06de0b5416b851d06e2006412a85bd154e291c82a8a2b088e019c5128a1f046215ac4ef8a430eda150c73d4a399c4e07a2500c533145627e45099023147200c45258a0094e315ac2c24a4b8406019a519c38f145f3aa42c24a0f8e0a399a500c1cb086a035476549fd886a16fc74e49f986da0dbc7e845d58bf617523e4c433071d1a4613c81c8898315ac3bd41f980f612641d941c789821612033c9f9038e07e43e4852900ce40c43488a01039227f43658ea720da15ac2b48ad5207a2cda500c7c9043607e24fec7c90a821a444fc81c703f214a481c81c893eb15044f6c5a90abd1a46523806720622d1c4fc8691038e07e43e485290cc2067c327818d0b66086c0e486cf0d921ac471889ed16ce0ee41df83dd16b22e1403d808d012202d405b8167141e29c4098850107ed27b62a08a0a8d23071c0fc87c90a52019c34889ed140227d4804820103921b2c75389fc941716bc2af4a018f92019c8188b1d03f214a411081c920ae1b3a4f6c691038e07e43e485291d2a07e43e4852915791a460e381f90f9214a40338a010d2240241008ac08d23071c500806704ae41640fc87c90a520e3434889ed04c6283a348c7070da2019c12b905903f21f2481882210d222b541318e6c9403019c83281f8838f071c4fcc1f904da2b9a0e3c0670f9207e42948a01201208044fc81c6940307e4011802913bd27e60fc80290f921b2c75389f9148d27f60fc87c90a522ccc73a856b0ad2) (ReplayFast.packedGroup 6 0xeb63eb83b2873b26bc220852500560e3c38187510dfa38f44ea84ed09be13ac24c849b14c639fc52a85c1134a17d42fb86c50ada0eb43a7872d105211ac2368045073920a627484ed09de269c25a8828935f13b427785430a8229441d48a5c934b17042e9862d14e520ae5358a5b0882027432684e90cb613ac533860308ca17e441589b292ef027432684e90cb625dc53386030bf226564d18994905726e425a882a9347209425a899a932b13ac4ca49778a4a25ac53185bf134629742a08976934713b427783a10a7625de31587d78ad229ca063c1a1031e13ac530897714ba25b44f180c70fad25de27584ef079625da4b5c4ed09d6242e22589b0820f004c1cb4005800a0f14485896b106620b404e864d0cb6180c08389a30caa193427484eb087226cc4dc84b30c7226fa4d1c4231211041e26f89db16da268c083496b800a0f14485882d013a25ac29285f916da16fc04e89af0e4a150c4d247d781721f5a4d7c541134b18ac4d1c56916fd25ce2fd85f9161525ae2f984e909da116424a490b813a25ac48585fb0bf22c140998b5092d7193432d900a921720b45a6842d121313a427589951336261425a80fd104920ce22c880c8e2f13b427785430a822acc1d48b388e2b143c2858b1c8c5707e438b869a8c4f13b427785430a82101655683a9163d041e21684990b7e14940fc87150e2e1d44393869b0ba61014205853d0a7e1504313862b020e3e12392c4ed09de2afc1d48b3e88bb00ac29384e909d614342a185410e4a110422e838f136626e438184b313891c9601584ed09de3a2c211838f0e061d442e9862d0e1b2b2c1d48b48880313b42758e96800b027427684eb0a4a100421180050e1a2cb43928b6f1cfe0e4457c8b770b8217e479c472588020274002870d07f21174596852508460e3c37f8e310e4a17ec0998b0c8e4b02743bf85250ac204c41138a088e1b0274292864d0cb620b422c8b6f0c062ddc2fc877f09da13bc386846916820ea44b68ac31412010410a8ef68e1b13b44c7400588461dfc00080050056007c5968a09105a11644b68b6f16ee2d042df84690e191006200801d005600a45968ac5153110067458b6f0b7e02743bf852516a601ec32684ed0cb613ac5c38569101a180c5bb84290bf226b44d9840108d21b0c392800c901b193432d89088eff13b427785430a821dde56183a916811c965a0803f09da13bc1d146e19c62156a300c0dd05b5130e1188ef0889b14d43704443806a07721ffc4ed09d6113c1f2c41b0832005c28d86e287371ddc3004391889a3a2a04ec4c316ae2e2c2b4839b166202745c183e516e2126421583ff0b7e102c005800507663a0c1c843ff8ad21c9439387130e060ecc001839087cb02745c18b8b07362cc427684eb1cfe2bf41f28a6f005e110c06983910e0e1afc4e080f087cb13b4275809d17062e2c1cd8b310a5a3a2c07c8423084216f431683890e061d442eb409d89862d5c04e807b148902763bf87070d7e0e6c598809d14de00bc1f2842307fe20cc23043ff87362cc4017877f0e0e1afc1f2842309da13ac73f896b15f902762618b57171615a41cd8b310efe1bf471f83b307ca14b4406845108ae2dc45bd840107fe11a404e8b45004a1b14506853b0fc7013c371477f87ca108c5c5839b166214b41c446d98dfa0e221f2cb8b09862d5c1cd8b310ad2203427484eb148a01ec01583e509ba058c36c844714de3a2c0bb8b7116360fec13d8e5307651b6627484eb07ca13740b1839b1662291401584c316ae01ec5c584ed07221c1c35f86b3012209ec58d817714de3a7c0788b7101a2106a1f2c39b1662291401584c316ae2e2c29685690c460f941c887011d4e09cc2c443e5888e10c47978a6e87371dfc1df865f0c9a16c45b2839b16e2203448583fb0db2130c5ab81a109d2063c2778973134a26dc1e583e5168a268c3f149738cbe19342d88b6507362dc4406890b07f61b642618b570342063c4b983cb07c20f8c5a287e5134725b4063497389de25ca485c77f0db20e6c5b8864d0cb6242c21a842914de24245bd490b877e13bc27589a309d226bc32f864d16ca16c4485477f8db20e6c5b88b8b09862d5c32a864d09d62e0c31c842d093218b44da46d98efe0e6c5b88b8b09862d5c40686550c9a13a432d84eb16f6180c36c845b170618e424c862d1396120c4e3477f87362dc42618b571716195432684eb08aa2e0c31c84990c5a265a36cc39b16e220340ce818f16f604fc234896d16890e6e5c5852b09862d5c2b4880d033a13b40c784eb1cfe20b457e8a6f0b82034c54e8423089e112c5c1813f0efe25b43b78773168a38fc36286bd07361b640794a9d89da13ac4d8c41b0832004c28b839692db13b42778e6c92d7034c079490b87c226c2484c13311ab181478d409d89de13b44068469013a2d12419c44920d22dc2416c4531d151ae62258f1c8987251457284c316e21ae45378e8b08a6108c2288b31170614c4522802b071e1c047538b8b0983099c260477b8a3a108235ccb8b148a009c4a28ae500f2099c2b586b916620ef45c1816720351ae6522802709da13ac2618b711cfe2bf406984ef0ef60edc00c86b908351dee522802709da13ac2618b711cfe2bf4069851d08321ae621186bb1da9130e522894515ca203432f81a10c9a063c0cb84eb0986)))) (q (q (ReplayFast.packedGroup 6 0x1c0c3a88401097f18b42e944018b7a10042df8ada88bb0b0c04e845d0b7a10042aa445d8d5a13c4161809d0a46193432d86030db612fc22e877e897f15ac25f86c516ee1bf421d8ed48db715ac13385230c4e2cb431686da8dc7148c0158e7c8d5b0b0c04e83910aa912fe015856b04ce1d2436286db0d5a1bf480c84bf1da915562b585230aaa0ffc3bf8b6f08621a6e2df8e7b1da915562b582670a462ca4313869b165913c6161809d0a46251427883910aaa2b4c5948627165a099c2b5869b8c5a16c62df86da8aab25142aa85618bf604cc566455584ce00ac1c883ff16de16fc1fd44f1928a02742fc8adf16562ddc1ffc44109823aa476a43fb8ad6148c1c686fd0e021b1475385550b090b0e32d864d05861164301865508b618e44a2809d09d20fec5708adf0c5a17e44e883b909e22b621fdc2c308b6116429b882d013a0ffc2fc83fb16d90ffe32d864d08b2180c32a845b0c72027432f85b307720684274818f09de032c4d48b610c5a16ac4e943fb8b7e15ac13385230bf225cc5bb90350c5a2afc2a186da858714dc01c839680030274292809d07f600144a28ae9018e2a841ff80010056007c59a8a1107722da47678201045a2b2c12e80bb0b5e0a2416143ff813a001453980c71542197c32683ff071a2cd41dc85b107722da44a28ecf040215843ad86b10a6e2ba401c84e909de077412b9041016a1f4a1ffcaa10dfe38c41ff83b916d215842b6c2011d9d15861fd8a0a87ff1bfc7188a7315420fec59a83ff0ac21fa42fd8b7f02662c4a1ffc6fd07fe2dcc1fd84eb09de16fc21886c50ace0edc00a86fd0e4238f401c820103b6144c3718b490e2a11a45bf8131026628441148b1287ff00e41fd882d0722100459a8b7f0a2e149c015838d0dfe17e471885610402076a1fdc4ed09de150c2a0870c838712d44e740c7813a15b43658ea704d614a40028945018e294c1fd8a72818f25140e182810cbe19342d9809d0ada1b2c75386cf0e0a1ac413580290a52031c34d8b8715d2410405d80b716d228441dc813107fe2dfc21b838e8d3713a427585ab1cea161c46c88d70ad612cc57043ff966a2b4c1fdc56b1ce9031e32f864d0b6602742b686cf0e0a086c014852908d6031c211845b08ae0e3c59a8b2b0bf2293a063c3bd0ada1b3c38280290a520eec1c683fb1651001604e8005018e0ffc294802904d615b436786b10e0a1a6c5ad807b011a02ec5b483bf071a2cd234dc09d0a5200a4135856d0e1e1b24718821b0b561a6c38b855d0bf220345a8470f8d9e1c14211845b071e2c8c59a869b8ad201ec235869b0846116c387456d805214a41358e9487ff001406383ff0ad90fee0d0818f164a032c2d783fa87ff027432f864d0b6620a400f802b003a11ac46983ff169a2ca4502896d077e2cf43888b5c87ff06840c787d708b60ffc1df80cb12ee2d7a3ebc52300562c8c313856904e61f5a1ffc523003e000427484ed08b625ec54789e70ad216ac139896d1cea2a2c2a083fe92f7007456243ff88d20ffc4e149778b520fee05d84ed09d60fea469caa1166a20ae22d8ac48adb0014063846b013a197c326865b0ada16cc5b985bf10522dfc30185f9085220ac59a845b077e26ec2d78b68905717e42928f389053115c40647e989da13bc2fc8ee72026150c38647e79f620242396c527016e3ed22b6c65f0c9a16cc04e8523000a031c235872d04e615b45a68717151e16fc2d587e7077e2c8c21888d3071e1bf438086c51d4e15ac2c38ad70c5e09f458b47e7834213b40c784eb1696032c05d83fa8adb0274291846b0fd21f9c01d846b077e2b142b647e78ad20274291838d0fcd1fa62b4807b0b1313a427587070e021acc2c4472d813a0014063842308b6115c3f482730e591fa6291850b0ad22c8c5a885ab1daa17e4370c6e10dfd1cb600280c708b6108c04e85230e5a2c8c2d58a2f1da91cb600280c708b6108c04e846b0e5a148c3f3cb290c4e1f5e2df87479c5639d2396c5ab1cb51c3e36386cf0e0a0e3c59486270de316fc36245818ebe38fc544456d813a148c32f864d152216c475e85810ada1d7c71f8a89079625b4545469b89d213ac36786cb0d62162675380910b121a660b1862309b917d62a18041042a07a21fdc7e50fd20fec3f3458180f6148c75e8f9f0d3115b629184e909da27fc5028a0300f615a42d48ebd0ebe1d9c71f86b115120ecc54f83e3136e0fec4e1449b8a521c3a235c4511d15100e2a18541075b29dc1d48a8a818f001452f80c7075a296c015809d0a4e0e343808ea714e615a483043ad877e0eb21ffc75f0ec238f4718839f0906156a1d6c09d0cbe19342778a61079629cc2d885a912f5031e52f8005013a297406383ad14b629cc27784ed075229444b689e30082085400f83ff14c601ec4d785230ad2100c3a989ed077e2982201c4e508061b121fec9af08aa299c2df85f90e8d0eb60028a5f018e02744d78527005611ac1c6870514e615a434d85bd0832298c1fe83ac88d7297c21187d714e60eb604e89af0056149c1c787050d361c0475386ff1c6216ac2c085cf0ab5031e04e8a5d00f625b44f1801f018e296c293838d0dfa38fc1d640c7877e031a1cec6f107a1001604e818f032e00145358a5f02f625dc4158a6b14b61104292802b071e1bf471f807b031e065c0bd847d073a) (q (ReplayFast.packedGroup 6 0x2b0c21288310d6e2acc3908a0085cb16c41d680c7086e03b40ce818f05c9109616180f102ce1092202c4050c1e108c2fb460f8b620eb4063860f1592111c202460f8b620eb456484050bef10dc260876d0dfe38c40328b670b490f9627684eb07c90eb627684ef075916c621b84c100ca1694011852916ce09b43ae86d10935169627684ef0e1916261a6863c880b13b427784048aaf0374081453f8746003c1cb42c381aa034c29f85a70b960b0a29fc4ed09d6034406a84210b4d10de237896d086d11be27684eb0b7e17042d38e7f058510de2c4864d0cb610dc2378a8b005a149410d81cb0d9a1d44813813b0e4911be558846f0a2614f61168ef088df193432d846f0586191421bd049086d11be23784370c9a196c824446f8fc62ac420082c502763ca4237453b8436291a170c19d031e0b8406344bf802e0b62170c0ed027d0b0e27684ef0b6101962a0854300ca12fc392813b09821a842a08543097e1c9417086270a0e13b427580210a760b0c20186cf0d7a14f448585a68a7b035421a80f28a77150c2a0806505c2189c29d845d156208ac76744038442072a170c5a5088e1694017869b058615042a180650a7e14f4283850d0a7613b42778f390bee155c201802f071e1c0c3a885d705e61a9427684df09de0ea4115860f0e9a1b9479a8aef05c20b9c42c460f845613ac30788628d4b13b427789d90752275a34dc5070a1a1a6a350c13300091a6e79c838f0aae3dea25fc47d097d19164b68ab1045e013453e45d5805a03ca032c5410a8601942c445b195de0ea45524065833a063c03284f181da0502032c06509e216922d3c4ed09de2aec1d48b3c8b4b150c2a0858980021092278c0ed1e0d0196032898d0a8225b459e8131135e10d427880d50a8610dc07986bd0ee6141c28685d48aab193432d88d489e313c401682c289e3150c2a080c7004e1092032c5430a8214ec0ce865b05da01944d78555156213c40168021058627ec2b0c22d1dfd155629d845c89e301944d7819d0cb60bb42a085430a761934783896d15622bbc77f8201045a0b0c55a842311a901960ce865b05da150c2a084370a0e14ec07680c70586087c09884c10046072c36786a508ba2ac4032803f047207f2260c4ed09de27ec1d489ea897f15042a1864d0cb6180c237c46f0e49117627684ef074110de27684ef16060ea4554442b84421a82212c4ed09de39da201c3a1156110061178efe87fb389c34f43fb841208844f542c389da13bc20141c3843602720b5c52900620e3438386d104364112063c0c70002027450a8a490a4605ac5188e990586115c51f85f90b56070a161c09d02d628c41fd846b14761934276865b0266180c51f85f908d210a44d6416b87f6292404e84ef09da0ea450e83fd0a4611ac51d80391d320b0c0b5876f0802174c2fc8133147d100627484eb0c4618bc26e817714510ff6291842308b628b474c86d902d7150c291816a87f70274326865b2092289a161c431158a28b20e1c54108d628ec2118457147e11a42ad87531c7a1c8438a86c4834b17ec44e416b829628844a28a350ad21b120a5c523206d031e32a864d0c7200040638a410c5a2922063c0050002027432f864d0b66052c0638a40829713ac0a589c8818f052c27489cf018e12c407e89bc829716ac52440c7838620d2002ca15000300144a2809d0002148c0a589af14a615ac0b58a67018e0694211844908aa298c34d8a5a834b25145298523077a296c015845c818f052c0b58a67018e2934002894514a6000404e8a6b034a0ffc2608a5b0ece14dc1dc8f1d0d6229843a189e2834b29ac4d785230ad6099c1ff862d14b6112c2d88a6282d7031c0a58a4d0002001404e864d09d2063c0cb865b08fa180c2fc816b14d605ec4ca416b88fa2514529856b135e148c0b581a5089e298c2b683fc834b108c27684eb14b6118476a8e7f0dfa279452a416b928a294c29183bd14b600ac21b843b071d052e00080c7000a251404e814b14f605ac54c83ff150e20b454981a5152e109429185f90b7e130450984be834b02744a28a7b02d62a641ff8833150d05ae4a28a7b0ad6099c29183bd150e00ac1c687011d4e0eec8158a90829702740008523000a2514161840109e2155404e800500020b0c20084f1085611ac4a2814b02d6109c56d416b8a4600ac1c686ff1c621c0c3a885f90ba605ac285857d0ab505ae291802b071a1c0475386ff1c6200e44a285f907762b642d4902b0aca095c757414b813a0004291802b000a0b0c200842b071a1c0475387070d661bf471c84f108fa12bc32684df0cb613ac03c82670ad60fec11f808d1d5640642c286c50c060d9c187895502960cdc0d285a50b4e14fc0b586c10c8913c6235850f0ac216fc291802b071a1c04753894515b6099c81583bb16b910ae2358945085615842df8adb09e22db22b0c46b0b7e2ca2215c523128a10ac2aacad30c4e099c2b58b1107762c92215c9450aaa2b7c2b0842a8aab11ac291856b09e22db42188ed50dfa1b142a185410e4913c6015852308ae11761c684378ad6099c03c802b0b1110ae2918adf08ae11ac56d84e909d610c476a87030ea2174c311862f09ba05dc567440185860274291894509e211745708ad308022b7c1c88adb08563b5438187510b7e12fa200cad300562b842918437071a) (ReplayFast.packedGroup 6 0x3d40058090913b0294444c1b1018918d628986530c961cec31d86348e7733a460685ab1092089c5d58f57050e0a34666856b0d2e38a480f46358a6e391431a85ab1092236c1138eb317ae2e5439d8ba100560eec2238e5b17b118d67228dc31936111c31a8863844e21667598be09087034c16546359096210c42c84cd09b2131c42387f3108a06a431a48599936311c0c08ddd02ce1fca41ac84b0fe60cf441e483399d232e42d5820f109120c619284bf85ce12fc53e4829857a2302406c2bb11851cee3168bdc84b7096c39d8829101a20b62d588b4905308bc11580c9175a33ec60780b70b561eaa3ffc8db117e1ffc1998f331185203610085211a9633ec2a18537046237945f787e3804a1f5e35280410dfa1c1c37f8e270d4e38c4512472f9f5e1cba12dc25b0e771cec138826f18a5096e12d86530c9620e41078d4b1a5e1e362d5863b103d096e28a85130f1a096c3d2c28d03f60054128478d8a2a144c329864b0f4a089c3eb83250c761e323ebc6530cbe192c1738a7d0d22003c0ea8bac864b194c1928327051a020412847a5909216ac6298dcf19f614dc72283c71bca329c2238165108613643f9478d8a2a192c3f487d70fc60cdc406828d049d0cde1c18f330ffe0afc0de878d0f4a0cdc3d6480d901a16ac46d88bf0666230a406cd7d1ada0c4440688be8fc7089c6718bdb006a1f8a3ebc849109620ec3eb85ab1e66373c199883c903f18bc46d481b854e23323ffc7ff1fe2236a406c5ab057a416c6be47e98a2e144c1738a7d002e0b723f1c1d519c5096e3f1827104b635b23f1cdcf04be358a3ebc7f31092212c41d85ab066e373a396c02b0e591f260148b368eff00a453c43ad80520eb23b7c02f0f911d7629189ec8e9f00ac1c6474d80522b523a1c52b13f91cbe2918b668c6b12cc31a4725805a2ad238dc3e31ff51c5e7f48fe28d234024781446f835211ba212c535084910be0148690879b10bc1e647158a4e3d12388c02b071d1c3e29189f48e1b14b4723426584ca403a384c0ad1735040626c81008df7135c31c469784ce1a5a0f9c6851ca9045e08b81f28937008c24d41eb842a07aa378c10f17111b6e0d48f8e8d9b19cc37d46c181da031a004c009158d1ab60c3819301951a962938e728d373fb410b8225175d1a5e03c856b047919ae01c81770205191606c81028c5717bc7e7462783663fba171c5db05c50f4627b871b07a1184e0aa84a88c1f015c1d145ff832206240bd4417802e045420b45f78ae20eda2e1c4d90996107a2d8c54b0749169e02981a283e707cc17745a584463fb22c0c2c1118115862208447196114ee2a181e889bf019c1048205161d130627780a7034511be25a84f4886f16e411a859503fd109e1a8866a838307043438500884b00c47bc44078c96194c31c44058cea180a201c1b70ee23e942758fc087f71a0471643e9837a032a165c5c105950f3606a8a0087970bfc0a043af9112120c44643ad84f22af21cfc885111a0f8444742c382620012022c22d00e9002600480448137403448a4009820e002455685270135061624c8b4703f100260c28abb00122afc03282c308aa2b0c29285bf073e28741dc8ab3159615a4315439f80122afc1618455158603b40c78197156e28740bd81670cbe193427484ef10362082161c52500122afc010864d09d213b432d8a1d092a009c2f98605061604ec76789eb14ee0fec77c4185820e002455f896b155a149c4b58aad01370fa45f8400980122ab41d6804580022872004c02108fa0194326865b0a4e0f2c0048005008a2aec745846b08462b0c30182c3121101162348427071e1bf471e87210e2a1bc2004c3cb0a4e00844eb806509d213b426f84ef020e0e3c37e87070e0638f439086bf0ea21cbc00483e9075e2aec2348409080e25d44c5839f0b86184c04d804501e2121c2ff814d0352061434b874f0e720f3427b43af89da13ac73f83ae87d313b427580d501a62aec73f8aa480130f2c0108527020e0e3c38386bf0dfa38f403284e909da13ac1f4898913160e7c25a800901e10fa61e580210a4e041c1c787070d7e13b42758469157639fc55280d3143a059c07843cb805e00c40638a76875f40cc55243ad88fa041c076864d09d213b40c781970cb613ac1d68ac3143a05ec0b3881d1042207c241860313450eb6010847d0c9a13b432d8603058626144c7844f08d22aea161c5f9157d041e161802d020e108c010806509da13ac2778447155a10d45948e7f0836106457680d10032146c2de851d076e2c8c1d689f7075e100416f853a875f193432d8605208e2c021d6c5290086100c3638e3d09ca1b141d78e908587041c21a82c3088e2a1a161c2c3088e108c27684eb155a2ca4115841b15461062172c51703b50b0e21180ed033a13b432d84eb088e2ab45948e7f08323c1c176851b0ac1041e21181070a2e14dc20c83e90042041c211851708320b941de83bf086a0b0a083c4231e3a041a161c52914762d345ae8b730796160475f41078846008427684eb0586041c1d6843514090eb60768b8d075a0fa621a8a92875b14a4110870907d21b2420142e5888a10d45b74107820e106a161c4231571008601085230b490086307840505ca1c9422585a708aa11bc2118437098216c41d680c7004203b476782c304563c1a161c2c31562))) (q (q (ReplayFast.packedGroup 6 0x15f42c08dcd0c5a376c62283bb1b9201ec6e0802b05222a7c35486b31c7e1c1c1d98ed5092e108c2188f051ba5023e28a85130cc2061c06284c1014a168203ec07d0c5e09c4329864b0c762342001c0930006023a03ec07d19cd096e012825a8f1b0ad415888728dff1a743d382bd0f211a7615f82c1107901f619b807c84b7018c73c8e7280fb194c325863b00fa18bc45b407d84b608c43258bdf00fa0e0c0de87a3016e311203ec8b50a6e096c11885ad11560aac16088d11b9a37045ef80250c5a376c03e87a30522061c28a85130cc2197c1f785a1051e392203ecd6507763724622807d1dba2a7a12dc25b066f09cc1388c4484b720ec12d833710720af445a425b8c960e0c0de825b0c5e1a7446d425b8a6e37043258383037a1bfc6b286351a66075401a8c4517be083412d46ff9076326473387070d6600bc0ea8035188a405c5ef469d90960afc3d643378a6e230c462883d0b5a0afc31782919b8232646e6862d005e399c6ed870707761acc6228a9f1b91069601f8ddf034a192c1bf8dbf06ea0a4445541a5807e377c0d283371a1115960528292866f194c325863b052208c45fc88b5066e22ac15582c1114222dc37f87a2866f192c1c181bd18ba02dc3d141a5807e377c0d2829184de31720d2c03f1bbe3424329864b0c7622d441c82bd034a355c1068eb317f1069641c864b0c6a0a446b887e9066e22ec1888d84807f1a7401f882d0b9e192c12f82710b560dfc2908537034a1e3449682b5053a23b42b289e9046d1596100822d051a2f1c6b085fb0aca1d6c38286a4834b196432586050b561e3411281a48f1b09c41398c2c8e770aa4453469d915a00fc32586530c760dfc39d869d056e248a39dc6590c96181439d4783851a168239dd0471b1d1bfe0c180a51156031419e81b10ff5061e0c3819301891aae01280410bea0ff4031425b816e1e4206dc1b102f100fe01f825b01b61aac10085210a6e08ac118872d04e609c437f40db8b5e036c355c5cf0e590c9602783a481b70bcc29086530c9614dc118863b01b61a7445a425b807e096c19286ab04e21cb62d788b48d57173c2d785131092083c39d8cb8864b16bc329864b0c760c94138881e864b0c9413986ab0e5a083c60c472d84e614dc2908eb30dfd1aae31a8c24864b16bc42482271d660f7c0648b9501761eaa12dc5af04b6173c67486530c9621241078227199618ec41a425b8b5e194c325863b04b61a74329864b0c7621243ff820f044e0a4446a42cd8b82034c16642918a2e14543298635064a0ca417380e505b1096e2d7886310fd00fe12d8291007e1aac13982710b9e08042908537045608c437fcc3f18321cb45ca46ab84b600fc14885cf04020bcc29086530c9614dc11582310c76036c137869d1896308c3c18b988d3b252419d833f10223ccc49646958b3e16c206dc2011b86036c3968be0807f0a44416803e8c7f00ac2bfcb81071900fe2bf82010a4200fc60a863f07760efc67a8ced00f600ac42c8ccb046a150c3c68cf1008e0e3437e87070dfe389c3598e310a761a54046463f8afe00fc60a86530c9618fc68381690d3a08d43188801025e060234ec1690a2a144c1178bb1016e007c04986a90d6638e438386a519da0ee467a86310f4a1eb41eac3ef0b4100fe10086530c9614dc11582310c760f541dd803f1a7e312c5f48de3016e007c02086aa807f0eec290869d0e5a2e645f6802b00f620c401f88b4906314843a7403f8dfa1c1c71386b3011a0ab429d803f008e2fac3f1c3d70b611cb62a187e28d3b308c6a2883117890f5628a8513078a0f542d082870e5a1a746258be91bea02dc0b486310f5a2274400469d90661a9434e85f4906720cc45b48598a2a144c1178bb10d4a1bf471c8e3d0f4a16841e483d71d2233c23d2c287051a01f466947838082009435286fd0e0e389c35385f5055a018a396cd550c6223422bfc82d188e33a429b82310afe370c5f083bb0e5a01ec6e5457f84020bcc2908dc319d2377411880db17c2150c22086a500821bf437f905f1c4e38c434a87a485230a442bf85cf8b9e09c41378c148b9f30341398ce88aff14dc41d857f04e209bc3c18c4b180a18d47338c230dfa083c71388d70bea14ec5cc80470f1a313a2bfc83b0a6e15fc107822710b209cc6128635183115fe329864b0c76148446b89090b5609cc44f8855184a30fc600857f051a399c60c86fd0dfe150c718855d0b9e1b12484cc471b86326c6b38e670c6a1bf469a8e270f49235e28a8513050e0a7c15085a107de1e723d2c5f50a762f840238dc70f1b0f5c36946358a2a144c3d242918ca6192c148863511ae20fc107878d19952366382874e91af194c325863b107e083c11388d50b56207a46aceb3178920ee01c81d4906718c45fb4635852220cc41f820f044e3acc5dc42918ca6192c31a863b052120c603d872c8523235428b85150a26192c1488227106a16ac41887fe906b1454289864b176201347ab8a7d051a0c9466b8cd30ffe0cdc18882bd11750a4646a85150a2621242d58c1510762ec405b879107de16841488183018a06c441a483b8a2a144c0268f5714fa0a341928cd719a60c4441d48d58a2a144c329864b0a6e3914759863b1072089c46a85ab0ffe0c9453e800f03a923565cc8be9174a00ac2238e6702ca1c1c35f86b311a7) (ReplayFast.packedGroup 6 0x50a4d8c51b0a3a16824d7c4db080d1bce36685d90e961bca4cac199019523661fa80c8918f08e47cc8f768e6f044424a472b87de032a339cf5d0ee911b60d6867305ee120c27c846d0e791a6e244869a8bbb23244678481118d0bf60f7805a83db0bf47de81ed0e6d11b62ee81090ca6196439586e508d9227e7638db6906b31d41018c648deb20d410d889e88db11b437a83f9058a173244fc2031a9d1a6e2078ed68b4b0e641e844c98b4a1a6a14ec4c9053a2362264c8f1053e1f2a12cc259113d0a6e0aa841e807f265401f829b0992203614f829d0f951326406803e89571324255480d8536230415487a8807f00fc7bf880d053600fc4d4c59911b31ec415a88f0901b00fc2cc88a48537203446c829b056200fc2cc87b1132b3dfc01f497582223efa46cc03f1ee6203446c829f1efe1e6246cc59910a1235608884891f8d203601f85991ee63dfc40648a780fe094212cc26d1ada096467d44378ba2217a066c0cd014610da451c8a3055e0a6c47848a390a20a7443748598436080c5e143d787ae0c9411a47af8f5e33e41018d4890973d5c7a447af8436083c66047a7844e083410c8cc884bb385c12e47a18bb61d2a3c8c84b0f221e84157829b0f5d1e863d382a30f411e4642587910f260a743cb484b90960ac415d82a51145212e82782b5053e213a41ec7b105361e6240fc11b05e120363d18839054a22823ffcf2109ed0ace3ff82b3101919a646c883f054e229227ac669097213d23d5c5430ab91cee25e833d0af90ade3398ee30d99024e15b80930f561cec46146df935220f436f88c30546229a3d2c7a503451ad61ba8ee487ab0c840d1403f8d6a00fc03983d48b0303940d143d5807e1ad47b885150b02144c1ea86b48b031ad428a85130b01126e011849b0086160a3f4c11b05dd1eb651c86c68d6b216401f46358062417205fc6b5017d023e2a48b54807f1fa4047803e8beb192c4ca408f837a25d41f781bd011e192c1c183370a2a144c40f85a087fb0394425437787fa17d20d3c1a7067a0dda01fc03f11aa080c31a87ad119926b626c8f4e935320f436f884891ab235c46a49a7837e0fcc06549a587c2211a4d1c029208239640e449958706207c19b49899ce20eca46ac7ad10911fa601f88d504061fa431ac26d1c2e09ac31a8c228fd3233446a82b30fd123564068866905b09b41358c468def123c37b480d91aa20fa3bac863105a21243d582a5114d1bfe3ba86ff109220343d54695874a02b414945639212016434a403f8c9600fc7ae803f0ac601cc4bdc78d115900fe01f864b1c9a200234ec225041633222b1c03f115a192c726869d0f190ade2b182b705720a843d748d19c2636ac2d58da8916b01540fe483190622f541078bb69063089c1068d2684bb22d412e403f906200fc03988d092eb14542898f4b12e925de124835891a300fc42cc8ad0c963d743c6c8d110b1141661482f0807f00fc41888ad0a0a200440f89548a0b20c42828973115a1dd4431859f02761e32431c86305720a8415987928f1b0fdc0e083bf0a711dd63c68775056e0ae43cb45058a2a00fc41885051002207c1bc851312eb3d342d0480191ae22b2282c83112e62004456878d10c6167c46287d3027614124b9c2311d65242e48582b7054223c241ec83d056e0a84159884e92ab236448ac87f053623fa46cc2a10566214246bc8d711b1242e47f829d12c120f641e8873053a2152484c05903f5236e7438ba691b321fc157896091af0acc15b886e84bb334c12e8c1491ab0ae43cc48d185720adc3e548c599f609cc60748bb8a8617d471d855e916b09cc12f8c08913f33ec12f8cce8f4b064c3d2829290c7218c3ce829b0f69218e14f82b110a9212e18c82da9063227c45688311096218c28a851307aa212c7b88862913f22b4418884b0192218a2b1c5630f9e0a743da48638c963d7442cc7db056a2582425c69d106d20f6157829b11e920de3ed82b110fd1e363c687750f3920c601f88ad1062192c7ae803f115a20c415082b9056e1f2c7b888f08ac31584650483185660ae415b883106f2023c3cc48318d3a1e5a40fc379014a20c440f48359a02083c662482d905a0a9c15f87a090671314266841e8dbb1b740f4481f8cc2197c2b281230346020440f48318ca6197c32582ff0d21207e40f8564905b1e441568836900320b42d68800905b34242d78cfa905306b424b43d787ae01641d2481f8636166a400c5ab19f11ffe41f87e9857e1ea23d6c829107d1e9618d80810b351df6330865f05b20b5c18c80e103451bde26681c0868f0d1c16d46df8dbe0aac15e88368dbf20f415388a28d3b06dc047c08f0c2b066406245818b023a142d04581814a3cf22becca90efa1b3224bc6730dee1b321bacef500c50cde0de8e54834b185472f409381260ab415587a68127228c16087a080fb089c76c403f807e069419b864b007e069403e837f0126125c4618ce706ea337a1cdc39b09f1125e673864b00fa0dfc3298cdf06ea125c31d88c4892f337c1ba85ad19f2192c1bf85150a42144c3198d05077e0eec6758c1319e600ac24b82330afa0a1c15685a107de1e9a2bec8a3051a334434b88d90dbd125e34e883d153e082c15386a9199238e431a869719a10a460f686f08127192c329863b116a22dc325862f06fe22dc2d685370a2e)) (q (ReplayFast.packedGroup 6 0x1b344b7864b060219647b5810f0b2e1bc461483cf03123d74171866f1852164c4df8659022e165c329858d12520f5c14784830bb20eac169846d03490b8e15488e2851f145c0e889c7050106260d78355051d05363258f5d05a225bc03787a5020a0b4449e846f029a274415481ab0b2e19644728f1907c6062434d811111ce121441b849710060cb4171428f86ce0a0a0a6c14d051d0b8e3088282851f16542c981d10502240412a8367002a04d41474105812e1e94037865306963c3a04bc7a50b2e192c7ae8659012e0b4408282e306021bc47b58c290b6a0f3c1ef893d12de165c2c681ab06ca0f42236c15d09590f4633784e1125225c42418faa86cb06ac1b282a90cde138447488ef08da237a171c64b1eba0b444b7806f0c963d7404b81050cce074416887a505c624f41e8866f09c2165c3258f5d0b1a196449787a11e321ce434d89050972249a1e8c1d1055219644778f190ba21a6c47342e385a201bc3258f5d012e041433381d10f4a165c2ca859305c624f2082c7a500de19641e8830102090f463258f5d07a2257c16888fd07a31b3416880970f4a01bc37283d108df192c7ae892287a3165c15488f70b2e240c0d5866f0b1a196447285d10132239c1e88489100611e425e85a487a3194c2c68659035e0d247768153064e12bc3aa846f07a11b963258f5d12460b44366806f0f4a2744154859711d206242418f190e760d2447d46cd90320b42333c28505020d6c308c1af06cd11b624185d90c210f3e32c89bb08f50b4640687bc820b3dac1688117121a243c78c40978f4a165c2ca859300de192c7ae8111021e025c082893d029a0b8e171851e829b043c08681d1029a1e32171c58d12de138433781ab031224bc3d0892512521ce41f1848309f1062615488e911ca23741f1846c820b025c08781110c963d74406858d139e24f43e387bb0f720ccc082414d82460a3a082c7c30f8e1eec3e087b909c219bc3794097821e04443d285970b2a01bc3258f5d101a16340c482e3069205341e781cf04fa24541d58097020a2744497866707af25bc492892909061c6a082c06f0f4a194c171814d0b2a06241e7827d03220cac162806f05c60cb408240978fd625f404b43cf821e24020a6c06f05c60d2408781110c963d7440689cf079e1f0c3e3878f0f7605343e043cf901a1f72171c285039e255a0c4c7a50b2e01bc3258f5d101a16341798919039e07442da83df12ae0d2413e89150756062404b89b311b224e204bc7eb100a1fc43f08097079e1b6a082c7a50b6a0f7c08781050c963d74037893d12de19bc0d582e307ae13e2171c73d0e8a1b9437c82e30d9a24420c4c06f1232194c0e7895704fa043c0c4819903220cac3be87a50b6a0f7c088864b1eba203449e87c30f761f0423687b692af0a0c1238e1e9233048c086828e922b06440cc80871c3d243e0e8828086cf198432f857304aa0d9c03f81a2921b0b4418b89c7039e0a12482c1ab120a13da41bc2a9106e20a2482c3e312ad23ee0e882848fc31f8448282a912cd1fc648787f091ef0f8c47b48f9a0760a023f5c90d0fd51e8648887a112310f5e23e85970b2a19642da88f903a20f5c7e688fb0552245239dc2a910061cec47749718e3226a4497891907321d2c52585d912511e3611c8233009a1e32480c239046601ac0ff48198c963d74480480590320aa440240bf817e13da487c90f055225c21cdc66f0bb2120c1cd49d381d2107a4e8c2a905ee23724e7c7bb127a0bdc3db46358a6a18d22c5c1bb0b1526ce47c896f92be23f615488fc91f3121447c82a9122a26cc4ac48f9890a23ec4d988f89203258c1548900921b2434154896e9397272c83b8a1a93971f6c3e582ab0f612726263842108c10b4e32c82d31e3127061fa83c0901b01cc406492b81d2292a404c247010d0d9e04089c0834b2464495880906ce06924e3cc41137a2702408c811125927166dc85ab1b6d270e2088476926f24fc49c84b3126d27062b98254937f00440e78f5a937b006416d454b8a960e8230ac1890c29168628985a08beb20a42fa49bb80b216c2169c11705a526e61408285069209524d4c925013e238247dc48311f5251e141832704a9247e06e8ff6922b120c4ad45a18a2a168246cc923127e1cec405483d8a5a096a41bc33111bd20464088331123d203646c87a58c963d74555428f8cc2194c32f864b051d1e3633086530cbe192c406466986560d6a2fac947055623aa147c239046a0c04406406f80de17d43c68668851b198432f828d051e1e923c6c8ad0b320ace15988368f13039418c82d480a7014c1d2466980de17d44568789053e20f22fac06f0f1a168c45681b7122a17d433449158f1a06dc463866980de19a23c6c1b700de22b47bf89150f1a17d62fa88d6922b3dfc0db878d118f0294062478d915a01bc48a40cd814a1b7a037c06f115a192c7ae80cd0f19203677e81fe819b3dc4456806f0c963d74485406f80de192c7ae88ad1352192c7ae880d115901be01f88c70c9600fc2cc81b7060201cc1fa806f01990536241873a8213120c084814c80df077403780c8932b06244ca47898f620ac4428446f873211ea0d2c4e1034a11ba308c6111cbe13e20a6c4b5029a1e222cdc015015a166a4dbcd67184926d67f38fe49367196434d8f18918f01cc46347378e6e) (ReplayFast.packedGroup 6 0x1b7657c898d16dd102e2df840a8a1301e43d685090a0e1b7411e47ad83921eb4363850b1c7208f23d6c7ad0391203634285b282bb1cf4058855282b305740ac44ff837a0df20dfc4cd037e13fa0e2c1c5005a034c765480586120dfa0acc1590035200e12b803c8ff300ec22983968fe319f42f186028fc32d0c762478f89b61e3a338c0691de5171e2b483b2807b00f471744f78ce213da15bcef10a263d5a0d6c1ad056d0d1e1a8834700de171a022c035009a01122a9c0590aa51e760dd84fe8aa7154c1d24577863a15da33fc5991c9619fc14a47978b8e0b5a3c9c5d1127919fe05482528ce70fc42dc45e196162c240d145df8bc2177c28f4627837e1a1c72a461786061e1a2cfca9f1ca22a222b9c30b0465134e33a863889a3161c7cf8002845f134442a879d055221ca0dac4d30ae606d44d3822f1c661a1c339457389a61a1c313454b82da0a12281c2311d9d134e0da89a70a950fae769817a836b134c0c981b502f6140c1f5854b845e38cc4e5450389a606d41f984ff02620322268c4d105820aac3c944d1909e0ab43cb43eb838204cc1c2428d84aa40ec28a8397078908be14680f701f63cac146822f0242122c0da84d309a203ec1b884e91fb6068c0aa815102da140c12286f709aa0fac17e83b70ae60a1226acfb70532167c2a5422f836a134c30b84d1051a03ec07b822f09d2070428084d50c963cac33f81451c22051408683671f7625da33fc299023e1bdc7eb81ef0619185e33f84930a0113460da828d01f603dc26986170266134230bc22f09a606d430b8501028a192c7e44617851a048430b80fb01ee0dc40da84e91e563d1c14146f781f603dc1b88f2b0fc1185e14680fb01ee08bc1b881b509d2185c09081330dee075411b8f2b03de1f860d187c182a23e1a37bc28d0c2e04cc1c2822f1c6601bc72080a504721bfa30bc28d01f603dc26981b509a314043258f82851b13442cf81b509a605ec0a881550bee08bc2ff813d051a01bc0c98293050208ac2b9cecf07890a36268859f036a134c11785ff030238cc146857304fa169411a885c8a073bac129851513560f12268c4d3036a05ec0a98151032639040c0850309a10fae1f58fc48a07134c33c835504a6185c31c44d1836a134c0bd822f1da6123c24983db927a1fa449f422f89a606d41ed84d1091e1bdc07e8f4f0c9619e427f81810bfe064c0a9815502a20fac1f9814105323904117804d00ea0e543e0835887b70dc40da84e907b6047428181510152068a281c1b509a60f6c09885010c9603ec07b843780363cac026829887b7134c71981b5030205ec0c9815502a2053c1ed85030a020fac249813b0fc20d543f88e41048a0edc21b47f18bee10da2b0cf250ac110de1e280371e3a006c29b806b009a24f421b87c78f8e217221bc4370fd633241058cde886f10dc43447eb8406085c69347e182a2054c0c987e100de39021edc1b509a605ec0c989a702a205540a985ff0c960a64720804d07b613fc0a083eb045e01d401b87c11dd60f121edc64b091613f43f08fb7048a0f6c1db83c28fd3174449947e19dd6094c28a8f1d07890bf603582fc8f8f156449d47c1848a3f623dcc3011c1d1ede456833b92460cec49f47a78a36014a3d2c0750092013c1ed47a1809e01d23c7c3550c811e361a88f8c8f07135c3204505823618ac730873d0a091df632986470b651ad610c842e8977010c2d58523044e1ad2258c4b1112612cc44544b1897612c23a1c20b044a34ca379c52d0e9d164601387428ae715cc379458d8a6a163204fc591013d105e2f38416885f14bc217469b8bce1a6a3a2c5ef0fd11cf62a989088df314ac50b441b8e7a106c4cd847f131d158e0178a74843f1be410f82f905f6252a17ac54d0ac5087e4a682f512c50816102821f04263312102cd01040a353a20dc73d090a106a39ec981130a120c4bf42619a12098462e473b809e16c239bc1230345073e67b8d4718a235ac6fd85290412073a1f1c3e30e6e23fc15189608e6f0a9c15e88f08d9b1b34424471f85460af4483471b8e3e36da37cc86f11020bdc43546f38a9a1e0a378c5290086072a376cbc904262eca372cb9704262e4236dc6db17f2084c5e246db845208446ab46cd934a2102355c6151de5199e0db86118c2a04fa258c4b10ff117660238e4e8b4b1e9c42c88da8b2b214c43882ab111d087606a85310439164e63d84311901125e06a821d88662fc2103c207043a2ebc5d382131751087610e821f040a2f0a10ec49717a9081e1038229042208746644207840e32dc10a8cde840f08841038d268b1b14b42938d088b0714a429785351bed125e1048bb6890308543554479888e10d46c9446f8b82175a236c5bf0bad106e240898a87c7214443782ab10fd0f5e24a811108f50f46440887d090621ea1e7cda91a4208545e843ab910221e4242887c84c309846b841cb8046160c0e543679c3e05121b2c0430082307219cc2791ea10cd62e589d2865f15ac13380791f420232194c8c504da314c13588c485c7097445642d385a6205c4608335129d0b4e1698339066222f2169c7fd065e2052168c73702790a3e071841a839f09844d141a584860a020c4c24102a60d24194414d8db61bb418a411785c6248a082c1cf00e208e204bc7a51ed21e94037864b1eba025c0a6810505a2))))) (q (q (q (ReplayFast.packedGroup 6 0xf5615e87cc85d30ba41ea45e3893e13722c6c49f076d15de2bb837b0cc5160e2f189c2828f160c2c681468d1f0d3c774468b8576219a340c1af0dee0502339c7e5111e0aec4b4466b857e0b04438447f890a11fc44b453b84fa25ca12fc25f051215ac29d8007047918f631e820f0436332a31ecd090406355a318c2711d6d18a62fc8d108c4b135c23246178bc611da2f2c71f11e60a9c4b4459d8b3a0a9415187cc8b3b23cc15d87b28adf15bc65d820f19d515be10d82031a7915262a4821b0406350a2a4ccf3041e32fa2a3c20f182515162b78545054a0a8c3e745458f6a0aec47a44f7845a0762267c02b093b149c2a1857e88cf0f4c65b820f19bd10964e4846487a7086c3f540978b32025a10bc225042e34021cec0a505310d8e33b8f408663043c45a4269865a09a42e743118bde207a165c4cf0cf214020e1c01f03850b1e1e9855284cb179430b41e7860a3fe20f2c6811009078e0d484b509ee1ccc24e41e1802200d47ad40df81be1e7c160887481bf0af415f87d0811b28f45be808d152a09e401480df00ce0db41b88203085e1b1c3678e390d62026456e903b20522d3a046c08d049a078458c8a3d16fa00f413e8add00ce0a2434b8e390ebe095c0f1901f16f1037e5be8a3d01be2a54297836b06da078458c816306b6078c3118f5281bf0dac1b681e11632058c1ab827d147a2b7406f852316f1078e1b683710ad615a456e903b169d078619686570c9e18ec0f08a65065a0db40c6819506d62abc51e41e1811a093401d81e1152a20ac1b6832d0cae193c0c6819506d62dd431e8631124224bc198817f10250786299836d06de3f4457985c1065a195c327837116fa18ec51e862f124200a42ce81e3122e23bc16386c70da2078456e408d811a2df20f1c2651c721b1c76240df84ce019c1b6836b06b6188c50f875f1c7202661448696811b14b403389dd06da0d8c1b881e508622dac8118af30b82037c54a803103c62b7481d8b4f147a15a403d84bb1d8a09e47a986c70d9e18943148e3f0d8a1ac454485490a8e151404680990739078e06f8a95006207942188b6b20462bcc2e0852d00ce15ac13181cd0d8e38e406786c503c60b2c0058e6e83c7019c0f186971479037e51e81e5088e29942208b7508622dac06f84230cd62c64317902315e614b413d81e7169e40f456e8a1f1c5209920f3c1e5088e29942208b7508622dac06f84230cd62c6413d902315e617042b486f883cb14b41b6837103ca2b7481d8b4f0ad228f40158ed500f61bf438386bf062229942b4806703ce2bcc811906a83cf033c2e080d30d8a13940f382ca8623019c4fc8af30b821b142a18b7883cb0794188867283cb29942338ed5084a0794579446794ca0e1c2338a0f15e5109606983ff805e1aea188c425152a28f406f902315e60ffc7408b75062211443358b1883cb15ac296838700ce27e4811846714ca2dac01580791daa03542df86fd09ca38e436281e50d2d109613184248ce72dac2df843116f214b4033854302961b622ecc1b91e7d171634186728b73036408181211e8d16762998ae28a6b14d438841098cde04222c9c68506fd160605285651c82068c2ce88b4897714bc25d447988f2164a19ac335149514260bb8284811700a40e68e59011512ee01482790fc10ea6315873d0e890e461b886830b32198a136c36f022616042f282ec849f3e9c0bc424d849a290c59986610c9e0dc459785b30b5623b2126c24d04ae2ccc1b6837120762c842b48a2b049e28ac136837106da40ec5908b330ad2093412b84bb059109b6033820f165d093e542827d162a09b41278aea85bb009c0b28090859314bc0e3842e84db0db41b7902113f22c9c2c88a58849f170437c424d87220ea4155836d06e209b4127851d06de093400c82dd15d62ccc51582730ace019c330864f165e16cc2a1901f0a4622e445f82c90ebd0ea659983a9097716ac59743a986d62ccc51582730cc2193c2d988c287230dc45998a2b04e62282136cb3315a2290c12f8371114107ae019864502de39a2006c00d0cbe19341ef85b9020f0684274818f09de032c3e9400d96c20034596809d0a4e041c54c80c7005e0e3437e87070d661c0475383c51c72003459681071532031c017809d0a4e25140f58ae114822e1c34b9041055a29c20f5c94515c229041338b86801b02745c383b916a615a4520807b020e2a640328523018e1b74013800d141225b45a087ad0bb22b0c1168ece801b29040838a99018e009c36e8b870a4601941dc8b530ad201ec27684eb09de1ddc1368b4100420e841d1868b001a146c00b86d50d8610840f58b6f05be171416c8af884db29040838a99018e009c5c381c3816e12ea083c1c314820e44596810716a62e1c21786cb1d4e2514570856b0a5e09b41dc85850b5a2d82083c509148201ec1d48a0912da2d04014826d03921b3c00086dd0d1e011c35a810701391ad636e86e687232904014826d0a6a07243678705071e10ec223843116ee29ac1c88b6e89373ecc73943a9948209b410c80b707522d0424d809c8a1314bc5c343a984321ddc014826d09da13bc1d48ac30d6a2d4c4a28ae10512142235ac07b016e00a4136808d0d621b3c35a8b868eef13b4277804100861dda40ac4310e223cdc236426d84da2e1a36ec0d501a61b723d6c5c10b7e) (q (ReplayFast.packedGroup 6 0x1c663e983f716bd16f6248830c87ff0ffc73344198b7a16fc2e0841915e100060008a3e8e2b005403a40218082010c010468d890a3c5226fc4df0d191c467708fca88eb020409a873688e71cf4315411588e6045423a45c3835e3d3c07e85c28b4f132c0aa86f080af015c2d347058362136437ccfa702f515e6042857904a11bc60d8817a8dd706bc7848178815f02bc00d43d98e7a0f642a946e9809e1512239c4730c56179c16c431f863e0d6a36ac7290ecd1ad632c864b0c091a76316858680c314b4030468d80ce2a6c1098a80885310e421443b186e60ec22b3c1b90acd0bf605682fc8657055c1954619806239aa255c619095519c60868670856f08b415b439189d20e420d5c1a90ffd02fe0d580be8567095c159468784421bc20d9c1b31f4519e60db80c91f5a3e92195c2cf06550ebe44a83ae8ce72674335c821096e264a31bc6590c96180a2a2c03700e910a621d84291bd108be2a2822e87ab19cc33583d50f35185e1f980c88c1b06bc0bc45fb8a4e1c542a08e7a812f025c2d945d98cf60cda2e8c0731e3d170e0c881408b630c2c303459f850a0a041a18254879709e467243b187960ec22cbc4d70789163612b81dc83cb0d3c0f245778ca218ea2b3c2ff09ea0c5c1be434580de3c8a178c34505e113d60dc82ff021e1ad417643818c9211ea1a9c1b306a60e02262c64707050fd60888474868f37f42188dec85e3382c799409f991e325c24c8c92803b131400e809f0b1a0fd4178837112da013c1a3873f058a3c9c1d2818b0152153c27a8561907e14063cc82b510dd13d63428f9b0aee39521a3c347013d13ce0d78fda898b027c1a382f1003a027c2c6804f1e4e01d440680350a8e18f4139848b8f520aec46043f5993e0fb60ae8e4087970cf440343b1a03a201a1cfc3ed0aa50bc604f82f1068f154c1f685b485e3007404f82e9009e1cfc1628f27074a066403a854f006a0bc423b847d05c62172178c09f003a1cfc793804f074a0b140c58c9f04823d0433b868500ea00d401980130a36064c14282f106b50c4e40b8965029a253a178c5c302f5069e37481a685d33edc39f8e6c823719f47a0409f803a046c04f885c858b1cfc2d88298823700d43d080a5036e3bc4289872b0649027e00e809f0aa63a6c11d8fb71c3a046c1cf815d06e225b41d8813b026e3dac0d182e9029203940408fa5058a0bc43ed82bb12c10b1616284890916123409d847d1ff20d1c19683cb07ea13144cc81ab12a60c4c375874109ea267a262c7ed0ba21fba1fac2bf0fba17443ef43cb93060afc3ea43b1813e3edc70e811b073e00742a98e9b05ea05744b6804f08ee0fd403a83b1006606e41e543f586e206dc03681a301c6020421b43b1813e3edc70e811b073e11dc00e85531d3605741b8896d0762068c07180811f4a1a2a1d8c1b7026a1bfc7b582411851027e00e837112da013c39f83d31cda0e942d8851b0a9e0a5414c81930316029476f812f002600dc09d8ed7013e0fdc1d884cd08c90f26673820f19710ec639f809f07ee06d420f84c50382140436a867904820e9e1ad828485e30af415f87ca813f1ebc3e988330f390076027873d013e01d41fa82f110c61dd400e854483c31f6c15387b0803b00d42a3801d0c7a0a1414083a7068640ec28c81e10a920c9415f83c90b3d0bc62c6880d0b1a400439e809f009e01d401a83f50f220a142d182f103c3095c01a80370a8e18f40a3828103c240ec2b385190a921614192807b07621d7a178c09f0f221cf41fa804f00ea00d41e98123061a0e7c178831705010fd604f83f50db112c681d83c488e30d2479d43f5813e1e641fa858d10190fd643f82ad10a10e9e01a8285068607821cfc54f0bde0e9a1cccf7f07c50b8e1e9813b0de9078e734817a813f027c1f781e284ff056c40441e38b2e027e39e8e6d009e0e9428985190a9e027c06080a100da3fdc42e8ef107a604ec37c409f809e0e942a785b11cda3dfc39e896d013e0f8c289806d036e0dac7788e3507a61a34171836b084e09fc1bd8616813f013c1d2854f0a2639b408885b11efe01b40db83f512da0e641f1836b1c6a100c7d3868d0c6e078c23e8131027611c42448f1d0bb2199433d84dd073e027c44c889b0ba2223204fc4b1013d0e7e43f839f0b5e158204fc4f30e721c6434e84790ac217ec42b809f110d078e31b806d036e0dac71a8fa702920444201851b0a263b5c1fc80e30036107c04180cb07be078c30b860d1de209fc12e883e8c1b04441bd814108a2114c1e241e386d6109c33d81d70cc6183412e88490fe6211c0f188448c6f0dac0db86871d92122c28086170c6e198a30bc11100da06dc3318e350806188430b860a8df33b5c20a84111ebd1a76442809f10a5160e2448ed687eb0fec1fa83e288cf0fbc73643d387a61a7423343b19c7e0f241d843f587ea160a2a3c6f90406151a37ccc210436301a30bce350cc6056c31045838b06165e0538f588b07160c2468e6c8b1b165c39d4583836e013c4ca80cb014e028473683a50a2614642c680371e3a160c00d458d932a185c06580a1014e0f042c683c68dbb3bc414046d58daa1b7a36cc85b0f2a0aa442646d58dfe1b1e037839c868f19ec173834706fd1a2e361892d0d161f12361c6c30f760afc42d46c3857a0b043ca46bb89ba0f1a35ac6491ca9) (ReplayFast.packedGroup 6 0xa12288cdaf02ce30d2279c02700f615a480d40ef84f203ba278c2790ad20b22277c569131113b666d82031a450a8e3d887cb05461e62275c5690a5616fc7158eba81df01ec077431d850a0a041ad831d097513a63358869125e0af44a44499831e0084092845e881730a430f8e7e876b14ac2b484990b7e1d2428887130e4e102a13bc27704eb09d462c40879fee006c2108159076a021a25dc0230c720db41ad449781fa1c1223fcc0b19ba059c630447581961ab4236c0eb1fed11ae0db89950281117646788c90906232a226c15b0c15044e08980ea886706bc0348ff5004202847c3817a8857062c7ba441986de043c01043f986e204440d781a11c6a04f40388fa687db06dc052802087cb0c5c61443a5804600043f1405580aa014401043538a4a389217ac2f507da1cf2170c08102c106f6040802080af043c27a81bd06d602947918021010203947d240018002015a161c00108e90a3e000879683c700040f1426d800213ca135c0010d01086600085b883d700042c041cb800207aa0e1c00104d9068e000828e8343000437b419d80023b7a0cbc0010c89063e0008e6882f300047ed40e38002038a025c0010095058e0008efc820f000434840d980023922063c0010b75019600080d88047000433140218002068a006c47f112100261828352800b000402b83a48003008400280c70caa003427484ed0002125422480090046019410e8b0680130b0c0044001831e06742788000818f00840048107018e1e52083c13b0011031e032802f0042002409d8107088e0e2c38387030d7e1d440b180c716d9058e0328447005e03b41c38655001a13a427583f91cca11b42308698820f14c403240c780ca263407a8af4800b0084004865509d2063c0cb877b05e604ec0978309000a24e4491857d147e0cb40b281791015027619e81ac80cb031c3ce865f0c9a16dc06380650f3a041a032c0c70caa00341de81630f3a2da45a58b5f0a5615a404e806516b9058e06380090caa003432684e909da196c22a84950276181204ec0c70f3a00244b68b3b08d2027423e864d09da196c2fc8603131d01963ce8655001a11ac4c6896b089e298420c8b5f013a01947048b628117059413a808a81df3b140148e8c818f00240108b2b02762c04011c64d0cb6412404e402189d213b40108939090624d2010c47d0c9a196c301893c801300241798655001a06740c780210046115c09e4023804200241798554801300240118021018e2a1c04e845d151628644f381c31541031e00480230042031c04e813303962932011c02107ca008c07782e11e36108c13540ef818e00841f280230266285422382188047008406386a107ca008432a800d004628b4524845d077e02745188a37044210ac7ca870e804719540068023166a11741df809d169206845b4402380463b1413c86cf0d7a1ac421981630122002c07744339d8a1b247188655001a13a4275843308aa0ef41df809d09ba019411086230eba3d542b48b4a88673b1436786bd0046195400684e909d610cc31184dd084611248348b2888673b143658ea70a5e1ddc7aa8ad30ad2251459143e58caa00344f083e513ee0ef44ff8a1109760efc50143e587ca2784223826b8a6a1c1c368826b08990f9601080c70266278a0e5c527092e2a4c4c680f514fd0186021806080430f940048a97140e027427484ef00ca0084110842b0a52072c36480b51c62157c2d1871887cb193432d860309d213b41f0c9351272120c49e40c7833a063c39080c6834302e434340c780122a0c4f98655001a06840ce84e909da063c0cb8a57018e178422b849505c317cc011809d00ca08847cb40f58a62412a063c19d031e11f40a2400980121b04783400981ea0804063822b00120b8404e8527005e01943eb844707c2149c825853e87c3035439742e185c23f7c1f083e501ea068432f822b053219340c7803d04fa031439543e18c9a03d432f85b30456002414481a10532027432a800d09d213bc47288eb11da16ac1f083bf16d10f9604e865f0c9a16cc57485ab0caa00340d0818f077e03143998ad881eb03d476782e193ee28b404e865f034219340c780c50b661cdc05b87c481eb031c04e82e10d4a28444f080f513fe25144f782670ad60f942df874681eb149c0178655001a13a4275856907ca0354219876f0e0e1afc07a816309ba188c40a43e5940a26341f2841913f6111c2fd46a58d4a292417080c70342063c22380c5016e1efa352c09d00ca1a92397c52717e10b8604e8527018e108c1708a2317e10b86211809d0e5e1c1c35f82e08edb16fc0a5472f8eda3b5450842e1818e108c17080d5005e03ca170c655001a0b842248423013a01945028b730e5e1db23cfc85d12460aec3de47478a4601943a3453f89da13ac4f88e7f1409117632a800d09da13bc22e84550a2614fa3cec655077e00323cac12f14cd1dbe293876e8d4b1cbc352447f88fe22623bdc64d0cb61812390c0ed0279061671f8721030919ae33584b3897a12cc407421984323df23bbc263143d195625786550c9a13a42758639126d1d064218e4308dd1cee3bd83b68e6f16ac59a469388d21a4a2e3c5c711611cce27484ef20091cae1c189ca8b8f22cc25988b68817171c005840a88df14cc237472989062642373c0d30dcd1c7e2eb850f1c6d))) (q (q (ReplayFast.packedGroup 6 0xaa4429432986520f0215dc3c1076e131c1e342a385760a8a2f6c0110e290ec61d887d912c917a614085e304a90b9617286008bc70a0418b82848bc309f433445df81ca00821ffc3ff10fa06b443745cf8056173654f8f9f1d750cf63fb8883067a21ba2c9cd8d044e2f32241c21f03e1105e68d820f1b190c5616a841705ad069e4ce882112be069c410831512a111de40e84831049046608c84768ae7020412a45679016248c19e893e8187030c060802089db3fdc71a43598bbe0d6222bc05503f5044e22484570225081610284ec85f70bec49e451f951a3ae225ac0e3083d055e0ab8fa4896710640418fa487130db41c4416380ce058a240c8c108eb20a4465447388e60c42202c6730966209c25a899687ff220c1d7c87d097a1fda1c4c44d026d0dfe0bf818100663e9a1bec159094d0dde2fc834486c7265423a43598c0a04ec20243458a4e1b841c4433b86da0082032c06501c61182131c26304f2309a13bcc1104ee310a194c3b709460f1a18dc08302b20eda174c377072d0ad604081368567387c00d8065028109d66ec82751a05099e609826719a10abe2448ffe85430c2c11c41f3837207ca14ec37d1ed50a1e2258ac884df111c1ff42698102094a125c42b1ed9078e2ec835e837f0fcc0df403f807e092c12b81e300de203414e4139827204cc0bd424b9efe078a0c6c18d033e03120f1c03f11c60a8449d400d875e0032044c05503ed015e01c891e807f00fc04480570b323a8c40682ae80af0224159803f04ae0d1201fc08904ae078c134801d037201bc406803f0ace0bfc27a80571dd60e1472a86490f0e0a2c20c86430102039421b8035065100fe12b81e300de203404482b304ae078c1fd806f037209a40448371007e0294036850705323acc77f851904a61c5c040813707da38d470a8123070a092a0e9c01503a509a60f1818304ae01bc40680890565000600083a283c7022413781e283e321bc414887c83c7095c04486ff014a0dc40f881b704d2136c4448ff503c509a601f811504ae0d5a125c3d1044a26d20f8c25701121bfc01f8359022b06dc05283710636141c010806d0c2904063aa8114811302247b9808902023a8c143410181120d8c0448f730201074e00784808203040404481d3045a3c9c14341d3807e095c1b08359063626b412b803f06b20d84080807104d215cc1ed410181123dcc04483630202022401f825702363d0432486470d060d841ac81af062e092c124831b0e123e1c15a823702860b440f8826903a605ec28f84490b990ad601f825706c202247a081af0e123e1c44e86830b6a0f7c179822b1c96066409f847d007e095c1b0832d135a0ba415a89270f262592174c7bb10521f0a080c0891ee602241b18239046a00fc12b836106b20c6c18581af04d204041ed428786761ef20eecf230c960cda044c2e904ae0dfc143823703ba0294044428785d20a1c11681830111127e24f8734853f1cd42cb41dd806a08b414f81dc8aeb038c20e43f98bc60f021bec5ed0bd2147a174cf71050e0dfc1198239070a07bc1be83850652097401f82571eba06e4038867b0a0e0d7c77583f905d2190a283c37104920c6c70f802086ff0c14143432987ee1f4c194437d81620a2c1fb87d304b10ae62ba8022850f095c7b8897a84e319b4337899884d30a2c1248506811324ec15c87bc807f0a1c044825704d209c4451880d007e075a138c28704e10a7e01f8298850f0a1c7a08685011209ba143c287011209a412b82b31d66060a143c08911ad09c6044895484df3dfc15741e9844e157a044c257011226dc2bc8269007a079c14e89c112150226137825704d200f4143829f0b6a3d042cc83df0cca191c33e86830d0a19dc0f48fb906fa00d4116807303ba3f2c31f8e4b0a2a02540c9867f064e0374138808886fb07a42e7829f1e8219f43428fb9136e08dc1458f6f139e0cee15a8922853f095c134829f03d309bc143825704d200f4100822b046207a431f426f84ae09bc1be85930bf60cea1bec26f04ae09a414fc37d046e0a7c01a81dd007e0e744bd437d84ae26dc14581e71ede25ea137c25704d200f4115823104dd02ce03f80b286ef11541e140bf8c9e19842d94089840209a40f4805d0462173c4e782b5102e257c4b28089097a02fa158c5df0c0904b6090812d00410a7e1be837f03163e42139c18701b509c614c8fcb03163f720f4c27103d2178414f427197c209cc5ca41e984e207a400f8c3e853f311414f8c3e84e301040f4806306ee3702137c27104de2e6462e8c2318960a7e15882a1053d18fe60c82731a69187e32383268c171ad480045fb8cee17ce03785b28bc309cc05b8be08b9f173c138826f1879173e61682731b1d140633a863a855f0abc2804481802e10da162c6510c8e1812027c04f0aa60b12158c29f05721202157c2af05621f2a2bfc0f702f9141e70f826c806300c410d85410abd07a6020802500c61a7c3538e270e0e07a42838e728abf149c2bf42c380fe0b0a14fc0410a86089c0128527053d0dd6293863e853f22ec2af829f06e909a62e78269105904de09b8125004117567d380208b77387c75245b98a3a0b5a2dbc8a911560bdc49e44a9876e05642544581831a067c0654555804e1af435888d28a7f1af42ea453582c2008215dc2a505762382294c2810636) (ReplayFast.packedGroup 6 0x1cc7bf86990686177c2fd803f0b8d19f6091835b06c201cc767860f00e606dc7bf867d0195191634c8e7e8c6f0c2431b80731d9e191234cc1b708261dc47d246378cc6134c1b0835b0c6e3d9434ac073073119f605283e282af056c0ab46459efe0a14400460f86da14a40614609850a177a300c01d07e917ee29a8e028bbf00fc22e45c99ad201e462544cf899e089c1078bc0823300642088118820318ac080457d90b6087c2be88648ac3080c6a944b397be083469943e786de0f9c10f8afe851717ec7ea40b3851602ca110cba11932088463144799ba233947668c94879f15843a74347868e0f3a12fc20f04bd105e13e8fa886b319d41ac43b5836e12ca15ac42d0769084e3a1841680ff01fc15a41e9804a07a20b1c47902c6084c63845939f4e05fa2c2c8b70ff612f445941f59fae07d432c8e208ac300ac3f3439187222f922afc60f1b3d15166da85f91b750b5607082d482eb05d449d4353809a151202dc3531c1a016a27ec1ef1f75139e1b785df06190ab63de893b055a238a26ac4fd0d110fae80481f70516038c7dd402386b60db401143a386d60dc44e540018982000218fc4e71fc1008e010831f004502c674d83ea815b135405680b1074513ae0f781a0899f2fd41068d5287d7133c2a985130d290da6325838285273cac149435386a60faa003c00706d1133e74d85530f0a1e9c149445184fe0d6a214cff71ed90f9e1b5836d07610b062288ed6815f1ef449182c1127502ae05580ae82eb1ef41f3893882df05d40b7802087ff17e469e43f19fa2386c2e489cc83f719140fd434788820fc219ec33d068d0fc62168dea879f37cc2188e00872311042168be2867b10e4220833c868f10a41a343538f8205fa16bce1b05b2042c09f428f85ae26c4147434182ca0d02072c0e505b10cf62168de685470d4c41c429d9f0e3bea0f9c3910b0906ee28985190a36180414e41639e4a32ac2188ca0829b21f44368883029a1fda05fc23703e602fc33e82a2817f08dc0f984cf046e058c23e833d03e602fc196883107e216d41ef8e33090502fe19e823703760f3c744851502c6048407d81af017e05fc706815102aa3e9c7c9805a817f0cf4275823703760f3c74485170a2a058c09080fb01ee06bc0b783f10efa02fc14186a705b2251c03f8020879f081c11b885c837720c419e86eb065a0f3c257814308fa07cc11b885b0afa06ec432433d846e07cc19e867705473d0415143f19ffa1e1a19ec23703e616d47fe83df07e21e1c10f8831067a0ffa275c23703e63dfc7fe87870ac2087c41841bb89f606ea267cffd0f0e087a1e7c1af1e1205ea096c07f025906f603f81bc85ef24f448982f712450ea641c893d05f222a21d0c73f0e690e7e2a184ea867f15ac51941bb9efe168c3cc833f03750e46754838c84231bb411482111a250cfe1c8833f01722f3c2678bb6867f2e4c6178025067e305a1c8cbd5017230ea19fc543067d062e41c818b10d10cfe61d855f185d06ee1e78da91b2234842678c3283170cfc3fa41638d8e077c0338ffd0efa3b440b181f303163ff430485b507be3dfc0e68f410cee1a941d0871b03e20cb47c5869883171df47fe86c703be019c768816303e6062c0a181bb1ffa18242da86c707420ea42cc8f63073e0f4426482e51ed6087a0ddc77d1ffa1b1c0ef80671da2164c0b1c68303760e440b1459383e6062c0a18ffd0c1216d436383a105463d042cc8f630cee0e7c20d83d101fa0d6c2c9439f873e3f322c9c2770b251b1e0c58e4b03e60a8e7bf81cd85461b620e3c52f038e0732360c20b04462eea353c5991f951a9617d885c8753087c1d482fb07a1183e2fc8da282c7058c22b42ef8aa60bba1d0c3a1007e20e2283c50706bd153e1e88e15107d062e0c5876a8743050c41d84c885f70bec491435385f622aa177c7450742183c2a782ee864338ec1a94215842a1b9411482111841085661d8b93042a305a0b0c32102c1155607082da8683155437783408d43301c0b28c5e8d33220c437833310d90f2e26b83c684ef1f6449f427584ea09dc13d83ca811714cc04546039efe1b1c36f45df8cba193c30140e181c2177a348c6ff1c961e42346c8e7054e25020b8c31902e20d6a343c93f123605344054681840635022b2c83f119e1564466433b852e1592072c0e501c20cec16b45358f8e24f21bcc36b06f20d0c29a467f85020a141a5903a8ae315e41a1903a857315c415c41b3869e06ca339c5151de1197e12b865e8cdf14642cf44718176151a0d8c1b108e1073e37a86cd039d07860f082a5057e23b2336c5e305b50f261e4821b040634ca1eec64b07b91346319816909a117966f78447195d16562f28594857b260c43c82bd12b119a60a985728cc71944323860287d33fdc1f4455582ca15521fcc4c101420f1c15d83f88cbf15e412e449f8782127c1e3465b81d24084123801a8cab00fc452881b107d085e10b889e8c9b3f5c7dd46458c42058a14bd009009a401c05282968c8715041a241a1835e068231fc03f203d0b9601c82e487db0dc41f642fd8cde1a32086c10d05f9126e18b851704fa14544de825282c7077c0b14369804a126a0f5c37103d504261b48108859309e416445058bde14121f5c1af07d516ee0d78f110b7517ee03f8081031d167647382a50f7d0aa62ce88710f36)) (q (ReplayFast.packedGroup 6 0x32c053849e82730004097807702761184077828108ca04e409181b70182030c32e864f0cc240f40a2c597004504e614085290942039c17040ef800203bc18480731efe103a077c001027606fc0778139000204ec097812306060dbc039807708463dfc230814702b6191429a83e1195e375c62b8d811a02034c3a64139800201cc0918f7f052e01cc084c157034a180a077c07700020d8409183cb0182099a000c0ff0001035e3248576800306dc000861080c332646e08d791ba6035c1374001824e12442448077084606dc7bf80b501de098412b8139028a0dac1b982ff1aea109c7568109030e191c000853500c2400c18783270eaa118c1dd814d038a31245cb83651db620f20e2c1c51daa00ac38386b3153e000c0b28ca4838b32842c88dea829b31741a08cb2828b3dfc09c81b70287231c1f14139836e231c7bf80ef091e11f4179830501920f7c3c1835080c3377c6e08bdf00c23712077c491091e12241798f7f01920f7c077880b127206a429a893d073624d2077c1b7091e03241ef88c71efe0cb423e82f3060a07c204acf7f1555020e23183c501ce020c252873a80ef01dc04a80ef09b2170a077c1b700ee0254077806d00d203f422a86f881df03f409c814308aa17fa075c2db01de09fa04ac14500e60e4c77880eb012a116c0a28069050a0a04145836b0cba193c3308657097503be034806d17f60ed40418fd106da063a04ac09500ee06dc0a0810f02223dfc0a280730c0e06fc075806d00d2108c4ca83bf0502117c32d83eb07a6071204ac42300ee05140758455091e124422c844b012a0e4c03681b701de032c05282e90bc623e2077c42300ee05140758455091e124422c844b012a01b40db8362812b04941ef80c10772183c142806d00d20df4196828108fa01cc0db809501de0b5426f814c81df0dbc20c80e101dd053616a836b09050256036806906fa0a0411d847d00e63dfc05a814d09be01fc00d80d10a6a24f404a866b03160be40e784f505f5073e10f85d9122d062e6438cdf18761dfc6df414d865a0534789878d1ed6120a075c18b01f20514075806d036e3fdc065418b831603ac03b846a838b0f440e283af0631062e0758393028a12440db80cb014a3dfc039806d05d215e429a81cf115903ae7bf814500e601dc21181b701820efc1f983b901d606440cd8111023a049408784990c0e1d542ef82cb1c2a17ec255858481d70fcc1f783bf028a030403b81b70316181c0a0845303c60fd4075826706d61764010827582ae0d7a075c60901d5099e0db835706da055c01041e39cda0c942f5858283170ee41f983bf028a0304039806d00d201dc24883890316078c1ab418b9efe02d401f87830a6a161404a4145836e01dc30a8139828a116409e4077827201b403b8069092d04e603b80fd0cce01dc22a81870271060e292818a82c30c2433184d306b501de03b812f01ff03e407f842881df02040b04095812a316a075c2750c8222dc2c28e050c5e375204acd051c0e03bc6fc407780ee04ec0648077027606dc04a82011d9e03ac17f85a502130dac0c38183011103ae04a82011d9e01dc225813b024e16f42d282e7072a10a40c380ea812b01dc225813b024e06dc130809505fe0c1476788c7018a061c050839504ce11b204ac07708aa123c22583df027611f417981b71efe03140c388c7012a0ee425381090c820d462b381f18bea248a084c491091e122423e82f3065a07c419682f3060217d44a5881712be258c4ad810912b9099e2f185b90bd1098601f88ac839f09840e7826684c72e1466a41cf84c609820c5c5f90ba501de0db861100e63b3c1a8830905fe073c0398077089e01b403483bf099a135c7a581f71e620fa401f82850c92046422e837b0dea062a147c535051d0dee22e847886a301dc0e7812300e60efc1428f7f0d5a0a5e1f686de839f01cc76781ce851f37fc6578ecd1a01073e0398077089e18040e78077089e01b40db83bf06c5073e03b806d039e0bfc26b8171836e0d6c0b882cf1fee10620e7c07300d2048c0db8f7f0f120fb40fb829706d60c241bd84c10186162c1478343062e3dfc05a825d08ba073a14bc07709ae0d842f1835a84d3408c32241a580e606920e2c3d1195a33fc70187251afd06968038eff052e0fb428c82688117022c2b08d048117086c1078cc680ef117c039812308463dfc05a8ecf0c6e06940e2836b05fe070434c87550a6a0b2c1f084111f4a01dc04586410809022e6ed8cb11a0a022c62d42cb8bf619ac18c41c580e618dc22f8123061a139c16f815b059607120adc07300da06dc208862b1fee3e9471a815b010202c428241c588be1a6403981bf1efe13a420641a580e618dc7678f7f038a06941a8840f8a6a1c5c45643198a6a32bc6808d8108de034c29f8772834b071403986371d9e117c0368123061a139c16f82cb081e104418c847307da3e940d2815b06ad0c660db82db063213b2165c1b70596188c0398ecf08be108c7bf86450a6a0f846578d010e823602206cf7f07c217ea0e2c0730c6e3b3c22f8123084606dc7bf867d05fe07043aa81c5081a3d0c2028535196234146a98d830a66080c37341c588be1d540e0807300da01a421181b71efe171c1af825707d614d41f08caf1a02360437a81c487d73bfc2a683eb052d171e0e0836b08be) (ReplayFast.packedGroup 6 0x3dfc0a140ef81de00041ed40ef84c2049c07783ed1efe01fc3c683e281eb1fdc4128559104503be0c9813b1ed901fe13080ef1ede028c0508073033206dc185813d01ea00e45fd8f29014a064c03f8237058a07fc28c894680ff09840398f6f0326028c07781b7060e0c2c0cc80a101ea04f401c8bfb0192074413e82c500fe178207ac073054203be7b780a7014a028c050819900e600040db80e1027a185c24a823900722fec7118e8f046e07fc2a9855107ad03867b78305014a0252032c07300da06dc07080a51fee0574803892b00c90386039900900d2100c07081fd1c3a146c2a880eb08f503860399009000206dc74780d701c20ed41ec40ed872e097428a88a681d700040db84030969035e19a8e8e810b06dc06280a51efe1952041c793116d01fe33a86b5058a0ac431c83bb0af5000603f8069000203f4036870480ff00040c389ac80ef14c4292852b1bed01865fc820d1aad008e29589de800306dc7bf8001004601840cc80a1014602947ea8f1f0ba203047d284ff00ee019416786df05060a14339825480ef01840cc80010046028c0508fd5036e05042488f1f014e122424780c1033e01dc27f813880c3008c00081b700c219c47b6806d00fe020c1b784190566020414140838002008c7fc807f1eda01cc00080610ce2008c03b81b701061a6c088814101f23f540758fd50dae181c0888f0d043e108c04283e70762363c68d8d87185a35cc6c68ed5051635642a185c102961bf2042c0d705821902041cf6d00e60004030867100ee06dc7bf80851de2145c076808307c503b60a0810b0849021603f8023050901fe00080231ff201fa041c07306e20a2c19d407f9eda01cc7bf880080c302147bf84911eda01cc036802300d20e240928131000201dc0db84ff050a0a0c778851701060dbc2aa807f05da3e94324865101c618ec1d8853500c1020e2448f6d00e6008c04282851de2144c28a8283000213fc7bf849100da01a41c48125026201dc10f8eff01da0fb439f8083089214d407740ed84aa01fc3c183e6810b3dfc2488f6d00e601b401180690712000427f803f0aca0a8c1698d8c804703b4011406585d60bb42a8884a804703fc0328001036e03d408a841901fe01cc0348085000203d408a802300ca06dc1b58021021601b419b864b1f7607dc065818f00ee044c42e891504fa0f4a08ac069036e066408a4023836e051432e864f0cc2195c0cd86fb004505160db80cb010a03d407f806d00d201940008077031e0acc312845102270eec23240f5810a03fc0398065000206dc09283ed01ea0dbc20c80c30142044c19b86490f0e0adc337884a822703fc0368065036e03d420c8ff700ca03fc092836f018601b403b83cb078e05c408940f580ca03fc09283ed00e6021403b81b701ea0dac09b80c3098202841e082bb0ae2145436e40f581fe1244244807701ea067c05080c1014e04e67bf83cb07820aec34485190a3a17c415c40f5836e032c07f8065026e195c098807702720eec07a84631f86104c7d2413981fe019409b86610c9e19740928077036e051207ac077049a195c327812502621224231863904d2101453480f515ed021e53680f515f5021607f806d00ca00040a68085036e043c20c8139028102160a680ff00d200040db8149010a03fc0368001036e03042ec80870a0e0772043c065010a0dac07f80c300da01cc0a683fb000206dc0608e350216063c034807703ee021c1e9854e810f105c0438460829b02141b580ff00e601b40348065000201dc0db8125026e0fb406184c10142176419b86490c8e053405087871fee2b04195835e829b07dc1e082bb0a2a3bc41e9865f107d021607f806500ee02141b7810f01860532042c159010a03fc0348001036e05260658995022b02847ea8140810b03fc039806d00ca01dc0db8f7f0292030c36f81eb1c3e0454042859706b9056607f807300ca3dfc0928296829b0f2c1b0414986da0d5a043c1d90a2e021a07fc0ff0002092a09cc0f91fed019603280ed891e06fa032c065030e01cc75986ad07be3bc428b83fd04fa1454290815700da01a40c88149065a000403b81b71efe0fbc18d8597078a0d6c25783fb066e077433282b7027203b440581ab127104e621181410892217429a80ef041631d469e85631a3103be6cc8db1043a321a032c065030e01cc03481950326000421181b71efe0fec2ec827505020a2c0408fa501a2038427a885d127a14d40c582f91225019635683ef030e06540c9819100ee055c201835706b60a7c1404001800204ec0df8001024603bc0978077027601942308073036e3bc47598515029a0dac2138138829b139c01080c30982028415d40ef800201940978077027611840738fa5010203bc03982831d6503be000813b037e000403280731de2145409780770276118409181b701de05340ac835b06d604e20acc077027604bc312414d81de000403280731de214544b9812f00ee04ec2308123036e0db41a581398042030c1fc40ef800201940398ef10a2e14ec03b813b025e118403680691efe06540ac80e70842056c19d885d11c60a9c49d406581de0a14077807702720a041b58001024601941f680c30ae20f02032c0ef00ee04e4140800106d604ec0db8193010201947d24139800204ec09780ef050204e403b8461036e)))) (q (q (ReplayFast.packedGroup 6 0x3e9c096406584a60944795826c80c3136c0c040178026005c03a405380fa0182027c4b3044e083c5dc403989b61902002c5151f3100060028001009e04bc0988e570bfa24f2000c005032a00e406d8001000a066c0db8141027e01cc0404001807206d400281950de212bc027813b00e611f4196800100a600e40da800508fa193c1b7865d06d6160426f83df0c0a120a029c32d00ce193c1b7865d06d62b245538605049a021c107857c809f0634002403b82da031a002c00500da00e4027811d01ee00ec219404f800a01cc0348eb300a6013c0db89950282032c000807f07f60e1424a803f00ca0f4c41c407f800a01cc0504069807200140db804f0d1e014c06580a50d29014e0028069007200040db80c100a6063c0e5816d06fd014e00281b700720304027807300023dfc0298ff5026e106471a80c480a700140db80390182013c0398f7f0d1e014c0a0810f012a0f8a029c039000a03047fa8136809f001402781b7019602940398f7f0caa01a40db8039025e01b412780731efe0d3c1f1404f800a048c01c8ff5018500160648039000a03dc07d842880773fdc0b74005807200ec002830b00720fec44e8398800b06dc3088039000206dc0028f0905a213ec3784005807209cc002804f0109001602780391efe06c444e834f06aa0c3426a8039000206dc44481870146029c37884fb0b4e12540fd83110bde30a452580050c420e9201dc42b111100e60db80391d8600ec0398f7f0caa00ec0398f7f00a600ec03980011efe01fc1f140578a5e0ce4217403b819200e601c803b011a0dc41b580011efe015c03980cd1cae165421d824d1592137c1f983aa819b015c0398039007602061b584e680af063401dc057018201b401d8039000206dc040811101ad020602b846700ae0304039803b007206dc04080cd022238d43158fcd0c920cdc08440cd80ae0304036803b007200040db80cd021e035e0cb8140819b00ec02b8081007201cc0008f7f018b181c01f85650bba0ea46db408180ae030401c80c501010256039806d0ce206dc04a40818102095c02b80c100e601b401d8039000206dc7bf81970282043c066839707e6144c28b88b50aea181c1e983ab051d033601d8057018202040db800100da065c01c81b70282043c085807300da19c40008f7f0c0e033431383370c963eec80383d30756217c29a85e4819b06dc0a0810f00e601b43388f7f07c6025604a82b28103015c0608039010203160888fcd07ea179c075409584860cea040c057018206dc01c803b0ce201b41598001159201cc7bf81971de2145c2ba8c9d01023fe414182430b29020602b8073007203040db800100da065c5648c9d0076050408781911efe09f40f580d680af00ec01c86aa8077098401c803b010200041f78f1d0da6048c060851701d606dc0108157077e0fcc0978ac901c23dfc12b828507ea058420d828e8077000404081b7012a015c01d80cd018a2b2405280ec819b025445640a19efe0332040c261012a03040db8123004204bc01c800101420a040408fa501c6327449940a1812a3dfc0608123025e038401c80011de2144c28b80eb193a028417f840101ae0cec1ce853b0c963ab206bc68d10bd028601c812f193a3dfc00082bc812b038400080f9061201fe21383da80af06dc01c8610809f06dc4638305012900e601c81b71d86160403f804f07f60e62027c0d7007206dc4ca86ad098203bc03f804f0c4e0e62027cf7f00fe098401c81b701960284064813100da26540778001092a01943a283d3159219e4027841506c6058c2ca84ff06860c52029c3fb07c5013e35d83c10cfe19cc1db4039809e03bc80881b7009e00e40608001024a0984029840300da01a403f838907f6124c07780ff00ae070c35a864c80af0fbc000833b048a1cd40834053807203040368069009e01fc0db838900ae06dc027848d0072030400081250806068c03f80d702620fec07782611efe401c02981630b29041e1e284dd020e09f41628500820f14e41ac40ff95920efc16284d3074d035e03f885c80af3ca41328f570a361552029c3ef15920efc0894039809e03bc03f8261000206dc30a88c7030e03140c6813d014200e479482650aae03fc22b4039836e098403f818d00a602d400080ef009e0fbc46381870c2a04f406280a10146035c249810707762174103803900ae3a2410a88311c460b1429085150d821b6c25689470056137413e8623065e0842083c85d040e00e47448e23058a0f1428a84a881af2b24264885c80a7231c0c38088809f03bc1308001036e0fbc1f984950222013c1b782ef1d1e292c06b80e90b961dc47d282d1085200e4336404f84c201fc07783ef00020fcc24a804f02223dfc029806900da0304803811507a62b2408383e2822b21f444088770fee214443f887910d6138413882fd0b1e0e242ed873910da1d2c15588830f1a21ba029c07f00a62172083c36b084e3bc406184030a2a137418d83c480a7098403f80ef000212540278111036e13240c380c5031a0b4401c80891062388c744821f0a260cdc0298380809f044400081b706e2231c0528403009e035c19d82431f4a038c23d86490ca21964083839c82273dfc3078f1d050214542d085730186197432786570c720c7207fc519007217a2077c0ef061204ec03f80f9836e) (q (ReplayFast.packedGroup 6 0x307a014c023041e089460b40238046083c10d82250402000c00e804f00660314029813b1d9e34c4014816518da31dc637843b0bf216ac32140299a5634d46968029008316ac02040539a360594634404f80460804001812f00da0f4a019c0330046083c10d82250402000c027805300db3fe407740538402000c112821b041e008c019804f1d660a0c06d84c30a2a04d400080ef00e6067408a83830612012432580f5053219a2027c03f196e0a1409a804e8067008c107821b000600fc0198035006e317c06282e3028e15bc21e80f0809f01bc3fe860d1fba25e40a884370166045432a4023841e086c1128201000600740008023196e18f41718cbd025e16ac291854118be01042b78037087e17e42ad875b0eb21cc43a884872066330c65a85cb01d21d5433683e505fe01b2020c541087a0dda011c20f044a0804001803f004634a42d580411a1609f475940418ad615b468e802b0181008e0018201041e007429d812f0276130c76785210046013c0208d3b1a6e16ac2b583ff0a82156c3a98e390d8a1db411f85c11a720c3c6148d16809f130c29082011d9e04ec097820f18e600ac03c820f007e0e3c37e87071c721acc82082a5057e1a5c11e8d510a160dda011cd0d1a2a319c68786290b5615042238344800708042d2803f0192030c01581430006008c107804f00a616ac76a8e5b0dfa0cfc5de80cf176609f441d81d71dd62e7424d830f059a2ed2027c0230192149c0a180c3007e013c0298ed50e061c043a88ea7013d008e0018143018603240118ed9009e3b543808ea70e061d4401f814c804716940018bc30286030c064820100a63b5437e8e39019e02645e4827d1076075c0ea8515093600445ac81488007089c10685a50192030c0a180b7000631d401f814b009e355c3178022829700ac6ab8ed50dfa1c1c06786b320822a7c6898d4304fa3bac1878317059a3462001c02b007e080441d8d571daa1c1c38086b31d4e41040018a9f1a26350c13e804f0c6205a42d684cf077635220a1c0c90286088c113820d1062111c63a843b0266353a0a1c0c902862f0c10588310296111c5d1414b887604cc5f94143819208941078831088e2e7421d8133177d03262d282010192089c1068ecf1a7903262d282010192083c7678bba819316941008ecf17cd030e76d8b971db6083c5c8409f8c5e38dc2c3850f0ab2174a046c16701e100a604f8c63011a322c64d80290442030c64b80c91922300402b83b9191d030e0618c91013e00a41108c9b0b52050a061cc9b0b56027c014822118c6326c061808d0772322a0a1c09f18c602346458c9b077a030e64784f1180100a60148c0080d310e40a140299936052c64885a9013e318c297802904f2030c10080690391030e0a58c91013e318c0468c8b0002326c3748353191a030c635414b813e318c0468c8b0002326c1dc83bf1802323c64b8057040208241a98c6a813f32640648c911802027c5d08c9b0a4600fc0468c8b003e0ee40ac8c8e813f326c2d58523007e0234645853700020ee402283bf191e31ac60085691d7601ec10785430ebe1d8471f8e310766157404f86b9029503261ef85b5193616ac0008c01011f02ec3e2408d9932326c046816b18c502360468ba10282023a053ce391c4e097a047cc9918d6150c64d85ab041e0dd4600408d9936009464c407d817e08ba031c3df0b5e032200dc06b00e2006a02fc3a120750106020853b17d2312c05b803f04fa010e00087a28083312c6fb8d6900822fa4118812f1946007409d80271bc237c42fc80431a7e083c1448321011d010e2618513046201f477f8d7b05be3a4a020c03f1bee010469f82270456312c05b801f1ad2029c05b801f00c6010c17a8de08083312c2e481df003e01746b480b71a7e0234020828900be1a7c71c8e27047a142c74e415b84f605320acc5ab016e173203ac40500e9055e1ea86a705510536317852b0e3d008e0a6850f0045001e01f8227000d053629585d71e6e3b520a5c5f9192905265d182cd1795051601f848b107d050e2fc81830a1a15720a0c001008904f66018c2b0273034c2e0882e80af14bc02b41198a5a3aea009c013023102ce301869080a30144059405b835e016a09bc34f06f104b613d84d0824f132c0d941178002045c3de4125835e164a08acf730d0a3d047bf811390ba238c15287bc82171a1c49c40f1804e0e3438386bf01e20f3a084c02705ba0594078c00b01e101f603e8ef0800f02dc293800680d30b24364850b20a1015e03d842f09de15a413c8069096e015a064c0c90fb5001e003825a820f14b428f40ff806e01ca07cc1d300e503be00081cd000200d402280ed802e1a9c34540978d06025a075c8ab0b6e11d2071c6530c2617da070c0e11b5e10c46cb40e1888210b46c940db8cc2193c2d980010745035e0808f0a819b012c1b340cb82a60fc419140c78a2a2182062c6a11971030e10483ac814f1a8c8204025804a029a060c52d03e5029e2d58523007e07a428581f2814b00fc39640a38c061e42050c67b0cee1bfa04ac22d050902365f4820d1a7d021e162863880d300a48128068810b40647cf8a1e8103108c20e833c80ff1cfc1fb407d8a2e144c25f40758762069c0d6831280e7000403a406d80de3e0c3c8406980520722032ce1f00c9019e07d80f70036) (ReplayFast.packedGroup 6 0x1d943b086b10da21d44718871d00d2059c013902880d318b42958c0b050e30ec61b85ab0ada01a2023c057008e30d46d98daf0a22367401f84f2808f015c06a8435010a36f461e8da5007e009c0b38046810b015c21a8085136a3b34045408580ae200c29580851b7630e46d085ab004e173405a8045073e3492042c52b0b7e18b40428c311c8e1b541e640858c5a14ac21a80d5004e059c0428591007a02640c28d8904fa356a04cc6a90ebe40a4046c69d0b56368a045c05701aa26d466e8c0b08fe3364013804680af015c0458c7f011a0efc63d408d99122ffc6438057011631fc01f83bb18fa15a4371405797fe015c0458c7f077231f4644803f190e02342918b9f003e056202bcc7b00ae322404c8c87000600940a08b9e813331ec6438c8917fe00ac02b80250b562e7c0008045093a31a202bcc61007e321c10d80570c6a31ea02bcc61190e086c5ff8c85011631fc6448057077231f2045c3df011502366438c890a460ee41df8c7d190a15a4046820100ae3184564822d18d216ac31f85430ebe1d8471f8e3103f21574640844b0bf2320a046cc89077e32141dc8c7d00020d4c00180571d9e3182045cc8718fe16bc00085b5011e2ffa043cf7f0f51010e01f883f007e021c15f8042810f021c08a803f1199021e000814480f314ac2ae87571d4e163434e40718f6e1202023c1850d5240a201dccdb1b6a36e461b80571b3d00e608f81a0805b1e3c000802d1d8200ec049402d807201e426d808b005a021c2cc807101ee03ec3538f8303de3bac0238124805b06bc26d803900f20d540828f01005a053c2bf4087811a136c01c807900023b040da8641080e021c19680991d360a5472081ef033202a414e826b045a11f41fb87d304b203aa04cc0790072136c04586411dd601c4023c16d01ee03ec7958047078a00f411c408b835e136c0a98eef069a0924045817d0e123e1a038c1af02f617fc0c980711e11023626d80791e260a42045c61b0b11021e33a8086807300ec01c835500023b044bd40618bfe06bc09f817b032601c201cc03900c100ee33b89af0b6500e601c817309b6101c3c780011d8203dc07d803b1e563e74049408981f600ba03dc173007501e63c780011d821bfc05085f2806316ac0184077924e2474199894280e73cac121807280e301c4035802e80e7387c010406d81b60332033c0db0379015606d80668077036c01d405381b605ba027c0db0111012e06d80548093036c10c404781b6063a020c0db009500ce06d80d88043036c010401981b606f412a401180220064016402f81b606bc2ea402d89fa3f2a011c4bd0139007606d8035035e16ec08e8f87037a0a0a00bd03b0505000e1008003000200bc00e856f002e04540e680350002014a00bc02f0402000c019801d0ade00d4000868b03c2005c07c82930c9614ec798401d8006011c78e8201000600cc2818023025e010439f802f00920b8c0238037087e00b400e8001089e013c0764053802e1a9a027c0030066140c09d8001022a070402740418002044a00ec203087e080400e804119fa03542df846908121c8c3858692805b00fc0008cc91d9a1c740168d4d0d9e1af407980d101a634642e587550e220bfc0e6404781b6080400180330a060b8c011812f005e012421f8037026a04ec00e803f0002011c6648ecd0e3a00b46a686cf0d7a03cc0698d19020230a473f815f0339011e10180030066140c10080010a8e011c029828100de0a5405181150ee9014e06d80230066000c100812f005e01242818547004e145c28a82e3087e0004161805300da094c00b866c808f008c0198003040204bc0178049004e00742818041008e080c31e852105c610fc66a80d3027203cc31686b70116139403d83bd0a9101b6187831704c5014e06d800300660b0c2a38023025e00bc0248135007e0f24142816504a63cec3fe4049840232847678834805f000c019813b025e008c1c3802f08761792017c003006604bc011802f18ea20d46598c030de61bf438187011c721d44753809918f214ec0ad8c98805f000c0198387005e14842618146805f00bc1c586fd1c7a0e1c1008003006604ec0978023003a014c024846500da30846268c5d18ae316c349862d18aa035c09e406d805e0e2c38386b30d7e1bf471c803f011a04246ed8e071aa614ec04c8d6e809308040018033070e014c03683bb04023acc01a8123026a007400085ed002e03bc0398115009201dc29d81370526131c2ce40779d920e0c1ee83f680db036c26185151d6600d4091813500020f1c1e085ed002e03bc039819d00920ca425187a5026e0da2029c02f07161c1c359803f0002151c046808b00a61ebc238863d0b6a16b43ed4053807e0eec2a4863d1cb60afc54f404f8fa60fdc3d740418d0233ba019c20107a63b3c01180331b7e082c6ab403384020f4c00180771d66008c01f8033041634f4610802b071a1bf438387011c721acc753804104fa344c34b82a5208101060008d331ff21b0c318403384020f4c00180771d66008c01f80011b32349c61d802b071a1bf43808e391d4e02646af827d04263fe4317863101be1c3446886410776368a014c1790b35008e112820f0046305c10780230436301c0018201025e0074107802900463b3c6118c1d17fa010460d40298046083c00180290276))) (q (q (ReplayFast.packedGroup 6 0x3d7433d81e71ece0c143478343055a3a6c11d8175021500167ae8f6703ce0fec13082ad0fa60c14347867b068624f433281b903da38644058939000a24fc0d4891309f21ce42ed893112760c7c48d400588fa1214731893280070184004801d035e03ec07b8005002e000c005800703263cac79681bb009d001e00580090006001c00280f701fa03ec0d78281050a05b4024800f00d9002e0048003000e03dc07d8001001602ac0288280801701ec14240038012001c1408007001203dc07d81af0006152c0394003801a007c00b80fd035e000c005811f018e0062005c0fd000e002400580c71371002e00280fd036a06bc00a806700aa043c08886070015007e00b84b0801f01cc033810f009d003600385090011001e00b8009000a03dc07e80fb036a06bc0ed85130a2a00a43478007003e048408783310222181c001800b801a087c0054007801203ec00281db0a2e1454767801701ee03f4003800f02da0544013828304aa3f2c39f80e30789003e00280070006005c17280291e2e002434780fb01ee03f40da81af02fe09f4149800f0042181c1d5800a804303dc0028ecf01f600a4004868f000e09f41498001026201f2007c001043e182c1174007801200a4347802d01f600140ed85170a2a144c767801701ee03f40d783311e5a0084017816d02a2009c026828304aa003c00380e107220d1c114885c800f026c03b8d8d179a30b40038d86805303ec00281db0a2e14542898ecf002e002407b80fd035e04cc08f801f00523cb40198027067a24ca014c02b000a03ec07b800101fa00a40ab402b8012007601681e5003900a60d780fb01ee002400b8001000a076c28a811f003e04cc28b82e51d9e03f4040833d0622009c20f8033024e3cac18687f1045d007e0bb805305063cac00c401d81fa0f6a00bc01d022e03ec0a9801700120d2400280fd035e0bfc06584c505fe04bc099832705ae145c0ed801e802f0074004868f002d0076004834902a603dc07d81af1e5606243bc84190c3a039200bc00906920a0c004834902a6001407b81af0002091c7c38041009608bc05f8ecf05090026021800581ee03ec004811f000a00c4029400580120c140008005002e024c014801781fa00240028039006a047c07d81b5035e00047e98b8f0506019c03f828c800b00b401a81af02fe03f40048133006a04bc0c9815102a6055400e822b159200ac72583c5002e0014271401d806a0a140a98009023e04bc180830b01fa08d4275902f003900e62da8035001206bc01c8fd302fe0f0c5c7815500be0a0a01cc009060a000404980298012047c07b80fb035e3cac01c84eb00510076140825d003900d607b80fb001201ec018cf2b060a045a004c0fd006200241ed83fb006300d408b85b1024212340568030806b00f401a81210062045a01ac03b035e397401a403d807600f201ac03b01fa06d424a841b0f7200d201ec2371f6e044407b80fb00b2154c0558088807701ac08e81a1022d00d617b800a806304340d0400f801e07d2015ce1100b5009625c81ac803f007c06e8133025e1d8c08f812b0206386c033826d0a3a3cac2cf8064803f0bc43c58557089a187c798401d810622ba005c129003e2f4c005801d004a0134015803101fe080401d40318252007c5e9800b004a00ac66d801d1b2a36dc6dc803f042e271401886191b361b2c1638ea70232367a015c03509ed0096012800b0466010a012c01f17a6002c09484428017000412b800b19b600946ca82170c690096005801f17a6007401d820106a6081200ec5b50049002e00e800b0049007661b89c51b6e36e4291800b04ae00ac6ae827d1b16007405a812d1b6a0efc1dd8d950b9e367a015c523003e2f4c0948eb90ebe029c29e8d22801736e42da8f7f0b46095c00f8bd3025200ac1dc800b008a367c3fc8db71a460e7c6d6402b8056367c01e8c368057365412b85a302321d7c7138e391efe007c5e980451a4600ac6db825f1ab900ae13e8db9186e007c5e980350252076c2da80951b6e348c2a1804700563652023c01f17a604a41dc800b077e367c3fc8db5056a36b200ec01f17a600d409481db04fa362c035801d03ce204412089ca805700ac12b8ea10e023a9c4e28119008e367c6da83bb1b4e16d405d80010f8900f66dc8d95005636dc12b85ab077636d401e80b5025a041c75840478056095c75080c10e0215ac7538d5d0b0e09f43198d8a807b36546db85ab0056007c5e980451a46000c24e40258002369c6db85af011e30da00fcdb7003e369c02e8c37017216d4031401f807a00946ca801f186d00f601e83df138a01bc01f88cd101a3e742e28070807b369c05e803f010e029201dc3bf077200ea00fc525003e095c1dc8d9f02b236e2012c0251b7100de0d780fd055d009e073829a8017002c12b803d1369002e1dc8057001630f46d28027077e011c6de816720521abc35887510d9e1c7467082871b7e36e48198d7701d2172c767840b05b208b43a2400b877e015c023852b001630e46d080270ad200dc66e81c70b5636ea01bc569050e36ec2a285ab0c7e17343b080b51c62011400187ab1a49002e0348c3100161acc3b4808c8017059c01384450f02024405a800b006e1f2466c4037806e14dc14380451b46157c0018d1f0b56150c03c40698c5a14ac72387670ed2) (ReplayFast.packedGroup 2 0xe00282f7022e09dc0058009001a248c01181ad1052202c257847d000500364b289a10e5220a2005c27705ee00344b289a1130e1214414400985ee23540058009003608ec01b8074801b0bdc3f48985004a258a005c48900250026058897507b5001e7b18241032606640588f60800b3dcc01f88ad000a)) (q (ReplayFast.packedGroup 1 0xe1308005022e3ff41488005022e046c04b8939000a045c2cc8f9d0236025c7fe877d0b6a0f7c17b8011000606240038567001a248c01184771051) (ReplayFast.packedGroup 0 0x2001408a800500061e7a002c0af000a217449d82bf0f79))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25221 : (runProg 6 (evenMask 217) (s25221,get4 s25221 0) p25221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h36 h58 h70 h76 h88 h90 h100 h102 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have good : Claims4 f s25221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5087,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z6002,Z970,Z970⟩,⟨Z2096,(R Z6890 u70 70),Z2096,Z2096⟩,⟨Z3096,(R Z7837 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5275 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z6186,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2245,Z7112,Z2245,Z2245⟩,(R u127 Z3297 127)⟩,⟨⟨Z503,(R (R Z5471 u36 36) u100 100),Z503,Z503⟩,⟨(R u76 Z1428 76),Z6456,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2503,(R Z7284 u116 116),Z2503,Z2503⟩,Z3635⟩,⟨⟨(R Z722 u70 70),(R (R Z5770 u36 36) u100 100),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1655,(R Z6690 u116 116),Z1655,Z1655⟩,⟨(R Z2774 u38 38),(R Z7624 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5153 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R Z6044 u70 70),Z986,Z986⟩,⟨(R Z2135 u97 97),(R (R Z6929 u70 70) u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3175⟩,⟨⟨(R u79 Z328 79),(R (R Z5313 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1186 24),(R Z6228 u118 118),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2328,(R Z7134 u116 116),Z2328,Z2328⟩,Z3352⟩,⟨⟨(R u76 Z595 76),(R (R Z5531 u26 26) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,Z6538,Z1490,Z1490⟩,⟨Z2541,Z7336,Z2541,Z2541⟩,Z3697⟩,⟨⟨(R u79 Z755 79),(R (R Z5788 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6737,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2855,Z7663,Z2855,Z2855⟩,Z4784⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5200,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1051,(R Z6088 u70 70),Z1051,Z1051⟩,⟨(R u58 Z2153 58),(R Z6985 u70 70),(R u58 Z2153 58),(R u58 Z2153 58)⟩,(R (R Z3228 u118 118) u122 122)⟩,⟨⟨Z386,(R (R Z5363 u36 36) u100 100),Z386,Z386⟩,⟨(R u24 Z1202 24),Z6278,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2373 u38 38),Z7181,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3458⟩,⟨⟨(R u76 Z614 76),(R (R Z5569 u26 26) u90 90),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1521 u26 26),Z6588,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2597 49),(R Z7367 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3762⟩,⟨⟨(R u79 Z794 79),Z5853,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z6775,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z7694 u116 116),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,(R (R Z4820 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5229 u26 26) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1082,Z6144,Z1082,Z1082⟩,⟨(R Z2186 u122 122),Z7041,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5420 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,Z6336,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7236 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3547⟩,⟨⟨Z669,(R (R Z5714 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1552 u90 90),Z6640,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R Z2671 u36 36),Z7434,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3811⟩,⟨⟨Z934,(R Z5956 u70 70),Z934,Z934⟩,⟨Z2038,(R Z6837 u118 118),Z2038,Z2038⟩,⟨(R u127 Z3049 127),(R Z7739 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5104 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z974,Z6016,Z974,Z974⟩,⟨(R Z2107 u33 33),(R Z6902 u70 70),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R Z3122 u116 116)⟩,⟨⟨Z261,Z5292,Z261,Z261⟩,⟨(R u24 Z1130 24),Z6198,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u76 Z2272 76),(R Z7116 u118 118),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3316⟩,⟨⟨(R u15 Z531 15),Z5493,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),Z6474,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2510 49),(R (R Z7290 u116 116) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3642⟩,⟨⟨(R u79 Z743 79),(R (R Z5774 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z6702 u116 116) u118 118),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z7635,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5166,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R Z6060 u70 70),Z990,Z990⟩,⟨(R u58 Z2139 58),(R (R Z6944 u70 70) u118 118),(R u58 Z2139 58),(R u58 Z2139 58)⟩,(R u58 Z3188 58)⟩,⟨⟨(R u79 Z340 79),(R (R Z5327 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1190 24),Z6248,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2344,Z7158,Z2344,Z2344⟩,Z3372⟩,⟨⟨(R u76 Z602 76),(R (R Z5536 u26 26) u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1497,Z6548,Z1497,Z1497⟩,⟨(R u49 Z2545 49),(R Z7341 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3704⟩,⟨⟨(R u15 Z762 15),Z5833,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1817 u97 97),Z6752,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2871,(R Z7670 u116 116),Z2871,Z2871⟩,(R (R Z4789 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5205,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,(R (R Z6096 u70 70) u118 118),Z1063,Z1063⟩,⟨Z2163,(R (R Z6998 u70 70) u116 116),Z2163,Z2163⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5376 u36 36) u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1248,(R Z6286 u118 118),Z1248,Z1248⟩,⟨(R u102 Z2382 102),(R Z7185 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3489⟩,⟨⟨Z618,(R (R Z5585 u26 26) u90 90),Z618,Z618⟩,⟨Z1534,(R Z6596 u118 118),Z1534,Z1534⟩,⟨(R u49 Z2610 49),(R Z7380 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3767⟩,⟨⟨(R Z887 u17 17),Z5867,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z1977,(R Z6790 u116 116),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z7709 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4835⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5234 u26 26) u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1087 24),Z6154,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2191,Z7056,Z2191,Z2191⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5425 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R Z6344 u118 118),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7246 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3591⟩,⟨⟨Z691,Z5735,Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6648 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7451 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3817⟩,⟨⟨(R Z940 u17 17),Z5966,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6846 u118 118),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3057 127),Z7755,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5112 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R Z6024 u118 118),Z978,Z978⟩,⟨Z2113,(R Z6912 u70 70),Z2113,Z2113⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z272 u38 38),Z5296,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1174,Z6208,Z1174,Z1174⟩,⟨(R u76 Z2284 76),Z7121,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5510 u26 26) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,(R Z6486 u118 118),Z1452,Z1452⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7302,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3663⟩,⟨⟨(R u79 Z747 79),(R (R Z5778 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6715 u70 70),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u63 Z2826 63),Z7645,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4768⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5179,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1010,(R Z6068 u70 70),Z1010,Z1010⟩,⟨(R u58 Z2144 58),(R Z6974 u70 70),(R u58 Z2144 58),(R u58 Z2144 58)⟩,(R u58 Z3196 58)⟩,⟨⟨(R u79 Z346 79),(R (R Z5335 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1194 24),Z6260,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2349,(R Z7167 u116 116),Z2349,Z2349⟩,Z3378⟩,⟨⟨(R u76 Z606 76),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1503,(R Z6560 u116 116),Z1503,Z1503⟩,⟨(R u58 (R u49 Z2549 49) 58),Z7348,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,Z3730⟩,⟨⟨(R u79 Z786 79),Z5844,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6762 u118 118),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7675 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5212 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u81 81),Z6108,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2169,(R Z7017 u70 70),Z2169,Z2169⟩,(R u127 Z3253 127)⟩,⟨⟨Z406,(R (R Z5381 u36 36) u100 100),Z406,Z406⟩,⟨Z1274,Z6310,Z1274,Z1274⟩,⟨Z2387,(R Z7199 u116 116),Z2387,Z2387⟩,Z3496⟩,⟨⟨(R u79 Z646 79),(R (R Z5668 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1541,Z6612,Z1541,Z1541⟩,⟨(R u113 Z2635 113),(R Z7390 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3774⟩,⟨⟨Z903,Z5871,Z903,Z903⟩,⟨Z2002,Z6822,Z2002,Z2002⟩,⟨(R u58 Z2977 58),Z7718,(R u58 Z2977 58),(R u58 Z2977 58)⟩,Z4858⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5261,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1091 24),(R Z6162 u118 118),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2217,Z7062,Z2217,Z2217⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z481 u12 12),(R (R Z5454 u36 36) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1393,Z6428,Z1393,Z1393⟩,⟨Z2465,(R Z7263 u118 118),Z2465,Z2465⟩,Z3613⟩,⟨⟨Z707,Z5752,Z707,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6664 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),(R (R Z7486 u116 116) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3847⟩,⟨⟨Z950,Z5980,Z950,Z950⟩,⟨(R u102 Z2070 102),Z6870,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3068,(R Z7761 u118 118),Z3068,Z3068⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5146,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z982 24),(R Z6036 u70 70),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2130 u97 97),(R Z6921 u70 70),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z309 15),Z5308,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),Z6220,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2300,(R Z7125 u116 116),Z2300,Z2300⟩,Z3326⟩,⟨⟨(R u79 Z556 79),(R (R Z5521 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z6514,Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z7329 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3680⟩,⟨⟨(R u79 Z751 79),(R (R Z5783 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R (R Z6729 u70 70) u118 118),Z1765,Z1765⟩,⟨(R u127 Z2841 127),(R Z7649 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R (R Z4774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5194 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z6078 u70 70),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u58 Z2148 58),(R Z6978 u70 70),(R u58 Z2148 58),(R u58 Z2148 58)⟩,(R (R Z3224 u118 118) u122 122)⟩,⟨⟨Z366,Z5349,Z366,Z366⟩,⟨(R u24 Z1198 24),Z6270,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2360,Z7177,Z2360,Z2360⟩,Z3415⟩,⟨⟨(R u76 Z610 76),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1514,Z6572,Z1514,Z1514⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),Z7356,(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,Z3758⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5848,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1951 102),Z6768,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7680 u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,(R (R Z4814 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5222 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1077 24),Z6130,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2177,(R (R Z7029 u70 70) u118 118),Z2177,Z2177⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z434 65),Z5412,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6324,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u102 Z2392 102),Z7230,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3506⟩,⟨⟨(R u79 Z657 79),(R (R Z5710 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1548 u90 90),(R Z6622 u118 118),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2665,Z7423,Z2665,Z2665⟩,Z3797⟩,⟨⟨(R Z913 u81 81),Z5918,(R Z913 u81 81),(R Z913 u81 81)⟩,⟨Z2027,Z6831,Z2027,Z2027⟩,⟨(R u63 Z3024 63),(R Z7725 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5270 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z6174,Z1095,Z1095⟩,⟨Z2240,(R Z7079 u116 116),Z2240,Z2240⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 Z489 76),(R (R Z5466 u36 36) u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1403,Z6436,Z1403,Z1403⟩,⟨Z2479,(R Z7275 u116 116),Z2479,Z2479⟩,Z3619⟩,⟨⟨(R Z718 u70 70),(R (R Z5764 u36 36) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1644,(R Z6678 u116 116),Z1644,Z1644⟩,⟨(R u113 Z2745 113),(R Z7585 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3861⟩,⟨⟨(R Z965 u81 81),Z5994,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2083,(R (R Z6881 u116 116) u118 118),Z2083,Z2083⟩,⟨(R u58 Z3085 58),(R Z7812 u116 116),(R u58 Z3085 58),(R u58 Z3085 58)⟩,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5088 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z971 24),Z6004,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2102,(R (R Z6898 u70 70) u116 116),Z2102,Z2102⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7843 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5276 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z6188,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2248,Z7113,Z2248,Z2248⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z510 u90 90),(R (R Z5472 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u76 Z1430 76),Z6460,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2504,(R Z7285 u118 118),Z2504,Z2504⟩,Z3637⟩,⟨⟨(R Z723 u70 70),(R (R Z5771 u36 36) u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1656 u88 88),(R Z6692 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2775,(R Z7627 u116 116),Z2775,Z2775⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5154 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z987 24),(R Z6052 u70 70),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2136,(R (R Z6930 u70 70) u118 118),Z2136,Z2136⟩,Z3177⟩,⟨⟨(R u79 Z331 79),Z5316,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1187 24),Z6242,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2330,(R Z7135 u118 118),Z2330,Z2330⟩,Z3353⟩,⟨⟨(R u76 Z599 76),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1494,Z6540,Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z7338,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3699⟩,⟨⟨(R u79 Z757 79),Z5818,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6745 u116 116),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2859,(R Z7664 u116 116),Z2859,Z2859⟩,(R (R Z4785 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5201,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1052,(R (R Z6090 u70 70) u116 116),Z1052,Z1052⟩,⟨Z2154,(R Z6987 u70 70),Z2154,Z2154⟩,(R (R Z3229 u118 118) u122 122)⟩,⟨⟨Z397,Z5370,Z397,Z397⟩,⟨(R u24 Z1205 24),Z6280,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2374 u38 38),Z7182,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3460⟩,⟨⟨(R u76 Z615 76),(R (R Z5571 u26 26) u90 90),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1528,(R Z6590 u116 116),Z1528,Z1528⟩,⟨(R u49 Z2598 49),(R Z7374 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3763⟩,⟨⟨Z864,Z5857,Z864,Z864⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z6776 u116 116),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u49 Z2926 49),(R Z7695 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R (R Z4822 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5230 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1083,Z6148,Z1083,Z1083⟩,⟨(R Z2187 u122 122),Z7042,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R Z6338 u116 116),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7241,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3553⟩,⟨⟨Z671,(R (R Z5715 u36 36) u100 100),Z671,Z671⟩,⟨Z1553,(R Z6642 u116 116),Z1553,Z1553⟩,⟨(R Z2672 u36 36),Z7437,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3813⟩,⟨⟨Z935,Z5960,Z935,Z935⟩,⟨Z2039,Z6842,Z2039,Z2039⟩,⟨(R u127 Z3050 127),(R Z7746 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z975 24),(R Z6018 u116 116),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2108 u33 33),(R Z6905 u70 70),(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨Z268,Z5293,Z268,Z268⟩,⟨Z1167,Z6200,Z1167,Z1167⟩,⟨(R u76 Z2275 76),Z7118,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3317⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5502,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1440 76),Z6476,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2514 49),Z7295,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3644⟩,⟨⟨(R u79 Z744 79),(R (R Z5775 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R Z6704 u116 116) u118 118),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R Z2779 u38 38),Z7638,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5176,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,(R Z6062 u70 70),Z998,Z998⟩,⟨Z2141,(R (R Z6968 u70 70) u116 116),Z2141,Z2141⟩,(R u58 Z3189 58)⟩,⟨⟨(R u79 Z341 79),(R (R Z5329 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1191 24),Z6254,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2345,(R Z7160 u116 116),Z2345,Z2345⟩,Z3373⟩,⟨⟨(R u76 Z603 76),(R (R Z5537 u26 26) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1499,Z6552,Z1499,Z1499⟩,⟨(R u58 (R u49 Z2546 49) 58),Z7343,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,Z3719⟩,⟨⟨(R u15 Z767 15),Z5835,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z6753,Z1871,Z1871⟩,⟨(R u24 Z2872 24),(R Z7671 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z4796⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5207,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1064,Z6102,Z1064,Z1064⟩,⟨Z2164,(R (R Z6999 u70 70) u118 118),Z2164,Z2164⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5378 u36 36) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6288 u118 118),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u102 Z2383 102),(R Z7186 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3491⟩,⟨⟨(R u15 Z621 15),(R (R Z5598 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1535,Z6604,Z1535,Z1535⟩,⟨(R u113 Z2632 113),(R Z7381 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3769⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z5868,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z1978,(R Z6815 u116 116),Z1978,Z1978⟩,⟨(R u113 Z2958 113),(R Z7710 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5237 u36 36) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1088 24),Z6156,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2210,Z7057,Z2210,Z2210⟩,(R u63 Z3268 63)⟩,⟨⟨Z455,(R (R Z5427 u26 26) u90 90),Z455,Z455⟩,⟨Z1388,Z6410,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7254 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3595⟩,⟨⟨Z694,Z5737,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6654,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),Z7469,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3823⟩,⟨⟨(R Z941 u17 17),Z5968,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u102 Z2058 102),(R Z6854 u118 118),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3061 127),(R Z7756 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5114 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R Z6030 u70 70),Z979,Z979⟩,⟨Z2116,(R (R Z6914 u70 70) u116 116),Z2116,Z2116⟩,(R u63 Z3136 63)⟩,⟨⟨(R Z273 u38 38),Z5297,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1176 u88 88),Z6212,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u76 Z2287 76),Z7122,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3322⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1468,(R Z6488 u118 118),Z1468,Z1468⟩,⟨(R u113 Z2525 113),(R Z7304 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3665⟩,⟨⟨(R u79 Z748 79),(R (R Z5779 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1755 102),(R Z6719 u70 70),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2834 127),Z7646,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5186,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z6070 u70 70),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2145,(R Z6975 u70 70),Z2145,Z2145⟩,Z3197⟩,⟨⟨Z349,(R (R Z5336 u26 26) u90 90),Z349,Z349⟩,⟨(R u24 Z1195 24),Z6264,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2351,(R (R Z7170 u116 116) u118 118),Z2351,Z2351⟩,Z3380⟩,⟨⟨(R u76 Z607 76),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1504,(R Z6562 u118 118),Z1504,Z1504⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z7350 u116 116),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,Z3735⟩,⟨⟨(R u79 Z787 79),Z5845,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6764,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7676 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z4806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5215,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u81 81),Z6112,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2171,(R (R Z7020 u70 70) u118 118),Z2171,Z2171⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z414 1),Z5400,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1277,Z6312,Z1277,Z1277⟩,⟨(R u102 Z2389 102),(R Z7200 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3498⟩,⟨⟨(R u79 Z647 79),(R (R Z5669 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1542,Z6616,Z1542,Z1542⟩,⟨(R u113 Z2636 113),(R Z7392 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3793⟩,⟨⟨Z906,Z5872,Z906,Z906⟩,⟨Z2004,Z6824,Z2004,Z2004⟩,⟨(R u58 Z2986 58),(R Z7720 u116 116),(R u58 Z2986 58),(R u58 Z2986 58)⟩,(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5265,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1092 24),(R Z6164 u118 118),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2236,Z7063,Z2236,Z2236⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5457,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1394,Z6430,Z1394,Z1394⟩,⟨Z2475,(R Z7269 u116 116),Z2475,Z2475⟩,Z3614⟩,⟨⟨Z709,(R (R Z5761 u36 36) u100 100),Z709,Z709⟩,⟨Z1606,(R Z6668 u118 118),Z1606,Z1606⟩,⟨(R u113 Z2739 113),Z7567,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3848⟩,⟨⟨Z951,Z5984,Z951,Z951⟩,⟨(R u102 Z2071 102),(R Z6875 u116 116),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3071,(R Z7763 u116 116),Z3071,Z3071⟩,Z5057⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5149 u36 36) u100 100),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z983 24),(R Z6038 u70 70),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2131 u97 97),(R Z6922 u70 70),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z315 15),Z5309,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1183 24),(R Z6222 u116 116),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2303,(R Z7126 u118 118),Z2303,Z2303⟩,Z3327⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,(R Z6524 u116 116),Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z7332,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3684⟩,⟨⟨(R u79 Z752 79),(R (R Z5784 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,Z6731,Z1782,Z1782⟩,⟨(R u127 Z2847 127),Z7655,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4777⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5196,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z6080 u70 70),Z1023,Z1023⟩,⟨(R u58 Z2150 58),(R (R Z6979 u70 70) u116 116),(R u58 Z2150 58),(R u58 Z2150 58)⟩,(R (R Z3225 u118 118) u122 122)⟩,⟨⟨(R u24 Z369 24),Z5352,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1199 24),Z6272,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2361,Z7178,Z2361,Z2361⟩,Z3417⟩,⟨⟨(R u76 Z611 76),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1515,Z6576,Z1515,Z1515⟩,⟨Z2594,Z7357,Z2594,Z2594⟩,Z3759⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5850,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1952 102),Z6769,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7682 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,(R (R Z4815 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,(R (R Z5224 u26 26) u90 90),Z139,Z139⟩,⟨(R u24 Z1078 24),Z6132,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2180,(R (R Z7031 u70 70) u116 116),Z2180,Z2180⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z437 65),Z5416,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6328,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u102 Z2394 102),Z7233,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3517⟩,⟨⟨(R u79 Z658 79),(R (R Z5711 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1549 u90 90),(R Z6624 u118 118),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2668 u36 36),Z7426,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3799⟩,⟨⟨(R (R Z914 u81 81) u90 90),Z5934,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2028,Z6832,Z2028,Z2028⟩,⟨(R u63 Z3025 63),(R Z7727 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5271 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1096,Z6176,Z1096,Z1096⟩,⟨Z2241,Z7108,Z2241,Z2241⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z496 76),(R (R Z5467 u36 36) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1412,(R Z6438 u116 116),Z1412,Z1412⟩,⟨Z2491,(R Z7276 u118 118),Z2491,Z2491⟩,Z3620⟩,⟨⟨(R Z719 u70 70),(R (R Z5765 u36 36) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1645,(R Z6680 u116 116),Z1645,Z1645⟩,⟨(R Z2750 u118 118),(R Z7595 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3866⟩,⟨⟨(R Z966 u81 81),Z5996,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2084,(R Z6884 u70 70),Z2084,Z2084⟩,⟨(R u58 Z3086 58),(R Z7824 u116 116),(R u58 Z3086 58),(R u58 Z3086 58)⟩,(R (R Z5074 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5100,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,Z6008,Z972,Z972⟩,⟨(R Z2104 u33 33),(R (R Z6899 u70 70) u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7844 u118 118),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z239 65),Z5285,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z6194,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2254,Z7114,Z2254,Z2254⟩,(R u127 Z3299 127)⟩,⟨⟨Z512,Z5486,Z512,Z512⟩,⟨(R u76 Z1437 76),Z6464,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2505,(R Z7287 u116 116),Z2505,Z2505⟩,Z3639⟩,⟨⟨(R u15 Z741 15),(R (R Z5772 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),(R Z6694 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2776 u38 38),(R (R Z7630 u116 116) u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5155 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z988 24),(R Z6054 u70 70),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2137,(R Z6935 u70 70),Z2137,Z2137⟩,(R u58 Z3182 58)⟩,⟨⟨(R u79 Z334 79),(R (R Z5317 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1188 24),Z6244,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2339,(R Z7149 u116 116),Z2339,Z2339⟩,Z3357⟩,⟨⟨(R u76 Z600 76),(R (R Z5534 u26 26) u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1495,Z6544,Z1495,Z1495⟩,⟨(R u58 (R u49 Z2543 49) 58),Z7339,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,Z3701⟩,⟨⟨(R u15 Z760 15),Z5819,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6746 u118 118),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2860,(R Z7665 u118 118),Z2860,Z2860⟩,Z4787⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5203,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1053,(R (R Z6092 u70 70) u116 116),Z1053,Z1053⟩,⟨(R u58 Z2155 58),(R (R Z6989 u70 70) u116 116),(R u58 Z2155 58),(R u58 Z2155 58)⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5372,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1235,(R Z6282 u116 116),Z1235,Z1235⟩,⟨(R u102 Z2376 102),Z7183,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3465⟩,⟨⟨(R u76 Z616 76),(R (R Z5572 u26 26) u90 90),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1529,(R Z6592 u116 116),Z1529,Z1529⟩,⟨(R u49 Z2607 49),(R Z7375 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3764⟩,⟨⟨(R (R Z885 u17 17) u26 26),Z5859,(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z6777 u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u49 Z2932 49),(R Z7702 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4823 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5231 u26 26) u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1085,Z6150,Z1085,Z1085⟩,⟨(R Z2188 u122 122),(R Z7050 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3264⟩,⟨⟨(R u65 Z449 65),(R (R Z5423 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z6340 u116 116),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7243,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3575⟩,⟨⟨Z688,(R (R Z5716 u36 36) u100 100),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6644 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u36 36),(R Z7441 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3814⟩,⟨⟨Z936,Z5962,Z936,Z936⟩,⟨Z2040,Z6844,Z2040,Z2040⟩,⟨(R u127 Z3051 127),(R Z7752 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5109 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z976 24),(R Z6020 u116 116),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2110,(R Z6906 u70 70),Z2110,Z2110⟩,Z3124⟩,⟨⟨(R Z270 u38 38),Z5294,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1168,Z6202,Z1168,Z1168⟩,⟨(R u76 Z2278 76),Z7119,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3318⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5504,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1442 u90 90),Z6480,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2515 49),Z7297,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3647⟩,⟨⟨(R u79 Z745 79),(R (R Z5776 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6713 u70 70),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2806,(R Z7640 u116 116),Z2806,Z2806⟩,Z4752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5177,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R Z6064 u70 70),Z999,Z999⟩,⟨(R u58 Z2142 58),(R Z6971 u70 70),(R u58 Z2142 58),(R u58 Z2142 58)⟩,(R u58 Z3194 58)⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1192 24),Z6256,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2347,Z7163,Z2347,Z2347⟩,Z3375⟩,⟨⟨(R u76 Z604 76),(R (R Z5539 u26 26) u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1500,Z6556,Z1500,Z1500⟩,⟨(R u49 Z2547 49),Z7344,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3722⟩,⟨⟨(R u15 Z768 15),Z5841,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,Z6757,Z1885,Z1885⟩,⟨(R u24 Z2875 24),Z7673,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z4798⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5208 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u81 81),Z6104,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2166,(R (R Z7006 u70 70) u116 116),Z2166,Z2166⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z404 u88 88),(R (R Z5379 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6304,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u102 Z2385 102),Z7191,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3493⟩,⟨⟨(R u15 Z622 15),(R (R Z5615 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,Z6608,Z1536,Z1536⟩,⟨(R u113 Z2633 113),(R Z7385 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3771⟩,⟨⟨(R (R Z889 u17 17) u26 26),Z5869,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z1983,Z6818,Z1983,Z1983⟩,⟨(R Z2961 u122 122),(R Z7715 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4852⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5248 u36 36) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1089 24),(R Z6158 u116 116),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2212,Z7058,Z2212,Z2212⟩,(R u63 Z3269 63)⟩,⟨⟨Z459,(R (R Z5428 u26 26) u90 90),Z459,Z459⟩,⟨Z1390,Z6412,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7255 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3596⟩,⟨⟨Z703,Z5746,Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6656,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2712 49),(R Z7472 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3830⟩,⟨⟨Z948,Z5970,Z948,Z948⟩,⟨(R u102 Z2059 102),(R Z6861 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3062 127),Z7759,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5128 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R Z6032 u70 70),Z980,Z980⟩,⟨Z2122,(R (R Z6915 u70 70) u118 118),Z2122,Z2122⟩,(R u63 Z3140 63)⟩,⟨⟨Z300,Z5299,Z300,Z300⟩,⟨(R Z1177 u88 88),Z6214,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2289 u100 100),Z7123,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3324⟩,⟨⟨(R u79 Z551 79),(R (R Z5514 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z6494,Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z7305 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3666⟩,⟨⟨(R u79 Z749 79),(R (R Z5781 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1756 102),(R Z6720 u70 70),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2837 127),Z7647,(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5191,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z6072 u70 70),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u58 Z2146 58),(R Z6976 u70 70),(R u58 Z2146 58),(R u58 Z2146 58)⟩,Z3201⟩,⟨⟨Z353,(R (R Z5337 u26 26) u90 90),Z353,Z353⟩,⟨(R u24 Z1196 24),Z6266,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2352,Z7175,Z2352,Z2352⟩,Z3395⟩,⟨⟨(R u76 Z608 76),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1508,(R Z6564 u118 118),Z1508,Z1508⟩,⟨(R u49 Z2551 49),(R Z7351 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3745⟩,⟨⟨(R u79 Z788 79),Z5846,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1906 102),Z6766,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7678,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z4810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5219,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1075 u81 81),Z6120,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2173,(R (R Z7024 u70 70) u116 116),Z2173,Z2173⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z415 1),Z5402,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6314,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2390,(R Z7224 u116 116),Z2390,Z2390⟩,Z3500⟩,⟨⟨(R u79 Z648 79),Z5700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1546,(R Z6618 u116 116),Z1546,Z1546⟩,⟨Z2652,(R Z7393 u118 118),Z2652,Z2652⟩,Z3794⟩,⟨⟨(R (R Z911 u81 81) u90 90),Z5882,(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨Z2006,(R Z6826 u116 116),Z2006,Z2006⟩,⟨(R u58 (R Z2989 u26 26) 58),Z7723,(R u58 (R Z2989 u26 26) 58),(R u58 (R Z2989 u26 26) 58)⟩,(R (R Z4861 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5267,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1093,Z6170,Z1093,Z1093⟩,⟨Z2237,(R Z7065 u116 116),Z2237,Z2237⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z484 u26 26),Z5461,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1399,Z6432,Z1399,Z1399⟩,⟨Z2477,(R Z7270 u118 118),Z2477,Z2477⟩,Z3615⟩,⟨⟨Z710,(R (R Z5762 u36 36) u100 100),Z710,Z710⟩,⟨(R u24 Z1617 24),Z6674,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2743 113),Z7573,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3854⟩,⟨⟨Z960,Z5990,Z960,Z960⟩,⟨(R u102 Z2072 102),(R Z6878 u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u58 Z3073 58),(R Z7764 u118 118),(R u58 Z3073 58),(R u58 Z3073 58)⟩,(R (R Z5059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5151 u36 36) u100 100),Z35,Z35⟩,⟨Z984,(R Z6040 u70 70),Z984,Z984⟩,⟨(R Z2133 u97 97),(R Z6923 u70 70),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z318 15),Z5310,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1184 24),(R Z6224 u116 116),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2318,Z7131,Z2318,Z2318⟩,Z3328⟩,⟨⟨(R u76 Z593 76),(R (R Z5525 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1482,Z6534,Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z7333,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3686⟩,⟨⟨(R u79 Z753 79),(R (R Z5785 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6732,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u127 Z2850 127),Z7661,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4781⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5197,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u17 17),(R Z6082 u70 70),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2151,(R (R Z6980 u70 70) u118 118),Z2151,Z2151⟩,(R Z3226 u122 122)⟩,⟨⟨(R u24 Z372 24),(R (R Z5353 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1200 24),Z6274,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2364,Z7179,Z2364,Z2364⟩,Z3418⟩,⟨⟨(R u76 Z612 76),(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1516,Z6580,Z1516,Z1516⟩,⟨(R u49 Z2595 49),(R Z7359 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3760⟩,⟨⟨(R u79 Z792 79),Z5851,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1955 102),Z6771,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2912,(R Z7683 u118 118),Z2912,Z2912⟩,(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),Z141,Z141⟩,⟨(R u24 Z1079 24),Z6136,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2183 u122 122),(R (R (R Z7034 u70 70) u116 116) u118 118),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5418 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1287 u81 81),Z6330,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2397,Z7234,Z2397,Z2397⟩,Z3519⟩,⟨⟨(R u79 Z659 79),(R (R Z5712 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1550,Z6632,Z1550,Z1550⟩,⟨Z2669,Z7429,Z2669,Z2669⟩,Z3800⟩,⟨⟨(R (R Z915 u81 81) u90 90),Z5935,(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨Z2029,Z6835,Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z7728 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4866 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5273 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1107,Z6182,Z1107,Z1107⟩,⟨Z2242,Z7110,Z2242,Z2242⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z498 76),(R (R Z5469 u36 36) u100 100),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1425,(R Z6440 u116 116),Z1425,Z1425⟩,⟨Z2497,(R Z7280 u116 116),Z2497,Z2497⟩,Z3632⟩,⟨⟨Z720,(R (R Z5766 u36 36) u100 100),Z720,Z720⟩,⟨(R Z1653 u88 88),(R Z6682 u118 118),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2755,(R Z7616 u118 118),Z2755,Z2755⟩,Z3868⟩,⟨⟨(R Z967 u81 81),Z5998,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2089,(R Z6885 u70 70),Z2089,Z2089⟩,⟨(R u58 Z3087 58),Z7833,(R u58 Z3087 58),(R u58 Z3087 58)⟩,(R (R Z5078 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5103 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z973,Z6012,Z973,Z973⟩,⟨(R Z2105 u33 33),(R Z6901 u70 70),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7849 u116 116) u118 118),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z244 u70 70),Z5290,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1129,Z6196,Z1129,Z1129⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z7115 u116 116),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z525 15),Z5491,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1438,Z6472,Z1438,Z1438⟩,⟨(R u49 Z2509 49),(R Z7288 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3641⟩,⟨⟨(R u79 Z742 79),(R (R Z5773 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R Z6696 u118 118),Z1712,Z1712⟩,⟨(R Z2777 u38 38),Z7633,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5156 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z989 24),(R Z6056 u70 70),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2138,(R (R Z6943 u70 70) u116 116),Z2138,Z2138⟩,(R u58 Z3183 58)⟩,⟨⟨(R u79 Z335 79),Z5324,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1189 24),Z6246,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2343,(R Z7156 u118 118),Z2343,Z2343⟩,Z3359⟩,⟨⟨(R u76 Z601 76),(R (R Z5535 u26 26) u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1496,Z6546,Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R Z7340 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3703⟩,⟨⟨(R u15 Z761 15),Z5824,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6748,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2870,Z7668,Z2870,Z2870⟩,Z4788⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5204,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1057,(R (R Z6094 u70 70) u118 118),Z1057,Z1057⟩,⟨(R u58 Z2156 58),(R (R Z6990 u70 70) u118 118),(R u58 Z2156 58),(R u58 Z2156 58)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z401 u70 70),(R (R Z5375 u36 36) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1247,(R Z6284 u116 116),Z1247,Z1247⟩,⟨(R u102 Z2379 102),Z7184,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3488⟩,⟨⟨(R u76 Z617 76),(R (R Z5581 u26 26) u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1530,(R Z6594 u118 118),Z1530,Z1530⟩,⟨(R u49 Z2609 49),Z7378,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3765⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z5865,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z6782,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u113 Z2953 113),(R Z7703 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4825 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z5232 u26 26) u90 90),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1086,Z6152,Z1086,Z1086⟩,⟨Z2189,Z7053,Z2189,Z2189⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5424 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z6342 u118 118),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7245 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3578⟩,⟨⟨Z689,Z5730,Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6646 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R Z7442 u118 118),Z2700,Z2700⟩,Z3816⟩,⟨⟨Z937,Z5964,Z937,Z937⟩,⟨Z2050,(R Z6845 u116 116),Z2050,Z2050⟩,⟨(R u127 Z3056 127),Z7754,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5110 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z977 24),(R Z6022 u118 118),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2112,(R Z6910 u70 70),Z2112,Z2112⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z271 u38 38),Z5295,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1171,Z6204,Z1171,Z1171⟩,⟨(R u76 Z2281 76),Z7120,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3319⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5508,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,(R Z6482 u116 116),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z7298,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3661⟩,⟨⟨(R u79 Z746 79),(R (R Z5777 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6714 u70 70),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u63 Z2814 63),(R Z7641 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z4754 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5178,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,(R Z6066 u70 70),Z1004,Z1004⟩,⟨Z2143,(R Z6972 u70 70),Z2143,Z2143⟩,(R u58 Z3195 58)⟩,⟨⟨(R u79 Z344 79),(R (R Z5333 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1193 24),Z6258,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2348,(R Z7164 u116 116),Z2348,Z2348⟩,Z3376⟩,⟨⟨(R u76 Z605 76),(R (R Z5541 u26 26) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1502,(R Z6558 u116 116),Z1502,Z1502⟩,⟨(R u49 Z2548 49),Z7346,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3729⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5843,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1887,(R Z6761 u116 116),Z1887,Z1887⟩,⟨(R u24 Z2878 24),Z7674,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5211,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u81 81),Z6106,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2167,(R (R Z7007 u70 70) u118 118),Z2167,Z2167⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z5380 u36 36) u100 100),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1273,Z6308,Z1273,Z1273⟩,⟨Z2386,Z7195,Z2386,Z2386⟩,Z3495⟩,⟨⟨(R u79 Z645 79),(R (R Z5653 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1540,Z6610,Z1540,Z1540⟩,⟨(R u113 Z2634 113),(R Z7389 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3773⟩,⟨⟨Z902,Z5870,Z902,Z902⟩,⟨Z2001,Z6819,Z2001,Z2001⟩,⟨(R u58 Z2966 58),(R Z7716 u118 118),(R u58 Z2966 58),(R u58 Z2966 58)⟩,Z4856⟩⟩,⟨⟨⟨Z179,(R (R Z5258 u36 36) u100 100),Z179,Z179⟩,⟨(R u24 Z1090 24),(R Z6160 u116 116),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2214,Z7059,Z2214,Z2214⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z5430 u26 26) u90 90),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1392,Z6416,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7262 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3603⟩,⟨⟨Z704,Z5748,Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6660,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7483 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3842⟩,⟨⟨Z949,Z5972,Z949,Z949⟩,⟨(R u102 Z2060 102),(R Z6867 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3063 127),(R Z7760 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5138 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z981 24),(R Z6034 u70 70),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2125,(R Z6920 u70 70),Z2125,Z2125⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z308 15),Z5301,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),Z6216,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2295,Z7124,Z2295,Z2295⟩,Z3325⟩,⟨⟨(R u79 Z555 79),(R (R Z5520 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z6504,Z1478,Z1478⟩,⟨(R u113 Z2527 113),Z7322,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3668⟩,⟨⟨(R u79 Z750 79),(R (R Z5782 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6728 u70 70) u116 116),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u127 Z2840 127),Z7648,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5193,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z6076 u70 70),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2147,(R Z6977 u70 70),Z2147,Z2147⟩,Z3213⟩,⟨⟨(R u24 Z365 24),(R (R Z5339 u26 26) u90 90),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1197 24),Z6268,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2358,Z7176,Z2358,Z2358⟩,Z3412⟩,⟨⟨(R u76 Z609 76),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1510,Z6570,Z1510,Z1510⟩,⟨(R u113 Z2577 113),Z7353,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3756⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5847,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1923 u97 97),Z6767,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7679 u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5220,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1076,Z6124,Z1076,Z1076⟩,⟨Z2175,(R (R Z7028 u70 70) u116 116),Z2175,Z2175⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z426 1),Z5409,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6320,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u102 Z2391 102),(R Z7225 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3501⟩,⟨⟨(R u79 Z656 79),(R (R Z5709 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1547 u90 90),(R Z6620 u116 116),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2656,(R (R Z7395 u116 116) u118 118),Z2656,Z2656⟩,Z3795⟩,⟨⟨(R (R Z912 u81 81) u90 90),Z5890,(R (R Z912 u81 81) u90 90),(R (R Z912 u81 81) u90 90)⟩,⟨Z2009,Z6829,Z2009,Z2009⟩,⟨(R u58 (R Z2990 u26 26) 58),(R Z7724 u116 116),(R u58 (R Z2990 u26 26) 58),(R u58 (R Z2990 u26 26) 58)⟩,(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z5269 u36 36) u100 100),Z194,Z194⟩,⟨Z1094,Z6172,Z1094,Z1094⟩,⟨Z2238,(R Z7066 u118 118),Z2238,Z2238⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z486 76),(R (R Z5465 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1401,Z6434,Z1401,Z1401⟩,⟨Z2478,Z7273,Z2478,Z2478⟩,Z3618⟩,⟨⟨Z716,(R (R Z5763 u36 36) u100 100),Z716,Z716⟩,⟨Z1629,Z6676,Z1629,Z1629⟩,⟨(R u113 Z2744 113),(R Z7576 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3860⟩,⟨⟨(R Z964 u81 81),Z5992,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2081 u100 100),(R Z6879 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u58 Z3082 58),(R (R Z7766 u116 116) u118 118),(R u58 Z3082 58),(R u58 Z3082 58)⟩,(R (R Z5063 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5152 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,(R Z6042 u70 70),Z985,Z985⟩,⟨(R Z2134 u97 97),(R Z6927 u70 70),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z320 15),Z5311,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1185 24),(R Z6226 u118 118),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2326,Z7132,Z2326,Z2326⟩,Z3351⟩,⟨⟨(R u76 Z594 76),(R (R Z5529 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1483,Z6536,Z1483,Z1483⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7335,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3690⟩,⟨⟨(R u79 Z754 79),(R (R Z5787 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6736,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u127 Z2852 127),Z7662,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4783⟩⟩,⟨⟨⟨Z88,(R (R Z5198 u36 36) u100 100),Z88,Z88⟩,⟨(R Z1048 u17 17),(R Z6084 u70 70),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u58 Z2152 58),(R Z6982 u70 70),(R u58 Z2152 58),(R u58 Z2152 58)⟩,(R Z3227 u118 118)⟩,⟨⟨Z375,Z5360,Z375,Z375⟩,⟨(R u24 Z1201 24),Z6276,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2367,Z7180,Z2367,Z2367⟩,Z3420⟩,⟨⟨(R u76 Z613 76),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1520,Z6584,Z1520,Z1520⟩,⟨(R u49 Z2596 49),(R Z7360 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3761⟩,⟨⟨(R u79 Z793 79),Z5852,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1961 102),Z6774,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R (R Z7685 u116 116) u118 118),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5228 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1080 24),Z6140,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2185 u122 122),Z7037,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5419 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z6332,Z1341,Z1341⟩,⟨Z2401,(R Z7235 u116 116),Z2401,Z2401⟩,Z3524⟩,⟨⟨(R u79 Z660 79),(R (R Z5713 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1551 u90 90),Z6636,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2670 u36 36),(R Z7431 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3810⟩,⟨⟨Z917,(R Z5954 u70 70),Z917,Z917⟩,⟨Z2030,(R Z6836 u116 116),Z2030,Z2030⟩,⟨(R u127 Z3045 127),(R (R Z7730 u116 116) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4867 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5274 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1123 u70 70) u88 88),Z6184,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2243,Z7111,Z2243,Z2243⟩,(R u127 Z3296 127)⟩,⟨⟨(R u76 Z500 76),(R (R Z5470 u36 36) u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1426 76),Z6450,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2502,Z7283,Z2502,Z2502⟩,Z3633⟩,⟨⟨(R Z721 u70 70),(R (R Z5768 u36 36) u100 100),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1654 u88 88),(R Z6684 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2762,Z7623,Z2762,Z2762⟩,Z3874⟩,⟨⟨(R Z969 u81 81),Z6000,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2095,(R Z6889 u70 70),Z2095,Z2095⟩,⟨Z3088,(R Z7834 u116 116),Z3088,Z3088⟩,Z5085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25221 ok25221)
