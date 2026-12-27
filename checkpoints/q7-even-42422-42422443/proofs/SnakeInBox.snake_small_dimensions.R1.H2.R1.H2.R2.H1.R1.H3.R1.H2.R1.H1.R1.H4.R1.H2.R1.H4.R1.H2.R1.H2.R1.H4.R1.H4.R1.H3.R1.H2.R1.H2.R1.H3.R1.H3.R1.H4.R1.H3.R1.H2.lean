import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s28484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 6936804531906789441586) (lf 57349)) (node (lf 1400995) (lf 138549740404760) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 1004396186398179364) (lf 13893197963) (lf 13893197963)) (node (lf 113643749955258445950943288) (lf 747674511205515276) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1138699) (lf 878301993364799516) (lf 1044946171204288580) (lf 1138699)) (node (lf 26941189349415) (lf 9297996768450533867548) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 122608163455024) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 1044932980017791026) (lf 2023647) (lf 2023647))) (node (node (lf 114908697059469) (lf 107214598504502) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 927837187193028654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 122609505796164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 9002812838871671652388) (lf 3326245) (lf 3326245))) (node (node (lf 51129505521677) (lf 702640714760290320) (lf 51129505521677) (lf 51129505521677)) (node (lf 532543) (lf 1044909887320743944) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 81372987817992) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 1044926380263669798) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1204363) (lf 837759150552727568) (lf 1044932977064706098) (lf 1204363)) (node (lf 100616656707719) (lf 981886979388424216) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 909832139095752740) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315739) (lf 9002839847275296391180) (lf 16846315739) (lf 16846315739))) (node (node (lf 7453250302387237781643) (lf 102265857007674) (lf 9003056051943247773766) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 981880387553411118) (lf 3288719377) (lf 3288719377)) (node (lf 68725987057755) (lf 134148203733040) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 945859285773598780) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161191059) (lf 107215269396544) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897448) (lf 1135007169977778230) (lf 105565532897448) (lf 105565532897448)) (node (lf 7449944167) (lf 909835982755938374) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 909817289648930852) (lf 3244337) (lf 3244337))) (node (node (lf 8117288054694580748428) (lf 783705505771405328) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197728441) (lf 105012756250636) (lf 141300197728441) (lf 141300197728441)) (node (lf 8657903665) (lf 801715503818473480) (lf 8657903665) (lf 8657903665)) (node (lf 3440993) (lf 846774590507466800) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 107212852920344) (lf 101162318069816) (lf 11074183301)) (node (lf 101716168319113) (lf 119853210615832) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465169) (lf 1099000915631702052) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792889672658288700) (lf 828752501322219556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1187981) (lf 138549740404771) (lf 1187981) (lf 1187981)) (node (lf 1089973376418857106) (lf 105564391342144) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16980353181) (lf 1098983324385181746) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 1098999265290518620) (lf 3293449) (lf 3293449))) (node (node (lf 12282159239) (lf 13087211606) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 1135020364117311566) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076870068535266164902) (lf 122609103372362) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 9002947946860493013028) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 864770299735310352) (lf 1826977) (lf 1826977)) (node (lf 178125514752004) (lf 122606553563172) (lf 178125514752004) (lf 178125514752004)) (node (lf 16577880243) (lf 7305739390291907379208) (lf 16577880243) (lf 16577880243)) (node (lf 3195245) (lf 1098979471933243440) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13356032135) (lf 13086933016) (lf 1098981670956597308) (lf 13356032135)) (node (lf 15772016811) (lf 6862972507520915324956) (lf 15772016811) (lf 15772016811)) (node (lf 133605361344659) (lf 860288695306485802) (lf 133605361344659) (lf 133605361344659)) (node (lf 1007735) (lf 1098971777499824170) (lf 1007735) (lf 1007735))) (node (node (lf 13892706439) (lf 95663954616366) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 7600878309163263246382) (lf 1499191) (lf 1499191)) (node (lf 876579) (lf 1099000916973879352) (lf 876579) (lf 876579)) (node (lf 3375389) (lf 846766893926055972) (lf 3375389) (lf 3375389))) (node (node (lf 6107127827) (lf 837748699420622864) (lf 6107127827) (lf 6107127827)) (node (lf 4362575901) (lf 738665112055087112) (lf 4362575901) (lf 4362575901)) (node (lf 109412288176133265261412394) (lf 1098999268176199772) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227975) (lf 1044926379994775590) (lf 3227975) (lf 3227975))) (node (node (lf 4362346521) (lf 837755296490422296) (lf 4362346521) (lf 4362346521)) (node (lf 1630345) (lf 108861584040006) (lf 1630345) (lf 1630345)) (node (lf 8121147495) (lf 936823496532164616) (lf 8121147495) (lf 8121147495)) (node (lf 3424633) (lf 990900775847247920) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155655) (lf 107215269134371) (lf 8117396152626348228658) (lf 155655)) (node (lf 11342749829) (lf 95663283355672) (lf 11342749829) (lf 11342749829)) (node (lf 14832771275) (lf 860285396368900132) (lf 14832771275) (lf 14832771275)) (node (lf 13872528070710125199416) (lf 76970377740300) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5033271307) (lf 927848736091652124) (lf 1098992666072973380) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 9298023790048298139676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626206978123) (lf 14965833776) (lf 67626206978123) (lf 67626206978123)) (node (lf 1827007) (lf 101165002424376) (lf 1827007) (lf 1827007))) (node (node (lf 936828446616682632) (lf 927848738104918074) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515577) (lf 981880382721572910) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 120952655151172) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 7748461263454904713252) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998020239958042) (lf 837761899331797008) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1581247) (lf 1098953083654496264) (lf 1581247) (lf 1581247)) (node (lf 16040911023) (lf 1098959682066612232) (lf 16040911023) (lf 16040911023)) (node (lf 3424599) (lf 93463052156970) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 927831143100301328) (lf 9002947954557074407474) (lf 1089541)) (node (lf 127005875364007) (lf 105558888153112) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300615) (lf 936838888822538276) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846119099) (lf 936825693676273676) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887580933094851559428) (lf 105564391104576) (lf 990906274479308880) (lf 9887580933094851559428)) (node (lf 3959873587) (lf 864791195288076342) (lf 3959873587) (lf 3959873587)) (node (lf 1567320846489067610) (lf 1004403883919212594) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3187075) (lf 1098981673104474172) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 113262784593998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897448) (lf 9298140900131284402234) (lf 105565532897448) (lf 105565532897448)) (node (lf 7986798663) (lf 1044943972181205062) (lf 7986798663) (lf 7986798663)) (node (lf 3391797) (lf 90167201792036) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615890572) (lf 9297942718657935556624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 909804096918732812) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13577380159482652917808) (lf 891787497708060680) (lf 13577380159482652917808) (lf 13577380159482652917808)) (node (lf 3539297) (lf 1044932977064558640) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617319431) (lf 13087604760) (lf 936849884811231288) (lf 2617319431)) (node (lf 828755251310133384) (lf 138546787385368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712273) (lf 1004403883113906214) (lf 1712273) (lf 1712273)) (node (lf 139105067245757) (lf 1044925283436396580) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1171471) (lf 819750793317302307) (lf 1171471) (lf 1171471)) (node (lf 7852204083) (lf 1135020367070330958) (lf 7852204083) (lf 7852204083)) (node (lf 778327) (lf 105015709040696) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 747687701318516772) (lf 3244301) (lf 3244301))) (node (node (lf 10330428900450345598984) (lf 119859854442586) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010609527555859234970) (lf 1135026961187078234) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1621361843598311524) (lf 1044957723055947856) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473729) (lf 990882085223497764) (lf 3473729) (lf 3473729))) (node (node (lf 1826971) (lf 9298086833846011674640) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 9932628016) (lf 47834057990151) (lf 47834057990151)) (node (lf 2007157) (lf 9002839845076273135624) (lf 2007157) (lf 2007157)) (node (lf 3285391) (lf 990895278289027120) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 10939727896) (lf 936852083834486844) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 8043564128240474112028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728661) (lf 1004411579963850794) (lf 1728661) (lf 1728661)) (node (lf 974943) (lf 9932668976) (lf 974943) (lf 974943))) (node (node (lf 9346855575561) (lf 1135002774548742190) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 819750797746552878) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925349) (lf 990896933999181884) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 936838887815643172) (lf 3490077) (lf 3490077))) (node (node (lf 12550643867) (lf 981863889643962384) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 105012487651336) (lf 12953559227) (lf 12953559227)) (node (lf 16846250155) (lf 127558314983528) (lf 16846250155) (lf 16846250155)) (node (lf 3195211) (lf 8117369124431514189862) (lf 3195211) (lf 3195211))) (node (node (lf 6510092321) (lf 981870486713761816) (lf 6510092321) (lf 6510092321)) (node (lf 15638077577) (lf 122609640570962) (lf 15638077577) (lf 15638077577)) (node (lf 7986896951) (lf 9003056017858387312648) (lf 7986896951) (lf 7986896951)) (node (lf 3187075) (lf 1044949469739221040) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 107212047581200) (lf 7674692309255023198258) (lf 1138821)) (node (lf 56628540203047) (lf 1135002771930857496) (lf 56628540203047) (lf 56628540203047)) (node (lf 14765654218) (lf 1004403882979688484) (lf 14765654218) (lf 14765654218)) (node (lf 8389615675) (lf 6789203536828359393292) (lf 8389615675) (lf 8389615675))) (node (node (lf 9597722763) (lf 107212853477404) (lf 120953527566404) (lf 9597722763)) (node (lf 131403384938639) (lf 85769960816668) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139035) (lf 120959097602096) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 945857086750343224) (lf 1056893) (lf 1056893))) (node (node (lf 1204243) (lf 107214866939962) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 1135002771931267118) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693605) (lf 127558314950724) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 9002839860469435924516) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 981877087407915024) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 122605479755788) (lf 1581121) (lf 1581121)) (node (lf 7449976881) (lf 7674584199774221926408) (lf 7449976881) (lf 7449976881)) (node (lf 3490139) (lf 7674674290458467172394) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 981874338628845584) (lf 1098976173398786098) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 113255469662232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297862) (lf 990882084351082532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727732019293) (lf 8560226075896518934540) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1206980094371930116) (lf 11275075619) (lf 9003056058540317540434) (lf 1206980094371930116)) (node (lf 92487031319406406267060242) (lf 864793394311331898) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16980353243) (lf 122607492431922) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 134150351650884) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 113257751363619) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 105559559422016) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577798375) (lf 1098987168514957382) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 7674755351953225105444) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 819734303461523472) (lf 221207) (lf 221207)) (node (lf 565315) (lf 1004423672578670604) (lf 565315) (lf 565315)) (node (lf 7986896979) (lf 1098953083654111240) (lf 7986896979) (lf 7986896979)) (node (lf 3309923) (lf 101159633616944) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4765048839) (lf 107214597963800) (lf 9003002001051137835064) (lf 4765048839)) (node (lf 1044936279962452104) (lf 837761900137103388) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 63227757748243) (lf 1004423674323501094) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104664395965) (lf 1044926382948024358) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5301985295) (lf 864786790262095907) (lf 5301985295) (lf 5301985295)) (node (lf 4094107685) (lf 119858042503258) (lf 4094107685) (lf 4094107685)) (node (lf 12987084341976450695248) (lf 1004417078461595704) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408145) (lf 765702099828031524) (lf 3408145) (lf 3408145))) (node (node (lf 10330428900450345598984) (lf 13087211616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 127558314950719) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 1004423677276291154) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 1098968476817391652) (lf 3178821) (lf 3178821))) (node (node (lf 1826959) (lf 981863891657768976) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 122607493087282) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389599349) (lf 9002857859474782650376) (lf 8389599349) (lf 8389599349)) (node (lf 3482023) (lf 108856349327408) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188963496369373188) (lf 138549404860440) (lf 9003002003250161090620) (lf 1188963496369373188)) (node (lf 12684927117) (lf 6863008536317934354460) (lf 12684927117) (lf 12684927117)) (node (lf 1810581) (lf 122606955888682) (lf 1810581) (lf 1810581)) (node (lf 2105583) (lf 120956211920944) (lf 2105583) (lf 2105583))) (node (node (lf 26939175837705) (lf 927841589735833654) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 837765196256067630) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 122608163848252) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 90167201628196) (lf 3440927) (lf 3440927))) (node (node (lf 12550627467) (lf 756690508969115664) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 1004406080123928584) (lf 16980091067) (lf 16980091067)) (node (lf 8389501029) (lf 134148204101727) (lf 8389501029) (lf 8389501029)) (node (lf 3359055) (lf 828753598149492774) (lf 3359055) (lf 3359055))) (node (node (lf 105563922071696) (lf 95668786282520) (lf 105563922071696) (lf 105563922071696)) (node (lf 58829979639883) (lf 127558315311208) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 936830095749414924) (lf 16577781943) (lf 16577781943)) (node (lf 3416479) (lf 115455969345584) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 107213659176976) (lf 9002857882564526833714) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 100062001020952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14765605004) (lf 122606552907812) (lf 14765605004) (lf 14765605004)) (node (lf 16980599027) (lf 828739301813977100) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476787339) (lf 95668786282531) (lf 134148204101700) (lf 11476787339)) (node (lf 1071961176664227982) (lf 837765199477293102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 127558314950704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 1098979474081218616) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570453523) (lf 927848738507571264) (lf 5570453523) (lf 5570453523)) (node (lf 8120705081) (lf 864791190456238134) (lf 8120705081) (lf 8120705081)) (node (lf 16443580645) (lf 14966161476) (lf 16443580645) (lf 16443580645)) (node (lf 3408175) (lf 8560136017098110894116) (lf 3408175) (lf 3408175))) (node (node (lf 103914386137229) (lf 6715398548333900709904) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 122604942131212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726385) (lf 6789149491433807593480) (lf 7315726385) (lf 7315726385)) (node (lf 3277149) (lf 8560280135584721895466) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10000343173) (lf 89619862323216) (lf 9002857885863061717048) (lf 10000343173)) (node (lf 128104447402149) (lf 119852807929880) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092016033906830) (lf 105014367191076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329235005) (lf 9003056020057410568204) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1155211) (lf 11275272227) (lf 1155211) (lf 1155211)) (node (lf 133603213598867) (lf 1135009371954053178) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103053766813) (lf 1044940128856637490) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 111060607402058) (lf 3350935) (lf 3350935))) (node (node (lf 5838675991) (lf 119859854393430) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 113256140816462) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040911015) (lf 1004418179181199434) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 9002920925262728740900) (lf 3391803) (lf 3391803))) (node (node (lf 1319067) (lf 837748701971038224) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 122604942622732) (lf 1630403) (lf 1630403)) (node (lf 16577896691) (lf 801715507710803976) (lf 16577896691) (lf 16577896691)) (node (lf 3228009) (lf 945857082320945200) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13355786375) (lf 105564055535640) (lf 936852081955340348) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 92369446502428) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512453668770955282) (lf 105014769352746) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153060609606779068) (lf 93468421029930) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13892722831) (lf 95668451065902) (lf 13892722831) (lf 13892722831)) (node (lf 1387141674337452068) (lf 138549740404832) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 843877) (lf 1044957721445335096) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 7748398213060121411620) (lf 3375385) (lf 3375385))) (node (node (lf 1946378251) (lf 702640708586242064) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 1004379691844468744) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 1099000918718709842) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 91264028901414) (lf 3293509) (lf 3293509))) (node (node (lf 2214830097) (lf 1134986279257047056) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177349128326) (lf 122608164175932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980549861) (lf 1098953083654275080) (lf 16980549861) (lf 16980549861)) (node (lf 3309941) (lf 127550328700976) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9731907717) (lf 107213659275292) (lf 936857579513495620) (lf 9731907717)) (node (lf 12617859212) (lf 837755298369716252) (lf 12617859212) (lf 12617859212)) (node (lf 65426781003847) (lf 101159298072624) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056431) (lf 828760197903614002) (lf 2056431) (lf 2056431))) (node (node (lf 82208726765350394861289480) (lf 981891933365026870) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 8043645202929371578414) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925315) (lf 122608834625604) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 7674647265562168016932) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 7084252365015470014480) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 1004418174752014344) (lf 139101174472861) (lf 139101174472861)) (node (lf 909415) (lf 738671711876317192) (lf 909415) (lf 909415)) (node (lf 3490127) (lf 91266713419814) (lf 3490127) (lf 3490127))) (node (node (lf 352291) (lf 11274993688) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 134153237594228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926621122665) (lf 738667307924226060) (lf 70926621122665) (lf 70926621122665)) (node (lf 3359103) (lf 1098999263142838320) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 828760192534904882) (lf 90117)) (node (lf 1466531) (lf 819750793317302296) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 90164181729316) (lf 15772377291) (lf 15772377291)) (node (lf 13872528070710259515448) (lf 801717702841729036) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1006739467) (lf 878304192388087836) (lf 111057922768964) (lf 1006739467)) (node (lf 25841409253391) (lf 864776896133988380) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 4563918896) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 97866467868722) (lf 2023615) (lf 2023615))) (node (node (lf 114908697043081) (lf 1135014320695902262) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 927837188803641390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 115461539381316) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 828752495953510436) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569869) (lf 9297861653864642740240) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 1044957718224109576) (lf 516155) (lf 516155)) (node (lf 16040943823) (lf 936830095480979464) (lf 16040943823) (lf 16040943823)) (node (lf 3277139) (lf 801734195516145706) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335443) (lf 878304191582781456) (lf 97863783186482) (lf 1335443)) (node (lf 127005875314855) (lf 102261024309272) (lf 127005875314855) (lf 127005875314855)) (node (lf 43435743043599) (lf 1004413778584485924) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315707) (lf 8560136003903971360780) (lf 16846315707) (lf 16846315707))) (node (node (lf 1155085) (lf 107214867333178) (lf 8560280153176907939914) (lf 1155085)) (node (lf 4362477585) (lf 95668786692142) (lf 4362477585) (lf 4362477585)) (node (lf 53332555816989) (lf 134153237332016) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050817) (lf 990895282047385660) (lf 17249050817) (lf 17249050817))) (node (node (lf 12013723795) (lf 105564055994432) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897448) (lf 1135007169977974838) (lf 105565532897448) (lf 105565532897448)) (node (lf 7986815079) (lf 936857580520210502) (lf 7986815079) (lf 7986815079)) (node (lf 3326257) (lf 936838887815807012) (lf 3326257) (lf 3326257))) (node (node (lf 8117414157133615939732) (lf 8043564121643404345360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197695649) (lf 76972189843468) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047094321) (lf 828737101985349640) (lf 7047094321) (lf 7047094321)) (node (lf 3473761) (lf 97861098684464) (lf 3473761) (lf 3473761)))) (node (node (node (lf 738671712145571973) (lf 11274575896) (lf 1098979471933341752) (lf 738671712145571973)) (node (lf 128105521160357) (lf 119854821228568) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223377) (lf 1004396186532397094) (lf 6510223377) (lf 6510223377)) (node (lf 114852675792889672121417788) (lf 846766899831734308) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537246853) (lf 138549740724348) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 105564391538752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 1099000916571226162) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 127553281818728) (lf 3326217) (lf 3326217))) (node (node (lf 100065692762246) (lf 138549404860502) (lf 100065692762246) (lf 100065692762246)) (node (lf 138001394393267) (lf 119853210615894) (lf 138001394393267) (lf 138001394393267)) (node (lf 1908841) (lf 945870277333106768) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 8560235096289913225252) (lf 3375425) (lf 3375425))) (node (node (lf 1269911) (lf 864770301345923088) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 122606687780902) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846315699) (lf 7674674271766769500168) (lf 16846315699) (lf 16846315699)) (node (lf 3244397) (lf 103358656905264) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7305658333200028598407) (lf 119859854393368) (lf 8560181066288524214332) (lf 7305658333200028598407)) (node (lf 12550758539) (lf 7084333436405832597532) (lf 12550758539) (lf 12550758539)) (node (lf 1089990970752647314) (lf 1004403883382341674) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1007711) (lf 97866467393584) (lf 1007711) (lf 1007711))) (node (node (lf 13892968591) (lf 107214061436974) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 819750795464851502) (lf 31339772796967) (lf 31339772796967)) (node (lf 942115) (lf 105015977476156) (lf 942115) (lf 942115)) (node (lf 3391773) (lf 90164517273636) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 864770297587499024) (lf 6107389979) (lf 6107389979)) (node (lf 8389140541) (lf 1004392885984198664) (lf 8389140541) (lf 8389140541)) (node (lf 16040943819) (lf 1099000919389798492) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 91266713255974) (lf 3293511) (lf 3293511))) (node (node (lf 6509830169) (lf 864776894657298456) (lf 6509830169) (lf 6509830169)) (node (lf 15637995657) (lf 122608835264582) (lf 15637995657) (lf 15637995657)) (node (lf 8121147479) (lf 990866692060708872) (lf 8121147479) (lf 8121147479)) (node (lf 3449251) (lf 1044943972181000240) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 113260637044803) (lf 8560118010396182773810) (lf 155659)) (node (lf 15369314469) (lf 981880382318559256) (lf 15369314469) (lf 15369314469)) (node (lf 14027415693) (lf 1004400584444756004) (lf 14027415693) (lf 14027415693)) (node (lf 2056315) (lf 1044912086343614476) (lf 2056315) (lf 2056315))) (node (node (lf 2885804043) (lf 107212853395484) (lf 1044950569250865220) (lf 2885804043)) (node (lf 96218744414351) (lf 927827291588378652) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398212635) (lf 122609103093808) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445859000902036996286) (lf 891813891221798968) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 936836693155233932) (lf 981891933633462330) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4362543159) (lf 981880384332185646) (lf 4362543159) (lf 4362543159)) (node (lf 7047258149) (lf 122610311200836) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 8117396144929766834212) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736280076) (lf 864783497096069136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 1099000913752653832) (lf 1564859) (lf 1564859)) (node (lf 16040714415) (lf 738665108900970504) (lf 16040714415) (lf 16040714415)) (node (lf 3473751) (lf 936842186350526506) (lf 3473751) (lf 3473751)))) (node (node (node (lf 872488965) (lf 927848735286345744) (lf 8560280139982768406578) (lf 872488965)) (node (lf 6715398561535624495238) (lf 105559559241752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967755) (lf 1004417077119418404) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298289549712696230074) (lf 1044912086343778316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1206973497100812292) (lf 113262785265742) (lf 9003002014245277368400) (lf 1206973497100812292)) (node (lf 3691405331) (lf 100066833203254) (lf 3691405331) (lf 3691405331)) (node (lf 1567320846287716380) (lf 860290894866645042) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3195139) (lf 114359142056004) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 981897979403911246) (lf 10537312403) (lf 10537312403)) (node (lf 12886417576) (lf 1135009369001033786) (lf 12886417576) (lf 12886417576)) (node (lf 7986798631) (lf 1044957722384859206) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 1098968476817063972) (lf 3424565) (lf 3424565))) (node (node (lf 270363) (lf 6863008529720864587792) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 936825694683004940) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990771) (lf 990866690986606600) (lf 1990771) (lf 1990771)) (node (lf 3162467) (lf 97863783039024) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764803079) (lf 95668450738200) (lf 9002947957855609290808) (lf 4764803079)) (node (lf 1044936279962468516) (lf 138546787581976) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1728595) (lf 1004406082137194534) (lf 1728595) (lf 1728595)) (node (lf 139105067049149) (lf 90169886474276) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1140973579) (lf 819750800632234030) (lf 1140973579) (lf 1140973579)) (node (lf 4094058533) (lf 11275075670) (lf 4094058533) (lf 4094058533)) (node (lf 778319) (lf 122607895085112) (lf 778319) (lf 778319)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453))) (node (node (lf 1261025489527685128) (lf 119859854639194) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9224227824150620029098) (lf 1135026961187274842) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257833) (lf 114356457824336) (lf 15638257833) (lf 15638257833)) (node (lf 3506497) (lf 9003001990056021557284) (lf 3506497) (lf 3506497))) (node (node (lf 1237135) (lf 79171280355344) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511682) (lf 12819005488) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727597867123) (lf 7674692286165279014920) (lf 68727597867123) (lf 68727597867123)) (node (lf 3375473) (lf 1044938474622779440) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9739988966106397196292) (lf 8053612568) (lf 9002947960054632546364) (lf 9739988966106397196292)) (node (lf 12684976293) (lf 783712103512260636) (lf 12684976293) (lf 12684976293)) (node (lf 14832787605) (lf 1004423674591936554) (lf 14832787605) (lf 14832787605)) (node (lf 115457138689183988937637950) (lf 108861583835184) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 26939175854093) (lf 1135014320159031342) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 9297978763947629002798) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 1004423675799896124) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 945846087204601892) (lf 3522845) (lf 3522845))) (node (node (lf 14698127515) (lf 79171279847440) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 860285394489851912) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772246187) (lf 1099005860212703295) (lf 15772246187) (lf 15772246187)) (node (lf 3244363) (lf 9002812839971183280166) (lf 3244363) (lf 3244363))) (node (node (lf 10805813393) (lf 85768349646872) (lf 10805813393) (lf 10805813393)) (node (lf 1908873) (lf 120956211945564) (lf 1908873) (lf 1908873)) (node (lf 7986798647) (lf 1098953083654602760) (lf 7986798647) (lf 7986798647)) (node (lf 3219847) (lf 114356457701424) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 734172510832263184) (lf 8117414167024857743410) (lf 1204357)) (node (lf 10846928735012479320070) (lf 837769590141796376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120960239353996) (lf 860290893927120932) (lf 120960239353996) (lf 120960239353996)) (node (lf 8255332443) (lf 801717704049704972) (lf 8255332443) (lf 8255332443))) (node (node (lf 10403029131) (lf 107212853674012) (lf 1098999263142838340) (lf 10403029131)) (node (lf 855780147877691534) (lf 1134992876326617116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003407790235) (lf 122610311200816) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067553) (lf 990893083024130104) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570224147) (lf 1135009371618508858) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023607) (lf 1135002771931463726) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 7248314431) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 846766894463025188) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186389) (lf 92368641196048) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222010417) (lf 860277698176778252) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944113) (lf 8117306057544056471560) (lf 7449944113) (lf 7449944113)) (node (lf 3539291) (lf 7674692304856976687146) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 981891930814890000) (lf 8117414170323392626744) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 113256140750872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191291231262545068174) (lf 1004423674189283364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926889492573) (lf 936825695555420172) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 9731940491) (lf 11275624544) (lf 1044956067077619804) (lf 9731940491)) (node (lf 102816619585683) (lf 927843789094633530) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832853149) (lf 1004411580500721714) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1044943975134068806) (lf 3293443) (lf 3293443))) (node (node (lf 1677910035) (lf 113262784872526) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 981890279936835648) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 7748542328248197529636) (lf 3506487) (lf 3506487))) (node (node (lf 188431) (lf 819734305072136208) (lf 188431) (lf 188431)) (node (lf 581699) (lf 1044940126306500620) (lf 581699) (lf 581699)) (node (lf 7986896947) (lf 6789203534629336137736) (lf 7986896947) (lf 7986896947)) (node (lf 3342691) (lf 891813885987192880) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597689991) (lf 102258473984024) (lf 1044936275868319800) (lf 9597689991)) (node (lf 1400875) (lf 864783497901375516) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421186) (lf 1044957720237375526) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153060609606975708) (lf 91269398102054) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731956875) (lf 864786796906020910) (lf 9731956875) (lf 9731956875)) (node (lf 7852236857) (lf 119858042699866) (lf 7852236857) (lf 7852236857)) (node (lf 12987084341976450695200) (lf 1004418177973239864) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 765702101170208804) (lf 3457297) (lf 3457297))) (node (node (lf 1261038684137005064) (lf 138549404860512) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1548349) (lf 14966161471) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 1044957723190165586) (lf 7449976939) (lf 7449976939)) (node (lf 3195205) (lf 801731996492890150) (lf 3195205) (lf 3195205))) (node (node (lf 8191210140627507527822) (lf 9298140877041540218896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503843527) (lf 105015709696056) (lf 15503843527) (lf 15503843527)) (node (lf 8121131109) (lf 936823494653018120) (lf 8121131109) (lf 8121131109)) (node (lf 3506545) (lf 114354578554928) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454791) (lf 138546787147800) (lf 1044938474891575356) (lf 92918464454791)) (node (lf 103365502861452) (lf 819740902141902876) (lf 103365502861452) (lf 103365502861452)) (node (lf 2007189) (lf 1099000916034355242) (lf 2007189) (lf 2007189)) (node (lf 2105567) (lf 127553281785904) (lf 2105567) (lf 2105567))) (node (node (lf 44531361882121) (lf 927848737836482614) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 9297996778346138517550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 1099000917242314812) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 1098968476816900132) (lf 3473695) (lf 3473695))) (node (node (lf 14698111115) (lf 6420169578360718196752) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 105012487815176) (lf 139100906021021) (lf 139100906021021)) (node (lf 1639378441399517284) (lf 134155384815724) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408207) (lf 7674692302657953431590) (lf 3408207) (lf 3408207))) (node (node (lf 1335331) (lf 100066832859160) (lf 1335331) (lf 1335331)) (node (lf 50033081278475) (lf 12819005548) (lf 50033081278475) (lf 50033081278475)) (node (lf 135805928259766) (lf 1044916486806503436) (lf 135805928259766) (lf 135805928259766)) (node (lf 3441021) (lf 1098993765584617520) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 783715955024183312) (lf 891810587452407858) (lf 1204359)) (node (lf 100617059377319) (lf 100063611633688) (lf 100617059377319) (lf 100617059377319)) (node (lf 14765654156) (lf 891817740586237988) (lf 14765654156) (lf 14765654156)) (node (lf 16980599019) (lf 7674674273965792755724) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476885643) (lf 95668787241006) (lf 8560226107782356140102) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 864786797241565230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 7248273456) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 103364025679932) (lf 8658034753) (lf 8658034753))) (node (node (lf 10134659219) (lf 107215269314624) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 864791192066850870) (lf 8120639513) (lf 8120639513)) (node (lf 15638241445) (lf 134153237332036) (lf 15638241445) (lf 15638241445)) (node (lf 3457327) (lf 846766897147379748) (lf 3457327) (lf 3457327))) (node (node (lf 121506572181645) (lf 6862972500923845558288) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288176160) (lf 860285394758287372) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8657936465) (lf 747672312182259720) (lf 8657936465) (lf 8657936465)) (node (lf 3318163) (lf 990885383758381098) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 107212048367632) (lf 891813885987291192) (lf 11074084997)) (node (lf 101716168335497) (lf 6443155480) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712209) (lf 122606553235492) (lf 1712209) (lf 1712209)) (node (lf 68726792364093) (lf 1098955282677858316) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731940485) (lf 11275624568) (lf 9731940485) (lf 9731940485)) (node (lf 837769598262853778) (lf 927847087629516864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2072797) (lf 1044957721042681906) (lf 2072797) (lf 2072797)) (node (lf 3178761) (lf 1044949472692207696) (lf 3178761) (lf 3178761))) (node (node (lf 3691175955) (lf 10939531350) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 1135020364117229646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781959) (lf 990902975072010314) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 8117504231320823922724) (lf 3440955) (lf 3440955))) (node (node (lf 1319063) (lf 837748703581650960) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 1098955282677751820) (lf 1663171) (lf 1663171)) (node (lf 16846332147) (lf 9002812823478508863496) (lf 16846332147) (lf 16846332147)) (node (lf 3309929) (lf 990893079265738800) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208351879) (lf 107215269134360) (lf 990895278289092668) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 92369446699036) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16309248211) (lf 122606955397162) (lf 16309248211) (lf 16309248211)) (node (lf 1139548161054572732) (lf 936842190914191402) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11745222795) (lf 107214061355054) (lf 11745222795) (lf 11745222795)) (node (lf 1387172460931514418) (lf 138549740404856) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 942181) (lf 105015709368376) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 9002776810074652622884) (lf 3408153) (lf 3408153))) (node (node (lf 3959660571) (lf 92368640606224) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 81372988039176) (lf 4094124061) (lf 4094124061)) (node (lf 7449960491) (lf 1044957723861254236) (lf 7449960491) (lf 7449960491)) (node (lf 3342661) (lf 891803990382477350) (lf 3342661) (lf 3342661))) (node (node (lf 4362346525) (lf 92369445945368) (lf 4362346525) (lf 4362346525)) (node (lf 1712327) (lf 12819005508) (lf 1712327) (lf 1712327)) (node (lf 138554908754148) (lf 891787500258377736) (lf 138554908754148) (lf 138554908754148)) (node (lf 3252619) (lf 7248314416) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11342520453) (lf 783712100156727324) (lf 108858899480644) (lf 11342520453)) (node (lf 103365502861452) (lf 8043618171436002656284) (lf 103365502861452) (lf 103365502861452)) (node (lf 47834326425623) (lf 105015708942384) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056415) (lf 846774596413128754) (lf 2056415) (lf 2056415))) (node (node (lf 82209907356971112272592904) (lf 100066497658934) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 864786792409727022) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 111063492804676) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 8117369123332002562084) (lf 3195173) (lf 3195173))) (node (node (lf 33537051025421) (lf 7600761199080276983824) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 1004423672310235144) (lf 16980091037) (lf 16980091037)) (node (lf 909391) (lf 81372987654152) (lf 909391) (lf 909391)) (node (lf 3539279) (lf 7674737338654227218470) (lf 3539279) (lf 3539279))) (node (node (lf 417827) (lf 119858042454040) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 134155385077876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926621122617) (lf 6567779557548658819084) (lf 70926621122617) (lf 70926621122617)) (node (lf 3383707) (lf 127550597431344) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 7305739413381651562546) (lf 155653)) (node (lf 1351717) (lf 837765192095219736) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 105014366699556) (lf 14698504331) (lf 14698504331)) (node (lf 13872496543863466164280) (lf 828739301008605196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812045835) (lf 878307490923020316) (lf 1044949469739221060) (lf 1812045835)) (node (lf 61026049810471) (lf 864776896805077020) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626206978131) (lf 12818350128) (lf 67626206978131) (lf 67626206978131)) (node (lf 1958111) (lf 1098976175546335282) (lf 1958111) (lf 1958111))) (node (node (lf 114909770817677) (lf 878307492936286266) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651826838) (lf 95663954772014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 115455096930372) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 7305739405685070168100) (lf 3211559) (lf 3211559))) (node (node (lf 10478020867438799962124) (lf 783718703803252752) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516151) (lf 74774039224328) (lf 516151) (lf 516151)) (node (lf 16040943791) (lf 1044916486538067976) (lf 16040943791) (lf 16040943791)) (node (lf 3293523) (lf 828755793683021866) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597587) (lf 864780748316999696) (lf 1098976173398458418) (lf 1597587)) (node (lf 127004935774343) (lf 102262634922008) (lf 127004935774343) (lf 127004935774343)) (node (lf 100949364644900102929465358) (lf 936838887815766052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250203) (lf 846753703007846412) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944059559947) (lf 105564391079971) (lf 990902975944425546) (lf 15944059559947)) (node (lf 1369129474381430800) (lf 95668786888750) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 68725718605853) (lf 134148203995184) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249042624) (lf 1044938477575929916) (lf 17249042624) (lf 17249042624))) (node (node (lf 12013756563) (lf 107215269593152) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 9298023806540972556346) (lf 12886417590) (lf 12886417590)) (node (lf 7047274567) (lf 990900776048754758) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 990882084149559332) (lf 3162419) (lf 3162419))) (node (node (lf 8117414157133615939724) (lf 783705506442493968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 122604942295052) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8657707057) (lf 846751500763267080) (lf 8657707057) (lf 8657707057)) (node (lf 3490145) (lf 936846584397054000) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 11275624472) (lf 7674737348549831868472) (lf 1105927)) (node (lf 128104447385737) (lf 1135026961187029016) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712335) (lf 1004400584578973734) (lf 1712335) (lf 1712335)) (node (lf 114852675792886373586534460) (lf 90169886146596) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1155205) (lf 138549740404803) (lf 1155205) (lf 1155205)) (node (lf 4094107699) (lf 1135012670488936512) (lf 4094107699) (lf 4094107699)) (node (lf 794719) (lf 860290895269298232) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 1099005862360285288) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301641) (lf 138551552344150) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393259) (lf 138546787385430) (lf 138001394393259) (lf 138001394393259)) (node (lf 8121032807) (lf 990906273606893648) (lf 8121032807) (lf 8121032807)) (node (lf 3408193) (lf 945846088949710884) (lf 3408193) (lf 3408193))) (node (node (lf 1269903) (lf 9298023783451228373008) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 105014770171946) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643)) (node (lf 3309933) (lf 936852081955274800) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1122313) (lf 10939531288) (lf 8117504244514963456060) (lf 1122313)) (node (lf 15772115115) (lf 7600842270470639566876) (lf 15772115115) (lf 15772115115)) (node (lf 1810643) (lf 105014769516586) (lf 1810643) (lf 1810643)) (node (lf 1007679) (lf 101165002326064) (lf 1007679) (lf 1007679))) (node (node (lf 7600842263877932630150) (lf 95668451344430) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796951) (lf 8043600166933097791534) (lf 31339772796951) (lf 31339772796951)) (node (lf 106994141370981130044981282) (lf 122608163520572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 891802890870849572) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 927820693310210064) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 1004393985495842824) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 127556167499880) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 1098969576328527910) (lf 3342663) (lf 3342663))) (node (node (lf 4362346513) (lf 927827290380009496) (lf 4362346513) (lf 4362346513)) (node (lf 1908945) (lf 114359142178896) (lf 1908945) (lf 1908945)) (node (lf 8121147447) (lf 9003001974662858768392) (lf 8121147447) (lf 8121147447)) (node (lf 3506553) (lf 108858899480624) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939531331) (lf 9002839868166017318962) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 95663954444312) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14832722061) (lf 828752495617966116) (lf 14832722061) (lf 14832722061)) (node (lf 8389615731) (lf 76973062094860) (lf 8389615731) (lf 8389615731))) (node (node (lf 2885902347) (lf 981874339434151964) (lf 115455969345604) (lf 2885902347)) (node (lf 131403384971431) (lf 85768350122012) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 122609505796144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 909828289731313720) (lf 2105473) (lf 2105473))) (node (node (lf 936836693155233928) (lf 102265520914490) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825655833) (lf 9298140893534214635566) (lf 3825655833) (lf 3825655833)) (node (lf 7852630117) (lf 127556167467076) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 8560118002699601379364) (lf 3162411) (lf 3162411))) (node (node (lf 10478164998020038606860) (lf 927833891879370768) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564855) (lf 105013293711372) (lf 1564855) (lf 1564855)) (node (lf 1076488969238724782) (lf 6567779555349635563528) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3359067) (lf 7674647268860702900266) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 89619862044688) (lf 9003001997752602951730) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 105561169854488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912858300559) (lf 1004418176631062564) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072701) (lf 76973062258700) (lf 2072701) (lf 2072701))) (node (node (lf 1206980094371930122) (lf 13087604822) (lf 1044949470007853136) (lf 1206980094371930122)) (node (lf 3959840787) (lf 100066833399862) (lf 3959840787) (lf 3959840787)) (node (lf 1567320846489067548) (lf 1004406082942500914) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3219847) (lf 127553281785924) (lf 3219847) (lf 3219847))) (node (node (lf 10537312389) (lf 113260637192270) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 1135009369001230394) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 108858899685446) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 7674737337554715590692) (lf 3359031) (lf 3359031))) (node (node (lf 270359) (lf 7084369458605781860368) (lf 270359) (lf 270359)) (node (lf 1153027620231119008) (lf 945832893937762316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852679251) (lf 1044909887320358920) (lf 7852679251) (lf 7852679251)) (node (lf 3195235) (lf 1098976173398310960) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764852231) (lf 107214061027352) (lf 8560280143281303289912) (lf 4764852231)) (node (lf 1044928033423917192) (lf 783718704608559132) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 63228026216531) (lf 122606687125542) (lf 63228026216531) (lf 63228026216531)) (node (lf 141304224719037) (lf 1098968478964940836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3154255887) (lf 819750794189783086) (lf 3154255887) (lf 3154255887)) (node (lf 7852236851) (lf 11275272278) (lf 7852236851) (lf 7852236851)) (node (lf 1827035) (lf 1004411580903374904) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 747687702660694052) (lf 3326221) (lf 3326221))) (node (node (lf 1261038684137005078) (lf 1135026965952036954) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 9224227824150620029082) (lf 138546787582048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241449) (lf 122609506025552) (lf 15638241449) (lf 15638241449)) (node (lf 3522881) (lf 1044925280752042020) (lf 3522881) (lf 3522881))) (node (node (lf 1826967) (lf 1134986279256768528) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 14966489136) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121131123) (lf 8560136001704948105224) (lf 8121131123) (lf 8121131123)) (node (lf 3441009) (lf 103361341259824) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9739988966106397196292) (lf 13087211544) (lf 8560280145480326545468) (lf 9739988966106397196292)) (node (lf 11476967565) (lf 783712105122873372) (lf 11476967565) (lf 11476967565)) (node (lf 16443400341) (lf 1044940128319766570) (lf 16443400341) (lf 16443400341)) (node (lf 2105595) (lf 111060607123504) (lf 2105595) (lf 2105595))) (node (node (lf 26939175854089) (lf 878304194132918326) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 7084387489496965791790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876163) (lf 1044940129527726140) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 990882084149395492) (lf 3359007) (lf 3359007))) (node (node (lf 12550627475) (lf 79172890460176) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 860288693024784392) (lf 139101174472891) (lf 139101174472891)) (node (lf 1126030764498567338) (lf 1099005860212703327) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260747) (lf 828753595465138214) (lf 3260747) (lf 3260747))) (node (node (lf 12953329821) (lf 85769960259608) (lf 12953329821) (lf 12953329821)) (node (lf 127557309087880) (lf 122610311659612) (lf 127557309087880) (lf 127557309087880)) (node (lf 7986667575) (lf 81373256089612) (lf 7986667575) (lf 7986667575)) (node (lf 3375485) (lf 1098992666072973360) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 878287698908119056) (lf 8560136024794692288562) (lf 1335429)) (node (lf 10847144907794593103878) (lf 864791188308672536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13960298636) (lf 1004406082002976804) (lf 13960298636) (lf 13960298636)) (node (lf 8255332411) (lf 9002812825677532119052) (lf 8255332411) (lf 8255332411))) (node (node (lf 11476770955) (lf 1134996726765027356) (lf 127550597431364) (lf 11476770955)) (node (lf 1071961176664260774) (lf 1134992876326813724) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 127550328660016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 1044936278552674360) (lf 8658067521) (lf 8658067521))) (node (node (lf 3422773267) (lf 1135014320964337722) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136281) (lf 7084387493895012302902) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 12818677828) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 7674692301558441803812) (lf 3326251) (lf 3326251))) (node (node (lf 121508719730843) (lf 92368641392656) (lf 121508719730843) (lf 121508719730843)) (node (lf 96716463925156082222497824) (lf 1004392886252634124) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8657936489) (lf 738665112927502344) (lf 8657936489) (lf 8657936489)) (node (lf 3178845) (lf 936842186350690346) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630814725) (lf 89619862126608) (lf 8560136028093227171896) (lf 4630814725)) (node (lf 101716168335525) (lf 113257751363608) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297806) (lf 1044940127917113380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329366109) (lf 9003001976861882023948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537246859) (lf 11275075651) (lf 9003056064037875679324) (lf 10537246859)) (node (lf 133603213631667) (lf 102265856458810) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353243) (lf 1004413779524010034) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 108861584146502) (lf 3318163) (lf 3318163))) (node (node (lf 1677910023) (lf 1135020366734786638) (lf 1677910023) (lf 1677910023)) (node (lf 67623924883483) (lf 9298140903429819285568) (lf 67623924883483) (lf 67623924883483)) (node (lf 15638257831) (lf 936859779543466058) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 8560199067492894195748) (lf 3522871) (lf 3522871))) (node (node (lf 778263) (lf 9297978747454954586128) (lf 778263) (lf 778263)) (node (lf 614467) (lf 1044957718492545036) (lf 614467) (lf 614467)) (node (lf 8255332435) (lf 6936777487219280986120) (lf 8255332435) (lf 8255332435)) (node (lf 3178857) (lf 909828284765110320) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134560903) (lf 102259078152216) (lf 9003056044246666379320) (lf 10134560903)) (node (lf 58827831894059) (lf 92369446420508) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470404365078690807826) (lf 122606687453222) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153060609606975676) (lf 93468420866090) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 9731956871) (lf 864786790463569966) (lf 9731956871) (lf 9731956871)) (node (lf 7852204069) (lf 1135026964140097626) (lf 7852204069) (lf 7852204069)) (node (lf 106390194929471084095471648) (lf 1004423675531460664) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 7453250307880231714852) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 138551552344160) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 860264503768612872) (lf 4362575931) (lf 4362575931)) (node (lf 8255283307) (lf 115455969452114) (lf 8255283307) (lf 8255283307)) (node (lf 3227973) (lf 828753594659766310) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 79172891050000) (lf 1318945) (lf 1318945)) (node (lf 13893165191) (lf 122607895740472) (lf 13893165191) (lf 13893165191)) (node (lf 13724936103172250681444) (lf 990866690986770440) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3539313) (lf 115454224400432) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11342520455) (lf 138551552344088) (lf 9003056046445689634876) (lf 11342520455)) (node (lf 12617859236) (lf 9297978754052024352796) (lf 12617859236) (lf 12617859236)) (node (lf 16443482261) (lf 105015306240048) (lf 16443482261) (lf 16443482261)) (node (lf 2105535) (lf 9932996656) (lf 2105535) (lf 2105535))) (node (node (lf 44533509398541) (lf 100066497577014) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957927) (lf 7600923345159537033262) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892547) (lf 108864469516356) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 6789203550022498926628) (lf 3490079) (lf 3490079))) (node (node (lf 14698373275) (lf 6715317483540607893520) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 891787499385962504) (lf 12953559197) (lf 12953559197)) (node (lf 1957999) (lf 630578717843881992) (lf 1957999) (lf 1957999)) (node (lf 3440975) (lf 846767996659007526) (lf 3440975) (lf 3440975))) (node (node (lf 303139) (lf 102265856147480) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 9932996703) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528440393833) (lf 81373256581132) (lf 66528440393833) (lf 66528440393833)) (node (lf 3506557) (lf 1044956066809086000) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335431) (lf 819744752043212816) (lf 936846584397201458) (lf 1335431)) (node (lf 96218610196615) (lf 1135007169977434136) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 891802892548751396) (lf 1695823) (lf 1695823)) (node (lf 16980599003) (lf 8560117989505461846028) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 95668786454574) (lf 9003002008747719229510) (lf 13624369291)) (node (lf 35737416622097) (lf 927837192024866862) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956382669815962) (lf 12818677808) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056865) (lf 909830488754569276) (lf 1056865) (lf 1056865))) (node (node (lf 10403094675) (lf 981891934036115520) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 100062001283126) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443547813) (lf 134148203995204) (lf 16443547813) (lf 16443547813)) (node (lf 3506479) (lf 9002857874867945439268) (lf 3506479) (lf 3506479))) (node (node (lf 121508719730837) (lf 7084333429808762830864) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268019740704) (lf 860288693293219852) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8657936433) (lf 6789167505832317108232) (lf 8657936433) (lf 8657936433)) (node (lf 3375457) (lf 9003056036550084984874) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 1134996725959720976) (lf 936849882932084792) (lf 10000375941)) (node (lf 128105521160359) (lf 8053768216) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510223439) (lf 1098983323445657636) (lf 6510223439) (lf 6510223439)) (node (lf 114852675792889672658419804) (lf 90169885982756) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537279629) (lf 11275272259) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376620322978) (lf 105564391260224) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810589) (lf 105015306715186) (lf 1810589) (lf 1810589)) (node (lf 3211529) (lf 114359142285392) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 13087014998) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 981897974907617358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 1044946177043005514) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 8560226089090658467876) (lf 3506491) (lf 3506491))) (node (node (lf 1319055) (lf 7600923328666862616592) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 1099000914021089292) (lf 1728707) (lf 1728707)) (node (lf 16443662547) (lf 6936804508817045258248) (lf 16443662547) (lf 16443662547)) (node (lf 3391851) (lf 1044936275599491120) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13355835527) (lf 113262784528408) (lf 1044938474622844988) (lf 13355835527)) (node (lf 12550791339) (lf 1134999475544096796) (lf 12550791339) (lf 12550791339)) (node (lf 14698569875) (lf 860285396771553322) (lf 14698569875) (lf 14698569875)) (node (lf 1153060609204125884) (lf 1044928581971279914) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 13892706443) (lf 95663954444323) (lf 13892706443) (lf 13892706443)) (node (lf 1387172460663029796) (lf 6863008546213539004462) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 876647) (lf 122607895412792) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 801730896981262372) (lf 3424537) (lf 3424537))) (node (node (lf 6107144219) (lf 783705503086870544) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 122605479723016) (lf 8389107771) (lf 8389107771)) (node (lf 8255266859) (lf 120953527591004) (lf 8255266859) (lf 8255266859)) (node (lf 3162439) (lf 936839987327270950) (lf 3162439) (lf 3162439))) (node (node (lf 6509830173) (lf 783712100156669976) (lf 6509830173) (lf 6509830173)) (node (lf 15638077639) (lf 9932890180) (lf 15638077639) (lf 15638077639)) (node (lf 2023543) (lf 909801898767892488) (lf 2023543) (lf 2023543)) (node (lf 3375481) (lf 134148203774000) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11342585993) (lf 783715955829489692) (lf 1098987168514752580) (lf 11342585993)) (node (lf 12617810060) (lf 837755299040804892) (lf 12617810060) (lf 12617810060)) (node (lf 12618104422856248672278) (lf 122607894986800) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056383) (lf 97866467541042) (lf 2056383) (lf 2056383))) (node (node (lf 82209907429036952849072140) (lf 107214598307894) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135801968418983) (lf 864786794020339758) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 111057050353732) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 8560090981101837107236) (lf 3227941) (lf 3227941))) (node (node (lf 51129237069837) (lf 8043483056850111528976) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671898730652) (lf 1044909887320481800) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 909359) (lf 801722106659618824) (lf 909359) (lf 909359)) (node (lf 3162451) (lf 8560226090190170095654) (lf 3162451) (lf 3162451))) (node (node (lf 1351843) (lf 11275075608) (lf 1351843) (lf 1351843)) (node (lf 14698537163) (lf 1004393987374891044) (lf 14698537163) (lf 14698537163)) (node (lf 66528306077753) (lf 6789140486433576091660) (lf 66528306077753) (lf 66528306077753)) (node (lf 3408255) (lf 1099005860212703280) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 11275624515) (lf 7674674294856513683506) (lf 90119)) (node (lf 1315106069256880132) (lf 864786790262095896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 122606552743972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13872528070710259417144) (lf 846753699786522636) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2885787659) (lf 927831143905607708) (lf 114356457701444) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 864776898415689756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278171) (lf 6375899184) (lf 51133398278171) (lf 51133398278171)) (node (lf 1958079) (lf 846777894948012088) (lf 1958079) (lf 1958079))) (node (node (lf 720655664502898824) (lf 927843788759089210) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 95665565384750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 122609640030276) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 7674674287159932289060) (lf 3227943) (lf 3227943))) (node (node (lf 10478164982626875817996) (lf 819747500822282256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516143) (lf 122604674187272) (lf 516143) (lf 516143)) (node (lf 16040911055) (lf 81372988145672) (lf 16040911055) (lf 16040911055)) (node (lf 3359063) (lf 846770192460939306) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 878307490117713936) (lf 909824988512075826) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 1135009369000722456) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 936853736860024868) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250171) (lf 9002857861673805905932) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944059559941) (lf 105564391891008) (lf 1098989367538319434) (lf 15944059559941)) (node (lf 1466419) (lf 1135002774884286510) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 860288695843356722) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 103364026007612) (lf 3162371) (lf 3162371))) (node (node (lf 14161436819) (lf 1135014321366990912) (lf 14161436819) (lf 14161436819)) (node (lf 12416630952) (lf 981886981401952314) (lf 12416630952) (lf 12416630952)) (node (lf 7047274535) (lf 1004423676470984774) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 1044925280483311652) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 783705508053106704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 1004411577950584844) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13577380159482921353264) (lf 74771354484744) (lf 13577380159482921353264) (lf 13577380159482921353264)) (node (lf 3514795) (lf 990889780730806320) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 11274838040) (lf 8560226100085774745656) (lf 1543577607)) (node (lf 128105521160329) (lf 8053850136) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027448465) (lf 860288695038050342) (lf 14027448465) (lf 14027448465)) (node (lf 139105067245789) (lf 936838892379308068) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286285) (lf 138551552704636) (lf 1286285) (lf 1286285)) (node (lf 3825623077) (lf 113260972736590) (lf 3825623077) (lf 3825623077)) (node (lf 778331) (lf 1004406083345154104) (lf 778331) (lf 778331)) (node (lf 3195149) (lf 134150351650924) (lf 3195149) (lf 3195149))) (node (node (lf 31338296188937) (lf 119857706958938) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001394393243) (lf 119854821277786) (lf 138001394393243) (lf 138001394393243)) (node (lf 8121032805) (lf 1044949469739343952) (lf 8121032805) (lf 8121032805)) (node (lf 3440961) (lf 8560280132286187012132) (lf 3440961) (lf 3440961))) (node (node (lf 1564827) (lf 927820696129224720) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 122606956216362) (lf 1630279) (lf 1630279)) (node (lf 9224480056519836713138) (lf 828737105475076104) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342701) (lf 945859281344233520) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13745036271623) (lf 13087014936) (lf 8560226102284798001212) (lf 13745036271623)) (node (lf 102816082649227) (lf 783712102841171996) (lf 102816082649227) (lf 102816082649227)) (node (lf 2007251) (lf 122606955561002) (lf 2007251) (lf 2007251)) (node (lf 974959) (lf 103364025614384) (lf 974959) (lf 974959))) (node (node (lf 1187857) (lf 107214061633582) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 819750796135940142) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892581) (lf 1004411581171810364) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 909817289648767012) (lf 3473693) (lf 3473693))) (node (node (lf 10537361547) (lf 79170608758800) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 1004396184519131144) (lf 8389107741) (lf 8389107741)) (node (lf 16846250187) (lf 127550597431391) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 6936777503711955402790) (lf 3162443) (lf 3162443))) (node (node (lf 6509830161) (lf 85767678558232) (lf 6509830161) (lf 6509830161)) (node (lf 1712265) (lf 122609506353232) (lf 1712265) (lf 1712265)) (node (lf 7986896983) (lf 1044909887589253128) (lf 7986896983) (lf 7986896983)) (node (lf 3539321) (lf 1098987168514752560) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 89619861536784) (lf 846774591044419634) (lf 1106053)) (node (lf 1368103) (lf 95665565057048) (lf 1368103) (lf 1368103)) (node (lf 14832771213) (lf 860288694903832612) (lf 14832771213) (lf 14832771213)) (node (lf 8389615707) (lf 1098955282677366796) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033517067) (lf 89620667432988) (lf 1044956066809086020) (lf 5033517067)) (node (lf 131403384971407) (lf 981870488727535644) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357895706) (lf 122609640030256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 936849887495585848) (lf 8658067577) (lf 8658067577))) (node (node (lf 936836693155217544) (lf 107214866743354) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8120639543) (lf 95665565466670) (lf 8120639543) (lf 8120639543)) (node (lf 7315693637) (lf 127550328922180) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 828752498637864996) (lf 3195179) (lf 3195179))) (node (node (lf 10478164998020239958028) (lf 92368641114128) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564847) (lf 81373256474636) (lf 1564847) (lf 1564847)) (node (lf 7449976937) (lf 6789140484234552836104) (lf 7449976937) (lf 7449976937)) (node (lf 3391835) (lf 9002812842170206535722) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 107212048089104) (lf 9003056040948131495986) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 1135012667535654936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 990896932388569124) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727732084845) (lf 1098955282677530636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1206980094170578948) (lf 119859855032410) (lf 1098992666073202768) (lf 1206980094170578948)) (node (lf 63225878437907) (lf 1135007172930797622) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810651) (lf 105015306387506) (lf 1810651) (lf 1810651)) (node (lf 3227907) (lf 9932996676) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 113262784675918) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 927847082797678656) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 122608834936902) (lf 16040927463) (lf 16040927463)) (node (lf 3408183) (lf 891802893421166628) (lf 3408183) (lf 3408183))) (node (node (lf 778273) (lf 819734302790434832) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 990868890211549196) (lf 1597507) (lf 1597507)) (node (lf 7852679219) (lf 74774038839304) (lf 7852679219) (lf 7852679219)) (node (lf 3228003) (lf 846777889042399280) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2617434119) (lf 100066497314840) (lf 990893080339775544) (lf 2617434119)) (node (lf 1044936279962468488) (lf 819747501627588636) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 50033618214931) (lf 1004418176765280294) (lf 50033618214931) (lf 50033618214931)) (node (lf 141304224522429) (lf 91269397610534) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5301739535) (lf 837765199141748782) (lf 5301739535) (lf 5301739535)) (node (lf 7852154917) (lf 138549740404822) (lf 7852154917) (lf 7852154917)) (node (lf 1827023) (lf 1004413779926663224) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 7305658340891777351716) (lf 3375377) (lf 3375377))) (node (node (lf 1261038683667218440) (lf 10939727968) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9224227824150619963546) (lf 12818571312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108541542568) (lf 1098992666073096272) (lf 128108541542568) (lf 128108541542568)) (node (lf 3547567) (lf 9003056033251550101540) (lf 3547567) (lf 3547567))) (node (node (lf 1564815) (lf 981863890047156240) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 105015307042866) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727597867109) (lf 846751503984590856) (lf 68727597867109) (lf 68727597867109)) (node (lf 3457393) (lf 1098981670956531760) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188959098322862084) (lf 138546786885656) (lf 990895279363031100) (lf 1188959098322862084)) (node (lf 12684976269) (lf 9297942725255005323292) (lf 12684976269) (lf 12684976269)) (node (lf 2007261) (lf 1044957720505810986) (lf 2007261) (lf 2007261)) (node (lf 2105591) (lf 114359142055984) (lf 2105591) (lf 2105591))) (node (node (lf 18143082815497) (lf 864791194952532022) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855654) (lf 837765194645454894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876131) (lf 105015977803836) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 1044925280483147812) (lf 3408159) (lf 3408159))) (node (node (lf 14698111123) (lf 1134986279256260624) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 1004403881100640264) (lf 12685107357) (lf 12685107357)) (node (lf 8389501035) (lf 1099005867393450088) (lf 8389501035) (lf 8389501035)) (node (lf 3293515) (lf 7674674288259443916838) (lf 3293515) (lf 3293515))) (node (node (lf 12953329809) (lf 1134992876326060056) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 127556167827560) (lf 1663051) (lf 1663051)) (node (lf 16577880247) (lf 828743704692326412) (lf 16577880247) (lf 16577880247)) (node (lf 3391869) (lf 1044950569250865200) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 92369916657680) (lf 846774593728774194) (lf 1597573)) (node (lf 10847144912192639614982) (lf 100061329932312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120960239353996) (lf 105014366863396) (lf 120960239353996) (lf 120960239353996)) (node (lf 8255135803) (lf 6936804511016068513804) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624254603) (lf 1135014318951071772) (lf 1099005860212703300) (lf 13624254603)) (node (lf 1071961176664260750) (lf 819750800967778350) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 127556167467056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 101165002752056) (lf 1056889) (lf 1056889))) (node (node (lf 5570256915) (lf 927847087293972544) (lf 5570256915) (lf 5570256915)) (node (lf 4362543129) (lf 837769594302578742) (lf 4362543129) (lf 4362543129)) (node (lf 6778560549) (lf 7248535620) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 8117414159328276348964) (lf 3359023) (lf 3359023))) (node (node (lf 103914654638229) (lf 1134999474738790416) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268288241712) (lf 105012756086796) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726417) (lf 9002749773083725561864) (lf 7315726417) (lf 7315726417)) (node (lf 3244381) (lf 93465736675370) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9463472261) (lf 107212048171024) (lf 846777892263657528) (lf 9463472261)) (node (lf 92919941079177) (lf 1135020364117164056) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 1044957720103157796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329366077) (lf 1044912086612508684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537246859) (lf 13087604832) (lf 1099005860212736104) (lf 10537246859)) (node (lf 133602945163411) (lf 102265856655418) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832853149) (lf 990896933328093234) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 1044946174157324362) (lf 3326211) (lf 3326211))) (node (node (lf 3691192343) (lf 1135020368882270286) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 105561170116672) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911047) (lf 945866978798223434) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 909817291930681380) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614215221262) (lf 7084387473004291375120) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 76973062479884) (lf 680003) (lf 680003)) (node (lf 7718199347) (lf 801715505026449416) (lf 7718199347) (lf 7718199347)) (node (lf 3211625) (lf 936849882931986480) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208302727) (lf 107214866432024) (lf 1098979471933669432) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 981877088213221404) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12470512451469747699730) (lf 1099000915765919782) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9445872513900345000124) (lf 828755799857102890) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745239183) (lf 878307492130979886) (lf 11745239183) (lf 11745239183)) (node (lf 7852236837) (lf 11275272288) (lf 7852236837) (lf 7852236837)) (node (lf 12987084341976450596896) (lf 1044940129259290680) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3522833) (lf 7674611236765148987428) (lf 3522833) (lf 3522833))) (node (node (lf 1946378259) (lf 138551552344184) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 630578720997998600) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 122609640243282) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 846767993437683750) (lf 3260741) (lf 3260741))) (node (node (lf 2214830105) (lf 1134986279256850448) (lf 2214830105) (lf 2214830105)) (node (lf 15503777927) (lf 105015978131516) (lf 15503777927) (lf 15503777927)) (node (lf 16980549875) (lf 74774039003144) (lf 16980549875) (lf 16980549875)) (node (lf 3277173) (lf 120952453627952) (lf 3277173) (lf 3277173)))) (node (node (node (lf 92918464454789) (lf 92369916755996) (lf 1098981670956924988) (lf 92918464454789)) (node (lf 11409850508) (lf 7084387479601361141788) (lf 11409850508) (lf 11409850508)) (node (lf 134155184259220) (lf 122607492284464) (lf 134155184259220) (lf 134155184259220)) (node (lf 2056439) (lf 134150351650864) (lf 2056439) (lf 2056439))) (node (node (lf 44533509398537) (lf 107214598225974) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669491) (lf 864786791738638382) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990891) (lf 108858027065412) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 801730898189238308) (lf 3522847) (lf 3522847))) (node (node (lf 8043618171440365453450) (lf 6862891436130552741904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 936823495659749384) (lf 16980123837) (lf 16980123837)) (node (lf 909419) (lf 6789032397843495747592) (lf 909419) (lf 909419)) (node (lf 3457359) (lf 936839987327434790) (lf 3457359) (lf 3457359))) (node (node (lf 319523) (lf 105564391079960) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 14966489196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528440393785) (lf 1098959682335047692) (lf 66528440393785) (lf 66528440393785)) (node (lf 3539325) (lf 120953527566384) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597575) (lf 878301992559493136) (lf 990889780730953778) (lf 1597575)) (node (lf 127005338443943) (lf 102260353220632) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 1004411579561197604) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980598971) (lf 828739304498331660) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 102265856147491) (lf 1044943972449714246) (lf 13624500363)) (node (lf 4362477615) (lf 95668786610222) (lf 4362477615) (lf 4362477615)) (node (lf 1810525) (lf 14966161456) (lf 1810525) (lf 1810525)) (node (lf 1056833) (lf 936852086518841404) (lf 1056833) (lf 1056833))) (node (node (lf 12013707411) (lf 105564055797824) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719529) (lf 100063611977782) (lf 106115288719529) (lf 106115288719529)) (node (lf 134155989721252) (lf 134155384815684) (lf 134155989721252) (lf 134155989721252)) (node (lf 3522863) (lf 891802890871013412) (lf 3522863) (lf 3522863))) (node (node (lf 6936696433977169445004) (lf 7600842263873569800208) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171361) (lf 1004403881369075724) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315529777) (lf 765686710691774472) (lf 7315529777) (lf 7315529777)) (node (lf 3408225) (lf 828760191729549360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 1135014318145765392) (lf 1044936275599589432) (lf 11074117765)) (node (lf 128104447402121) (lf 138546787303448) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 1098968476817285156) (lf 53331750412305) (lf 53331750412305)) (node (lf 114852675792889672658419772) (lf 801730903557947428) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537279629) (lf 13087604856) (lf 10537279629) (lf 10537279629)) (node (lf 1089971177395601554) (lf 981890283158061120) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980353181) (lf 122607492759602) (lf 16980353181) (lf 16980353181)) (node (lf 3227913) (lf 1098992668220751952) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 10939727958) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 113257751511118) (lf 103916399648939) (lf 103916399648939)) (node (lf 15503777959) (lf 1044957722653294666) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 936838889694953508) (lf 3522875) (lf 3522875))) (node (node (lf 1564833) (lf 864770299064221712) (lf 1564833) (lf 1564833)) (node (lf 178127595151426) (lf 105014367518756) (lf 178127595151426) (lf 178127595151426)) (node (lf 16443662515) (lf 828737102790721544) (lf 16443662515) (lf 16443662515)) (node (lf 3178861) (lf 101162317971504) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208417415) (lf 10939449368) (lf 103361341325372) (lf 11208417415)) (node (lf 11745452171) (lf 6715398554930970476572) (lf 11745452171) (lf 11745452171)) (node (lf 16309182611) (lf 1004400584847409194) (lf 16309182611) (lf 16309182611)) (node (lf 1056887) (lf 93468421357610) (lf 1056887) (lf 1056887))) (node (node (lf 11745222791) (lf 95668451147822) (lf 11745222791) (lf 11745222791)) (node (lf 1387172460931514404) (lf 7084369475098456277038) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 942187) (lf 1098983324787834936) (lf 942187) (lf 942187)) (node (lf 3490073) (lf 828752495148138532) (lf 3490073) (lf 3490073))) (node (node (lf 3959644179) (lf 819734300642705424) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 860277697908342792) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181262891) (lf 122610311331932) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 990883183661023270) (lf 3211591) (lf 3211591))) (node (node (lf 2214797329) (lf 819740897712504856) (lf 2214797329) (lf 2214797329)) (node (lf 1908935) (lf 14966489156) (lf 1908935) (lf 1908935)) (node (lf 8121147507) (lf 8560226073697495678984) (lf 8121147507) (lf 8121147507)) (node (lf 3408249) (lf 945864778902454320) (lf 3408249) (lf 3408249)))) (node (node (node (lf 756683911430455428) (lf 878297595318222876) (lf 936859778536783940) (lf 756683911430455428)) (node (lf 1433647) (lf 837755300651417628) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 105015977410608) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023663) (lf 936846588960702514) (lf 2023663) (lf 2023663))) (node (node (lf 82209907429036952849072136) (lf 100066497855542) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7010591510958326464662) (lf 9298023799943902789678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990819) (lf 114355585286212) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 801730900873592868) (lf 3309861) (lf 3309861))) (node (node (lf 33537319477261) (lf 702640713149677584) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564735) (lf 1044940126038065160) (lf 1564735) (lf 1564735)) (node (lf 7449960495) (lf 828743704423890952) (lf 7449960495) (lf 7449960495)) (node (lf 3195219) (lf 9003001991155533185062) (lf 3195219) (lf 3195219))) (node (node (lf 1368227) (lf 11275272216) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 860280998322323492) (lf 15772278987) (lf 15772278987)) (node (lf 13872528070710259515496) (lf 9002749775282748817420) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3441023) (lf 134148204101680) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p28484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6e1c7829a841b07f41064439899e10e224ac4cd0929101e1dd840680ef080c03b4433899e10ca218c4cf086110de267843686030e341804305871a0c12183c38d060d0d461c5835086970e2c1a5434987160d22118c1ff046108ce0ff82328577080c15d42bf84060afa231c3bd08c508ae0ff822a85ff0e3417f4303871a0c0a58dc0db1635435e1c590d68587080c16142bd84060af2160c203058109a6100826887b30ee41ec43a787120e9a1d4c38907510e961c483a4893b133424e4499899a126224bc4cd092d126e266849aa3830ee48e051d58a3a457a8b7c1ed22dd44b6101912ca20b07fc88251d38a32176a8e8c14d239f1e8436ec7e30db9473677986351dd9472e22481088ddf1bbc0db51c98a32153c8e3c4f30bb51cc63f18730845b08ac116800f09ce08323ecc7590fb147160f683aaa3871a2c14881d2a383018429f83d8a37f037c06d8026a37b131435084d2a377056c0c451b983ba46de3d481890dd71d3c37551b58c3e0d2a26bc4c509ad46ce3d087e18fc61f828d8c5350a9d46be02b803900fd46b633786770ca546ae0fe8057234e009c0f580d302ce074a8d4c3bb0ad614021a6c38b0699469e01d805700fd46962ac808709ca09643d987158e821c5200fc017003e01fa8d1c01b00fd468629e85390d15467e12e834aa33b0a8457e519b8c3e0d328ccc55903f2447a8cbc6a307514656292804b0a9201c43dd86c18f361b028c9c1ff0a6a08b28c8c0cd051116ce29585b305d2139410b86b90f650d3e1c5834ea31f0e2c30f834ea31b05a40d2518b8d1e17443204299871e0a628c4c38903da0e928bdd17b22fd461e2848548a30b15642af9082a3070a548c0c5890b0a14028bfc1f9010e096a8bec1fd046a0c0c119442b880e10ac20d517ba1ee1b128bcd1791b4603cc702517981ea03dc6bb5177808204ba8bac6910c810f0e01983c2a1b30e2c2dd85bf06951ebe0fc808f04b51aa62878559076207e404380330d511d663cd87588e2f14742ed462b89d213ac31547118a7e4362369c6a30cb104ee22181e70d3a13142be8387019a0cb43ce87a30ff61f4437687170ff21b4c3e79173051203f407f85a70b52094c2938049010e00ac2ac850504b61c4c388879b0fb61acc3d78707001a139410b813b0bd206dc33581550c160d3a8b9c57d070e0a840668286a2e3035c085516f86f245b635183aaa2d71a541cc5169898a1a7422184d4a2cf07bc1d5516587620f0e28783c2a2c738241388fc2a247021c89147838a1a1e0a8b0c3b9099e0f62392c08f04b1043e3f487248213043c0de8108a2bf07f4020820ca2bb457428a851121314576794850d1e55456e8ad90870a2642ba8adc50d0a1e42228acc12708c50bc61c282f0a2af1af43a95155805e00ac7145133870244ca8a9c02f078501761dc805d01c60f628a8c02721be0adc181514f8e8645363fd8716a297131426a818722931e7c8a3c7f10dc543f62d490fd0ee1451630d86190a01450e2b1858c845f07fc11750d983fe43621d6c3890759450628c854ea27f0ee40f7810d00ba03641ec513d83de043a89dc15d091d10d626780e3086944e6310845b093144de3a587a58f4e1e9289ac3770ca944ce0f4839ca263185c0b1833aa25f13341c586290d1544b62e28127057d06a606b81ef020d069e0d381b90351447e272911f0ae544ae296805107a144a6103806f0fd71bec35ec7eb0d79449e3e186fca24b18d42b95123805603cc05551218eba1d4235ac3bf0eb21ad437f8206877f0ec41df511f8f7e1fa43d543c587620f12255c183095544761e1857322331d543e1c7db0f851c3688c870c8d53096c38686a90ea20f1288dc0f101551d9e3b391198fd21d4288bc5c30c520b0288ac1dd036e134c37687fb0f39444e05791118ece1fa4362510f8272178c0a88607221b1b7c3d387e4a21706f40dd82990cfe0c12884c72d0ff61f72883c61d0931441629a823d05f2017c11851038e0604ba87cc5570ae51c0e08e811b03a519762a490f90e0510d62c58434852f0e3c14b465b8cb619b432e50cf8406433a385c4cf08691ae635c870aa2031c243b1c79b0ec543be877870ca1ff19ac2d487f921fb1fec3e550fb8fd21d9a3aec6a90eb943e63f487b49dab15642ab8ed4a1ef1fa438650f58ebe1da2878c55921e11e0e31b85728d631ac43c150f38a4a0f3a3dbc5490d5b1ab43db475f8d5a1d7a878c7bf0ae543be3f487bea1db1a442d447058fd61c12149c38f05251dbe35a876ea1d71c143f5870ea1d31a5c30150e78fd21c0a872c7db0e21438e3d190e18fa21b4a86fc141027e009a1d5c3890755437630e816b0931436e066829d01fd43660308230a1af0dac0f683aaa1ab1cdc3fd87ec87370e041cd4077823e0afa039c07300ee009a58dc6750ce2097c14b4aa995520c641858aac95532b0c1878aa8942b434c58d831b061e285258dd0d316360c3451650d386320c2c18b8a1aa1a3168c2cf9052a19f047c2df82bea19b06ec0e181a4a197141c2fe85d4a19306f40e281a4a18f0bd4192420783ea081a861d0c305a60b141688f00a18b19d433681690699430e86182cd05ae3bd2861cf1105964032860c29f0546266a85fd0bf0b3e165c7e550bf9f9a168c83950bd862e0c6443650bb853e0a8c4d343c187620f0285cc1e90731) (ReplayFast.packedGroup 6 0x62a967c6e90e794b3625792cb87fa1042917c15b0c2248bc0c552c98dba1bb2963c3ef01461052962c4af24211b8e25386e2a587097c14b52c1a28e1e7c26952bf867a123c3a0873ca577086c14a82930cfe4aea936c427084a149493683faa57b086c14c92bb83960c1295cc2bd0576049486e52b782be0cea930c36924c1479e07191e6a56b0f14959c0ab25631b343ad52af8eb60f12956c25b00924aae3598712a5531524953c6ad0ea54a96063918ca54728547d752a18c4e09941a75279871649e294fc039253b467c03f529b897619628fdc1e923f54a663c7879ea52f0e6c94ac18b25271ba43a55291819e03f2925d24b07894a3e28d824322bd4986930825d075606e40de925ea51b19e4919528b837a0eaa944c7870f3a135a943c25d231d49760ad925c82cf05940b38026a4bb0d7c92e528583de45b2941c16b03494a0687086f28ee71e3c3b951cf89ae473c0a9527f8cde19dc32c527d8d9a1f1a93dc581084949e6311834d0b83170434552778b020a1a93ac1ed231949ce05184188df71ab437d52718ce20a62937d255240d49b63b786f4a4d7189c1a7526984ba48cc0e2918ea4cf0d9434a839aa3d347a407e5265894e498e34984d4a4c309743368671069e0714919413b854204ea92fd2330cf20d3a92ec6110679496e1cd864324b31f5c3a252578ef21eca90bc16b242d47c68f885a6a4ab1d2c929c7a509ad48562229214a4a3135c8e781508187030c09681a0a49f0c1450a524d87de1092925c7010eb549268a686cea48f09842b65245873247bc0a85243a1be0c12920c0d1084d48fe314849ca47b055c0c4523b88860a8c8fd51f78af647da91cc39b241203f291bc62302da0ae41a8523581ae48ce12e8296a4631b740a646efa28e1bba917c6430fef1bac3fb522d80fa0422915c1630c2e0cf28f2c18b23ca03f2914c163091d489e1298276a44b015c1175223a2420f3a8efd1df09a9488629a822ea43f04e40a8521d82d6126a90dc57b084948660ae84a50c1e123a90bc3fd0935449e8938572a4030774900521587fa10d2909c7d30b5148461fe920f82ea18a424d520d8d3e0e6a905c4490215482636a874aa40f1a841cd520580760832901c0a307de1062900d16923ff45240c551fd8f4a1c728fdc6a1073647e689b84d4a3ef033c21251f58182106a3eac74d0fa947ce01d91aa8db7451c36d51f1a3d6135a8f7c6df0e9547b626a91eb8f4a1f4a8f4c7710d9d479e2c58296a3cb438437351e38d621d5a8f0c60f0919477e32191dd8fae1e7a8edd16923b3438c07f51d7889245628e1c7590de91c5638a86f6a37b01048d5c51b0419469635b879ca33f014c02a81d2a32304ac01351838d661bd28bec1b70f6545ae00c807ea2a7033c07f51519dc6144c779514b8d26129c269513b8e7e1ea2894c7370675449609385c505814476320850d0c8504ee1c5813aa22b08dc8d5510b871e470a879c1f9234910ae1dd842aa1b745f411750b9871a4542402c4c52229200e1d8911c8b6707dc2d94801871e460a3ffc1dd22951ff601691288ff7143489247f1870e46423f7c38f233d1fa61c0916a8fc70ec48a947258abe1c923edc4c722751f460df910a8f4f0ecc879479b8a16081a1cec38107390a1e1c3828684af07e412b425b83f2096a12cc1f904b11e460f290da89ab131426a43cb87660f2a1e8c3b307a10bce1c282f2842f07dc10b421583ee0852109c1f7042508660fb821885130e1c14443f9876a0fe2177c38505dd0bb61c282ec86730e0c19c42b183f60ac23a7c38121710e661c08398872f0e041cb439587020e5222bc3b708ad0f361d983cc879f0ecc1e74453876e114a22ac3b708a9123e263848e884b132c21246f18e9e1bc23a6c74f0e991cfe3a7873e8e6b1d3c39a471f8e9e1c7a36bc74f0dad06de3d381b68dd31e9c37447798f4e1de23a0c7a70f211b563d386d48dbf1e9c36f400d8e820032391c7410e451c063a087008d9b1d0436646c38e821b0a359c79b0d651b2e3cd86ca8f0b1e6c3c247cf8fa21f3a3bbc7d10eed1c6e3e8871a8e571f8c39547898fc61e222b0c7f10ac11f5e3f887ee8f1f1fc43c747398fe21ce2394c7f10e511eb63fd87ac8d6f1fec35b478d8ff61e323c3c7fb0f0d1dc63fd87708e6f1fec39b472d8ff61cb23e4c7c90fad1e663e487988f2f1f6c3cb476b8fb61daa390c7db0e411b263ed86c88f571fa43d546a78fd21a9a3bec7e90ef919ae400866a8ff3201433547bd8ffa19aa3d9c8030cd51ec63ff866a8f5b1fe433545618f7a1582272c7ad09c91eae3d584e48def1ecc27246f58f6213920dbc6f5036d1bce37981b68de31bdc0db46ed8de206da35bc6ed036d003635b800c8d671acc00646af8d5e0032355c6ab00191a9e353800c8dc7077426284d50f3e1fc437191ba8853101c214841a866f0e0c19b433b87060cea19ec38306791236263848c88fb132423e447f899211fa213c4cb084d0fde1da83f687f70ed41fd43f5876a0fd222cc3b708b1134e26284d289a3131426851b583d246f28d4c38b2369441e2669106a34f08dc8d351978712465a8cdc201235145c61c5919aa2d3079c8b451338d4244ca3d7c55f0f5d45660f79170a27317148ac51178406445a898c383226144ae1d9912aa1bb133489c44b98972437214ac38f0529)) (q (ReplayFast.packedGroup 6 0x4d4c5af4c4780924ed25bfc38b071a4de25afcbdb0f170e2c1c692f48d6b1c043cd43298ab21fea115cc47274608ac194878b0a162d7c35a8cae96bf08ac1948035195d08ae1158b5f190908ae11583290f16142c10383290f16142c925422b865200b401a82c716e6311c1158cc896bf1e2c2cc8d148f172d7c6238b7f0456335c19482c70f152dfe5af8b7f1ac9330604483f896ff2d7c1948b7f005a144466086ff0eb20f146864cc18652144465cc02d040d30f62ac855718da4e4469e4c398f761d641df4b5596aa00bc0158ba096ab2dcc0198b54985f285463d4c27815e49f487c4c21a1ea0fe2116c1ff04592e4e38986cb26ed0ca65c9936706512ffe15082a3140d0ca66238b5f03fe0e341c78329271208b2194c38d071232e411a832897272d7c61a8c050b3230e25afcc47071a0e3c8c9823916be2efc5af8c47071a0e3c8c9823d27722f4a5afc38d188e0e3c8c9823d047e2ffc5af8b9305aa2db25c9cb5f17fe0b545af802d17fe14541c68c47071e464c11e939519912d7e5ff8c47071a0e3c29a8233008a464c11f82391842304c60b8b5f180a144c9dd83c50eb61b0c0378b9301ee309c205840f04de30e46178ed50c6a200a610cb5f180a305c28993bb078a1d6c361806f172603dc9de8c2697ff2ffc623838d071e464c11e8239182e332468d90cf058e32ba5ffcbff071a311c1c79193047a4e8c2398cdf058e33025ffc38d188e0e3c8c98239047e4eec29a8233008a2d7c61e8bff1726306e99d806e97ff0e34623838f232608e48678c090a6a08cc00d800f17fe304c0cc812e97ff0e34623838f232608fc11c8b5f270a306c11e8c0f180a4eec1c58687039e06fc1c48393277a10dc613810d01ee26dc4de832f083e2ffc9c88c20a77b102c2078c21185e30e42ab850f0c76200a9ddc035005e2d7a9dcc2c727462f3a9dbc087011231949c88cfa972730140788b92a76b00bc1e2915700dd4ece01a85170d691c562af87150f5d4e6638683c499734e6466d478ba74632e2376c7310dd91dde3bb878aa763046435353af827246449d6d10d02994eae0258070a75313dc2ed53a7a6e2303a9d2c3c525624dda115c23b04554e569ca8206a7470e2c1c6838f27430af415d84f3003608ca9cfc38b071a346c9bc8caea73b0254134539b810e02aa9ccc59918f54e5e2788232a72b1bfc9c9c7590fc54e461c5838f271f15ac04f8268a71b15643d55253846a457a399d2530e651fae3f58206a7170e341c48320a71330d411a8cd6a70f257c18989628f0b1e1437f5385871a0e3c9c1c53f00c208ca9c0c52507954dfe047855f07f54df604480aea6f71ccc36f814ca44f028c91353798b7e0af29bbc087015d4dd62ac917ea6e71b2437e5371871a0e24192536f8a4a4db602583d0a6d714948c353698b6e046422b5367871a0e2450a4c47871a0e241928a15188d4d96316817906f94d8e1c5838d057a0aec275801304194d8601d935f8a3a0832115c38d071e015c11553038afa4c0a9aec3630fd14d6e1c186110f594d661ac813d0bda0aa418582f10fd24d5e3968742a6ab1a7c0f282a324714d4e01a86b4a6a308040ff82948b83170c2e0534f8c22190a961c027237e4b0a9a6c5d70bb246029a5c2970532098410f8500a69306f4385534789a646cc304534581a249ea9a1c5e3027211fa9a0c7a50e8213540d5848ea5e31284307869303ba49941b392f0a5fb079c06792fd09ad4cfe05f81eb03494cf6024802f00e24cee8ab83c0a673178c09c869903c6053436c86dd0dbe1e1c3d087e508fe135c30383c70876150c1f6533782ea18a424c52f38d264bca06ac0d301aa009a904d20907394cd60ad93338c220cea998c3710cb14cbe2f88306a65b1a4c25084d4a523079c21f9290a657129c0c553298272178c23e53278e621cea992d1dd0c8948be1af922ea64702fc8eb46e78f9e1b9a8ffc1dd02ba128c8ff84d283470c540d142f3862a04dc2f282f2a64312844f7531f8c1e477a928c1e302a146462f18602834704dc061c69903c6494205bc4bd018606940d180b723214c760f083630d2a0c5c1cc531b82d20d3a521ca4b0942290a97cc4bd01864be40135319a632110c2208b3ea633275421e89c6a62f162c07184368fb3144c1e287d90ba94b7e09e92dea62b065c38153138e721d12954d2a907894c4603e810ca40f07a490352298c2e48a2987c4c10cb14c360b49170a61712ec9655287819e076421f926521c7438c07e528182d24a1a8d2c0df044e0a620a4d28101f903b62628139234a135a075c15b07060764076818501d603c437686dd029103b637286e10dba1adc0768148a613012410b52e58b164b92983c29303960c1a982c1d703114c0e15085a6a6030a8453652cfa59e062297fc2cf1b614bf621292fb8eee1e8a8c6c0c706de463297cc1650256068297bc5c908ed44c615491309c4f3f3c71380f11ba14bbe09e92eea5eb047c15d52f389a64bc68ee8640a5df13241c185ed05520bc439a87f8a3bf1a4c8ef52ed853208741138326a5d746fc14c52e98cee1262973c3bd0776125a972c0e305314b8e06381a6a5c306cc07f52df8bda0bc296ec37507554b6e202817309354b6600d812e8db71b6c0c24775827248c43ba52d78de21dea96ac6e103114b4e18f83ad0cde19c495e52d18fee) (ReplayFast.packedGroup 6 0x341c5da8b3d1a1502060268505193211a4239808118ce341c5da8d0b1a3e07e42ac8b3d876e18d42d6911e8103141464c83ef00660f143ad87550d9a1f0c59e8c6b18e6133426787fb0aa2101c0408021015e05e48bb4b3d8066356c68884c38ab2021c019850509861334267880316a60f1431986310bbe1d443ad90f70d9a4dd412c93772736165c1c184a5094e03342c78b3d24ae49ea688cd111ac5356e0198469197635442d68b5299770ec465d83289a231564282880316a618b42d5871696a715640fc850507620f143a885450f551ca601591948ab701342ad85091a31156e2ad80331a31156e0268cd91ab62fdc239855b1ae5157639482de8ab734643a986ad0ea211a46ab83b7193231c404381f918de2d4c05184c30b5a1eac2ad855d0a921a5c2fa84710cd6106c3e783e708762e1c68885a698df133c293852518dd35be02487fc889b11348c14d3f8eb61b349cd42db85b61cac39d46b58062013428586b50eb60f1469f46b580621ad40264d3f9912013469f86ff0eb200c428583c51ad3166468c4d5b878a34626a9c11f025d34fe018879a9a57107c10c4d2785422bb2688c50901e24ad266cd27308e23142637cd2f23823152629c5270a4a2ff48e08c1e98a32fdc02685991799313626785270a4a2f0c8e08be28ecf1d9c1e24c37a5ae10925f8c31b275d2ed626785270a4a31348e08cf89707133c62b91c11a652d4626693d49693133c293852513f331448e08d268f0f00cc05786cd255d1abe241924a895b047c1604487a3c6492a23fc5bf273d0f3e9bb92b122c901364fc804c879317fc141c7e10f610866028852d079d0136688804d0506086466c42839ade2fc42348d530b5a144c1e484711ab60efc3ab87c91ad218d418d85d4843300bc5c18035186e00cc5da86730382090413883ab0655044e0f1869909a6022e8d98606809b1abc5f88d6f27de16b45a48513078a1d5c3cc87510efa439c3ae83b107922d4433d867309860c6c2e884711ab6120c2438d3f193231bc08984ad03ae01343298b44809b07e409c85e3089e053436c87870d6e11fc045804d0d4d044e1e481e30d324fa41e4869903c62d4426184cf08ae0024089814d0db21b7c35b87e50c0e17842f283d11a564704629828304311abe5f88d6f27de16b428983c50eae1f242ea86af27d92d265a493ef9aa611a45f84b4997e22d249f6c4711ab54fae8e884d296930f246b78513078a1d5c3e485ad0ea21df42298d69093e144c33d8673099a18d43298b490baa078c18d869927d3443c0329338a7cf1d9c8b253e58c7615ca889d11307f54f8e27b8462961b0a7c58651618a1e200a65dc7c50eb20f0a64cc4cd099e28ee04f856b080d28be08f84238b7e0b02210c47b08f2108c210917c87930f245f849e78fc2181a1e4c47113ce11cc1e449e79476356c26689e90382072406381a08793356c6b783c90d5f18d46b443c997e2356c2668a3b13d24f8c0cc8bb51ade05e44f384cf148a21bc4398a37025628bc61b82cf006232ec9ef8d53089e120c69f8c99058213cc27b84070102006404f916118de34ac9bb83c90d5d32666ad8a3b099a27a41b793e2945f4f8c6ad84cd147627a434281d1193209ac1ba8297145e0a7c50853e39ab628ec26689e90382072406381a4a7c34f7c23b4a3b94762fc29efc4cd27a147ae00c8406947728ec8f593df27c230dc6b48d110a224d4a9f0c67b039a19cc34091770ca6047c28e837724a60c1c19253df86f647ae33d86730cb128ee4fc8a3b23d635ba51dc9f91ade356c2668a3b1486174466c867303820c641d68a2e9477292451cc5d1148d27a64f48a391482129c5224a39894612945244a298b7e176a4fcc47317e1279e33981c1099a27e466c8a3914764f7c6ad84a30942279c51f8a3d063228a41bc83a8a7bf11c45f8527781a249da9eed3d108ed4f6e18282bca3d719ec33985c90ca5352650484d494631b2435f4a1f8d3a110c8b48a09a3d616a2357c6c90d5d0e5e34f839693f327e464c8a3b099e28c434281d10ce6070421e869d1a922ed49ed8b8304760a64504829f14520eac1b4837506a60ddc50f89e70dc628fa6a4c4cf146228ec21e8d49099a28e420780c71ab6128c4f353db814607440e08065020e03c44b353d98a4e01249ebc28104294f560908462a7a7047c8bb53d1877a44e28c9d19300dd4f3e2849352a79b18a40ba834ea4b71a54307925aa79746cc26953c983fe07f41255321a366180a4f4c9e9264227aa9e3c05104294f1639c833a9afb35f41678d78a7870cfc17a82baa783187424a53bf89e608c29dec0890155045e1db81172777021435353b982d612729d3c527009208529cfc33f05814e56292804b079d0fe62ab83f8a7230bd411853898c3e19529c2c52726114d9e292854896432cac1548b20973b0b8c5ce4bf3a7662fca9b1cbf327662f6a99dccd70c054a5e0ed9296a4fb0b8c66d524b823216dc22c5193854208528abc51721eb00d41e24ed58ab215ca66bc74d0fcd2ca65948b2b09462a0261ccc39230d2fe63a6839c97e74d9c9d34bbf878a455c0384b8d87d6092a5bfccd716fe0e2c1c692f5177d2dfe3c58b7f17f21e2c5f98b8d04e20b4c5eb4bf3a6c62fcc3c58bd304862f2c2cc8bee97e71e2c5f94cdfa1ce085266bc2a719ae145c28a939e99af))) (q (q (ReplayFast.packedGroup 6 0x473c0d880f1030946e68dc84d4a8b7078c0ef89928db7056c36d507da0fa391a31fc63f0cc2180a8cfd19f25f1516602c84328507183c1415251826e1a5c0d192510b46515e36f87e513cd514e0ad945281f7438407d47ff83621ffaa2ac137254d1aae03786bd0d5547e635091f90e9d1cce34c8732a8a704dc36d473383c61ccaa28c69d09ad1b6e0eb86db0299513e10d8324a89b0d84a0847338e660bca05dc0bb21bd512e2f283150c0d4b26964814ca89304940e954278c7618dc82853c78c5e1eb26bec2810c8a43ac3924cdfa1ce19123c7d35320811b9666f86f88c8b14b49e34601824a509a0d5c78f0e89063e6be8d88831b06340d5818e835b174434886e50dd21f843fa918b0c8a19843004153893e19620a7c153035a053aa23c1b10311511625392652292063a300c5990c01510e34986e280bb470402e8292a88312f420c543f8d364912a1ed43d06360c3c4af543d93660c344b6498d931a50ee21e8992a72343448248599208d3dc68298dc720824e447b8524583c24912a1cc4b50ca550de0ba8350a86b0184117541580be5052a05c0db281550ce8e083eca6af1a6c0f09356a8630784a17c39919ae181a990c5d12642135aa16c5d1232150ae2e8868f03be50a69d68602a84f0d04160542583c604dc34c9408a5df184497754238b32421a75dcebb1d87168c2cf8ec29d773af42cc8ebaa8431a3c2e88602a83f11bc20d541d80ae0154183541b8d32078c26b54199e820b2477c5417a1d60852895c7090ec644aaa0ac2f904613cf6a0a859f1e7950567a685a31e7d504e0179160a82307a492a4f3d8b323cf29abc2f326ae0e62a07c0f7276950360f092548e1b4b5c38683c2a81702541495409a3a2135aa03c14d03620612a02d0f70e49500e0e58106a4ab1a8492a874ea80307bc1d653ff8a4e4aa29fec04b27694fee0788e1e8117022c26b53f98d964ef29fbc6c90e0d02c605884d693cf179430340b18f4217944f340ad8162000c05653f5a366135a9f9c2830c0d4fc606b8292a7df06e40e28106a72300bc02493a718cf319c037419f83d6067a8c9c527232531ae17a8c6b27214fb63ee8602a32700bc96e80490ea21d6c87386c323254fa627584e705ea4e4400d82c2a55314249544715876a1c52961d35125854d2e8c0934aa39f078c8e740ed83c603b2976c0df25d948e60f292388857158c21550b989fa42e2639c50d18e52d262878b48a63f128498f52fd887e4bf2995c1dd26551b8e1ae86e2a32b04948ca486183ba21826a8c1e71aa1341e2518d06a7ab00c4103539f80660f129c6c50f21f148ee0f3923aa3e705048f9533586be4cd2940c3712501499e0ed9266a4cb07749325217896e485a1e1c3b107851c960fc87248e9f1a843a744b9899a12e2994c1b9038a042a7bdc5250a4e3dea96ec5090fc54b5e043855904b14ad628983c4a56314bc298868aa55f07b496e52a78bca0bc2944c25d2799109e26a92fb084d49ee0b58498a4af158c20351f384420c1283ecebf059e39fa80dd07d059e406a8e1c24523e546560e481c7230717041605139899e03640e94d7383c20532430c4a309a5217e42f88610a01358e0ed81e503c225623c0c7970f01356e0f481e1148d35661bb92848b07160c2804d518542033422190e322d1353606784410af6109a6a0c6710cf2194a688c57b143d341e0ae8cea99e307740c44ceb83ba062a66cc3130622291a64fc6992321323e3d4874d2265323634c81e325124ca2000c0010789322e275820c98e308d4637c2f5064d314e016879a976b150c2618c5309b24d4c5da4c6b80360afa3f5c7eb00e1319e87386ba98b700f4063812e98a7133c6294c4d83f20a043924c4388e631425dcc2f505792ec626684cf166b025c20344c3809a130c59a8b9917ee103c2cb8be6973311c42614b35898602042388b90961b155c3d5455b83f214149c644c38102013433d8673098619641388bb90b322e62261cc510102130c239855b177a35cc6b1863b04e233ca2adc55b0c6a18e45dc827119e1156e5d88d5f0c6e09c467544c398a20204026855b161a130c2cc8d5e961b1a140e88673038213342cc8bb904e209b41d58297161a2cd2261c55b099a16642d18bb918de3534138826d081633c46388d41098607e41da83bd22722d4465f8d190b560cbc2848714945f04e4401c3170d6b05348f783988ab72e6464f8c9304e209b42828c8118b6156c645840b0b2e32322adc55921f2023c3df90f721f61ebc1fd832f090631dc9ef8c8e898735042418d568103336464c804d0ab614140408c4d178e07e42ac84c308ca11bc5f48bfb17be0edc63544c38102156c66c8c99178e0134626850507de2fb45ef803309864aa2040c55b0d6a336464c804d010230046218c33183232ec62080330ab2021c2828803078a1aa43a8875b065a1df43668a2f015e302c252924b08da30b2621c4090b2e30aa040ccd90ab611c40404b3da54e461a040c04d1932020459e8c670066141426783c50ea61ab4954936b0a4e31a48e08c4298e718d42ea4b3d809a2cf45c1cd6919112cf60268469167a2e0c2828b490b5611cc6ac85b70d52330c19684ac97070134293852508e62e0a5a4c3b10ab207e45a94b3d8ab207e42828b3d076232ec5a48d5118d716b45a9d1c307852cf62ac81f90a0a) (ReplayFast.packedGroup 6 0x4cec3f283532a2e1e940a984d2aa2b54544e1831b12c5545618b831912d9542e06394b88c5f1eb431785feaa130a84531545385422bfa189c5e5062650ba9c3d52913590c461889387063a0c544d64311938625b418889b2a3670a8456f4a218c1e1844510510f8d26109a533c3770da527461b1836113051b6e063952d063e0f7c2a683e5048608f412383090a5e540436d91b30a86028c4e8835306d20ddc5339511088602c2533d4f503be1a6488782a128a6299a4e8c3df07ca14bc4e854f5854247cea918a6aa36754042978247047a090c1f2854d07be54b418f86db0612266e1ef83e50a86028c2ba91b306a60da41bb951f0d3254543f287dd0dd21b7c39b899b070e47cc4ac948f12dd47ce34c84c503c6501ca5f8982a36714bc2a1867104ea0eac04a8565273a07540dc81bd0b1a53d4219912d233616fc15c91f3291611dc24f951f0d3246cc26946db8612028c36d89d106120d4c1b4952693a319c413a83ab040202542b2939d037206ec0de858d29ea542421983bb23360ae4a8547d185422c3c3e88ae88db75464338898113661b6c0eb813706d2053413a83ab0dba27542b281bd0f421a742c6843310c20ff44e8552daa02279c184854301462ffca9785432a5a1ad2a98c5432a5f467488790baaa5b26fc2f18139297154ae14f8824aa530a7c4cc51b3a3665452894c5e52842056c30882a922521f72977ca5f14c229bc9778a66a8a7514c2e894c12979514e575945315e5549ea8c82a114da2ba4a298af0a80f075ca03499b92e6266c4cc89a92a4b0aa499a552395ce5304588552185422c3aa8fc9d712d626c4a60897eaa3b19e433891348fa31a743e85517853e26a236dc6db2a311ad64ce89730d3e1ad40d89292a9730a7c34b89792972181a4d0c99d12e6268434f94daaa1f515c4cc46db936626044dd813706b61b6aa86d0bb137f26fc4d0519da33a543a85dc2a12175443e34c81e3221e178c07b808aa33b0a8ca8b50bb85462bda4dfc29f137d279ea8690bb233902c634c80b103ce135c3d087e113ce546e1508a0281631a644ac895f03ba02c2a8cca0f054225b25ffcbff12c60a7c4ae551785422beaa8ac60713ce544e2f189aeaa232834150896aaa1f269414f89c0aa1b42ec4e1550b818a009aa84c3d500c5541e0c18982aa0b27544ec84a7130116f62de87169613273c1508b08aa070aa4967550180fa3782a24c6870d0a048ca2454e98d3e0e6204dc09b29d153fe34d8398a9fb40a41658f40a9f73c5480882cf20d553e629b83d8a9ab41a42cc9066a53719e4338929a9bc31124a6a4ddf9bbe168c2cc8de09bbf377c2cf8de69667128c59954f7859e3a0aa17c69b285d4b060ad92c0a9eb19e4137834d29d153ce2878c46a8631a6ca1854f18a1e4ff2a77c31b291d53b60f481dd03c6278aa75c6870d0a440aa74c56504d1539e0f580bd020d539634e9482a80706eca0154e3803a0064007822121be018a8f9c6790ce2175c32a50b9a3e642e2a70d0bd124a0c6c42d54df924a17444934a8186aa0d841b18a80a93f06eca4f54dd9456075c54254db82721ad2a6cc20b0a3d535e10081fd04ed53560608108a9a7179458e4b2782ba056c59354d18a1e4ed2949c1db06c252b49498184a52b076c1b092952959533e1b0835514fd533614f94cb86c20d8c53754c986a20df2049c5bf0e2d0246049809103a50d060928341057511862308498a98f0774a22549983765262a62d0d5269d530e28493b4a983075c34785d12945529630784a502ba5292a39c5d10d3251caa5fc97712ea18442f294bea96f05d4a5b54bfa4621ec2960c4a725824caaa5ed3af15c552ee8a48184a75b178c09c93ad0c0d52e60eb93aca96f12bc86e54b583ba056ca28913b066d52ce33c86710ca948c609b9230a963127c23b5307840207fc1019306a95f1de43a554ad83b60d841cc54ab83fe07f412454a983ce10fc26b54a789e613dc2c6544786c2075c1cc87470e961b743749446a94b06243fbc7f72315528e09b85e5285105061818301028208baa50c693094e520aa4fc1cb0219527609c92c8a9371b640a654998396042a8a1c3fd22854cee18e931d0ba24ceaa4bc5d1193d52561ad80eaa92706e41d5548f8d1e523aa48d1430821523e0ee9480a61f19e4338930ea91b116c1fe8494a8af078c09b8697284a168ca2b814ca91700f40975489897a069aa43c1ff04060c02a42d1b30c0952061b39480a907075c26987a10f3e1b748a39447a88e0532a40c4a70ba251cea3984d2a8ff14bc2a752cfa66a0d7c0ad92ce8b07161c2c1547d862e1ad2a3dce971d2b166474a510da21a35ca35ac1e10d6951e610e8062a5a70c2ca2647d1826e078c18694088d6b0d8435a45c584060ef42e285008cbf0c7c969821b0fa1182610081ff27e11816304865f0c0951de07281d2a8eb174434c84d128e71e843cf87e10fae180c330918aa8e32c44589942515d5491609c9244a8df12f420d546d80ca0f1c1f6546b8fc21f5c31f540d863a503231fc5d10c7d0bc639882f0a8d3147484c546782d612dc24d546586120c7c30185e512bd518e34c84d6a8c3008400d80e48fff0c6c34c87ff2811052e1b39265094e1e843cf86dd228e052c0d88cf0a88b0d9ca22545f8d321744992c4a724ca0d9c992545d83c6135c3cf91472812)) (q (ReplayFast.packedGroup 6 0x2ffc07d82f12a2a02c42e989e70d2e19e4338919d29ca127c329950d0b924eba2e9c35325350bc6a808bff13ce054ca8a85d101f606d634b93af137d02c6a85897881175404045835301620da41bb81b505e2198ca8d830f0542174a331c66303be1a5c1508aeb06361744a5e4663862a15d434b82a125de0a8418a94c1026e0c5457982a902b65254a2a8663278a1cba178d51913360a8409b830d15e229b458982a9266a525439d866905e106d62ba943d0fa226844af895912c225bc34b83850bca0aa430893350e761ce439887bd036a4a9a4d0c7d1287a26ac4ba89a1136126ae3e8943d28ae547a3e8d519136626044dd89d903ae0aa416ed505259d02c604583532a02279c5ff91b30fa20b741b881df026e0c54058814d0db21cb4a2a82a91a4d0b763e8950117fe279c8d9808b06a6077c16e80b128a51f46a808bff2366279c18a943123391b6ea62925c85bb1a3c2f2831526765304a8440b18bca0c54a178543026e0c54a1f935700ca083c894408b8ce2022c18483a71429022e16e808b2a0202c48ce951105422b9c34b81df242253d2058c2dd0116540436d844301622ffa36dc08b05ba4d1c16e808b2a0246cc221942485bb022ca8089e72a32548458480f50fa1022ea808671287a47cc045919d2a2225fc1d581d703724e1a045d1f32a0250f433c943101161b6ca1e8575087a4a6c8a1408baa02022ca1e91f328620b744ac8671075607541d395010d32135ca4787a112de1f84a8e85c928c90b76102867107560754a31879f228e1e8439586dd037219e4a12897513420534a8e8a670362172424f8cf105ba0d6c1539171135550c65ff91b32a1e179409b94250b4652e28f9d501287a19e44f3852f23e5022e045827ca70f26c409b951f029a1b643969455054e0aa48b889b8a287543c1c39142a3e7546424dc49b13a946ce8d9938695130d6c1ae8a88a2530c941274b2b86ce2caa4d7c15d25291e3e09b8139135d1ad62d1859f216d180e66b91908117031c04586b50cf214ba07dc1e103ae25e2045d50101f6022ca8845d393ba284450291291405022e35a85d301f6031405c95010c060c6c04586710cfe0a8446f91f311c60c7c86f83a721720c0c1b484ad28f5174ea8080fb0c0654444bf89d70d2e075c18d85d28d6b540407d919c8c0754844ea41b383d2135a0a9d517138903ee0a9808b0146540433886b5255e180c1d383ad06a609c41b4837703aa0944032878f2a5a0c6c221869909ae030c3d181b301f51e3e3c786d387ce4e42301c6d308861ad43698309063e50c40a995010ce24abc058c0b103ce1a6426b87a10fc219c495782a10b322774501945f0bca284430185c92a3950c633892af02a64d1e33c8443054250940f3869914be520429794708da71ad41848671255e054ca8086790da61b6e4ac81dd0d325204297896e8da70c7c184950f070e1b4c36d521186ee52cc2e494a28da7078c33892af0d3219e42ba85a3087a450c1bb94b30da6172424f9346a287078c34c84c5134225ec4ba89830bca48c4a5f87a10f62134c307849f242225f24d0c1e30d325204a2b89b48db7078c18f83090ce24abc34c80a30cf2518c3d0879f0dba451ca12897529021ffca0389b5093e0d4c36946b582a654045ff86b5018e0c6c0f180a305465424a9191428d6b031c36d950117fe078c0a986990116028ca8a86b5053e25e4a4089c521a250c236dc0c70612054ca808bff01461b6c4d082a32a12548e22192c183c61a6433c867128ba4b043ff51b3854646ca4d0d5010146054c36d830917fe50c42d189a0a863078c34c86790ce2518c3d0879f0f521b748a3874d2a4625e43ff94072583127c917c3530cb11b6e1848bff03c61b6c15191438d325424a4094528db70c245ff81e30d321ad414f8979290227120a9d5012a32031c0a986db01462c2633c852f03c64b0236dc0c72a02054c0f180a30ce21b6c1d3836906ee48ba36dd50102a619e4184849b0a5f0ddc25d86d2893726044ec81ad86ce52820a9d50113cd022e04586710db6054c1d681b903aa0e9c1bb836906a64abc29780a32a0250c4a889521063619e41508a6b15de2c440ad94a5030a2c240d6849f2286126aa18c08b0ce21b6c0a983ad03aa0e9c1bb836906a64abca94952d063650c2a96c6990542110c4ee8a050dc62842a18c5430d320a84221945128ba1e84a188a6eaa53022c33886db02a60eb40ea83a706ee4abc05192c18542110c53694451625266e1508ae8811719c436d8153075a07541d3837706d20d4c95780a32a021534917808b0f1e0c6ca88478f8d320c6c4ac896f25822582045c0a30ce24abc1d3836906ee0eb40ea922f011654444eb86970ba717449d789ca8117028c33892af074e0da41bb83ad03aa48bc13881bb0a8619fc4cd83031452022c2cf8f0f20ae174c3c7408b8d32022c26b95290f4250c44c15529a91e27324cdc0a30ce24abc1d3836906ee0eb40ea922f04e2266a917c9d5130226ec4ec95050d3a51142cf922e82a754044f381532a4f0c6c5ff408b8d32178c0454153aa02279c0a9953117fd054ea80951502a5548ea56950b853e25ca4d0d50d0bc604e4a5c89a082a754048ce950117fe279c2a18153137e26742f181392a15054e34b854302a6178c4df54318fc21744302415383c619e433886072862) (ReplayFast.packedGroup 6 0x357c5d0803101e22dcc3e38c851abe2e8401880f116e62d7c68a822b26161be42cc90e71a1a19146854b5f990a0a8401847c7982e09ac6718b5f17b632ba018cd5f17420e3c1c5938f19f634543e38c17261600c437fd3f90dfd1f1e1c7838b271e33ec68a8d5f1742155c1358ce316be32bca878b551a064ef468d86cd0f8e1e0aa87c26b19c62f6e5ed950f059a346aa87d1d504820b146644d03871e0e2c9c78cfb1abe2e849db83b5045607dc5b98b5500924ef436286a70232340c2368bda9abf09b460b826f1abe338a9a3c021002204ba6afc0a316fe0b2c6574d0b87c633d266ac22b05023192649c1e103ca25aa619d3471bd92fb621d841a93f327e4a8784c318652dee0fc80870d4d27e66af8d0b2a1e30cc8e18b7b0a1e1f8c3ad86c317da143ca878c3323862dec01789f90a361a140e881cd0ce60704340915f0472090c9da807105320c1466a8c93075a039ca88c30d2365543e9d98d0aa8d74acc3f149f9899e012402589f88fd31a5418c87e90e8e51ac3a254178b5a11623e8d41704b11bee2858c530df64d9a372c6e5040d1cb630882a9061e1cb42f287dd28411cb639687370fa14bce25381dd25e553fea409137290505260668148a9cb06ec1d64589871e16243454b4396861d82968c17329c94b2e9688640a4b3190492c94fe9687543c26284c9098e2d0c21d92caaa1f132426284c7095e2d0aa76c1750c520d3291fc3bb247d53960b78026a897100c25a8410a47f0ffc280449d8c3a1272884c175247d12c625893c08c4b512c884930c8c4318843128500a3c708fc0864b39805e144c8f143f78996131c1fb476780661d9ca76476b87ea53942544761899613242628b3887ef1d843ae876b0ea20fdc00183c4a9db132c26394ec975b11ac5d651e3878a478ca82c4c7099216b42294781898e13242d684a90f02114a254c4c7098a12a2a7ac4c7099216b4a7a9164895318d425454f5a3c6114a1fac4cb098e155c1fa5381899613249c054ed81120fdaa72d0fb0f2953763ae936e82bf012c1e6408da1ee023412d815f0d4d50c62609430a9a71a8c1d343fb8aae0feaa66c4a706ca48eaa62c69d09a94d5e0689356a3f307a48fc4e7d9c8a0b3c73e54bf8b820af286ac68f0c22497486a8640a97b16ec2dc868a8c07079434d860307395236310948ca97304ac09691bea9670c2c154874f26260ce2a52c6a103d20e743a387e10bc6181c3a587a509ae04e418e86a103d2168c1ce87470dba35ca904c1e52411528e2f18606a413482407f548385464772a40c69d28f7079c22184d6a8e30c74899453b8a761a2aa32cfbb1f7e18d47e05463a8c60a8c14f8984a8c72a6c150898aa8bb2b0c1518994a8af07fc14d545583ca1f52a29c3bb083150fe0f2839aa6e74dcc9bb53578b024d149ab82888cc70794331543588824d52a18c37b0cb550ae1ba9166a7eb12fc32d53d58976196a9e2c0a304f14e1e85f8fc4a6af1de438e4d498d3a07746a453478306399a990cad9094a29627a6c5171e9903ee0ef80faa61b0c54a2a52418b024902985c51127a94c0629f943486e70dcc98644218996108288ac03b222930de2658c36a3df111498551198d32134a69fd119077d0e560198d3f078905460a891ef072914e602b8538a5df12a43cbc7970ea947b606b8106a2771a748f685a69e73146ca3f47d5a41a1f5489d4edb9e721c9476d4ecf8092012c7674f4d8a1e14247a652c18a16144428b90948a7314e41175151a2a24a9e28a85171fb94a6e2cb8daea4df1a746a452118a264ed266cc50f22b9335e66b8cd8a3e70c54a514cd9a9da5372331c69b0cc60e724d9ccd913660c7450c4cf182ba128c67851dd8d3e0e728a1c5e329a544ee34f85a6a2531a748f850bb83d2386e350926e9a4f0ff421940bb8faa4832059c0b30175335ea7681e103b627aa584c0c1082929be12e816906de0d3a4e2c1210b8d26fe932913b24b926ce66c8b1e93570d9c307864093431f9c3a694ac933737240788e208e7f1a6499046878d324fd464f409b8e7653341b3950881331a1c342856504d2026c04c81d28e6b0e0c2f2830f05521fe439a873f0fa34a9c0d8833a8e770a8ca29472f8e7a03d43748cea8dc71744331931c8cd347748c5466399ae18122e9ccd728410bc670d80f11b8509ce10081fd04e50b761b389c485b70c6c2f18139285502c602882168117022c0da95010ce2022c9578bff0162279c8ce869903be19c495782a30886514ca3187a10fc20c6c2e89191217502c604580b1036b0dec98740b18116540433892af13ce54548ce8671255e2ffc0f181530ba206d2045d5010cf219c433f808b01620c7c1d383ad06a60da41bb81d5037206ec18182a7224a0b7416d95192a5a544216dc2db26020a845358a6f063651cc24f84a1093229a216dc2f105420c6c2e98b1115de174416d93348ba70c6c34b844328b90bc6a9082a10d3a110c57886e316250b7616e951912b225844b795110ba2184425392f285bb0b744c0898312fe0c6ca39849f094212644be42dd85ba1a5c18d82f1093e12642e989d7294a273a2e9d4a10946274a178d48313ae4b3c4dc42dd93760b744ec40b1aa022ffc05882f1054654244f386970636467422191cf01e24b02178d50101622ffc4f3831b03be0a8c34b94530ba24ebc85d40b1aa02)))) (q (q (q (ReplayFast.packedGroup 6 0x33ee1e180332565305ea888bfe97270f642788406945b13dc5164b3d837a0a623bbc27d012a09d205fc0bf241511f60ee84a309a910962f18139088215ec06784250eee11f253bc3850bca1eca521cb3d25b928d65c993748c4f09943138350945b0984400445180960edc3ae86a708a24dba512c2cf05ae39ea4f6cea905963a12376c1370dda4c323d7c57321de1eba0c5c15b06be062a435c1dd0946531494c848c8e5f265c1518ac48b4f0a0496b441795022a2453b42ef84da4d8a176c377075505963a58779088215ec067924d019e11043a586d501fa028c20b40b7816e169c0b282ed05de25b41518a2d13fe45bc930865f17b60ddc4f68a2514360af41d5835b0552405c0de8599053208f480a42ef82ca02dc2d3886d10d2035c14c82ef250a28b44ff821b246a4d2c50d8a25041609f41928a15057a02f4a67833785524002177c0b71ab2169c06b8299016e27fc10d8a1b06a60a5c1298a2d0d3e48d41bd8a25142a27b415494ad02b64c4c19b42ed816e169c1764165816e169c0b282ed8d4628b415182ed12d9059605b86190b4e0e3c0b2896d054628b41bb83ab0e5e19520b2c38f0b4e02dc30c80d705320a5c129844910d619544ff8a350d160bbc0b28a2c946b0704988486b89d652f443581c123c646c2177c3530b4e035c14b8253053202dc8b7940106da27b4512815b05dd21ae62194bc85df0c2410785dd05f6286c1548337264e0bba397c1c1297902de05b8a2d0e5e0a8c4b6472f816e28b42d382ed81ae0a6414b825313fe059691a8d03144902de05b896d05da292c52385a701ae0a5c129829903de0e3c91a8a2506ba05944f684a724ca49740ad843b0e7a042c37480a319d505960f7886d06ea50ac05e94e7074a19cc11d832705f2074c0b2911504f90bb605b896d05da4c8c4f642ed8f3a1cdc2d380b712da035c14b8253149649749308a24816f292c52381e724c2289405b879f228e0bb44f684a706730d7c8dd42eda4c2289430885a706ea4624184835d13fe197c50d82a905d902de05b89ff0cbe286a05bca4b148e4984512872f0b4e21b4434835d05520ce44f681ed23124bb48b48a4302d602da397c35306ea27b41548339894e49940ad872f26690bb63d0879d0e621cdc19d83390362094c176820f0529169e523858b146a19e42ba869d087a21ac60b8a4b1a1633ec24f84a7148627b40b5921d267e0fbc4b680cf084a1dec3b886d70f964a442d380a30c76069468a81ed1459342e60b8a4b10d6162c51a843d0ce20d4c68a8a2d06d24abc512944313d933ee2c58a35087a1a743388cfb09aa1e8c3d490e10e9a34346858a2c9a1b305c525886b0cf24834933835913da29bc5124d0b982e292c435858b146a10f433892af22ce27b44b68d5b278a4a4267dc1dd03d227b48e28a2c982f305c4f6930f182e27b4435835306f234545164c1783ba21ac2c58a35087a1a7468584d50f521d3460b8a2d06c2483260bc86d10d24d34a8e486b90d6292c6858c1690d7162c51a843d1a1a27b4435896d054628b49308cfa90d721ac4ff4cfba8862892435c58b146a10f468689ed1ab64fc493287a90e9a1e7c3eb91470f3a077434e84cb0aea09fc435821b143617ac512926119f628b22f5c737094e18440ad925d06be4d6c9a7911d265617a42f590f29ab7094c12e89bf144934362c58a35087a1a7433c8671255e29bc5168a251ab634341ac861109aa27fc8fc879d0f3e1ea418487370fae1d348ba8cfb05924aec1298338982f291c60b81b513d9305e2c58a35087a1a740ee84d50f3a1ea439b874d1abe25b41518a2d13fe498432f8377144a286c154835b182d357e33f8d59145a0d84a748a1513fe0c2410d92bb0602094c12e82a7144a346e0ad83369a1b0a8c4b680d713fe291c33c8d0d27e2087468d8d0b1495346e24f886d10d218b42538a4313da4b6c0b580c703d64be268aca470b1628d421e8d5b1c3534361298a470b1628d421e8685071e21b443482a312da097412f8d0b144a292c52189bf13da05ac06394e703d6467a685c49f10da21a49a68d409a07291c107821b14360aa41aa8d5b0d42434ca5983990cc21d1c39882ee99f70e4450a935c99eb05bc22e849699c73e147cf832f1f5d33561c281370de1173e2e785710c79332634a815d094a4a5a657c0cf286932162f7832b0609319626a9299091d305e0ad916924021e74051873704f2094c19b4bdb86ee534a5d0c04929851cb61ae872c94130a842be869d2902110c50445398cfe14e41824b739cfa3ac25afc5170a1640fa5aac50f0a12144c85b47c789e213a42a743e38402515a12bc69b02724434a51403184560e2c1c6838f190a00c46328cd507c62e845bf8caf16aa095c1388ce3065e2b7454c82e30486332212bcc8504562d543e38b7300920f8c5bf8caf1a2a00c4632855919aa305c288802d040e1be487b90e704ae0aa41094b55990a34542cc8d0c8f8f32140188cd507160e3c3e38b5f048e2d5454c4b5f982e0f8c5bf8caf058e33225aac03107c62dfc6578c8519aa0e341c782a9152d1f1e1f18b7f195e2e84642803119aa31941c5838f04e20914671832f15310f8e0188c651a2a321466a92d70e1e1c14115864519ea345464285991a1a0f8c0188c651a2a321466a92d70e261b2c9db80a316e62d5488d4031990a) (ReplayFast.packedGroup 6 0xe0c0ad81890dc21adc09c88f690670764924865f117e22ac45188ad0636132c067838302b65272415c9030cbe231a377c13d24c20ebc924802509fa0b8416181790dde24dc48a84cb14dd1bbe0ec849f1056242426580cf06ce1bbc0ae84af12151bbe09b83850dde4c12415c1d9093e540a09ec3af249204f4067885c827b49841d7849f027a214432f801f10ae056c43a835f0c2207640bc84fd004a13b400b82c1025e083443685db0d1e17440c792cb01e239da09ed2491056498409e815b10ad20ae26284cb125d04f6930838503b221d442b813d036e1cf4a92413d89fa13b427c84f5027a217a411c67f0529207e431910910ad206625d88088bd704e449e43af906e20ec53b882307061a7424f88f9102a0774924882b087a13543cf87d7228e1e943ce857b099609fc1d788190cbe207c2f585e5107e1ecc25a8617106529de34e849f11f220540ee9249105610f426a87a50af6132c8db88190cbe29dc40f51b7877a0eec88488330c1e12ec41f48f9a49220ac265849f07760ef447c881f070a20ec34c85e50af610f48cb879d0f5a182c9dc88330c1e130441f51978d321342408c1e328e520262108809249220ac40c865f106e20ec34b84cb103e0e142bd85e5232e1eb43ce843d283620428cbc4fd004a0eec1de860b092a20cc30b860f104620fc15f888291f3197c40c4809884220248b788f899d71a5c34e895091f307b486983bd09fa13b42ed847706ea0eac33888f919d63a76063827c99d709b492990c9053123e613a9253052922be18d933886f307b41bc91968537432414d48098842514c47c930f101222bc67548b786ee196a457c8af094622da675c42128a64c3c40488f924c2228c45788b7117e0d6c8db48f9a3e209bc91748098cbe076493080a324924c4440488f9121223b40678ceb122a379474e84a3121533ae26292650f3e1ea48a38ceb06a647c442b890b02ba3352675d32b1a0e33aa74ec8570ffe244247cd31124c2009427e865f05860764a21835b11f2128c68386e1228e1cdc3cf913109aa1a6448048f9898a23e4537890291f337945ed88f910c60c24a12894a9013197c0ec92610146243c47e8e9d12aa20240c586e10e6e549274ec02507760ef46f28377291625241ad8e9ca6230eec21d8410a61f49244448879112210fc32f888125cf2244449884124d30c54a12522f87760ef49738495038a19e414b51f187760ef49738495037245c633683aa8db70d7c36d4e359e963bec1648f0a9bcb0eec1de93c099d7242c0aa92e694df0aa444b8025002e21d40978137061a525473148838d460db4a49917090b738f49d98e689013498432f88091106220439688929013129c48788fd0e5a2542213ce351bca03c47fc4421904e109c3388679084220244428921077a0eec24a891d02ba0764924891908821a7425184d50f3e451ca2980a310b633ac917892690b71a7425181d924922464220815d09aa1e7c8a38367265520261de83bb084e19e42108495123a209c9248919088215d40678a6f036a241449383830c2e058c348892103ce132c99684a1221e1e743c687ad10b61232210c421097a2212210c4210fb712ec493444d8d4e1aec038442182f2209c24f844d124245a43cf914703ce0eec31687db084210523edc40f10111dce90d87730fb5246e2f1891a884f209c9248919088224840f3844f110a109c646892724ca1e7c8a38809894e0eec1de8809082932361dd8b7d89761042213c827089a2484227888507761084213886b89761062213c3bb077a028c207842727822472213c69d03ce492448c857b0882033c265815d094611f490084270f4a0d4c93489050706185c3d9886b10b711e448d4421924222140f39249123211041dd83bd124e129c932879f228e1084404c0a303162414884891d06ce341a210d249123211040678921110a249c932879d0ee2486c3cf91470f1a15ec25381e7221e1a741dd841906ce12bc48e815d0c1e4c7c683848d0b3203c41f383e516fa108448d444f818e0eeca20444da4922464413930f124a248434e81e70af611041dd885b2836019c034879d0f4647c497e877121c21f3c2ab8d4d252216a405180890a4a141420c885b124a248440483af12363234257891d089e1132987c8272492246422080cf12424be60f380ff25b743843d1948089630eec1de84b0a493162c92452c1920a183c884891ca4930ee41dd80e308714316063841882d705ac9734ea3a522492493b4ea1a18a471274ece9d1d46120c75052b3884644940929106a36f056c0ee8699236e218294cc59f137d06560098011032a05da94bc2a3158138fe71f82d713d938fe72682cd1c7d4a1625d8476a49b4e3c20c4a4f94a229743968a4ea3bf077425191b88ad3129c0ee91de868b15a41a28268a46b264c1508aa281230244a3b521d93e20a844ad4b3d967a0eaa905d03f27663c328f1c2a3102d1b6e34984a70db526be25189aea37713a49d4519f8c3e299a8b3c1bd0ce20a5a88ac25f017209da886c4b5220d43be4ad82a313ed3d369608f4d1e52141479350d386ea462280bcf3d25824d4c800d0010b46508a800d0850b3e425273ec4432885386e1ff83d89abf0c345744b2586ce2c926add0bf29a9345655282a1132934363519388989b31347ca4d0b84824d82681c1992915)) (q (ReplayFast.packedGroup 6 0x1a841d740bf819e10fc8ec94a8804b1adc3708184803f00bc5df4017802e254467581690976007c05f80170962252c1dd852f0c3e106448880a3018e224c1ad91fe803f005c00f883b10da05a4258894b0702009422789510d4205ac49980cf2952035c4739281077a224a0b5c01712a2007c41d924911ce520406bc017003e20ec14e895107221ea43a694e12265009600b8951003e005c41d844307225384a08401f802e25440d988e7003e0de443681e302d213f401288bf02d649541a9844f04ba46a406b93f0889f005c1aa891082d705ac0b441b382d2356405f829f06f205a46ac80bf0d4206cc3d4874d02d644ca1bcc37902d10ef60ae84a310090ebe64781b2873b078ca044017873a005c0b484fd09da13e427a885f191a078c21d941b0f46438421d83bb09761124222882f125220cc067927301f90e7600b893c84af022c21841eb8d3221820b5c30929c21a8ca00401782d2005c0b5886703d60de412b88a286f310ec646425783d21a1c2e4943083d70c241bc94e0835f07ac05e91ec82d7005c0b4816b1082219c6f28863077649cc34c88610f3e451c0ee84a302ba061a0b5c4bb02d1005e00b80bf02d602fc0f0869b02720c6c6b982570dba1d1c2d1839c82d71a6c18d94db027205a40b581e10d3606bc448880306aa4a0448741af83c21a6c18d940882d71a6c18d94db03c204e40b585c9035e12fc43f8891053e52920d7c1e10cb60d4c401416b8d36464434387e711122fe200bc16922de005a0aac7a1093e446200bc1691ab205ac00b8025025e04e418d84c9077a053436e86df0f421f940aa9119193e127c97b41559ab205ac4488879106e2124964815502ba0eba0b5c1d703be20520b4c1af12aa13f427685db035e255c0b4816b093e21d418d88d707731a640f193ea82d721d41c8801f004a005c1de8477025e07b40b5894d0636235c1dc86d9029a078c4aa43b991d615f434b84c707720e1c3d68617231a24521dcc5e3128905a60d7895710ea0c6c46b84fd09da176c05f869b11f2078444b83b9100635cc1a983550dba24543a38169073a4cfc151883e8773078418d88d7093e25548e8911885070dac41341af909a207c0d7886d10ce23cca1087e50f4a1f74347838707720eec262948f108205ac431860f09421eb426885750b0210ec42e41af903e13f427685db077220ac227868f0ba206bc0f1828302d612f445593af0942134c84e90930f421b743f0814f0c0a17ae3ed92dc85071a3c0128017077a04bc44584772842127c9e541af90562244426882b089e1a3c40f838702d615f42f581af11da252414194208bd720ac22785d10d1e207c47685eb2851113e2278892915b031ca20482b903e13f427685db105602fc34a88f8905713f427685db002e00940bc812f103e0d9ca50882b12a2075c34785d1275e22b2415c367294220ac18f8951298223f2415ce990ba2254240fc3bb077a0c24a70881f10da434c4a888930d26078c1b384a709a61e7c8a38cf1067220aa40fc3090ba20c6c43390d310820d9c97986110c1e207a426c8db217a007c426831b11cd236e27e84ed0bb6236c43688e7003e1a5448048db89fa13b42ed868f0ba2236c1b188e30bc6464499d87e70e9a1d3c43348e389fa13b427c84f510be0d8c2e8868f07764cec47c81e10cc2222c92c849f2189236e2e8868f003e213447188db03c64eba480d31d0e961e9447c889302d625444a584a1236923e60128017077a05e4a23812f296123de09c8d7291e713f427684f909ea178c42f416b896605aa476c5e31279212606780cd1091207e1dd83bd103d20164028139128105860b091e091af04e44a2488b8bc6222a463c15518c922ae9d78938914745bc05f42ed8d460bb242ec43110b9222614f88e2910b4ecc76f48819dbe4ecc7d8487987020e1c00f88e290af09f413b836904d1214634f829f0b512126497924911c520ce15182a1003e236a415c9112212252a413c1690691202688b84948fb753743a8449d8a1e1f8a210d12107890ebe1d78948816314b4058413d8cee195205fc421017e04f44934421924202fc493849d1bca247421080a3003e235c4138d510946031c442449d8842028c413801f11ae127c6a889208843514c05f87da875f0eec1de849c817f02fc44284bd017e22140639452817f248405f89250d1e246c00f88d7070e0eec1de84c503ba129c269879d0f4a1ecc9ad92c0817f007c2be88d6803f007c21092491232248421e801f017e0ebc2108885077a0eec4049109123a249c49094df25e1202600f80bf075e10844828927110a0eec490944308762c22210c0c123ad0ebe00f813d877612ec224841081af086c15f40bf803e07ac06b80be803f1084404813d003e12f41d7481986d63a82377ca2513d90ebe1d7924911121104973401f827a1084404801f0ddd1fce17d82308ddf214432f8848803f007c377865f22de21e2377d16f1101007e930849f075e1bbc32f88a324c2127c1d786ef0cbe22fc27e84ed004a4984160849f075e1bbc2ed80170cbe083400f882b0636127c1ae86110d1e17448c587f30fc220648c8888a90330dd478e8e27033627b2377c881120623b40f6837506ba0e9447e8443061251d4480413d884220241d7849f2492076440c9261027a1bbc415883311e623b426580cf06ba) (ReplayFast.packedGroup 6 0x15c43a587430e821de48a687ad23c2490493b852909f90cc60d9817906620cb4405891e89fb16c427e480b82ca0334348857d087e0d4c0f9945526aa50fc2b780a5014e1d2c3a186e90daa1de48a6923d0f2245cc144804922fe1c4c35983b31a9a202a46bc1b31062057421f835306d2209435091de830b13b40c248d386ea10fa2c0c43f06a642ea0c2c15b03b20594066843f06a603f43689147030912fe2c084be919f07340e880629197468429a8c4281c3038401348c382ba077463248bf8886079c8ed48ab888250ea37fc0f1005a1bfc98548a781fe03f4025802b011201c451880ae91470dec0d3453ba25602c229bc5370a75228622f85bf0251174e18c85d326b9005e00b92ea9137005c5164621802e188244bc01725a1224e00b94b882cf005c0b34891802e490a059c0170165223600b94e28b07005c2c1488b802e4d32444c0172585035600b80d490ff005c9a5487d802e4602400c017100121e600b914490ef005c86f4073802e01ca013c017004d140600b850090eb12f48c6486d86ba44c2433d10706f905460f0815090c70c5492848518afa2142430c3531c7d217e1b28cc890bb1874a1c484f83d253fa3a7c69b0e9d1cd627f8734909b144c9cf484b83d2324a0f2c1e529052126257948c90832d0c5f2483f968633fa41dcb4316ed20de5a18d4690672d0c6a2482f968630a2415cb431755207e5a18d4a90372d0c69a48159686350a402cb431a9d200e5a18d228fff005c13f8165237d18fe347863e8fcf07748dc47dd861e48c20a5c1dd02951f6e0f187fe8e9f0c74a6d47358bde42e238ac30f29811b660eb94448aeb1a4c99244fd83f21c52258c355151101768f3805c86e70594150952b02c90d660b2894f141220e21abd207229e0a221a5c44301d90cc61a584a706610d2e44684a1111d0cc6252894685cb129498241a38676068c19e4283a1c6135212ac1ed2505068e12a85b282cb0594101820103fe0a0c14981c526a219e41a8890d0cfe4c1c47d81a3123e0b941bb89530e5a253a0d1c735050612c40b2892d0c1220d42768cae82cb0a0c0ff820127e205940d142e583fe08049a88293036b19c494541a385060b940d188a706a60d2c450835906ae230c0da887685cb068c1728165114d0ba61498671037a0eb20b2c2830346059421d81ff04024d441498671037a498495783ab06622282172c6a10346059421d828303fe080414980c923c60b94276923885cb0a0c9a8867f260e08040ff8293038a03240b28679103a080c1008351104210ec174883d05ca0cd640980c729ad0ba610081fd05d209d2139c797077d068e0b2816983fa07fc1f383e50499059614181650c121b620b2c3350506059410181ff040218249a882930cfe15d43388679019207140de930706a220740b483ad0612203ca12883882d31a7441281e91042207426281a304e60ba40b442e58c2207a41c284c502b64994253879d23f21cdc35b82e506750ba61bd92d3102509ce1c2820303fe08048088f9305d23dca0d1c35304e613f20b2c165066a0a0c10181ff04024d4414986710cf207140de83510346228445383ab255e0cc61bb88772886230a0d1c283066a05949a8867f260e08040ff8293037a19c40d188ef0d3a0eb4184884f11ea0a6e09c839c83470a0c19a816526a219fc983829b064a07fc0fe824900ca21640d1892285374d4410081ff052606f433883ab0ce213fc101802303fa13bc00a92af06ee04bc2ed907c82cb0cd40f380e7098a0a0c25881ff04020dcc151829b09f2481c0b29351052619fc2ba80c9260e0cc4478429b86e60a8c3a741b583fe080426081b5018e0a6a3a7c20304023e941978f8a86e70a0c19a81e70962080c151873523f6481c0b28907036624ac25184a1110e0dcc49a4165893e0a8c0b2473583fa08041a98274866b0a0c258892d0af6132c10181ff040218249a88293106a1b6433f86710cf203240e281bd260e0d4447d890d070a0cc448f83ab06a621944a781df0d2e1cd41548f8d066a1bb2198c385040607fc10082a30d3e07947d28f8b1eba0ba619882e786660b9c174917c8db30a0c25886d9097f12fc41a46d9850612c42c0c443088224b227ec82510420d5c40944f9a47647ec25fc43d10510f8e25391fa8697080c10083490696071433c83e28963038c2c583e2850712c425f8283286221f227ad0711e2e0b3c8094399840608041b891a88507236414188d306c2076c34f84f507321d1c36e88f7109513d614188d3062e212a25fc4bf0e961e9414188d30d3e13d440d947b11bd13d6a80889a897f12fc4744273818e09ca258c4b109fe13bc2ed44bf8506234c98e884a896312fc25888de89db028ca6b44d186f610fa25fc28311a6080c100835323520d5446744b190960a0c46983170e9e1d1c36e88f711b10a0e14188e906ee10fe0fe820104e90a0e21f88cb0506233c39688e4887f10fc10181ff089f0c0417f866f29c910fe18f889a877b0d240dc917106950a0e1018201050621f427f84ef06d246a41a488e9037207140e48367077a10fc2ed820303fa27b478e443f8712005488143bd8ba223920d9c17503650eee28b85091ddd0ebe2ac9412870330cc738437983ba076c0ec89c08367080c100862906a105ae0ed81d9104905a640e8825107a20849ac882c81af))) (q (q (ReplayFast.packedGroup 6 0x19ec0e686730d02122c246851d041a004c191830701264cc4211448d8d0207342468b99097e0c1c2458322897f127c9f0448b8916123628d849f041a00fc1da448b893e19ec0e68681099a2e64193830727a214bc049847687e7152c28043b587ca106a1cdc1e1145d07a60f485e30ba50e66611848318590e5e0f1831b0d0d0dce5fd8bc1059e2f421accad90ba22b5a1a5c5070a163102172c31b0dc506ce43e8016833353dc725416b806e4a720b4c11f1a0505466fe8e21059e3842068c6c526ed02fe9c282e10649013e0ae82e4804702fc40b80d1017e20e434b81fd03fe05440118825009e09340328309087e0d4c4169245101d013e05f815101a20c2421f83531072008c41283970e8e1f8434b8543294620b2011c43f063e207401183771079008e02782030046005439685d1104220640d9415181a202fc41c843f06e60c7c40e837706d220f4396882081a302fc40b94ab07d64f2205fc39b017e23fc06888bb063e4f242a1835881a302fc49f8869027212fc027843f06a6248c18b83f302a102fe25f804f017e10fc101802303fa080400a80d102d205ac1da8e3d025e066424680f309f105a6068804f097e0d2c1cc83090a760194245816909dd122e34b8443123e10fc1a992451275034602784bf06960e64184853b02ca03340fe81ff10b21a5c068824d00ca13fc90440d1809e0344123816b0092122a1ccc39906320c6c42c453b869612fc027832b108a0c6c1cc434b897e0594066804f070e10fc1bb837506d21a5c29d85d1122622540ad895312860d2c438453b804600540d944bf854205921cdc165054212fc21f8375009e008c00a812f073513fe221886489f31114277c20303fa13467d28fed059e3ba225fc2e1009e0dcc50a83250731123610181fd1bf2380c1678e0e8917013c068820303fa122c99e8ee2891700b403886c30eb6455c244cfdd059e3e8a068c20303fa07fc06843f3887e080c01181fd0402005403483b51da238f4097819902f237e48a893a51dc50ed61da83f1a7663f721dac069059e14547c18e63025e06640bc8e0326e6081a0b5c20303fa05aa1ccc20303fa0d5e7e08edf059e3e7a027c04f06e610fc27f84ef06ee176a027c04f017e07f42228ee927663f4a173c1e701f9013e17381ff03fa0ed412680650b9210fc27f84ef0bb6194402783570b2e11cc73a404f82ca15f45a1843b017e10fc1a9838703fa0334221880d129e219434b81df0822106c7a683fd01460e644a380f9121a1b3c30b8163229a1cdc3d686b70512013c0d143b58b9210fc27f84ef0a86176c32883570886253c1bb891f0632198a1abc1650afa2d0c21d80bf070e20d441c869d08220ff441883991042185c41685e307910b9e40b8443116505ae6c592ff1b4103467a98ec9059e3d9205fc4bf087e0d4c0b283870afa0344262869d02d6134415080cd03ce07cc05f945526aa481c1ab874b0e861d2436a914d0f9e1e448b98851005601242ac85050a4e15cc3df87c50f8243dc87386c10d961ab49ba938500e24ddc2a4815b05ce1bb20f9c1e7019a0a8434e84c50afa1dec3b8871f0dae1f2c8b9828901fe03f498185a9009200ac2ac85050ae61efc3e290f721ce1b043659375270a01c49bb815b19a902fe0b584d109f203440f38165054215f48fb8d4d0a7644a40b2858107e20fcc1da80cd054207cc05f9169117e3544688879d0056012c28285250f1a15cc88f87bf0c260234228848c817f05942c081e70542128c244848b017e4a4487087a328a102fe1da81e702ca0334150869d098a15f421f8353070e2824a2880bf0a0a1e74015804b229a1cdc3d68a3503460a222c0c3f303ce0334150869d0afa45cc751871d229a1e9436a87cb08fa03fc98185a900561414613453b89a205ac27c91f701a20594150869d0afa0cd438e87d322e64c0c2d4850509d913e621f893506ee245a268c16b087e20f42688377104913460b5883d105203440b2857d087e0d4c14f84f9240e07a43ea874b0e861d243bc914d0f9e4d1493b88510a0a134440984a309db4dfc87d90f082d703440b2843f06a605ac276829f217513b641288d31026235ca21882082d703440b581e702ca13b415084fd8afa44a2276c4fd02ca129c2768d5089fb0594150857d019a1a7427e85812426059415080cd0afa079c2c0871d051245cc2b785710d3a13140fe81ff0a8614ec3bd86d701fe03f403280490ee60934403453b82ca0a84066857d0b021c7414491730ade15c434e84c5070e07cc8fb8d4d076a023c02887690ee64a446a886cf094218c43d6926d0bd2179c29d476982ca1c748b991f7011e0ed415080cd0afa0a24293856f0ae21a74262838703e622fc250863126fe49b43d987690bbe1eda3b9c73d087e0d4c0b2838703e600ac51a93770c221b143d9808d034516062b781e70f4a1b543bc932d01fe03f401591f70112444a27ec43f110e0dd448b43358f4a52020b5c16505421604068c165087e0d4c19a80cd01a205ac48f40d181a210fc1ba888e866b0cd4068c0d1106906162f1831b28410346068816505420614486439b840607f4198ce771cc60b3c71e41b3825e39da0b5c4ed26a90346068839912a5034634881b3065a05942be843f06a60e1c1b4837302d60cc44148831104a132c068815d0c1e129492d839b0ee6) (ReplayFast.packedGroup 6 0x12320e4c1c919ca07240e093b31829072616b81c107822f020e0c4c3009a19cc0e0824307560cac026c31106461a1433d81d1039a19cc0e081c90d02133465493d119a60edc1d48ce10b5a013466382d718222f5426191c3099e2dbc1828c49053231f497a81f7069e32641368ccf19ba19545cf81070a1a155c31b80f1223e26d410889a8809b0c8c66e81f5009a31f408689f904ee103c2cf8cd0809b0c8c0fa8c1117aa0c44654833f095a13cc34081cd25ea0c1464c8ccf023e01343428c7d04de2e7c66e86ff16de00e402b823f111248920fac323062232a428a8bd48103021c0fc804909f10136191804d010230441388b9f04d6318c66e8323075233845da84cd062232a49e88cd30b5a0edc2ad87510786332a040c323075233840268507176a13341888ca927a2334c2d683b7021a27e40fa8081173e332c2068cdd21ea333c586875086230c8c18882cd05960ea45fd8c4107322e62188c2a706460c441e08bd509fe16065e093b317bd13fe628868503a207048e1824304d62d7413884ff052e2f1c5c88bcd020e0a04078898489f34aac2d34487801e4b621cccce1251e3102188c323198e2f64188839906e63052188c31117b10c8e33981c106120eb40e6868106460c0c50a432389f20c8c243851b0d121a1433d81d10ce616044658239041a003c009822f2466108a2c0c1c1039a0c2433983ad0d02493a29dc62d22c11456086851513f113e60e081cd06121a0427c820f060a19cc1d68a1489f30c8c243810d13f213e416482d309fe133c6228c4b0a2b047c0ce917689ff146c34281d117862f6411c853504d6083414b800f045d13e6191848718ae133c5fd448789860c8e08689f9075211c419143c1821a11c44fc43a9821a11bc4fc432397820b545fd4311821a11d44fc410d821a310c1918311021a314404082d505a20b1c5de8cc302d233ca191c10d06220c8c67083a9173e31441e082cf19510f061918ce105ae05a466343a9821a0202188c10d0986306408684c3009a14241df832318221d4c356810d009a2ed46218c410bfa461a086c10d08e60c4468f83231996127c0e681c10d020b541648c191962133c9e9830507510c461f583108753463497a4311a7660c440868469090e0ea416983c116c62de45b884cf0b5a09c41358b65170e2d645b3852d16910f0618882c905a6144c9d9810d08d2121c025802f0fc64ed43a8875b0eae439c36187c927560c3418d80b10782133c6058c1502d22e540788c06899f146c11c915e8783313c2d68c7318a90ea69d98311021a11cc2438c411716146c8af802f04720f0462b87510a5a4cf4873830d26110c46191831107d62dba188c10d08e60c8c6708513090e012c01787e30ea21d6c87386c30622304428d915f047201bc6248c7d0c8a03c41408b9f04da318a188c10d08e60c8c67085130fc61d6c361802f064604342398ce105ae331c1678ca9090e012c037816907ca2e7c0798cd0821b0fac0e683230d02127c1d4847727be0c0c0e8867303822f545ae83e517ce0eb40868bcd01ee0c421d4cbdf07522f0428b90f50eaa1f0c28c8323093e2f541638bd1145218b45fb8ed5178e32641f2841087530c8c33981c107ca133c1d484f9142a2f5227cc51906460734340830509df08e48d844cf893e09c420d448787be121c2398be2890f0f7c2438c1f19f234cc1ef8323199a0b4c673827104d62e9c6348cbb1a5d121e1ef8323199a2f8c16a84731a65118e13e827704ca0df2225c039025d0e6627f8cf30596330a1b9d28f17310c8e1b98323188608f428c91b086e70e6424f847708960c8c231848706e6127c33981c106560eac1388418890f0e64191849f08ee112c11a837288c74f7c344868503a207343408c99052e121c23190db09f1118e26684cf09e213cc2318406890f1334267801900364f8c20343998646127c26684cf073208f41f2841108361f1c59a43998646145423484cf238219cc1f68b991e9a13bc01e840b090e30b41cc82f525ea431c86b8d52890f01349d98b82873330641cc8c0b090e0efa28ac32307ce015c11d8515006e030403f4515893e106a25fc50918710d2e2508a5686470d2c621832307ca12fc1a5832308e62f049d98d190b3e322227fc2cf05ae32b227dc0f328d50dce266837327a22fa2246c5e718810d2e1a584ff091a0f7c699448d891a13fc1a5849f059e145423b83df09f5145624f93df19662f441ee858116a217a420d44ff891a0d2c24f83c70766184c28a84fb17be2f0c23b90f50a5a112c9ef84ff0b5e2f4227dc49f07d60f94467841b082200f404b8bb109f6009c08f93b3059e32c227fc51503ea1d443d582cf09fe155c2ac853b1932317a309c48d0bcf4ecc68f448d86960c8c5fe848d1781160624f85e6891b310461d8635091a14342c083df183d17a627b8bb08b0316040fb83b30a5a447a2f3c3dd082116062ab855918463264600453b899a32d49e88d3889ff133465f93d11aad13e624f847727be0dca246c5ab0b5a2d44616434b864601341a5848d09df13bc0408b9489df4d4c0408ba4891b0c8c24684ef180e0b3c16b8c77190205a462844ef809a0c8c2778599187513be02693b31ad112fe68093b318551236026834b18824d4c68f44638042118a191c3230486130a245c98312fa12844bf4323893e)) (q (ReplayFast.packedGroup 6 0xf8498b810b0d7200ec03f8bdb00aa014c21b86710a720e9ca1e8369088623aa35cc92101a6036435c410b81b210747d88e051f7a3ecc0198509078a1d443ae82191eaa46bc73240d3924210540fa91590216034c44b492180f2248446c90d0926b09dc13e8371271d1d963b284149243236403c8920912f24d413b856b10ad1f1635188968f4f0da49c74515a94e14522b3c5630acd01e6195807903df0e24a4c932903de44e408580d3126a10541c49499265207bc89c87658f8a106a03cc3eb00f103561ba825480f301e41f081f50656035475d46b9882a0f8498b83ff04ca215a03cc3eb065601e435c80d981b2042a35cc32b07c201e406a8265083a0c9c1708415089600ec8d3807f008a39ac73987a70eca1ae405885971ec5112e1ff931710ad035647b83890072112c03f81ed00a6130c21b8671238901e6193832b082a07d408580d3126a07d403c880d283e07d48ac833104060354159938f04ed24d690284e911fd24ce15b8306925f39a40198dec925b42249d98f40925739bc2398fec925338f416a8e76924f0b3416b8ef887831604a0a83c0924b07d47db48d991b2179e18b831b158510ce2f38964813310cc2189317037a072c04c486390c6345247ac8f5058120d61c68834924726fc558490d84c22432133c4f109d2099a490cfbf1f6e165c7de491f8be2386c407491b92364e3a48eca3b0831035606a810a923753b451d41c989e6072248cd4b51571245e131802690c7487491a8863122b261c1508a969157296c56b8adb137e2ada0fac98d115607d2489c583086d244633b86790a81243e8d28888921b08a42804907901e224247bc01323450176980853f00b921863be924a8987241c0c984c28bd321842f448c38946230a0f9c44303e5005e9a88016913713a444d43cf80660f3a43fc60910fd20063048800880b010447b417383ba452a06dc1730809017e06d805e921711048fb46098c12008a03dc07b00ea01f401180268753083c1d446ed805e51aa271c3850dd911462718450811b07e404645cf8d2e173a484c35f21a9241e225811d0985241616b8e9884cb00448b5416d82da0992481c5af21e5023e7908ecd1e3e3c8c0478ed292033b947738ec91dd2023c768426789ee099a45dc8bb1d1d23fe20a8407095e106a47ec15b260923ee16b82cd1df52256181948710ed07fe44a81ff05fd23e613b88f504d123de64584ac91eb09dc19f827c863b2b0456b831d13f923ce78393b320792246a43889091e309aca6448cf948e288c4678a48900f26cc40348ef86e209a2132c43f04ca0d3a476c12503a51f163e2827691d72aac56c8ad70e5a2ad2474cb1115ce2c3c3968aee85732b641b38a5884cb099415c834c896312c459248e7a7060932472c1e10fd30d8c3f448e3a8920aea46fc05b045d1a26344850086870d0c2ad48978c3a0c8a32cc6790cb10ea611583a8892f225c24b40a18386028443b48dba6862af2244c38d10ee009c0e98125060d107e2448ee2813b027444b8406811f157c047841f184234aa46cc9f7063227fa46bca0106362b6a469c06302cd233e3968a18919714242828fda9177391c16a8ebe9167077c4bf4895901e0c0a179c13726f60bca449c1cb220a0a62447c0f727f9221e1f2880c90e3203c183486590ca0c6c6af486590ca283a434cab50c222b6228bc5130a2e33647a84859861e277a0c6d14903191246146824886a3188c1a843478cee21620cac34709220652432c30f140521662b6880e839f18a4a1b41bf88021c2a083c1bf039e041a422c4bb083520f618f82509073041408081d2906b203c191483185160c1a416c1dd03b2264a414c2fb064520962f2830f0e7d201e58c8807166d1cce4e089ad13861ccc4b1482183c6258a40ed0af0bfa42b240cc415096e28ea40bca3b096a106a409d19b0821203e2f885ef0a012036238841a9017179450b45678ace0c8a3d7c3e7082117ce2ec850089f304a43ff44cd86460d4427c85f28343224c0d04197899a065c0c987ae900f0c5451547f3874a0e9c0de9270833f4fbc0cf47d5882a106c3e2c4af147514f629e87f28f8319149c987088f6f10d4a1947af8286074a15cc2b90a011e463518b3c824f049c23b410b83de042a3bdc11f004d1dce31a863b1f9d1da60ae860f25951d2602994588e8745ec9cd4703880e1bfe44b8498892b188424a46ef82ee074a371c63b0c7242ba22cc0ab09be154422c8481080d1b5e99b938e8d170ecc1db8fde8d1343742034685a7362dec36246818ace101a33dc5590f5d19ce16b8e76880b101424b417182e205b401346638056446a309d41b226e51c22f4c6ef1c85099e8cd841480bf099c0b8925e80b7017c02d81d28bcf10f44b544fb805e13ea2e0c61106be4bca0b5c1d302ce0e62026c04d02d514de02685368b130134a5f4091809a02422c0c04d0b11156e02691828a2b0134a5e44ff809a4ac227cc04d0b81133602693148987013494f448d809a49e21e0c04d22150ea602691a0873301348814373809a1c0a191c04d0d15074e02681d28623056c30892ca832301340c891028157002c00280aa84230d948fc41f588862b1a0e8c52d0f5507360ae91de839313ac2a741c18b5a156a086c3750655013602681c106a604341b984fe821b04344fc84710b0107061d481c90382) (ReplayFast.packedGroup 6 0x4ecc777407d80fa00da5e0cb65082d29c61d086a4937326e41ae89e124d229c25dfcaa70542265a39dc98713121cb44cb41538e76054a5dec801246e2e2a5dac0f11b0523de9d988f694eb37641678db68913223424441b5852606d414a4929897a24a24bac97514ea275204cd38f01312ec65c884f8937b26f44e04bab825a0df25d3cbf300612e9600791aa973f3f147f682d71dd12e6601893b31809293e5278a5a91c74e842c4829111c52e566ec80f11c5d29d64c089d9288626ea4dcc9ef24d229d24bac95f137249a44ba94ef13692e46400845f17171ffc1494b2b851a222224dc49b12d924f649e8a9506ba29fa53eca7d06b62caa5c3cdd52766364a4c1c98316992e0e3ee87a096f7077426b4b7995b62b5c2538a5a96ef3da41668f7e91cf0c7c4734b719dfa3c641668f4e96df27544dcc9d713621cb44dc495f92be25b44b0872d12dd0cc6896833085bb369c9d98d8a8137026c16e4b67805e35e2376c0070dd9254e096895296cb00f4a458d53023a0d221aac35514a12d8e0788dfe96bb4ecc20f4b59a7663f421f8c3f11de52d46020925313892d269d98e0896870c941958b3d84360932499d3d322ee046c18344f9852607140e584f89047208c4994b35849a0caa597d44f0499271614a8801052619fc33c87ff023e2712596ceed27663f5a499c8010526072c49987fe95030e241c5841689630d9c5964417882e2a0425849bd887a110c4de4b2d86ba2942493c92708ed28ce2208b2e886710cc2208a32964b15f43d94b19924a174498c40e1940227ec25089fc81bb03740704b0d85ae422247dc939095a23ea4bdc43d12f523ee47d94fa96130b5c7584aad80624ecc6094aab9e26403c16790608b874bd403b85c326352a5e43b830695273c5c9d9905a89eb445c93d42cb859613d2545d3b3204905261c38148951344040584a7d95260d7453e4927a25a17a247dc92729f90b2e47d8f4b059640b253bc97f08822a2a49cce9f1272391a537cafd0636281a52bcfaf1b7a03c470b4a359d520b2473d4a319eb202c47e84a2fa71e09e2091c01b01ca048a516d42720ae18e48274a2581e2274250bcfcf1f9a18d47e449f98d9602b24f9c471082127b66f680f31cdd27464c5941113250b764e882dd12f1277e4c5897106ca265a050c1cb014106860de81a09393277c4e48a2a93bf0c6c18b8b369033206420d49cf859a39e24e4c319148d270e558835d158926ce063946e935b07644b5498d83ce07744ac4983894a2d1a1a5c4a70695256e0e181c500c517ce2eb85f2853b0a744ad497d92fa0b541648d8c92fb36ec1638d9692cb400c78182cf20850d461a8826f06990a764fb829d13e1255e062804292ab00fc8d549538256222246fc3a911bd25164a2900692a3111420a458d864613fc2c642f1a2f20bc47db494f901e0c024a6c1e123b9252e02592109293112442249479a9a033c8f446b98d7227fc18789f28d730c6c35c4945a0960b3c7834943894a273a4a0c2c91db924fe09182c0927b0d6c1b38b2c8863160c218493b95ae110c4ca493985ae3afa49bc261101d249649289d708822d02492c43d0886272247bce13059e38ba476c2cf204522164428f2491874224167901c910b424c167901e90c715f42bd8a64902f183c46147f38fe60b5c16590248fe73cac1668ef68e93205c20a46d38b1653e21a3c3d3247d03e649c8fbc80ff1874297403787d600da02cc4430865015e310849880ab165c73a40538cfe0d1a01bc055018200da026c4e7238d00de026832700aa00dc032807f00ae014c369805901f209bc149886281f31fcc431405987ce015401b804d064e1b4c5ed90d300fe014c02b8059014601943a483a5074e1fcc0ea8671086e24dc492943d10ca033407c90e10f46520415c474980aa00dc03f832721a6121c5ed874906d250f447584431cdd1b4e026832711b21b4c46c804d064e015401b807f018e24ea3a4c8ed1f61013602a80c107ce01322adc891098719bc1d3404d80aa013401b807f018e121c75d42658582529c2ad404d80aa03041c68055006e008c13288f700fe21dc02b8885009a0bfc448866f0cfe0e9c1b4855a809b0f9c261920509d601541368d0b006e01fc47b804d018e121c3a4894105824f3449e47498e9224fa49ec40d27b9130e02a803700fe031c243885a809b221402a803700fe014c011826510ee23dc1c6826f073e0dd41b483a1009a130c22583e700ae014c1498059127a25060298059283a19fc21b893f83ea39ba49ec2c1232a13cc27b8d270b19221602a803700fe015c011826510ee23dc19588d9190a0bfc4488fb1058219dc47688851277121c732488580aa4c6c136888491db09c44424123824623b249cc5971f7d24de0fa8fc4924327f449089da92530dd40d3492193ea510c500489786ee09f2377d20f224901561f380548d730c34556453992523992225c389073e0da437741ef879e3e1203ccee127663f0a02ac05503de01e202ac41500f2099402a91c307c2112c3e388fe82170a6c56740d984d61fca02ac055083611c475d40d3827227f202ac055101a39ba03cc8d901a600ec8d5807906564e42069c8d900aa0cac479407991b201541958fb680ab0fac49081ef00f201541f081f5262e345418d921c80f3015403c90d080ab01e449080d301b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c01e847327aa054c5d382350486090419283ed123e2a5a5d3cbfd14592a06029889492ef279c60b85d1207119d61388ba68caf11c40188bf301462dfc239867d071619d41c6838f071209c432b80c1187a46cc8ce8153196e129c67280c7150232a44bb4cb79ac232dc1668ce899cb0e2c1c78389094e228c5f44c3d994631d41668c7e974330f46b24a2d945a40e48198635206d19769cb82688c2b058c95f44918cba4e12157c615055e4ada146c25f051a19fc24882091121252e9d98d8f1e0a252c7884b5f96be363c7868f0317423b2a5afcb5f276636fc6b78f6c832704740c94ce19b920b3c6d94cdd8b2e3c3a66cc171231d18f624f863c99a717c4193416786ea10fc0f6812d183e02d40b347efa51a1fba2e1c5c327a510969b3939526de10949d54cd181ee1ff2666c50b174b012c3f54a8b974a2a2c7804ba5999a09c413590311c2a3eb47c78cd91b7600ac078939b0d8a43dc2d392d70b323dac13f8ba5205d33366698e1504da33348178955047233448068fad1f1e3dac1408ce1206233742cf902899c3308c227886499bb334c70a8ccd205e25547d6826d0472146c80c803f19ba031c060840f0cb6026a66ec9c51d09334e6698dbb19b3470c8178ccd999a40c2669d0311f5a16648178cd31ed6133c7424cd3a0623eb481280f129e52e9611c8ba5244133468188e85251e33348174ccf848646aa666c5991f591b261208036815f021c87286c90f864dd4057835f1da9332e1208de0998f0d9c1b18a528ce7399c3398e3c8ad318441af856894df08d41954a2f8832111451d49cf939e3a62451c0c7145e1062260c61b248d12e65378319062e283a236d1fd22e50deea18837b018e09e426088a308da12e46638a3b1993111420d4cc7818e21aa661d485283532fe4f3919d17fe0e5ca8642c3804e0884161413d8cde04f2584cb091d351e5e3cb83c483df3efc70281ef1f61234e21f88d2996b3ccc3928ed899673d142cc8f42996336e46da86371b7531ae27584e718d532b68969337257107061db81c099530aa465544d7a45a00dc084439d83c60a6c1ce84d714aa06c4a5d4c9f889211c48fa48518d3a1a5c56b47d1807a00e48e5458d8ace163212dc55904b502ee14f80bb10a11a5629687d08c871a5432146598ce219623c8c3770f2132661f7890a847708ec01b4c9386460bdc2c447eb805a1faa06ec1c501b914f602d853c9247294c4918ac48227178c0894829a5ca162c4144c8f88e21062646c37504f9322e49983249913014c1834c85a0ce41647b991931b95320631c87731ffd31f67fb86371ff11aae1d9804b0d551f4614080510fa131de24184ec90bb14342828ffc8ca712ec329886a8d0302c46d4465390ba1a043294c699ab64e1a632d32f07b12f665ec8a5a98c708d4136829298bf3f5c84785992121315e7fe82cd1f5106660cc8ec68a2f145c8ae4c55a0120b3482841258b7e049248ecb55123a425c2869094923b141428390988f0b1e1492546558cde19dc93f84750ca91176232845d1239219e99b886698a34a9c77885051ddd313e8538f37059e409a599cf47216a0b3c8154911a8222cca313c43f069a189c4884b3396662a1a625c58f278d28ae36e8789243e51b49a14821909620824e0c84b1456077c4e04c498bca544a094cfdd059a3e8a06ec1cb02520372622cf53059a3d92621c4a5094e2b425fbcbf728b627f24d6c1d7135931067e48ff9059a3e9a61dca990542262261cc03f041928ae42588211455202e2f1880a8293077c0a44c339b4a36c41668da0963f3e5c0438e2c9557424c166901e87770eec771850b1fb128ce10d92e486630cc423b47f38fe62aaa4dec9bd088628ca58bc6610c7920860f388208327064c09745818be216024f1cd6313c529ce05b830d14e62c7c58b9443164523de9d988f701e229d20b6c02102da09a2125c24b07d2092231ec68f0c7930b619185410c412bce1ad8af2952b03c46f841c78d2e1a4454a4191838e0642408c31b102124a6063892886a3188c1a843438cda0d0a615c36b24e91f161c487c486db0db4686489b8c12226a614c07d1bc11dee101877a834719840d1462f8d1e18ba266c38b0999309e0ec91e48ed312943b4419183720642040c02b01010d0e33c83428aef15dc2bc87aa97b32b4c2518ad6837f11141ea81be9307260c5488a9509422a3a1eac3d517b1308e1d39167074930861d383a50ce24d2253bd2611a2925ee53b844312f629da60ac3e118292e365c6824882cf059c0d24c1f825a04ac0134b4b863627a24c1c983094e128c5a54c19a67217445674c1587be0942603c865054250f2050c0a1060526360f1898c824b0afc15e8125231d234e86490cd11a606924dbc2a1136d24164828c071c860b4c72649059d0e24147204c1389622ae41ad8a5c982346c40e48800981704bc010889489c703342714c0198023992603c2d105aa3aa251aca351d0d30167d78fc1059a3e7a600ce7705a6399a5fed52713cd2fee1f383e504a12fe639892de97ef516c4c64be9854654225f3c0dd0e17160c3854b2b843a2caa5f2c21d11112f8e444823297bf091c01b4911922214025accb591dc929ee53e835d06ce128453d4bd981ba10da461c8c31e452f5612f8b8a837f009c06e81be97a34bd46a98bcd83da21d25e3cfd91787) (ReplayFast.packedGroup 6 0x17949f947df809614b49eb452184da3e62271c5210aa6447a25fd2dd0eb61b0c3a890e70a4e01249d39385097e4cf4271806e801b0294033800c8f6f28bc20d478f888a4c5a33dc6392a0d0cbe197867a8ee734fc76a41d187660742260c4c11c8d1c362be82888bd7368c7d88fb30bd63ef2341c70d1ca9118633c840d08c2495a109d0eb0425185630b86148a7b10fc66c41c1876e07021eac6830a79007600e83d4832307140c847599042270233ec1dd13590d0e33e834288970dd422540a1a90e028239dc8e704a10f5600783d485e70c5417946fba746238a376c201121912de544821881ab12dc06380d48dbf37f49d98e188297052c07886d88cdf1cec4ca43f38a9a0fca32accc7158a0d8452e460784024cdc9c784968b872a5c1924585a68e1dea261cdad01e63fa2260c02d1b050ef613e88ef04ed0eae7638e7709860fac6c48e771d623b1c28783ab1bee03c426043ab875639341de8eb11d8e143c1e287550f86161413682711d7e3984754855927ca103c76043bd9d6200bc1de8d888b0b3b1c2cf8e768abb012428792dd0a4e1d449da801f1486439c2ca81df23e64e12281c0f109cf14242604007800e4ed2261c5991d89130637693b48963012c3fe4405809600b43f582070ffa1bec0ef86f90d2e4ebca6e43bd9cee0fac76285991d8d0eae9d98eb0858f0b1c545439d8cf249ec92b4307894e250a0e0c1fb276104f650b8c8118f904a62388129024225e2094c271027a00f405a81c108e604a2118c2311f760b147d34231930629ec4f48b290636338a0e0c31f23124d1c9e98140825309c413680b5041604f40e085c3025107065a88c2282830c7c2618894825309c405a81291882301c0a08c55251e08d41208b77155607046f19193216507060e082cd0b3240aa0e0c59921690506819928f196d04a6138826d016a04f41de80c70cb6070411881291f9a3f0c7d0850f073a4a3c11a81408253196c094893d187a4a3c11a824116aa3114619830700924cf408593b4846309c409e80c70cb609b41de81c1131a1a746038231127a0eac4af89750b46312430387e50dbe1e3c0a643ab88860a844dc836715e508c6138813d180e196c13683bd018e070434e8231075627a4221898305420a6c9348ae2875709c405a813d018e45dc08e865b093233d41fe866d08160e9c94782350482321407b8b191ba108c64ba859f217e4a3c81b41c191d229f40e08fcd1f421dcc59041c185422dba09ec0b5027a08d4105826d004600f40e0891f18c6479c5a8882310020a54a0580c7038a11d486790dd24ae2a0205fc75121ce02fa0e0c1c1016a04f4192823504da09c406389330caa2f020e0c0b5027a09041388da5251e08d419282711f963d5c05182e1270a0704384413d88e609c409e8231174e3e841cec2711f9e0b247d74231974e09b41388231104e2d92118c27127aa32220e0c75925ba458a0cdc585098104f648f80c704e204f423993d4827b04f405a820b04da09c401e8ca9099e11cc4e2413d816a09b495d8a14816b47541388c3909d602d403b813d0336196c0e08321155228b43978c0483830c9c8c4413d987213ac05a80770a06139c8de803723aa09b4138917716ca121c090823127aa04f40a0839d038206d461d891505523d9c65890152326403a1cecbbf036a07065548321195105067e58fcd1f9e3e1c7e18fc71eae0efc29381c0827b4f545b28037178206d42588bbf186604a4622830718ae012429394c314022b64521810b888649a205acc390a0646f401b91d504da09c401182e1027a042c0da80b527a62d949ea8141060e12c45df4307986604a4622802f078a1d44873938518ad0506138813d0216008c05a89330cee17741368c3909ce05048ea93d522ee04849e98487061246f401e80a308e21bfc65b8307130627a434b90bf07390c1e10286ff196e260ca1085d10aba1f7a05ac26d04e200f405a91c510ee19bc336830726361012085c0c704e204f41368c3909ce050463783bd05f6505418484e923aa008c32b803d22ee4d1c243812121b64f548f38c0b075606f414b86790f6e11c437f8407082210ec53c893d0d2e042a3dbc26d0cae09c409e8c3909ce050463782fb282a121c86d8c0b075606f414b867923ce47549ea917702420c248de8037004600f405187b70dfe32dc672898313d2249434b839c981709b432b8271027a30e4273814118de0beca0a848721b6479c8ea93d522ee048418491bd006e008c01e80a30d1a19b460587b70dfe32dc67289e9124a0e761ce8ad88f6f103420787b699cb1bfc65b89830ba23f3c83a859920ed32de620906d0b3241ba605c26d0cae09c409e8c3909ce050463782fb282a121c86d866d0d1a479c8ea93d522ee04849a383bd061213a4011803d08e21bfc6058407082210ec53cc93d14fa0d741b385d1131a1a1c53c4c0ba7aa042e4928a7d021624820a0d0d3074e308c9e9866f028104f68de91d504da09c401e832b11b204f406393d3181504f609e80c719532f047d790350b3240da0e0c1c10ea132260638416987b30145f9c2c505a62a2a48fc91f174f047c4bcc0c722ed25de5f48978923f031c9a39463041609b41388023007a247c205847327aa054c04d8977046a2a068bb811b19120c924bbc023150225da48fc48708e21044a31820b04e2)) (q (ReplayFast.packedGroup 6 0x13240af46398c660bc4440862307be18e49d99041207640f4288865780963342319c3dd11021b7c31180f10c6618e67818f0529e23c3a319d3b3208240ec28884b08c4736fc2d9d3b31b1d07960f294af1a99169e0ec876886ff129c1bf458d8612434a2c4c35b11f915fe2889127040d159e114932e828b2cbc1284025828a00922b0c61f0a5d00c6018858c8a7700c46494537806220a228ac0311859142e01888de89ff00c449f44f58062159a252c0310a29065e0188196892300c441c405b8062016a0b5c03102d512160188536887f00c42c4409180620242211c03109fd0e66018839886e700c41b9432380620c8a0e9c03103a50ede1ed8410833f00dc64f819e8317129c0ee92652292062a1c9c04b003d099616a83aa824700c413280210245041e71e8e6b1ce635ec0838404871f0b341d54211802208421bfc79f228e1e7439b837f03150e361ad9406842300845ea401797ca005a0c6c4a70421052e2538367029605cc07a818c87170c7c5ed438982721a84a3e437fa44e49721a4c3470e1508061008916866730a48d3430b8a1e4e64392416d887e1404134862302d90bbe7538e6705de166475242ef85de0f9474f42ef9d4e167c73342e384ba2ef2155c2a324cd0a5e252860f0e8a1f5c8c54291807a106a142c31b28590a067258e3d0b323922116c387164908ae12e8349038a1fba10bc5270921084e10e8b8a820f14442858ffa81f70a8406682e6817717f41d5408186f203ec4f1403180624dc41164031a6e202ec051865726c62dfc10b803104e2020410940bba6e202ec03e8106842716646774107871e00c49b8838d0712305c2cc8cda817700c42a1822b041e0e3c1c4824f020e518a040c281178900c6018808104260a1405d8c6d042e2ecc0198d65174214ec0408213050a02ec1c58ced0712105c018808104260a1405d8c6d1aca143c1c7838b271e34f410b8bb3011205e43c340bb852e02ec10bc65705dd02ee14882ab05c62ab405d878b198a085c65542e397ae0aae1c7838b271e0a441c5838f07120aac1bd815306ba0d8c156c9b715d90aae1c5838910d6105a14bc2790146195c5bf936301820a5a142c081192e2f2c32b8285251e09f2142cc7f179631ec3c582c518e9084e12980810426195c13c421384a6020413a821301762fba109c253010208b410980a316fe2f5c140c22b05022f4c115838d071e0e241c98adf05c62f3a116c38d071230ba109c279010308b4040821326c609c41488284852f02ec62e821718c10a1605d838d071e0e2460b8bd2842f08ac1c6838f07120b8c8d9421381022f2a05dc2432715020605d822d01022e6205dc22b0cae08b40408b97193a1e2c63a928f18f60b8c1358c5923862da402482130062143c1d885590b66021c27d8033169e0d4c1648217194603bc23a80bb1921084e10992d6842f1d0c15686848103195c148878b00620ec4115838d071e0e24142928f238609ac8d98297042e0204171830b18ba2dac14080f1133902061158ca718c202045b6429784562e745cd429180fa041a142c78b00620e341c493b318120c94115838d0712303c1718aa90456083c1c6838f0712092403e91b2845b00c464b822d050a4ecc61a428580660a12040c2ab01010a16115838b071209ac6b28c6d0a1e169c38990f70d961efc9bb93651da908b633a8bb2842f08ac93e8cbc817708ac14281f707160dfc1c6838901762c5419982ad21fe1a9c31990f0816b17f49b340a99c1a03cc7f54077a6be004c2114045808a3aba02ecc3904f10116054915f28d2011402e905f059a408c13c80b5017a4f4a022c0a900ba417c471909504da38b41169083013e0a446eb8eaf0082457c27594691fb603c4166902318d601dc3bd8f7905c2011429382170e124f4c0bc89f8852302a401b422d815209b471680371bae00ac4718fdb01e208b436386bd00de012c83d83db200108b671680890cc502a6757847301510706060812881533abc1208dd71fb6017482f9099199604a471680f1015211c4848865b0cf502a602e93f51d5e017484c905f01520b3481140a98482375c66581291c5a3f6c078805d2132417c05489d90c7212f484840a9823e05e402e8ccb025209e412982411bae3f6c71680f111c6247484c9095046a3de429381f720be345c68985f50bf211a48468471076e16b484884f50c7227e44e987090dea121424193a70afe15843de405d84d601743648dd680bb09c4716802b1f2e07e458f80a91ef208d47ed80f100ba08b498082f520f6408c35581191d5e11a4846405d91c602a47bc8fdb04e238b4078802b163e07047578291046a01740bc915f23aa31ac020867908e253ac0c98d41073e23c20e0cfdb1f2e07e414b90011d5e01043ff811107b61faa054c2711c5a238c7ed9095009200ac7cb80f118ce4f6202ec05d04e238b202ec05d1fb609046eb82351ef2238c84a826b005603c40518f97163e4f649fb80a880bb238c84a82711c5a3abc8af826b006e3f6c7cb8b1f1bae03c401580a90d8a439c9ec8f7918d6408c234908d0382012c02e907a904f21dc70680f3104d238e1218955251e470c6c38df511c603c473a48e3a51e470c6c38ccf0052238c729804918363aba471c2430a3646c243bc3e51041209e1f28fea904303c407b8e328fd71aac83d47e5870a) (ReplayFast.packedGroup 6 0x5ce4c98971132e26241bf8172867b056c0db873d067906860e281a089db202c50d85ed14790f8e1b283e2865f166482b42b39d123a5c197853b1d1e0acc2078dee85670acc732432f9cca3a2474b832f1bde0ace74a853b1d1e0fa41ee8d7f05663a2a197ce931d123a5c287853b1d1e102c746850904da09c472b8e870c760cbc2768c771cf212049e88e908a773a5c2cf8e648a134ecc72044f59ffe17f47fd44d9a15218dc85541c792e2296c4ed8a5514ba071c2e881df17e1133608f93c2892b079c0ec89ea8923168c2cf8e368917226c483419d84fa09dc1b7819d2499121645085da885700b46c040a9904202a21d4c9ed01ee2a52183c48b060e274c25189d687272d8c7794355a33615ac47c85c685ef3b8c6c583931dc90afe2018494856703c4a78413f97d2542a091d46304ba09d2082c10514a60d6c558410586c20d52073c36105dd02ce2b2832280fb008415982688063041409f85bf0c02080c091803101661242018c64d027e0414091827101ce00c409082f705fa17c4a008b8d00fa450446c8b5e8063193432881050c9204fc09182710bb201f42df82030b0621f415f82f5006209341f6832b090a44fa018c67f0062104215fc07d293e19fc18283a92921048e0918651083504fe1b8937882471124082c651027e10642df86010c9a1924664810526f20afc656833f004210ac20384f10999041609f8651199210642df86010c9a0dec2338105220e0dc41608021080e0ddc0f8889b024510c61ff843088474c6418c89bc827f0dc409f419b805a15fa082c64d0c92080c1d482fd020904fe21185bf05821364205826f057a04fc00d864d0c92080c27a819b0a120c142ec8052833713642df840b057a19343248203033616042f944f589b20dec2df82c1088a0ddc15e813f003618043268649040614ec44584f48a130ea4117442389b20dec2df82c106ee0af409f865104e2180421185090436006c0f884450121142620587af0499108e1bd85bf05821364205837704de0af409f801b0c02193432482030a32108c02985010242066c2c184f583e2024226cc5bf06ee09bc15e82710c9a192426c81210a760bf414a8b8d28c6136e46c888089b316fc160865108224acc01082030ac6495c2c385f2804b4ecc778400180020092116c0010459132e00087e4899300049f944bf800212fa0a4c0010291131e0008c4a898b00048be44a9800218ba24ec00121fd11960008cd4879300041e4445580024d6a075c00101d5114e00087b08843000437941b7800206da1fbc0010d6d0fd600086f0879b000433543cb80021fe2139c0010f7907f600087b282bf00043d641218c9a1924191410589ea17ca081ce3d006a39a2080c77b112901ce8288f0b059e4022004c5251eb5001671885991c65000600283df000201cc2398be0800b00040028cf70012000400281011839001600283db107d001608183db106e0024002882e80130484420800100120f6c5f041038002040c5ba83db1075040e00083e107ce200a080d3cf1a510026081803d0252041408080bd07310016284802f078a1d6c3808c528003000400480050206057c2058d3682bf00040048d051aaa132c264850f07ea0fdc87d867a8013119c0394005907e040c00283eb00fa20dc9c0875d0ea2455c24e4005907e20ec017815f0eba1d441e2850f103d0006000812117b9000626584c70992000422a8453000a0022000c4cb09921dfc358875f0eae0f2c1e684d90001002600484db08420f32081c761088a040a090c47300e5040e039884108ea106a04bd11126f901ce04b8073098a0482039c09700e611940fe81028243025c0398465020604840fecba31a2e34243b5840b19f904861398675012e01cc0fe8d5d17d604a4618803502421a120fec67504e601cc0fe84a902520f9c5ad44a980e60f9c5b041fd80e6040c01a81fd07ce2e12139c1030a26025c2328bb7175e09cc25446758cea0304232807d16ad19d604b807308ca01942628ba317ba0414080803d29ce0e62262c675005e01cc08184c5024207f4342c40b1a7507f628981fc8ceb2fd433a84691aa919d659c8102898b040c2898465176e2ebc0fec797095104869f383f4812f01cc2328103081e10245db8ba907ea1db43588b8f2a0a2eb2039c83f00e6040c40f850d08ca20ac04b882f006a048204bc07308ca20ac40f8103012e20ec017850d024304841e24097812e2102090c75121f60fd4206881a812f1194415807d025101ce081881f0a1a11944158833107e1e0425488150f2a1e6487d875707ea0f148ab881b005e20bc4208097107607f4094812100e600da232c1030cea207c23288330c6a131441f44658cea040c40f868508ca2052342c83f006653d233ac67507ca345c6878599190d19d634283db020600cc35586751a591aae2898767006645943a887570eba1e649c08d21081212a4692468587b600cc1f283e71a52359c5c091652242057a33dc75100020f32262c4c7098a4bbc4264675a56a44849c0418383061e1a24ec82f02522102081cd71194a201408185990ce9040e698849d171219ec3ae87511a3a040c1e18bba8cf71a144024103893a2e2433d8c3f100a040c09483aa8d0b4e041f48d6c893b132c264804b079a1d743a8849d1a3919ee9d98d1c8ceb0f746b6415f8996))) (q (q (ReplayFast.packedGroup 6 0x3040bb8369117222f405e80c116f206045528c29016626520c0c0c1017a49840bb40c1818224ec0ca8ac30302061c05e8371033e4a245ec8a5b06c247ea0cfc181018226541b888bd117211ac5524195818226540c083710c3e22f445c9261154a04ec8b4849f14cd061e53b945c818303044a44181956e02f452d885103022b0c6ac893b0a5e18741ad81cd15a5060605e8a5b13fe0e2456640bd817a2b0c0ca818706f6060485d40bd830e0dec56d8375017a26540f3819d154a031c06a8ad304f24cb4129846c832b065405e819d1a2902f61ba80bd033d0676957867121a64bb44a98928832b2b0ca2e829f154a00dc0d7418183022b0a0c3c43b136505363d0879f0dba451c0a681b1030d06061b18ada82ef296c5618adb15ae53340b9cc291329051624380390b09050e1ba892082130b5472540b3827645a201cc23308e200e2041cfbf1b463ec47da8557282500e601e83b5007204241f6843b002a01045968469007a09dc239827d0052004c3db8419266e4e3c04183771686051426d408384ee4e3c240825302860c248a883f1010602cc15d8b3d16f230641ac414384a20924440408387762f1c0418ee31f463f543c2879a82130f6c14840b381664ecc17b40b39dc6369c7ed8fd10a222e92041c3c527661d4476e88611dd502061ab82c712823bca00ac0830212010401c803d00220054040831f167a09f413b825d04660f940a1408181060cac23880810cfe0054041810905f60a640e28041007a09f41d086770a6e09dc13080110832101c23484988103020c020803d04fa0e7c646801504ee097408480130022020433c834302e602cc0ca8177092610620b9c1cb106102ce14c82f903a50206041803d008209f408483a1002a09dc13080110a6e23fc21d80830fa200f40208c8d112e005413b825d061200e4239827704a609f41a9892117ee22ac0e3817307260c842e88139159d00560418041007a004413e8277068a005404087d128c6215c1d080b2810300e46f08083007a010413e801104ee0d1400a808b06461a340ce8109063e00e404081a9166a088c0c041a9863e2ffc4f383090a864eb4a864015807a0104041819d04ee042401c801505f617bc2f881a9063e09342a683f3233621ac23141a9807a01040ce87d104ee094c13e94631a2a1e9c44b836908322efc24f85d1187624240e34181808200f4008847308d211c428f83550831050e133841b06fa09a43a4864b0c9e14da041c03d0286020c4064143807a01040a181090072004c00884f109e617c447a8301060608a429f940310ae0a742f385ec810710ec01e804104ee094c13e8143021200e40098011001e020c47a833f09ee060411790d317b606a45fb82490c4618040b9422f828600f401c804111b209f421d8353088e188c51286de81070bfc0a188d907ca0bfc02080390286185401e827704a604241708015001e188c5af822f04c2172c2f9851f12ca05440ff93b30262020a17fc43b007a010413b825304fa050c8698bdb06d209241ed85ec849322ac18d8920830308bc42b88f905fe500ca3141438212010401c803d002a0044124825104361534045827702860f94133414384fa09dc1a28857106a0ef43524109807206040208475049a04243e8803d0052004c008800f04fa09dc2668325191a0ddc1b4865d051611cc2388469083610ec4ba83930286112c24088f7196618cc9258efd0b323bfa319c6b10eae4ad4317cf270b323ca21c9cb9527660e4c6cb44b185462cc223ac03d0212060411e847525ca226c00883e511fd11d601e804104ee11d42b58c8e88eb042401e80410022215c1924233802a00440078c1e821306040208039007a003c12482510a6a08cc23a8109035228543194475807201040c08251007a18e4a1e803900820604128803d0c72003c1248535046609dc12e80130576010401c803d096211d401e83b489630b1c4be80f1072606b61648dfa8303010401c803d03020c9c13e827706d2094c5ed90d30d7206b421d9179227a19ba0d6c6b911d624844558a4f24d206b4557432181d62ae40a58ab483030c8401e804104ee00e40098aa909621c44223946304fe097415d83df08e606044c489871ee20aa42cc900a89632aa401e804104ee00e4009844728c6097415d84730a2e02ac0c08989130e0aa477a84b12009111e0208039007a111c0d7819c8c2b010401e80390c46180607886de8bdb010401c803d08e606044a589648b9700f4020827704ba2eac13e4447807a010413b803927de09f4084847108d2219c20c8447147514ee163894480e714ec03945c7822e30da19ec33d0f550cee30882a906ba0cea2c3c93d14fa26e43ed835b06ce289a050c6110fee0ce2029c0530141160e67a88088b03147461c44d19256160473784710b9213445cf816908351606737856588e2158e0e0841a8843108438d828689af030426b42cf9de20b3c7d5453b86120b1c71a446b82765202219c2d307550cf62ef860d0b961a3c0af93ec80b3016421941818156266c0788e11059e37f2055cce11b1d020e78780f100563c4477a85af2186303478183c30ea21d6c3aa810f0efa1b343e180ad277a02ac33182b101060604039861508d6492c784418183021fec2aa833c8a1300d45b342c785aa0b1a04cd31701310dfe834863520c9) (ReplayFast.packedGroup 6 0xb68438f230a2213446e9802d040e1be487383ed20f238a401d826f1f2a1f7c7bb8063047a108c81e403b9e460fb482c80631619000e2689001000600ec028d28f1d5500ee001805100760fb48de8eaa8077014400184d1007646ac8004051a07a000c98b827f20f21344104820b086208e41228f770422374c02486450e121c1c36090e50e4201441368b8b0526200414a8389038a1182028c4d11c524554078806b062e0a92001c4131e4609fc26890870a22000c81e8051047f091c8004051a0f2374c1f68cb9047a1be466f8f7680073c8c00182d120b1000e79190870a22104c174827f20f213441378f950ab20b1c6e98431047e3ddc29680510d2a000c3724431a10e1344215c59921090b1e1848f2300ca0944755806302d20b1a209cf23082640f401b83ed00c6108e16a908888270cac13f907909a23c8c01b8dd3210e144465c86f921ce19142cc9261210a018c7bb91b127d2230a174d3170ec900060a3800085c7242c97d9168855b105c171809a853b033415088be845f39941648e62839f382471585991c59071e86082ac834f09740e7405d80ba09d20cfc2e9052904b60d3812d11a505ce222829c82df090c195412180720e6206ed19d13ce1a1ca8640638a3204840b782431852008c1ef83e500c6025427b85bf0472253c3c784670412071c237847302e6106c4d980dd04da09c421b90d90ce2022c0cf83a72545071e614802302420f9403183df0a32175c04a416f88e605ba0e1c7510ab2071a0b7c1210a3230a401183df07ca018c04a85bf0f1e0fac233895701ba10dc045885a812b10c41f9406387d60f940908c29004617242a180630386031c2398095045e0fcc8e985510c5a05bc26084131d7908be04a81c3018a02e403183e5024230a401185bf0b7208bc39a8a1508e60f5447940958386031405c83eb07ca119c09083df1852008c11c809509ee16ec211846f0822101c4ad8498812b0484121823908e6018c04a83e5185214642e4880107aa32fc268442389ee16ec23787030821070e1f2941e82df108c98c89bd12f6181434b89a080c70254090806306ee2f6c121827480c7048404a854b07d60f9423383df1852008c28c85db08de46ec23985bb0836104405c80c5080e1a2437f81c3038a05bc031888d001e08f40d783d511e6301c26844138afe458479143d5a63201641e0c31b056502764bd83551249025623783eb07ca119c09083df1852008c28c83c10836104427b85bb0b7e0254137891b080e126406281c3038a51e404e41238af643f490d412188ce0f7c1f2812118521464237914128fe07248d887c70a62104420d809f04da09bc8e480c502460f54203817702de4432091c099233e048c19584da87ab101c3e2946303ea13421e7d46309a104861f281c90a32176c237841b12aa14648a0947f0a62048413a43c187ca152c40943bd879e36721dac49f233d0e4e91e82868507079c1414389a0fe31347bb437f976a37c21abc9711326129c4cb435586ce0bba1a4c67d131a22ca1a2c44122a50d0e21b840b08710cfe0f692a486471a6c18c929486431ba43a08d07258e486218ed29b1b5900166ef80f1000904fe09f8976860315ec34e92fc85ff21e4351913484af4c5c12b42fba57a24dc95d428d851a4aea17cc4f7056a09a217bcb6f054223a2161d2bb04be122a155c2ab1ea2470c16183e7215d0b0e35a8ffe85574ecc84c429f83c6134c8a48588853b0d2448940c3a5c2030a148cd8501e237ca0edc9450a7650620d9c1b31469059613f8165111604820d5c31b0179034e0638254819310ec0fa92cd01922b442218990819310ec0d581f51366008c0ed8a59105a057414884bb0a5e0ddc208919f0cb602f4428860b0c322ad42ec8383068e244c3c780c9154615f456585e301a61312148c43b1366076c52c882d03ea2b6434889b314b24b3456c8c4305720a4420a80a306b21da2148c15d07de48643c986eb260a27f20edc43b035626cc22189710946076c4cb8291082a0fbc90c87930dd60d9c6784291936625c425181db132e1a74051836723fd076e25d884506ee467c9ea89890bb20d6c61c8a92835710ec4d981ab12e2262c0ed869f108a07d44c980a3017a4b3418c89af132106ae21d89b3088606ac1f784111582296425782a305222b420d5c443087626cc0fa8ac114b21a7c9668ad102ba06ac56c8845063a028c94941ab855606ac90c4291882a104405184bb10be2b620edc43b13660a441f7898b12e2076c4cb81f513260ff4253829d13210a4621d829103e90a764c58971132e277c30792190f261e343a687ed241a167c3214291931626cc4b88415086a10440519463097612bc4cb885f13210a1e3f892ad050d092622284d084671f842294231816e283a117c23d0b85084e1bf906a84070e3c73341d1871e0bba0e5c40112a100d601780351b1506061ea8180809f0d9c02740fb888603ea007c00f042502d628380b4838f07dc0e841b38866273a0d8c035085506be28d84ee803b006c00e4191807a06420d6c981152245a43ce878d14fe48a454741a9894a14020cfc3530461065610182c2830f165426341818782142a0bbc609036505ce1fe8cf510922f9c062841282a306ec0e584fe8183054416381ad1bfd02f656b80bd14b6030456d8177156e39f40b94177817a)) (q (ReplayFast.packedGroup 6 0x5363428695029a0a84428838d0612032414d8608871b053415080bd0c9a0e44869838d0d0a17eca778694871b13cc5ed85f6829b02f4551864d0c02110c34a831b28361e843cf86dd228e0ed4526814d0296053c34480f111060e3435e43b5817a506c3cf87d70f421f8418d850906f61a242e883bd2842181435e86610b3218f419f414d9546180428480bd0c9a110c34a941b0f421b7418d81e7149a05140a5814f0d120bbc078835b029a0ed435e428586421fd2119c68f0bc608cc14245098a4219341ba85088a4319341bb83690d1202f42e886bd0b821a12284ca4d054217ea15ec43b262e07d215dc2bb057a006c9df447fa52e14d21fdc5fb0546294a1bcc37b154d0c2e32880bd06160a8c1fd86db06f617ec3a78608861723641958651006e17dc185847f0b3e14248238dc506f203c40638e1c8a130f94178895511e511fe6e3905301ee0f94824430b8bee236419580bd0ca200dc2a185992722371c1bc80f106160dec70f8f0f0db630e42e8851d20ad0fee0f082e50b321fa21bcc43b017a1a5c46c8379054617ec1b0867c86f310ec55e829b15810c2e2cc832b11b24ecc82042478146031c123827f05421a1434494c70bf5091e123840b07ca317c017830b216642947a492dd04da1d44a028f9a861716648518f4706161482123d3b307ca317a04bc0890942025c1fd41c58eee02e423f8276817702ec15941c3823e316a062c639038608f410891e7052a15344008293038a090c13b8275018a1ffc2308063138a208c0638353048e0c2413f854307ca06c428486b50c2a19dc8a18379285d14260018313a7663cfc76b830b1e61070e03183df07d60f9431c92bb23ce15344038313171a200410485ab138a0f546e1903d20923e44822915b1ede070c3f143138c724aec40386c507ca479c2a181af04ea0d4c47986b50c2a169402c93ad06262c721fac387019a0fd202ac05509a106c628481b11c890f3e0128fda858730a41e7402380460b0a103c023040d015e011805687ab30a41ea4095804602520e3cc29038d037661480dc855b30a4156409d985202721a4cc2906910d5e6148356835b30a40d642f798520bda0d4c02303510bfe01182fe819330a406442fb80460bea029c02300a51b8e61494608343008c0d0430798520c1a15fc023057d05ce011817287e7008c1f946df804621c20b8c02302e104fe614813e8db730a439746c780462a5a362cc290eb11af66148c3a8d7330a462446b78046307a35acc29137906fe01181be892f008c24b46b380461bfa28ac0230a291ac66148c068d5730a45fb449b9852126a351cc2917f9054e61481528d3730a44ba44898046122234acc2924391a266148bbe8d0b30a491a40599852016233fcc291631026e614809a868f008c1a3467d985227422f9c0230be519ee61489248cef30a44bd467580461a22337c023101d07d661481f48cd730a4399416b804605aa1bccc2906f1024661480908cbb30a4a2e4651985243ba327cc291095193661494628c9730a48d9464998525452321cc292a1918fe6148bfe8c7330a48ce46339852279a310cc2928b51866614943c8c2b30a498c460b804621e2072cc2901c907c661481f0804f008c01346099852263a300cc29130917ee61489708bef30a44c545ef985226ea2f6cc291311179e61489608a03008c28045cb9852268a2e1cc2912e516ee61489988b7330a44d445b5985226722d8cc291349161661489c68aff30a44cf454f985225ba29dcc2913a914de61489ca8a6b30a44c94519985226c2288cc2912b9142e61489a68a0f30a44b544ff9852259a27bcc2912d913ce614899689df30a44da44db9852276226ccc2912b1135e614898089a730a44bf44c79852258a262cc2913ad130661489cc896730a44c8434b985225a2011cc290045034e25980d2848b091456a834b15a1129628d854e88270e0c209449d88121342249cdcf092604a42cc8da489270f946e58da50b3e373a245c3b116a5030ea0d87a321c2030a23ac66924c511b67ee86351fad118e7b18f650c6a3d7a229cffb1ffa18d47fa445187ce1342225c5b10b6a057a224c1610d890cf62b7833c888f388c82e844708920bba094c2ef089641cc2298dcd088e30a40948e2307b64174831804b08a25342229c3e7088f41742238c2908a6388c09482ee88a7028c40682ee88a303c47e5444b9e324ecc82e4449889204a4223d3b31e3110e601f8cce847f4ecc0014213847e084a21bc80d1be110861c38420886304cc09a86b2885700540804423a5321b6a161c2090416086c161441382b606da1ded41b0f3e1f5c3d087e106360d742e8863f0b32330a075c35b01d50e262f281fc86db13cc29a93da85d31a9425242d187861f8c6bb40438072010a163cdc71b7e0ef46bb424589024c841a584a314b901f603e88f482c3155c29283b30a0a1eac02583b321f61a9c228816107f508fe37184d8840f188437f406ba1da1b9c19c40519e7a134201dc5f70bf617f424e402d80721dea001c00307be10c2001c4d1200200b40e484d70006134468a80632112518c2e88bbf06ee2f6c1b6805111f500b601684d1007608fc81e403b805a00ec79182d51d5611cc844403b89a209142159086805b00b426b8eab02522032016d08720f2374c02584d11e46144401680f10ff9) (ReplayFast.packedGroup 6 0x8ec1f380750836059c0e18191268e104403292cd0806043a032c41b032207041f68065022a0da41a88626822b0bdc34e81c5048e473c4f4410f8cea101c2a592e90a81043631f863305e6192a054c245038902062b2880d13e602a4137808100c6145c1ef840d021a167c08c810e821b0204031851707be150c0018213047e3cfc6c88f2d1e8230941df8f15005e504c025875109ba137c2aa85530fb21d741e885e30b3a0b4c26440a980c602a40018471047e3cfc6c88f411dae043479d40a98102018c28b83df0152045408cd3b31bae195c83d41158102018c28b83df021f3ca46ca888f1e5d02a62cf808180c60094238841b015209bc0b480811b163bcc7718eed1da2043631a83ae81530f7c23884d1004a106c031865b027a19ec20e808d1b163b8c772802f2826459402584dd2445020601e8080811b031c0a2803d040a11cc040403d807a2f7c01293b31fb2165c228403d88e60814020803d018e354c5ae40419692081402082d5110e2204012930b0dfa1f0c16b85c9040a4ecc20f8fc308e22cb41948f89099a093408681448083081423983f0804b3f6c01280411b5e0ccc0208daf1cea07047068fdb00661b247df8f6307d63fec0db93fe80830f3c73a80410a3a045492982151f7d01061678fab015239d41e78041023e3ffc27a85af1f7e11a47f88119011a04543a89253046a29bc087877d064e505c170848105620b341968fcd03260ddc1d0839f0c560602167c3cf042a3efc6388115823e3d8c73a83cf038238347fd8fdb1196045462342158152047c73a81b788e613d2054c11f1ff63f6c1e792dd0ea61ab49b58fe51cea070470684e707b602a208fc3df0a863f947fd804b1fb6018c7ff8513276a047c7df8e7505aa3bc40e08826823f238c7788e75059e0b5c1f2811f1f9a340c05441158a4e03a407780f3005601240fb8c9b11963f6c1d892a90fc6007c34b875121ce4e1410a813726061f343e98731036e4c3408a93ba821309940848f50858f4c2434042af838209d2004c527001107e61208bc683eb09440fa40d19f6240fc2cc9040815f36fc6e380d1015e16ca068c2b3038216ca057c0af04d6124c31180d1055e368a068c50f05a21d543e18d7703f237243c185550aa6137c31b8d990ea2439c01987d90d2e03442a182c71b82132c05842c79b46167c1ee8dc2815f02bc6e481f980c603460688dc4815f36746df8d771976021c2ac81f90066143c1e186a9058e33ec3a8875503b2056c87b87c3015e062496b8ed50dc20a84066857d0d224b3c8a684550b5e1c34295848a855f16640d78dc481a316646d1408d808a4b747fd4043802e082402140558afa03341c381e728a2015427e8a0904b21e743d4806700d245348b987f10ab2021c17e808d055e034217ec46507ee4e142188708855f03340ad8157050d096e2ac8087005601c422686bb0d7e43dc3d580af055e096a09dc3ef0601039e33b80e70d69049609d84d48043008423040318062049215dc36b067d07462e481d0803713a415d400f8036003a173c2ab1bd5022e045814c852f0d9414b42db8a0a138a006c06900190b1601784be81430d7c05042bf86be0c420b6c02102d90af62588536815725f405542bb89e20afa152c669232d0a4e1c2838884b3110c96d82e6848f110c183422982a6174431942279d1e0b1473f420d930601ca0e7c1f103a503de2f8801300420834111889081bf0ff424b405588864be2008cebb00aa39ca002c14d0022097400280a304de304c07b91c918d2111c207840b0b32037c83740f781ee00546a940f7829a004412e8c13000a09b41378ea70b32167c09483e5127100160e7814d002209741138005039212b406483eb06fd00160088227029a001415e859f0b4603dc1f08de6800b004411381cf006e00120e7c011039e089e0a6825d04a614d42fd84f3084617b20e7c0110876053412e8145039e24841e080bc839f0534008825d04a610ec60982a7017a0c2449081cf044e2ad4a478a50844f02f41de82db1595073e52e891915b1017609484930b3203c47124011829a479c0fa801104ee0174207840b01be091c0e283e9170d071662f93b31e9216647a340df848a1bbc2c1405d829a479c0fa800300ba47249d98f3c80bb05348f381f5000602f48ad805d27663cfc76b83bf0eaa1f0c2e88ed480bb07d44964011829a479c0fa80bd002209e402e895509d600b41fd86db0caa11fca2f805f8b3204a2016d261036a2ee4611401184e20d4c0498205029a479c0fa8011054e017c1498295037a037c3388f39005a07141d6830907561aac1ac94510f421cac16c41c5829a479c0fa80bd07f61b6c23f94430a11017e049814d23ce07d405e8c71035e017c15d926107f61b6c23f8aa928be17442cc905480bf05348f381f500be2484930865080bf00dc638814d044e004417e842b0452024c0d7891d04e2479c0e79261224a11dc1ec83ed0812017c0e241cf817a0fec36d94ef08fd017e01b80bd029a09fc1c8805e838b053413f81cf1cb2021c8c282590e261b2c3318d8080bf0efc3ad8723054a0eac14885990bfa371c2818e1e802302f40a680110042084412f91e703ea07141da81af041a13ac160832d24c2017c1fd86db08fe09c4284d45f0ba2166484b8f9d0d5238e21dad1150299071601080930389)))) (q (q (q (ReplayFast.packedGroup 6 0x1d405890d10b3e03d430c909f1f020b8423884b7083a0f52058c0750066009407c8fe31ec245943a8875d21ce0864058844105c2186203ac5a300e904661f3841b006e03a41f083eb000610dc01984d1202e08dc9c881191ef61664954846f10390466856909b1efa0f0c3a890e701621914170811584fe1ac2028c02d00a103a601b83e707d60904074901709a103a61f583e701d103ce23980c7138a006a074c241202e00942cb81f8811b0c6c874405187d60142017c3c3078a00bc6ba408187d60f94040407d80fa09da023c4430d3a11f43d187cf21c21e7439b914d0f52057425181e7070e15f406683f50e1a45cc07d829d2606287c0238527010e029c28282fd04b5004601284d1005a165c777808d0021001e00380250b2e1342003cfd901d200b4012850f09a2165c18e8e0b0986001c27d40e9804a134407480ef8b2e3bba074d3b3007a39a206dc691088a0b0c90a8435157e0fbc40b40ad94b2110c2fd409b849a05349728c65064d01d62cb802480db36c431a8daa80d73f9c31a8fe080530eac1a9827d180200a473980d118e2393c29381f7004a37b45e486370a1a24bc734806d07620f148b085cd0bf217d416d91990ea21d6c2aa83cb0d92439c366871f1af601ac9d39173015901ae13e83ab01a207446bd8c711bda393c0bf817b005201aa036d2a91cd101ae73982c51cd101868e18061054e00a4600827104d60196012892f075601267348d7b1bda019472a40298756238c2868ccf005201846388439054e470c7348d7b1bda393c1e180490ea21d6c3ab87550eba1b0c36687c90f86019472a826b05de1e0c31b84dd09be155c736806b00da02b40eb8381093a166c3ec91c31af6090c1848543275a12949b685331cd501ae6f68543075603cc07483a907ba39ac2ea82190d2e048a032c3c30eaa1f0c3ad86cd0ea243dc2868cbb072a4dd49bb8ed501de4b3a030d1c30a860eac0688e69045e09c413583b10a26238c4978ded07861d443ad875521ee1b343e18d7b1cc639540fd85af19760e549ba93771daa448c2bb80ef00d500c60188377061600c41bb88d9006e0cac057826f0c5a00b40128f851dbe15640cd403f805a09d2018c02d00620cac46c830b110100c625d865927aa175c2ec802d04ea2f6c8b6852f233e0c9c0de861b273a1bb414c402d805a09b43168031004a07040484031805a00c45be802d04e212ec32c826d01724f540188061052a00fc0e08065097649fc32c93d500c6150427885d70a3a119c1a383d7080e18743594065a7aa175c28e837b0c16140429783ff0c6618e42e486430c7e039c1cb4061807e4d7c2eb851d046e08e45be83ed00c214fc280944b07fe2e4a018c02d04e212ec32c803f27aa4d7c2eb851d06f609b4205806500ea08941118235043e14f401894d3038e04fc50a864b06b60cda03ad3d50a3a175c25d865900ca49fc9af854b0a8212ec1db40658c1615b4280402d84da00fc13881c1005a082c06d80b9018e046408f817300ca026c08a83a5074e102c20781b90cda0d3c03a87af049d01d604d812702d101961058075001e0ab420b8027043e019208ac11f0232045406380b901b600b4105826d007e09c40e0809b074a0e9c0dc866d069e06040b8809b024e4e8411341278e6a05042ed81270329060604d83a503720e9c336834f0116028c24f840d0ada161c39a855b044614020b9c11f0232031c05c80db005a082c136803f04e2070411c82ad00ea05c62ad81698d620aca08fc27103820bba08cc02d046a00fc66780db04da0704008840b081e0edc08c85991d6e394472e8d7d1d65046675c8e531d6a35f472f4115807e070421d8115199e004208ac0c701b600b4105826d04e20704177843b007e070404e91e70136022c1d28c21037e06e40dd81bd081a12140b9845f08ed043e02291931ee9039615084ee81b700fc13881c101b6103c2378011199e3002032c17100c9036e13881c105de09b40e080251ce218ec0484065a46e49ac280402d805a16040e083aa805b0194138802d038207444aa8e810b323a0a016c065029a09b41388c3909d600b432e85d10db501962c081c104e2255403284d1004a09b4207813d012103461018e62812339a472a850f0ee501d60da82351845019621d8010803705340e0806500ea07c400d8bfa80eb01940e08015025e046c6a9814d08e611c420881f1003630545ed80db07d653640728403041a01d4068920b11e64ecc66e407580ea2d2c59940758bfa1664155406580ea0054097811d090e046c04883731aa60534239847108220ffc21780db07d65364072823b0dbe0c94176806481cb07fc358939081b702041f64075802a121c097811d02361114048401b81b60704238846908e6006c04581bd073e09d49ea80e5068628ec20883e707ca01d2072c14d07c20f7c39d40db802a04bc23884690036106c64780df07320e7c06d40df885a1b8a03ac01b00ea031c1ba80db8f6e09e203ac14d063e00545e8812f090e4d1c08e811b00ea33243db80e504f20e7c0e94075802a04bc08d811d090e053418f81c10e7609341f6820f088a02440ea839f05960c1c4c189e905420bcc5738aeb0296297a00dc01501b6035400d9337025e121c134811d0236037c07281d3073e0abc13c406588e60534a6c831f0612022c234847107c2) (ReplayFast.packedGroup 6 0x941ed8035001601047d98fd125ba504c3ab84df0f92432c2398fe680830094005801100a2070401a83db0b1e165421d8081008231e47028fb11f72020c2f592dd28260fbc23c87510eb615542ac875d0efa1b340fe8f85272a1de404f841d12161162020c04b00161494465804114860c6c00f40418016012c29288cb002207040128c831c123f5401580410f6a1eec3dc875d0d821f0c9ca936d00e201bc2b990f9019e04e40a384e10b8d010600580b508e63f7201ac01100a2002c238808108d2001c1ed804108e60094035852500a211cc012806d038200d47fc8fd70ba2290a020c041002211c40288081000e10ec01283090382002c03a859508320fbc0c1c15f098a2d1452481df0eea242a0afc30100be0a6c2604075804a002c2ca804100a20204003843b0612111401e4041802211c401d403d946e2d0414d8b3a807711cc1bd91ad0cb60ddc5378c8a806b00942c785950ade04f41a98051004a01b44658309040a18d43188fdd1c1e32847f982df0aba1c9c231815f089631c4291848b03f62a2a008c0510022002c040825100ea134401a83db16b24ecc4408da70356333201ac081002209446c58edf001601d426883db07763b8c772804b0356007a008c00b08e202041848473007a00946288ef31806473402880071b160f6c7718ee5006a0efca09852500961d443ad875309be15542ab85530eba1b0c35685950fb24db42fa94c3084a007c0af847b03be526a005c05101022f1c008843b010236b42388ff5192a08140e08e0b1fb200ac01d830908e611a4012891d08a63ff47f7916522c216b43a887570aaa154c3be87c918e61a5c26485a90bc61f349b484570e56002c0c182d8807702047de80111fb2070421d80250a1e00bc3ab87550f921f0c23880811fea325423484731fde3ff43fd85ad18e615542a9803a802311c42b180811dde004402041818612285410d824e804f304428d82768043479c007854d047a009c14a8021100104ee46c80c70656060421d80050c9e05e49ae83630e961e9405e813b283611fa09dc13b1f5d060602f8651006e23640bc8005018e0cac1b18a57027707bc1358880820b11249be40db888a26ca002cac1000a036c0828ac5094e12845298abf037e270a082c0db02760dec52940db8bee45a43d08789088602f406d83ef05c62aec4fb8181036d036e06d88ad14a5036e002817901b604120c0c3c711b5036e002835301b600fa002c0050bee110c05e803f01b62ac40c0837b158a12f406392e304fa27dc46c832b23aa0ef4a324181800a00fc06d8ab104a617dc2218a531246056c09d916924021e7439b922b00a22afc24984b501e23f2209dc5f709462afc01891ef027621aa06dc2530bee09740c08a9a800b17dc22181e7017a229445481c306de0dc45298ac50ba2517c25394ef25e215c423a8abf0c1a036c55d82e30196053400281a683872ac42fb844303ce02f40e5837b158a184423a849f018e070c86241cb8bee0df425d80310832070e664813a837f2b0431485f7242e519c09dc13b157506de3c78445058506d60288250833f1504280418d99ae2a145438687150505d60ec81d700bd042608482b280fb110c978405f80be131c34f8175033e136403e834b02ba13dc3248361064652b405182970a9e12ec2838bed23f1017e02f817580fa0d2c0cf84d90946141a02fc05f0ac2153c283819f00be4984288857d070e01f41a584d902ea10ec27b860f06ce0a148c5417580fa0d2c307819f0d3a136423e879d02be13dc2f184fe80bf141c2f3819f09b2017c2a7835f00fa0d2c30b944308760c843fa918b09ed017e0cf84d906ee12ec9ea835b20de3f24031805e80fb01f40c8805880fb141c0cf84d9036a153c1b3818d036e510c2f3817506d24a84314834d094e13dc2e884af296e4cdc907906520e232b42de840b00f906de0cf84d9098e18fc1f141b58a0e18740c684b514ce131c31f81b50c92035a0dad1ef00b1063690a8059031a153c283861d033e136425a8a67098e1924a26418d8a0e063490a8058831b06d40c684c6836b067c26c92612886179a0c6c19f09b20e44324818c833f067c0da80d5069506d61bd854f0a0e1a7430784a1036a1fd425e90c513660fbc21d9340836b141c1bd854f0942183c27b84bd033e07b42e8917506ba46342f3419f89ee0dec2a78507098e07a427f419b8632213a0cac13b0831064622292cc830f00fc1298181a2e60cd438e417f80a2093a0b9c387290228243d0879d030e1f848744171805a082c33a841882d34abc86983750ce24bb44a992e280ef17cc03b8566827f17642eb887e824f19c458d92ed0d6e24a2065c56f023e1a7437b86f50d861dbc09392870506032c1fc4127a2d21e8c870879d0ee2079c0538cc11a9a4eac1a24119807e046413e412384ba00fa08fc5450af2352208cc2090401038e02880ae80b702e40e5403f807e09e201cc0390b16038c972837300b6222207cc57d0542129c50f40f594e61ac2077c31b119d036606c819e81d318cc0118a14816308bc1d5405187ce0fac058802d01d24ecc02880f5202e03ba07ad017079d03a61f583e701d2000a058c3e707d6046405880e9a00201d47ec40b1823201d41f583e70162405c5e140b182320f9c01b80e907c20fac11b80b100ea124470540b18836)) (q (ReplayFast.packedGroup 6 0x1cc349862d00f608a403d85ff0bc6190a03dc5d10b1a1812039c07314da022405487a10f3e1f843eb80970b3201ec4ee807d8ba22c5c046407b8112025c2c9854300fa02a43ce87710f4a1a4c02b849f094229a40c88a6512160fbc20c920f19ea00b405c8a6100f6184441e829314bd025e22185d113ba0c6c661408990f602a43d187cf015643843ce878d0ee2110c0f38097004a134431d89dd088a29941a292911a9a242c0348089020902ae22186930b5209244314097812e02a6221941b13b9025e22181e70f3a1e8c3b890e1004a13442228a65019e0d149488d4d121600ac4538097102101f63168a6317d2110ca6584d100de1114532407380e602a4a668afd08862354253811f22d21e7439b879f0fae02ac57688d103ce0d9ca7785d128be11d403e85710c1a032c17192c515e902ae25386930c220d7c0c589bf0ad24cd432085cf120501ce05484a722d239f43cf914700e62bc41b48a0f009e0d54585814529d901ce2218367094e53bc2e892f100e6282c1b484af1f9102a61b384a70d26110c8b487a10f3a1e7c3f087d7015615d432085910b32198433284a9015102ae2e880a98296283a03ec07d15f1026e25384a10b8603542e54083887a110c2bf40818016241203acb1106ce29aa039c05f1cfa2812038c1e703c6017a037d207247632bc3a5849f01461de464c841880db4b342e540579546053402b80050c02110c05e861313e1015e30081e70886226444e814d00ae293405e806d154e1744253944329de517c1b392f1153215c423a8aa10c1a4b1406582e3153901b64f88057149a1a74300844300fe2a8423e879f228e128c2c48561153101ae00582b280af27c43008443017a506c3d087e103560de405e9497153d00f6030853880730a3417d40358cde1b1a019c27f271d006e298815106d9005e20c86d70f6d00460b3825523d5002e04080170022006c646827d08e2002c20d83e704ee10642b58015025e046c1b4938f1aa6121c9a384730326225c28f8033073e0e841cc803905160a3c33a8407049a026c669851480670044005807304a2030405580f106ad006e00b801100160054063812f1aa6006c01a847308e209bc1bb91e7007a0204028803303ea02a40ed840b19e900f6063800b003600d413791e708e611c413f8015025e04446a9846900a2020418480110a2e002c00a851f01e647041f6840b007a18bc1df875121ee1df476d8cb5282e07142418f3509061664627403d8a2e4ecc4428a75203632e437c877d007a10142cc88ec807b420481086af211500d6063800b002a354c00884730fe602049d98b710b323d4478d82cd1dfd00ce00881b4802f00cc00b801100a20204128403380a200440058081003f2d0c03540178616002a008c01700160044040803302fe03640a64011899e083c0058471038210641f7841b087600d400b846908e6014400a9177268e121c08e801f004602bc0088445007a2f6c8d6865b220e194c66b810106a6101c346810d0aa2015c03680f100be19ac179940d0a3101b670c94131c3d015e05b8911057a0e6c59b403d807a1a5c34e8b4c8047014402b830f0636017c03688d7143a008c1508a1080db2f6c46c81810d45015e0208bdb01d22362020c4db14960a8418681ab1626008c591401f890e133c21d81c100a20054316801f0082015c05b81ab0302008c93080f480af18b4028831b0ba2017c21389e9266e2484105821f040d01069e98bf30c5a45dc08e934707de10ec0e08051002a053406f820b024207540f886b1028203dc1b4805700760c6c2e889e9084e017a01dc62d130606b459381890dc2451c3c6879f2432498c5a3401f8c5a02bc00f80110ba218d49fd849a806b005c23881c100a2002c00a90d3083600d4020813b007601ae31c863f0c8618cc3519338807704ac0e0803a8083434c095837b038200540a986db00770684011821d1656065c01f40358016005c8698034802f002c23881c1083211a400a803b06f604ac020801706560c9c9578671121d005e11a801725ca08441ce4041838211c420d83db029a08d423881c100a201041ba81ed0259010623881c1083610ec18486c50452037201dc00b08e2070420c841b002a333c23493d322ee4d1c243811d023600ec0a680df046a082c0e7816b073e0e8c045803f0c0e4e3c2b58429091a189a01dd3d308e207040058015199e11a4239803b00822a2c664841b07b610641f7843b06120144035803d00da166402282e70a0638ea036c06b03f6247484b8de9216e38e485090b11ad642d42c8856f01e216dc318849b091614a41e4406b8b3a168485b404188e2002c00a8ccf0382106c01d9177023a4f4c20c83ef087611cc184846900d609ac5a891e729b2010201ec183007901ae028803f045601b4094849300d60a2c2cc810e80db10641f7841b08760c2453e893d0d3a17440c18cc9007901ae20c83ef083610ec1848cc90f6e126433c8299046a010605e835910a217440af803c806b0204019c17f0615007e1979054802341342cc904e801711c40058035006600441ed847311960094028946500da01ac292804b003e290c236401f8bfa0c6c00f8fdc80231594008403380220704238841b08d200d400881c100a2002c012804101c6369c6ba8033078645843ab84df0f92432c2398db08083) (ReplayFast.packedGroup 6 0x5e4002862100ae05740ab815902b62b4455a836929da4f34035871d229a1b543e580fd01fe4c0c053817b00ce003435382ef0eb61be49e983c326163c4a038c0cd0afa05e4310849f048a0644563803700e2056c0be8ab501fa0da436793cd229a01aa038c0cd070e30dc90181488003001402b862100de05e40189261004a134455a84450706056c1af8ac70af6033c038849f048a18d4000841907de30dc01bc1391595000606784d1006e001431080310146102c016894719ea0b7403c83f1078e000468191c9020d01c605e9261156a1884050406fa4ca129ca21879d0f461dc43c690e100de0054930802509a2227c2b8844515664a1c68882e31a9a0d1401580a502c214943da94ef0a9101be93287a30f9e43843ce914d094e1a442be80f9053a03ec066917326060a24282852726ea1c3c38286ad270a152418a85e502e5015e02b800480d7094c12e9173002901663c88014806300140188057817a0cac035400580be27f42218005008e015c4ed926113ea510c500803186ee00fc03f803109761eda02bc005008e0dec500926113ea184405e805f13fa110c03880d501c20d7423a4005817a00144fe819b00bd011e00a8057029a27f402c88471086017c03f89fb008e0dec4ed405980ae017c4fe844300b20da40a1405980ae0054500805f13fa110c34e807100b201bc0f680d5018e22b461581a513f6038451083ef118d01be500805f13fa110c34e8071108e210c4ed8921094e049202cc05f13fa110c4238843093e02cc25e892080af017c00a805705420164037803f04fa094c8b987190fae01cc5248a470d22174403a849f097a12bc4f589ab148101d609e80930832332448d4073802a061c02f406f802a015c02c805f054200941a9836906ea01b4037844309a2111403989ef13ca27842b8861100ea127c0ca407588860a842be80cd1aa2287c14e910f08ea1ca2039c05f054201cc4378873146e07cc023890b148a0fbc257841880e7017c22182a10afa03342b79265094e510c3ce879f1aa20a744298855229a451c05280a7072501be036805f054215f40668387149227ac51186910c22056c037870d041e01cc39e8739082609cc09885dd05d6286418f830480e70cec9998a19054e0c7c227406f82b6184438e87190e36104c39c83cd02620cec99985dd14320a9c18f830280db125402f405980be00b4063806d06d21254051805f0542033402c80fd09a21b3c8a6870d041e092c18f8259119d0166012805f0876110c02c859b149227ac51192cd13d228e415f406d818e028c02f82a1019a00fc12991730e3a1c6436a873901f6292452389eb0d2217440ba836724ba03f42d38a2300b24b14520405786ee00fc2b0807f0a5e12ec30d939d0f6d0056036806f15f601cc03a887500de2bec02b807505da2c4400a831f15ce01f4506871514d501d60378afb00e615840378afb03da29ac02b807d141a005418f8ae70e2a2c4200ac06f15f601cc506836900fa0c6c01f826321a6534c1d283a714d601d458881b90cda3ebc1aa834d002a121c3bd406f872201b431c808300f60c5c4a6874b0daa01b40f08a6b011201bc3a340898b620d14044406f80de01ec036807d0b62237447087e1062e07840c285d305ca1fa42ef85e10a8e15bc37a876326de0794044c0db1601020e03d806d00fa1d3c582407d80da2c3a037c37b00de2c4203dca0d00db01b4037407380e601ea037c07d00dd01ee03d8a0c80e701cc03d8b1100f6020c02b8b0f07160ddc573837b007e0aa45358253261a0d6c9938d1a80f701ec036806e80e701cc587862d00ae23a418f806a81072bc4041807d15dd020e0368aee80df01cc589406d80ae01b425c838b10c901b6036808300de1a6403d8a0705362bda037c69d141e020c14d8b0680db02241bd8a6d072218cc350808300da0d840e6806f161647bc5814089833601b2041c44300d901f603d806d00e6066c57f407b80e601ec508806d00e601ec22181e700ae506c3d0806b063e1f74575406b863601aa03dc69900da0ddc01f837b04a601ec4ee844300fe282c23e879d0e6e01f42b08a0480fb0d6c915407b80ae0dec1c5886500da01ec0858a5e80f701fc02b838b0d32079c03d8ae509460a7c2b08adc80f71a6409b91f30772172424f88b680db01cc02b850b0b7201b41bd85c303ba01ec3d0838b0b761f7402f407b8d2e07ac5bd85cb23de020a036c50b0d2e16d418c807b0b860d84a56874b0f4a50440f5843b00da020a03dc07306f616e2039c0730a1601ec2da805f06c623941728597281901ee02f809b00f653bc2e1407b80ae01c4869805f063e16ec5c1911880e7015c0f3807300f6110c03e81ed21a60dd418f8ae901a62c2c996879d0e6e21b443a8af080fb01ec5078afd062e213a03dc07b088601f4503941b0f421f840c28af680fb01ec25c884e80f701ec03981e70886174403e941b06360e5c9348cc30e7e1e7406185470a8a199c2ef8771225215bc02b90d309a20c7c46688c90dea11143b18ae126da353203ec1ed00ae434c18f8a030e5a21d4502407b88860a8ca4087a10f3e1f843eb807b0b32022431f862d0d4a022c11483bd00fa02340e384a10bba44bc57c408980e652043d087e100f6079c22188250b321e7c3eb805721a60dd418f80d314062b94250807c80f7))) (q (q (ReplayFast.packedGroup 6 0xc7c11a891d00520eac7398009006a03447358f570926381c7e181d1225a00bc02581f7058a3f1c08b8750806b00b44978387061209ac2be8e691c9e0ec41e281f727fe1d4419e8090801f00340168051001e01348dd846f08ce14745148001046a082406780a101861edc20d8171040e0f6c4ad400f803e013c006802d00a20c240008235063e082c10480a1001e00fc04e869b006a01141a4805d14fa51443d086dd00c2127c2c380f1029d018623b87b708ba116c0604045919e08c403684ed05de514439f838f0f4228fc5fc8a1c806b247400380291eae3f0c1ed84930f8239aa007c01f001a000411a820904160c7c027802d00a209ac05e807f001e02fc15380af08ee0fb4204843b0d3601841488599008a00d407891931c010186006826b005a0144032405985da06f4070951d00b100d66cd8d9f1bba35f46ed401f806a007c184802b041e192405b80cd0e1a1c743d294811391012601683090756300449782c904d6012201ac01f061200ac46c80691429007e005801e805705fc000401f8566002c195801f0412082c537802d00a20c940158061007e015c03d80c900f219bc01a87d529120f6c0f88489014e01f415b819e80c30cac00f8209041629bc0168325005609ac0598089010a0234362808700c210ec20d8a2b02a901860428697010e0a6c046401f8056014400f40578112021404388af011900ae01280670c5a015c071805111023ef401685051c0a00ac7d882d122c21d5c2ac87991f0a09ac7d784bb0f6e3eec24084aa80af019c1bd832500ae1724239807100a200b4056800708de10ec1c08060815b019c192805708e601c4316802504d60242038c5d90c5a00945e3807502063d341e285970eaa13443e1938d00e24584205855104fa02b433780d480af002c02b406780ce002c732406780160cac0338209041629bc028832500ae46ec0498717006a033c003844501b5015e0338a6f005a0144192802507562174014800707b624bc074826b1f863d5c02b92b481d324bc1708e73001203a495a875121ce0b1c72740e98012369c7e88f5914623e241d981f7042e1c142ac85cd09c9019e005885a80c3019c030818c802b048c00a4027804e0052023c27f008d00860108014802f09fc00b40398072005203bc0770029038609f801481b3036400a40df84fe053206ec27f0719010e021801481b709fc17440d784fe06a206ac1650029034e13f82f8801b0034140400f801e0052067c2110029032e13f816c819328cc00a408f801a023a061c4f9002903060bb8014817f2e4400a40bd9762005205bc27f0d4502d60068eda8167208c00a40af8da60052056c27f126902ae00689008153224c00a40a78ffe0052052c89b0029028e13f93a081434b9400a409b801a3b3a04bc27f0c95022e13f808a811b09fc321408984fe18fa043c27f0c71021613f86328107197c00a4081a3ce005203fc295002901f6147801480f7098400a407984be005203ac00d1dc501ce0068ec880e30034773406f84fe09a2035c58b002901a610d801480cf035c0c6406189a62a443018a8c80af04a405f849280230d1c2008734801b002c006820500ae018c9d98b72801b002c008805700c6003202bd3b31cd23abc2cc8eac806f1a5c312403180c60202008c00b0022018c0188037000216fc0288205049a0da45dc403780c6019a018c01100c600c2008c011040a145c9d980371cd201ac02b806905ea0182035c3e507be000c32b859f20f501a60088067a18e015a030c39f07420da437d4057840a01441268000806f01446c0403180a20814128800080230994159400da7662c22002c063251e0182000c05700020dd40698010800300c40028001001a02f405685d1072e2952008c375018e12f449488ad01b61edc008827b09d2457a018c057000229641ba800d0062001405e8bcd006e434c09391c4806f21a400a857d156a0e0c1198aca801b0014018805715b2000452e8037001a01ac27991690f3a45343d4844311822314310806715720e0c0378015029a15f40668d51053a45cc3f8926f010e01a417e406f8062015c000819d14b901ae27988c1118a019c55c816301a62b52033c0b3009f498400a400d806e015c000803114ba127c15d800c806f00c40008a5d06ea015a006c031093e000452e805702d2228a000c0310002003455c835b006200040068ab902b60e0c2798ad908861a740bc80050fce13cc56c84430d3a09140c88ac9019e03b4567400d806200042798ad91182231402b926106d211ac00a400182f2001431080570062000429a835701924994a21879f0bda451c9308369002a05342be913b06ce1b640279305010a33ec25984af20b500060028057000202f4a77814d24c22ad40d5803701d50006064869102f200143108057006201bc45a8001002a01c4006806b15a2183c0338ab506d20ae431088b50c1e019c06688b1184e0294053807325aa03342be8387229a1e341fb9173091e04cc2af828680e701442494067819a15f41c3869106be019c07f86cf0da2453439b845507ee1f5c144813500e901ae0668387116a18840358ab510d2019c07f86cf006e0fda033c35f019a15f4348806700e61c7439e87f5045a0a2403ad11d034501ce374833880d703342be862106d24f3412980370841003606688b1116a) (ReplayFast.packedGroup 5 0xf9420d849f0022150c0628013010a022405b81130119004e05280a1019e23fa008c007000a0374013400f800e018c006c0070012001408483e50b3e22ea004c007000a018c01e4005800e2f7c0048007001a090c28d91ab1e7206bc00287c70392037c00980a9009e0b0436f8326801b002c004800700c6003413e867307ca0f7c49c8001063e152c2a6892705fe031c20682570139003600381b100c6145c004836906ee0e841f283df001a09bc05c895700020c7c11e8011001e0d0421f808b00d6008404783c50ea243dc05a867f06250046198840d0155003e0cc859f20f9003613b80990fa9002600383eb0016001c0b7800d1d3a0022006c00702de00241b780c7000e09dc1f283df01322062004c00700c60cac121823d001a0f7c004800700c60f9412189390bd20f7c3bb803f0a9a152c11e832501ce028412b80d323350036003832b064a018c121823d07ca0f7c004854d0a96003402b800700c6029428085c5056a4a141be400d8a2e063c5b9907d0136503a004c1b10a2e01d40398e6b078a14b43a890e7064a0b8416340078016007c00390d300a2001c0158007003e2f6c0008251005a082c1048009001a00fc1d283a7009a46ec0498717037206ec336867103fe0d34450804317c60064037400d800e007c000800d008e0d24128826b06d20d4c0048209041600b45ed804d012616f4159831b00220104007822100a60fbc237841b040e10ec01d4011863611bc664820f07aa4704345841907de4d5c4988b3f00aa1612006c007000209441358081003e0da4041802d17b60f5434d800d002203d418d830f10b203bc50e8e7d142500460128ded0d0639a2004c009001a10cc177400d800e0aca004c001000e007c1288369001a011c00b8209041600b415980090636008c00e844507da004420a401d87aa0a8429d84d7288617ba00bc0a30162003e08a82b2801b001c00f8bdb000209440168369010609ac04083d506a60acc006912508ee127c257800901ea008c18d80ef14420a92006c69b016203d405d8290801301240124007803e24a4006802d003e001c1bb803f00124f54297861f0c8e00cc20c4009803e001c1bb916d037600fc006804f00f60024193807727a9002611a8058800f003401680510612007c0078001063e082c02380070116002400b803f087602741f6841504ce00741e980330196046200bc3490542126c35c801724d21cfc072401789a60d54262400986d23b0c150869a800f0034016800f0002082c0288007001211bc233802914e2005c01f4029a376013422280d680130034028800707b600b44978025003e003c00080470692)) (q (ReplayFast.packedGroup 2 0x2600383eb0016001c0318007000a00440d7851b005a002401f803d0366004c104800f03660a9c01e854307ca0bc4133841500be0fcc04f8735002a021401b8096802b02843ea4013800e00140e484a501ba005400d40118012001c0028030801f285405b80388013002c0078009005a09ac00381af000e) (q (ReplayFast.packedGroup 1 0x340d780d9022a0bbc0028009000e06bc06c803d041200b42a6826b07ca0f7c00183d500b61cd404a4003800610dc8ad82a1072a396a007c0050565) (ReplayFast.packedGroup 0 0x700c6002c0048007000a000401e800f0866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28484 : (runProg 6 (evenMask 217) (s28484,get4 s28484 0) p28484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h56 h86 h88 h90 h100 h102 h106 h108 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,Z7567,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4936 u20 20) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z6176,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3093,(R Z6930 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z194,Z4140,(R Z7745 u98 98),Z194⟩,⟨Z1130,Z5137,Z1130,Z1130⟩,⟨Z2295,(R Z6360 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7104 u10 10),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z383,(R Z4464 u124 124),Z383,Z383⟩,⟨Z1389,(R Z5484 u112 112),Z1389,Z1389⟩,⟨(R u113 Z2540 113),(R Z6544 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,Z7226,Z3496,Z3496⟩⟩,⟨⟨Z686,(R Z4766 u124 124),Z686,Z686⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6019,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),(R (R Z6738 u10 10) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,(R Z7395 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4002,(R Z7594 u98 98),(R u65 Z28 65)⟩,⟨Z951,(R Z4997 u76 76),Z951,Z951⟩,⟨Z1989,Z6202,Z1989,Z1989⟩,⟨(R u127 Z3162 127),Z6981,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z244,(R Z4206 u20 20),Z7795,Z244⟩,⟨(R u56 Z1192 56),(R Z5217 u20 20),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2351,(R Z6397 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R Z7122 u10 10),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4540 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5649 u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2595 49),Z6571,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3547,(R Z7249 u98 98),Z3547,Z3547⟩⟩,⟨⟨Z719,(R Z4807 u107 107),Z719,Z719⟩,⟨Z1645,(R Z6062 u98 98),Z1645,Z1645⟩,⟨(R u56 Z2877 56),(R Z6793 u88 88),(R u56 Z2877 56),(R u56 Z2877 56)⟩,⟨Z3760,(R Z7490 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u76 76),(R (R Z7650 u98 98) u118 118),(R u65 Z69 65)⟩,⟨Z1010,(R (R Z5047 u76 76) u112 112),Z1010,Z1010⟩,⟨(R u56 Z2040 56),Z6232,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z3200,(R Z7041 u10 10),Z3200,Z3200⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4249 u20 20),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1286 u90 90),(R (R Z5264 u20 20) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2394 102),Z6446,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3357,(R Z7169 u10 10),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4688 u107 107) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,(R Z5834 u112 112),Z1479,Z1479⟩,⟨Z2645,(R Z6624 u118 118),Z2645,Z2645⟩,⟨Z3613,Z7277,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z746 79),(R Z4855 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6104 u10 10),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2953 113),Z6820,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3811,(R Z7511 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4100 u76 76) u107 107),(R Z7696 u98 98),(R u65 Z130 65)⟩,⟨(R u86 Z1053 86),Z5090,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2128,Z6302,Z2128,Z2128⟩,⟨(R u63 Z3237 63),(R Z7081 u10 10),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4355 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z5435,Z1341,Z1341⟩,⟨(R u49 Z2520 49),Z6492,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3451,(R Z7204 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z631 15),(R Z4739 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u26 Z1512 26),Z5963,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2724,Z6698,Z2724,Z2724⟩,⟨Z3645,(R Z7317 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z764 15),(R Z4909 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6135 u10 10),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z3023 63),(R Z6867 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3860,(R Z7535 u88 88),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3930,Z7574,(R u1 Z9 1)⟩,⟨(R u86 Z902 86),(R (R Z4960 u76 76) u107 107),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u102 Z1952 102),Z6182,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z3097 u44 44),(R (R Z6949 u88 88) u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z201 1),Z4160,(R Z7753 u98 98),(R u1 Z201 1)⟩,⟨Z1154,Z5147,Z1154,Z1154⟩,⟨Z2303,(R (R Z6364 u88 88) u98 98),Z2303,Z2303⟩,⟨(R u127 Z3262 127),(R (R Z7108 u10 10) u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4484,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1394,(R Z5499 u112 112),Z1394,Z1394⟩,⟨(R u49 Z2544 49),(R Z6555 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,Z7232,Z3505,Z3505⟩⟩,⟨⟨(R Z694 u10 10),(R Z4772 u20 20),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6027,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2850 127),(R Z6747 u10 10),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3719,(R (R Z7401 u88 88) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4018,Z7617,Z35⟩,⟨Z961,(R (R Z5006 u76 76) u107 107),Z961,Z961⟩,⟨Z2004,Z6207,Z2004,Z2004⟩,⟨(R u127 Z3166 127),(R Z6994 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4211 u20 20),(R Z7828 u118 118),(R Z268 u22 22)⟩,⟨(R u26 Z1236 26),(R Z5236 u20 20),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6404,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3318,(R Z7127 u10 10),Z3318,Z3318⟩⟩,⟨⟨Z455,(R Z4628 u107 107),Z455,Z455⟩,⟨(R (R Z1445 u76 76) u124 124),Z5701,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u49 Z2608 49),Z6591,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3564,(R (R Z7255 u98 98) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z723,Z4812,Z723,Z723⟩,⟨Z1655,Z6071,Z1655,Z1655⟩,⟨(R u56 Z2884 56),(R Z6797 u88 88),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3764,(R Z7498 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4056 u20 20) u76 76),(R Z7671 u118 118),(R u1 Z91 1)⟩,⟨(R Z1017 u88 88),(R (R Z5053 u76 76) u112 112),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6248,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3210,(R Z7050 u10 10),Z3210,Z3210⟩⟩,⟨⟨Z300,Z4317,Z300,Z300⟩,⟨(R u26 Z1292 26),(R Z5291 u20 20),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6454 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,(R Z7174 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z586 u10 10),(R Z4696 u112 112),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1494,(R Z5865 u112 112),Z1494,Z1494⟩,⟨(R (R Z2671 u20 20) u36 36),Z6644,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3617,(R Z7288 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z750 79),Z4882,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R (R Z6113 u10 10) u88 88),Z1783,Z1783⟩,⟨Z2965,Z6828,Z2965,Z2965⟩,⟨Z3823,(R Z7518 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4114 u76 76) u124 124),(R Z7716 u118 118),Z152⟩,⟨Z1075,Z5097,Z1075,Z1075⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6316,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3242 63),(R (R (R Z7085 u10 10) u88 88) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z354,Z4366,Z354,Z354⟩,⟨Z1356,(R Z5441 u124 124),Z1356,Z1356⟩,⟨(R u113 Z2526 113),Z6518,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R Z7208 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z647 79),(R Z4746 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1528 86),(R Z5974 u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2744 113),(R Z6704 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3663,Z7328,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z768 15),(R Z4916 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1863 100),(R Z6148 u10 10),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 Z3031 63),Z6882,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3866,(R Z7549 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),Z7581,(R u65 Z20 65)⟩,⟨Z935,(R Z4965 u76 76),Z935,Z935⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z6188,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u63 Z3128 63),Z6959,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4176 u112 112),(R (R Z7764 u98 98) u118 118),(R u65 Z221 65)⟩,⟨Z1174,(R (R Z5188 u112 112) u124 124),Z1174,Z1174⟩,⟨Z2331,(R Z6386 u88 88),Z2331,Z2331⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7112 u10 10),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨Z406,(R Z4508 u124 124),Z406,Z406⟩,⟨Z1400,(R Z5505 u112 112),Z1400,Z1400⟩,⟨(R u49 Z2548 49),(R Z6560 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,Z7237,Z3521,Z3521⟩⟩,⟨⟨Z702,(R Z4779 u20 20),Z702,Z702⟩,⟨Z1606,(R Z6032 u10 10),Z1606,Z1606⟩,⟨(R u56 Z2863 56),Z6757,(R u56 Z2863 56),(R u56 Z2863 56)⟩,⟨Z3739,Z7427,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R Z7632 u118 118),(R u1 Z41 1)⟩,⟨Z967,(R (R Z5030 u76 76) u107 107),Z967,Z967⟩,⟨Z2024,Z6219,Z2024,Z2024⟩,⟨Z3185,Z7019,Z3185,Z3185⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4237 u20 20) u112 112),Z7841,(R (R Z273 u22 22) u38 38)⟩,⟨Z1261,(R Z5247 u20 20),Z1261,Z1261⟩,⟨(R u106 Z2380 106),(R Z6412 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3324,(R (R Z7136 u10 10) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z512,(R Z4641 u124 124),Z512,Z512⟩,⟨Z1464,(R (R Z5739 u107 107) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2622 113),Z6599,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,Z7265,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),(R Z4834 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6088,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2926 49),(R Z6805 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3773,(R (R Z7502 u88 88) u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u76 76),Z7684,(R u1 Z104 1)⟩,⟨(R Z1022 u88 88),(R Z5061 u20 20),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2099,Z6280,Z2099,Z2099⟩,⟨Z3222,(R Z7065 u10 10),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z320 15),Z4325,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1299 26),(R (R Z5303 u20 20) u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2475 u44 44),Z6468,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3393,(R Z7188 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4716 u112 112) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,Z5942,Z1499,Z1499⟩,⟨Z2700,Z6660,Z2700,Z2700⟩,⟨Z3632,(R Z7292 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z755 79),(R Z4896 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R Z6120 u10 10),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u26 Z2978 26),Z6838,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3830,(R (R Z7522 u88 88) u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4118 u76 76),Z7729,(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1119 86),Z5115,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6344 u118 118),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3250 127),(R (R Z7091 u10 10) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z365,Z4438,Z365,Z365⟩,⟨Z1364,(R Z5452 u124 124),Z1364,Z1364⟩,⟨(R u113 Z2530 113),(R Z6528 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R (R Z7213 u88 88) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z658 79),(R Z4751 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1535 86),Z5988,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u56 Z2764 56),(R Z6711 u118 118),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3680,(R Z7341 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4922 u20 20) u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1885,(R Z6160 u10 10),Z1885,Z1885⟩,⟨(R u127 Z3062 127),(R Z6894 u10 10),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3875,(R (R Z7555 u88 88) u118 118),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u20 20),Z7587,(R u65 Z24 65)⟩,⟨Z943,(R (R Z4987 u76 76) u112 112),Z943,Z943⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z6196 u98 98),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u127 Z3151 127),(R Z6972 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4193 u20 20),(R (R Z7768 u98 98) u118 118),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z5210 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2344,(R Z6392 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3270 63),(R Z7117 u10 10),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4524,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1407 26),(R Z5604 u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2569 113),(R (R Z6564 u98 98) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3538,Z7245,Z3538,Z3538⟩⟩,⟨⟨Z714,Z4800,Z714,Z714⟩,⟨Z1629,(R Z6048 u88 88),Z1629,Z1629⟩,⟨(R u56 Z2872 56),Z6767,(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3746,Z7483,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u124 124),Z7642,(R u65 Z63 65)⟩,⟨Z1000,(R (R Z5042 u76 76) u107 107),Z1000,Z1000⟩,⟨Z2029,(R Z6226 u118 118),Z2029,Z2029⟩,⟨Z3196,Z7035,Z3196,Z3196⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4245 u20 20) u124 124),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1280,(R Z5257 u20 20),Z1280,Z1280⟩,⟨Z2384,Z6438,Z2384,Z2384⟩,⟨Z3328,(R (R Z7150 u10 10) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z519 15),(R Z4676 u107 107),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1469,(R (R Z5824 u107 107) u112 112),Z1469,Z1469⟩,⟨(R u113 Z2633 113),Z6608,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,Z7271,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z742 79),(R Z4845 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6096 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2940 113),(R Z6816 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3795,(R Z7506 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4078 u76 76),(R Z7690 u98 98),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R (R Z5069 u20 20) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2108 u42 42),(R Z6294 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3227 u118 118),(R (R Z7072 u10 10) u98 98),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4346 u107 107),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 (R Z1309 u10 10) 26),(R (R Z5309 u20 20) u112 112),(R u26 (R Z1309 u10 10) 26),(R u26 (R Z1309 u10 10) 26)⟩,⟨(R u49 Z2509 49),Z6484,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,Z7196,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z620 15),(R Z4733 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,Z5956,Z1504,Z1504⟩,⟨(R u49 Z2707 49),Z6672,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R (R Z7310 u88 88) u98 98),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z760 15),(R Z4903 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1817 u107 107),(R Z6128 u10 10),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u106 Z3008 106),(R Z6847 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3848,(R (R Z7528 u88 88) u98 98),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4124 u20 20),(R Z7734 u98 98),(R u100 Z180 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5132 u107 107),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2203,(R Z6353 u88 88),Z2203,Z2203⟩,⟨(R u127 Z3254 127),(R Z7095 u10 10),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z374,Z4452,Z374,Z374⟩,⟨Z1375,Z5459,Z1375,Z1375⟩,⟨(R u113 Z2535 113),(R Z6536 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z7220,Z3488,Z3488⟩⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨Z1542,Z6008,Z1542,Z1542⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z6731 u10 10),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3686,(R (R Z7360 u98 98) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4931 u20 20) u76 76) u107 107),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z6166 u10 10),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3082,(R Z6903 u88 88),Z3082,Z3082⟩,⟨Z3880,(R Z7563 u88 88),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R Z7568 u98 98),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4953 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),(R Z6177 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z3094 u44 44),(R Z6946 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z195 1),Z4144,(R (R Z7746 u98 98) u118 118),(R u1 Z195 1)⟩,⟨Z1141,(R Z5142 u107 107),Z1141,Z1141⟩,⟨Z2300,(R (R Z6361 u88 88) u98 98),Z2300,Z2300⟩,⟨(R u127 Z3259 127),(R (R Z7105 u10 10) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z392,Z4468,Z392,Z392⟩,⟨Z1390,(R Z5486 u124 124),Z1390,Z1390⟩,⟨Z2541,(R Z6546 u98 98),Z2541,Z2541⟩,⟨Z3498,(R Z7228 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z691,Z4767,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6020,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2846 127),(R Z6741 u10 10),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3703,(R Z7398 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4004,(R (R Z7595 u98 98) u118 118),(R u65 Z31 65)⟩,⟨Z952,(R (R Z4998 u76 76) u112 112),Z952,Z952⟩,⟨Z1990,Z6204,Z1990,Z1990⟩,⟨(R u127 Z3163 127),Z6989,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z247,(R Z4208 u20 20),Z7812,Z247⟩,⟨(R u56 Z1202 56),(R (R Z5218 u20 20) u112 112),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2352,(R Z6398 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3294 127),(R Z7124 u10 10),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4546 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5652 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2596 49),Z6575,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3551,(R Z7250 u98 98),Z3551,Z3551⟩⟩,⟨⟨Z720,Z4808,Z720,Z720⟩,⟨Z1651,(R Z6063 u98 98),Z1651,Z1651⟩,⟨(R u56 Z2878 56),(R Z6794 u88 88),(R u56 Z2878 56),(R u56 Z2878 56)⟩,⟨Z3761,(R (R Z7491 u88 88) u98 98),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4053 u20 20) u76 76),(R Z7651 u98 98),(R Z87 u98 98)⟩,⟨Z1011,(R (R Z5049 u76 76) u124 124),Z1011,Z1011⟩,⟨(R u56 Z2050 56),Z6236,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3201,(R Z7042 u10 10),Z3201,Z3201⟩⟩,⟨⟨(R u102 Z291 102),(R Z4250 u20 20),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1287,(R (R Z5266 u20 20) u124 124),Z1287,Z1287⟩,⟨Z2401,Z6448,Z2401,Z2401⟩,⟨Z3359,(R (R Z7170 u10 10) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4690 u107 107),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1480,(R (R Z5853 u107 107) u112 112),Z1480,Z1480⟩,⟨Z2647,Z6631,Z2647,Z2647⟩,⟨Z3614,Z7280,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z747 79),(R Z4857 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6108 u10 10),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),Z6822,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3813,(R (R Z7512 u88 88) u98 98),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z139,(R Z4104 u76 76),Z7702,Z139⟩,⟨(R u86 Z1057 86),Z5091,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2135 u107 107),Z6304,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3239 63),(R (R Z7082 u10 10) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4356 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R Z5437 u107 107),Z1343,Z1343⟩,⟨(R u49 Z2522 49),(R Z6494 u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3452,(R (R Z7205 u88 88) u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),(R Z4740 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1513 26),Z5964,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2738 113),Z6700,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,(R (R Z7318 u88 88) u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z765 15),(R Z4910 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1854 100),(R Z6136 u10 10),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z3024 63),(R Z6879 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3861,(R Z7536 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3943,Z7575,(R u1 Z12 1)⟩,⟨(R u86 Z903 86),(R Z4961 u76 76),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u102 Z1954 102),Z6184,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3124,(R Z6956 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z206 1),(R Z4168 u107 107),(R Z7756 u98 98),(R u1 Z206 1)⟩,⟨Z1167,(R Z5168 u112 112),Z1167,Z1167⟩,⟨Z2304,(R Z6372 u88 88),Z2304,Z2304⟩,⟨(R u127 Z3263 127),(R Z7109 u10 10),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4496,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1395 26),(R Z5501 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2545 49),(R Z6556 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,Z7234,Z3506,Z3506⟩⟩,⟨⟨Z695,(R Z4773 u20 20),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6028,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2852 127),(R Z6750 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3721,(R Z7404 u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4020,Z7627,(R u1 Z36 1)⟩,⟨Z964,(R (R Z5008 u76 76) u112 112),Z964,Z964⟩,⟨Z2006,Z6208,Z2006,Z2006⟩,⟨Z3175,(R Z6998 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4224 u20 20),Z7829,(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1238 26),(R (R Z5243 u20 20) u112 112),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6406,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3319,(R (R Z7130 u10 10) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z492 106),Z4630,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5704 u112 112),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2609 49),Z6592,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3566,(R Z7256 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z726 15),Z4826,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),Z6075,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2912,(R Z6802 u88 88),Z2912,Z2912⟩,⟨Z3765,(R (R Z7499 u88 88) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4062 u76 76),Z7672,(R u1 Z92 1)⟩,⟨(R Z1018 u88 88),(R (R Z5056 u76 76) u124 124),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨Z3213,(R (R Z7051 u10 10) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z302 15),Z4318,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1293 26),(R (R (R Z5299 u20 20) u107 107) u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6456 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3378,Z7176,Z3378,Z3378⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4704 u124 124),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1495,(R Z5868 u124 124),Z1495,Z1495⟩,⟨(R u100 Z2683 100),(R Z6647 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3618,Z7289,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4890 u107 107) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R (R Z6114 u10 10) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2966,Z6832,Z2966,Z2966⟩,⟨Z3826,(R Z7519 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4115 u76 76) u124 124),Z7717,(R Z162 u20 20)⟩,⟨(R u86 Z1107 86),(R Z5098 u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u106 Z2169 106),Z6336,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3247 63),(R (R Z7086 u10 10) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z356,Z4368,Z356,Z356⟩,⟨Z1361,Z5442,Z1361,Z1361⟩,⟨(R u113 Z2527 113),Z6520,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R Z7209 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4747 u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z5978,Z1529,Z1529⟩,⟨(R u113 Z2745 113),Z6705,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3665,Z7331,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4917 u76 76) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6155 u10 10),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z3036 63),(R Z6883 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3868,(R (R Z7550 u88 88) u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3978,Z7584,(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z4979 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6190,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u63 Z3136 63),(R Z6961 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4184 u124 124),(R Z7765 u98 98),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R Z5189 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2341,(R Z6388 u88 88),Z2341,Z2341⟩,⟨(R u63 Z3267 63),(R Z7114 u10 10),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4510,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1401,(R Z5508 u124 124),Z1401,Z1401⟩,⟨(R u49 Z2549 49),(R (R Z6561 u98 98) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z7238 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z703,(R (R Z4780 u20 20) u112 112),Z703,Z703⟩,⟨Z1617,Z6034,Z1617,Z1617⟩,⟨(R u56 Z2866 56),Z6760,(R u56 Z2866 56),(R u56 Z2866 56)⟩,⟨Z3741,Z7437,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4032,Z7639,(R u1 Z42 1)⟩,⟨Z969,(R (R Z5032 u76 76) u112 112),Z969,Z969⟩,⟨Z2025,Z6220,Z2025,Z2025⟩,⟨Z3191,(R Z7020 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4238 u20 20) u112 112),(R Z7849 u118 118),(R u102 Z277 102)⟩,⟨Z1273,(R Z5250 u20 20),Z1273,Z1273⟩,⟨(R u106 Z2381 106),Z6416,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3325,(R Z7142 u10 10),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z513 15),(R Z4644 u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1465,(R Z5745 u124 124),Z1465,Z1465⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,Z7266,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z735 15),(R Z4836 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6090,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2927 49),Z6806,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3774,(R Z7503 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4073 u76 76),(R Z7685 u118 118),(R u65 Z115 65)⟩,⟨Z1023,(R Z5062 u20 20),Z1023,Z1023⟩,⟨(R Z2104 u42 42),Z6284,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3224 u118 118),(R (R Z7066 u10 10) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z4326,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1301 26),(R (R Z5305 u20 20) u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2477 u44 44),Z6472,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3395,(R Z7192 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4718 u112 112),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1500,(R Z5946 u118 118),Z1500,Z1500⟩,⟨(R u49 Z2701 49),Z6664,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3633,(R Z7307 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z757 79),Z4897,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1797 100),(R Z6122 u10 10),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u26 Z2980 26),(R Z6841 u98 98),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3831,(R (R Z7524 u88 88) u98 98),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z173,(R Z4119 u76 76),(R Z7730 u118 118),Z173⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5125 u124 124),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6348,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3251 127),(R (R Z7092 u10 10) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z366,Z4440,Z366,Z366⟩,⟨Z1366,Z5453,Z1366,Z1366⟩,⟨(R u113 Z2531 113),Z6532,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,(R Z7214 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z659 79),Z4753,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,(R Z5990 u98 98),Z1536,Z1536⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6712 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3682,Z7346,Z3682,Z3682⟩⟩,⟨⟨Z811,(R (R Z4924 u20 20) u76 76),Z811,Z811⟩,⟨Z1886,(R (R Z6162 u10 10) u118 118),Z1886,Z1886⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6898 u10 10),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,⟨Z3876,(R Z7556 u88 88),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R Z7588 u98 98),(R u65 Z25 65)⟩,⟨Z948,(R (R Z4989 u76 76) u124 124),Z948,Z948⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z6198,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u127 Z3152 127),Z6975,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4194 u20 20),Z7779,(R u65 Z237 65)⟩,⟨Z1181,(R Z5211 u20 20),Z1181,Z1181⟩,⟨Z2345,(R (R Z6393 u88 88) u118 118),Z2345,Z2345⟩,⟨(R u63 Z3271 63),(R (R Z7118 u10 10) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4532 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1410 26),(R Z5606 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2571 113),(R Z6566 u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3540,(R Z7246 u118 118),Z3540,Z3540⟩⟩,⟨⟨Z715,Z4801,Z715,Z715⟩,⟨Z1630,Z6050,Z1630,Z1630⟩,⟨(R u56 Z2873 56),(R Z6777 u118 118),(R u56 Z2873 56),(R u56 Z2873 56)⟩,⟨Z3756,(R Z7484 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u124 124),(R Z7643 u98 98),(R u65 Z64 65)⟩,⟨Z1004,(R (R (R Z5043 u76 76) u107 107) u112 112),Z1004,Z1004⟩,⟨Z2030,(R Z6228 u118 118),Z2030,Z2030⟩,⟨Z3197,(R Z7036 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4246 u20 20) u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1282 u90 90),(R Z5260 u20 20),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6440,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3351,(R Z7155 u10 10),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4678 u107 107) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,(R Z5827 u107 107),Z1470,Z1470⟩,⟨(R u113 Z2634 113),Z6615,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,Z7274,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z743 79),(R Z4847 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6099,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2943 113),Z6817,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3799,(R Z7508 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4080 u76 76),(R Z7693 u98 98),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R (R Z5071 u20 20) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2115 106),(R Z6296 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3228 u118 118),(R Z7075 u10 10),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4348 u107 107),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R (R Z5312 u20 20) u124 124),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u49 Z2511 49),(R Z6486 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3433,Z7201,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4734 u20 20) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1506 26),(R Z5959 u10 10),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2713 49),Z6692,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3641,(R Z7311 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4904 u20 20) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z6130 u10 10) u98 98),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6854 u118 118),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨Z3854,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4129,(R (R Z7739 u98 98) u118 118),(R u100 Z183 100)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5133,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2204,(R Z6354 u88 88),Z2204,Z2204⟩,⟨(R u127 Z3255 127),(R Z7096 u10 10),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z375,(R Z4454 u112 112),Z375,Z375⟩,⟨Z1376,(R Z5460 u112 112),Z1376,Z1376⟩,⟨(R u113 Z2536 113),(R Z6538 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z7223,Z3489,Z3489⟩⟩,⟨⟨Z679,Z4760,Z679,Z679⟩,⟨(R u86 Z1546 86),Z6016,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z6734 u10 10) u88 88),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3688,Z7363,Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4932 u20 20) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R Z6168 u10 10),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3084,Z6904,Z3084,Z3084⟩,⟨Z3881,(R (R Z7564 u88 88) u118 118),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,Z7569,(R u1 Z5 1)⟩,⟨Z864,(R Z4954 u76 76),Z864,Z864⟩,⟨(R u102 Z1906 102),(R Z6178 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z3095 u44 44),(R Z6947 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z199 1),Z4148,(R Z7751 u98 98),(R u1 Z199 1)⟩,⟨Z1142,(R Z5144 u112 112),Z1142,Z1142⟩,⟨Z2301,(R (R Z6362 u88 88) u98 98),Z2301,Z2301⟩,⟨(R u127 Z3260 127),(R Z7106 u10 10),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z394,Z4472,Z394,Z394⟩,⟨Z1392,(R (R Z5495 u107 107) u112 112),Z1392,Z1392⟩,⟨(R u49 Z2542 49),(R Z6547 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,Z7229,Z3500,Z3500⟩⟩,⟨⟨(R Z692 u10 10),(R Z4769 u20 20),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6023 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2847 127),(R Z6745 u10 10),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3704,(R Z7399 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,(R Z7596 u98 98),(R u65 Z32 65)⟩,⟨Z953,(R (R Z5000 u76 76) u124 124),Z953,Z953⟩,⟨Z2001,Z6205,Z2001,Z2001⟩,⟨(R u127 Z3164 127),(R Z6990 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z249,(R Z4209 u20 20),(R Z7813 u118 118),Z249⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5220 u20 20) u124 124),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2358,(R Z6399 u88 88),Z2358,Z2358⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z7125 u10 10),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4548 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5662,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2597 49),Z6587,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,(R Z7253 u98 98),Z3553,Z3553⟩⟩,⟨⟨Z721,(R Z4809 u112 112),Z721,Z721⟩,⟨(R Z1653 u88 88),(R Z6064 u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u56 Z2879 56),(R Z6795 u88 88),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3762,(R Z7494 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4054 u20 20) u76 76),Z7653,Z88⟩,⟨Z1012,(R Z5050 u76 76),Z1012,Z1012⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6244,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3203,(R (R Z7043 u10 10) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4251 u20 20),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1289 26),(R Z5267 u20 20),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6450,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3372,(R Z7171 u10 10),Z3372,Z3372⟩⟩,⟨⟨Z573,(R Z4692 u107 107),Z573,Z573⟩,⟨Z1482,(R (R Z5859 u107 107) u112 112),Z1482,Z1482⟩,⟨(R u56 Z2652 56),Z6639,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3615,(R Z7281 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z748 79),Z4858,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6110 u10 10),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2958 113),Z6826,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3816,(R Z7515 u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4106 u76 76) u112 112),Z7714,Z141⟩,⟨(R u86 Z1058 86),Z5094,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6310 u98 98),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3240 63),(R (R Z7083 u10 10) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z349,(R Z4362 u124 124),Z349,Z349⟩,⟨Z1344,Z5438,Z1344,Z1344⟩,⟨(R u49 Z2524 49),(R Z6496 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7206 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z645 79),(R Z4743 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z5968,Z1516,Z1516⟩,⟨(R u113 Z2739 113),(R Z6702 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,(R Z7319 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z766 15),(R Z4913 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6143 u10 10),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z3025 63),Z6880,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3863,(R (R Z7537 u88 88) u118 118),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3959 u112 112),Z7577,(R u1 Z18 1)⟩,⟨(R Z914 u90 90),(R (R Z4962 u76 76) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1959 102),Z6185,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3125 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4170,(R (R Z7757 u98 98) u118 118),(R u1 Z211 1)⟩,⟨Z1168,(R (R Z5179 u107 107) u112 112),Z1168,Z1168⟩,⟨Z2318,(R Z6376 u88 88),Z2318,Z2318⟩,⟨Z3264,(R Z7110 u10 10),Z3264,Z3264⟩⟩,⟨⟨(R Z404 u88 88),(R Z4498 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1397 26),Z5502,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2546 49),(R Z6558 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,Z7235,Z3517,Z3517⟩⟩,⟨⟨(R Z696 u10 10),(R Z4776 u20 20),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6030 u10 10),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2855 u120 120),Z6751,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3733,Z7416,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4026 u107 107),Z7629,(R u1 Z38 1)⟩,⟨Z965,(R (R Z5010 u76 76) u124 124),Z965,Z965⟩,⟨Z2007,Z6212,Z2007,Z2007⟩,⟨Z3177,(R (R Z6999 u98 98) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4232 u20 20) u107 107),(R Z7830 u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1241 26),(R (R Z5245 u20 20) u124 124),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6408,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3320,(R (R Z7134 u10 10) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z503 106),(R Z4634 u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1447,(R Z5707 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R Z6595 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z7258,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z727 15),Z4827,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1657 u88 88),Z6079,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2920 49),(R Z6803 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3767,(R Z7500 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4064 u76 76),Z7682,(R u1 Z101 1)⟩,⟨(R Z1019 u88 88),(R Z5058 u20 20),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2095,(R Z6256 u98 98),Z2095,Z2095⟩,⟨Z3216,(R Z7052 u10 10),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z308 15),Z4319,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1295 26),(R (R (R Z5301 u20 20) u107 107) u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6460,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,(R Z7178 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4708,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1496,(R (R Z5871 u112 112) u124 124),Z1496,Z1496⟩,⟨(R u100 Z2689 100),(R Z6648 u118 118),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3619,(R Z7290 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z753 79),(R Z4893 u107 107),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R (R Z6116 u10 10) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u26 Z2969 26),Z6836,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3828,(R (R Z7520 u88 88) u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4116 u76 76) u124 124),Z7727,(R Z163 u36 36)⟩,⟨(R u86 Z1108 86),(R Z5100 u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2172 106),Z6338,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3248 127),(R (R Z7087 u10 10) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z359,Z4424,Z359,Z359⟩,⟨Z1362,Z5443,Z1362,Z1362⟩,⟨(R u113 Z2528 113),Z6522,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R Z7211 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4749 u76 76) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,Z5982,Z1530,Z1530⟩,⟨(R Z2750 u118 118),Z6707,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3666,(R Z7333 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4919 u76 76) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z6156 u10 10),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u63 Z3037 63),(R (R Z6887 u10 10) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3873,(R Z7551 u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3980,Z7585,(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R Z4980 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6192,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u63 Z3137 63),Z6970,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4186,(R (R Z7766 u98 98) u118 118),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R Z5192 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,(R Z6389 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R Z7115 u10 10),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4512,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,Z5587,Z1404,Z1404⟩,⟨(R u49 Z2550 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3525,Z7241,Z3525,Z3525⟩⟩,⟨⟨Z707,(R (R Z4782 u20 20) u124 124),Z707,Z707⟩,⟨Z1627,Z6036,Z1627,Z1627⟩,⟨(R u56 Z2870 56),(R Z6762 u118 118),(R u56 Z2870 56),(R u56 Z2870 56)⟩,⟨Z3742,(R Z7446 u98 98),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4034 u112 112),Z7640,(R u1 Z45 1)⟩,⟨Z998,(R (R Z5034 u76 76) u124 124),Z998,Z998⟩,⟨Z2027,Z6222,Z2027,Z2027⟩,⟨Z3194,Z7033,Z3194,Z3194⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4239 u20 20) u112 112),Z7850,(R u86 Z281 86)⟩,⟨Z1274,(R (R Z5254 u20 20) u112 112),Z1274,Z1274⟩,⟨(R u102 Z2382 102),Z6420,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3326,(R (R Z7143 u10 10) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z517 15),Z4646,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1467,Z5746,Z1467,Z1467⟩,⟨(R u113 Z2624 113),Z6603,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3579,Z7269,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z737 15),Z4837,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6092,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2929 49),Z6807,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3793,(R Z7504 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4075 u76 76),Z7686,(R u65 Z116 65)⟩,⟨Z1038,(R (R Z5067 u20 20) u107 107),Z1038,Z1038⟩,⟨(R Z2105 u42 42),(R Z6288 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3225 u118 118),(R (R Z7068 u10 10) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4327,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1303 26),(R Z5306 u20 20),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2478,Z6480,Z2478,Z2478⟩,⟨Z3397,Z7194,Z3397,Z3397⟩⟩,⟨⟨Z618,(R Z4720 u112 112),Z618,Z618⟩,⟨(R u26 Z1501 26),Z5954,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2705 49),(R Z6667 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3635,(R Z7308 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z758,(R (R Z4899 u112 112) u124 124),Z758,Z758⟩,⟨(R u100 Z1798 100),(R Z6124 u10 10),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2986 u42 42),(R Z6844 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3832,(R (R Z7525 u88 88) u98 98),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4120 u76 76),Z7731,(R u100 Z177 100)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5126,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R u106 Z2181 106),(R Z6350 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3252 127),(R (R (R Z7093 u10 10) u88 88) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z369,(R Z4446 u107 107),Z369,Z369⟩,⟨Z1369,Z5456,Z1369,Z1369⟩,⟨(R u113 Z2532 113),(R Z6534 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7215,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z660 79),Z4755,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1540 86),Z5995,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2806,(R Z6717 u88 88),Z2806,Z2806⟩,⟨Z3683,(R Z7351 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4925 u20 20) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z6163 u10 10) u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3073,(R (R Z6899 u10 10) u118 118),Z3073,Z3073⟩,⟨Z3878,(R Z7561 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R Z7590 u98 98),(R u65 Z26 65)⟩,⟨Z949,(R Z4990 u76 76),Z949,Z949⟩,⟨Z1977,Z6199,Z1977,Z1977⟩,⟨(R u127 Z3153 127),Z6979,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4195 u20 20),Z7793,(R u65 Z238 65)⟩,⟨Z1190,(R Z5214 u20 20),Z1190,Z1190⟩,⟨Z2347,(R (R Z6394 u88 88) u118 118),Z2347,Z2347⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7120 u10 10),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4536,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R (R Z5639 u107 107) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2576 113),(R Z6567 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3542,Z7247,Z3542,Z3542⟩⟩,⟨⟨Z716,Z4802,Z716,Z716⟩,⟨Z1631,Z6054,Z1631,Z1631⟩,⟨(R u56 Z2874 56),Z6781,(R u56 Z2874 56),(R u56 Z2874 56)⟩,⟨Z3758,Z7487,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,(R Z7645 u98 98),(R u65 Z66 65)⟩,⟨Z1005,(R (R (R Z5045 u76 76) u107 107) u124 124),Z1005,Z1005⟩,⟨(R u56 Z2038 56),Z6230,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3198,(R (R Z7039 u10 10) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4247 u20 20) u124 124),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1283 u90 90),(R (R Z5262 u20 20) u107 107),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6442 u118 118),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3352,(R (R Z7156 u10 10) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4680 u107 107) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R Z5828 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2635 113),Z6618,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,Z7275,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z744 79),Z4851,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6100,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2946 113),Z6818,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3803,(R Z7509 u88 88),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4092 u76 76),(R Z7694 u98 98),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),(R Z5072 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2116 106),Z6298,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3229 u118 118),(R Z7079 u10 10),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4353 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 (R Z1312 u10 10) 26),Z5431,(R u26 (R Z1312 u10 10) 26),(R u26 (R Z1312 u10 10) 26)⟩,⟨(R u49 Z2514 49),(R Z6488 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R Z7202 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z622 15),(R Z4736 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1507 26),(R Z5960 u10 10),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2718 49),(R Z6695 u118 118),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3642,(R Z7313 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z762 15),(R Z4906 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1850 100),(R (R Z6131 u10 10) u98 98),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z3018,(R Z6861 u118 118),Z3018,Z3018⟩,⟨Z3858,(R (R Z7530 u88 88) u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4130,(R Z7740 u98 98),(R u100 Z186 100)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5134 u112 112),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R Z2212 u44 44),(R Z6356 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3256 127),(R (R Z7097 u10 10) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z377,(R Z4456 u112 112),Z377,Z377⟩,⟨Z1382,(R Z5462 u124 124),Z1382,Z1382⟩,⟨(R u113 Z2537 113),(R Z6539 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,Z7224,Z3491,Z3491⟩⟩,⟨⟨Z680,Z4763,Z680,Z680⟩,⟨(R Z1549 u90 90),Z6017,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6735 u10 10),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3697,Z7380,Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4933 u20 20) u76 76) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1899 102),Z6172,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3086,Z6905,Z3086,Z3086⟩,⟨Z3882,(R Z7565 u88 88),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3907 u20 20),Z7571,(R u1 Z8 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4955 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1923,(R Z6180 u88 88),Z1923,Z1923⟩,⟨(R Z3096 u44 44),(R Z6948 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z4158,(R (R Z7752 u98 98) u118 118),(R u1 Z200 1)⟩,⟨Z1153,(R Z5146 u124 124),Z1153,Z1153⟩,⟨Z2302,(R (R Z6363 u88 88) u98 98),Z2302,Z2302⟩,⟨(R u127 Z3261 127),(R Z7107 u10 10),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4482,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,(R (R Z5497 u107 107) u124 124),Z1393,Z1393⟩,⟨(R u49 Z2543 49),(R Z6548 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3501,Z7231,Z3501,Z3501⟩⟩,⟨⟨(R Z693 u10 10),(R Z4771 u20 20),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6024 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2849 127),(R (R Z6746 u10 10) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3716,(R Z7400 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4008,(R Z7610 u118 118),(R u65 Z34 65)⟩,⟨Z960,(R Z5001 u76 76),Z960,Z960⟩,⟨Z2002,Z6206,Z2002,Z2002⟩,⟨(R u127 Z3165 127),Z6991,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z258,(R Z4210 u20 20),(R Z7817 u118 118),Z258⟩,⟨Z1235,(R Z5221 u20 20),Z1235,Z1235⟩,⟨Z2364,Z6402,Z2364,Z2364⟩,⟨Z3317,(R (R Z7126 u10 10) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z452 65),Z4552,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5700 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2598 49),Z6588,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,(R Z7254 u98 98),Z3563,Z3563⟩⟩,⟨⟨Z722,(R Z4811 u124 124),Z722,Z722⟩,⟨(R Z1654 u88 88),Z6068,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u56 Z2883 56),(R (R Z6796 u88 88) u98 98),(R u56 Z2883 56),(R u56 Z2883 56)⟩,⟨Z3763,(R Z7497 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4055 u20 20) u76 76),Z7670,(R u1 Z90 1)⟩,⟨Z1016,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1016,Z1016⟩,⟨(R u102 Z2060 102),Z6246,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3209,(R Z7046 u10 10),Z3209,Z3209⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4252 u20 20),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1290 26),(R (R Z5288 u20 20) u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6452,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3373,(R (R Z7172 u10 10) u118 118),Z3373,Z3373⟩⟩,⟨⟨Z582,(R Z4694 u112 112),Z582,Z582⟩,⟨Z1483,(R (R Z5864 u112 112) u124 124),Z1483,Z1483⟩,⟨(R u56 Z2658 56),Z6643,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3616,Z7287,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z749 79),(R Z4881 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z6112 u10 10),Z1765,Z1765⟩,⟨Z2961,(R Z6827 u118 118),Z2961,Z2961⟩,⟨Z3817,(R Z7516 u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4108 u76 76) u112 112),Z7715,Z146⟩,⟨Z1063,(R Z5096 u107 107),Z1063,Z1063⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6312 u98 98),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3241 63),(R (R Z7084 u10 10) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z353,(R Z4364 u124 124),Z353,Z353⟩,⟨Z1355,(R Z5439 u112 112),Z1355,Z1355⟩,⟨(R u113 Z2525 113),Z6500,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,(R Z7207 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4745 u76 76) u107 107),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1519 26),Z5972,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2743 113),(R Z6703 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,Z7321,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4915 u76 76) u107 107),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6144 u10 10),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u63 Z3030 63),(R Z6881 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3864,(R Z7538 u88 88),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),(R Z7578 u98 98),(R u65 Z19 65)⟩,⟨Z917,(R (R Z4964 u76 76) u124 124),Z917,Z917⟩,⟨(R u102 Z1965 102),Z6186,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z3127 63),(R Z6958 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4174 u112 112),(R Z7763 u98 98),(R u1 Z213 1)⟩,⟨Z1171,(R Z5185 u124 124),Z1171,Z1171⟩,⟨Z2319,(R Z6380 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3265 63),(R Z7111 u10 10),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4500 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1398 26),(R (R Z5504 u112 112) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2547 49),(R Z6559 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,(R Z7236 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4778 u20 20) u107 107),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6031 u10 10),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u56 Z2860 56),Z6752,(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3735,Z7422,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4028 u107 107),Z7631,(R u1 Z39 1)⟩,⟨Z966,(R Z5011 u76 76),Z966,Z966⟩,⟨Z2016,Z6218,Z2016,Z2016⟩,⟨Z3182,(R Z7000 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4236 u20 20),(R Z7832 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1254,(R Z5246 u20 20),Z1254,Z1254⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6410 u98 98),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3321,(R (R (R Z7135 u10 10) u98 98) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4636 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1452,(R Z5728 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2621 113),(R Z6596 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3574,(R Z7263 u118 118),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z730 15),(R Z4832 u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,Z6087,Z1659,Z1659⟩,⟨(R u49 Z2921 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3769,(R Z7501 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4070 u76 76),(R Z7683 u118 118),(R u1 Z102 1)⟩,⟨(R Z1021 u88 88),(R Z5060 u20 20),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2096,Z6272,Z2096,Z2096⟩,⟨Z3219,(R (R Z7054 u10 10) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z309 15),Z4322,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1297 26),(R (R Z5302 u20 20) u107 107),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6464,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,Z7179,Z3392,Z3392⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4714 u112 112) u124 124),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1497,(R Z5899 u88 88),Z1497,Z1497⟩,⟨(R (R Z2695 u120 120) u124 124),Z6651,(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩,⟨Z3620,Z7291,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z754 79),(R Z4894 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R Z6118 u10 10),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2976,(R Z6837 u118 118),Z2976,Z2976⟩,⟨Z3829,(R Z7521 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4117 u76 76),(R Z7728 u118 118),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1110 86),Z5101,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6340,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3249 127),(R (R Z7088 u10 10) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z364,Z4426,Z364,Z364⟩,⟨Z1363,(R Z5450 u112 112),Z1363,Z1363⟩,⟨(R u113 Z2529 113),(R Z6526 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,(R Z7212 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z657 79),(R Z4750 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1534 86),Z5984,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u56 Z2755 56),Z6708,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3668,Z7336,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z792 79),(R Z4920 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,(R Z6158 u10 10),Z1871,Z1871⟩,⟨(R u127 Z3057 127),(R Z6889 u10 10),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3874,(R Z7554 u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u20 20),(R Z7586 u118 118),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R (R Z4985 u76 76) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6194 u98 98),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z3140 63),Z6971,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4188,(R Z7767 u98 98),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R Z5209 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,(R Z6390 u88 88),Z2343,Z2343⟩,⟨(R u63 (R u56 Z3269 56) 63),(R (R Z7116 u10 10) u118 118),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4522,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1406 26),(R Z5596 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2551 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,Z7244,Z3536,Z3536⟩⟩,⟨⟨Z709,(R Z4783 u20 20),Z709,Z709⟩,⟨Z1628,(R Z6046 u88 88),Z1628,Z1628⟩,⟨(R u56 Z2871 56),Z6763,(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3745,(R (R Z7451 u98 98) u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4036 u112 112),(R Z7641 u118 118),(R u65 Z62 65)⟩,⟨Z999,(R Z5035 u76 76),Z999,Z999⟩,⟨Z2028,Z6224,Z2028,Z2028⟩,⟨Z3195,(R Z7034 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4240 u20 20) u112 112),(R Z7852 u118 118),(R u102 Z282 102)⟩,⟨Z1277,(R (R Z5256 u20 20) u124 124),Z1277,Z1277⟩,⟨(R u102 Z2383 102),Z6434,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3327,(R Z7149 u10 10),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z518 15),Z4648,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1468,(R (R Z5748 u112 112) u124 124),Z1468,Z1468⟩,⟨(R u113 Z2632 113),Z6607,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7270 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z741 15),Z4838,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6095 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2932 49),(R Z6808 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3794,(R Z7505 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4076 u76 76),(R Z7687 u118 118),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),(R Z5068 u20 20),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2107 u42 42),Z6292,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3226,(R Z7070 u10 10),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z334 79),Z4328,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1306 26),(R (R (R Z5308 u20 20) u112 112) u124 124),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2479 u44 44),Z6482,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3399,Z7195,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z619 15),(R Z4732 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,Z5955,Z1503,Z1503⟩,⟨(R u49 Z2706 49),(R Z6668 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R Z7309 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z759 15),(R Z4900 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1801 100),(R Z6126 u10 10),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u106 Z2997 106),(R (R Z6846 u98 98) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3847,(R (R Z7527 u88 88) u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z179,(R Z4122 u20 20),(R Z7732 u118 118),Z179⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5127,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6352 u88 88),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3253 127),(R (R Z7094 u10 10) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z372,(R Z4448 u107 107),Z372,Z372⟩,⟨Z1371,(R Z5458 u107 107),Z1371,Z1371⟩,⟨(R u113 Z2534 113),(R Z6535 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R Z7217 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z669,Z4756,Z669,Z669⟩,⟨(R u86 Z1541 86),Z6003,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u56 Z2808 56) 63),Z6719,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3684,(R Z7355 u98 98),Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4926 u20 20) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z6164 u10 10) u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3075,(R Z6900 u10 10),Z3075,Z3075⟩,⟨Z3879,(R (R Z7562 u88 88) u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R Z7593 u98 98),(R u65 Z27 65)⟩,⟨Z950,(R (R Z4996 u76 76) u107 107),Z950,Z950⟩,⟨Z1978,Z6200,Z1978,Z1978⟩,⟨(R u127 Z3154 127),(R Z6980 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4205 u20 20),(R Z7794 u118 118),(R u65 Z239 65)⟩,⟨(R u56 Z1191 56),(R (R Z5216 u20 20) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2348,(R (R Z6396 u88 88) u118 118),Z2348,Z2348⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7121 u10 10),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4538 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,(R (R Z5648 u112 112) u124 124),Z1425,Z1425⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6568 u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3543,(R Z7248 u98 98),Z3543,Z3543⟩⟩,⟨⟨Z718,Z4805,Z718,Z718⟩,⟨Z1644,Z6056,Z1644,Z1644⟩,⟨(R u56 Z2875 56),(R Z6791 u118 118),(R u56 Z2875 56),(R u56 Z2875 56)⟩,⟨Z3759,(R Z7489 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R Z7649 u98 98),(R u65 Z67 65)⟩,⟨Z1006,(R (R Z5046 u76 76) u107 107),Z1006,Z1006⟩,⟨Z2039,Z6231,Z2039,Z2039⟩,⟨Z3199,(R Z7040 u10 10),Z3199,Z3199⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4248 u20 20) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1285 u90 90),(R Z5263 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2393 106),(R Z6444 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3353,(R Z7157 u10 10),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4686 u107 107) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,(R (R Z5833 u112 112) u124 124),Z1478,Z1478⟩,⟨(R u113 Z2636 113),Z6620,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3596,(R Z7276 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z745 79),(R Z4853 u107 107),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6102 u10 10),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2947 113),(R Z6819 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3810,(R (R Z7510 u88 88) u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4098 u76 76) u107 107),(R (R Z7695 u98 98) u118 118),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),Z5089,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2119 106),Z6300,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3233 63),(R (R Z7080 u10 10) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4354 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 (R Z1314 u10 10) 26),Z5432,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R u49 Z2518 49),Z6490,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3437,(R Z7203 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z630 15),(R Z4738 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,Z5962,Z1510,Z1510⟩,⟨(R u49 Z2719 49),(R Z6696 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R Z7316 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z763 15),(R Z4908 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6132 u10 10) u98 98),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z3019 63),Z6866,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3859,(R Z7533 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4132,(R Z7741 u98 98),(R Z188 u76 76)⟩,⟨Z1129,(R Z5136 u124 124),Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R Z6358 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3257 127),(R Z7100 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z378,(R Z4462 u124 124),Z378,Z378⟩,⟨Z1388,Z5463,Z1388,Z1388⟩,⟨(R u113 Z2538 113),(R Z6543 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R Z7225 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z685,(R Z4764 u112 112),Z685,Z685⟩,⟨Z1553,Z6018,Z1553,Z1553⟩,⟨(R u63 Z2821 63),(R Z6736 u10 10),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3699,Z7394,Z3699,Z3699⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),Z6174,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z3092 u44 44),Z6916,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3883,(R (R Z7566 u88 88) u118 118),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28484 ok28484)
