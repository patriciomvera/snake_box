import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s36582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846119099) (lf 1044957722250641476) (lf 57349)) (node (lf 1843361) (lf 756694358065217564) (lf 1044942872669356068) (lf 1843361)) (node (lf 141300197728441) (lf 981870486714155036) (lf 141300197728441) (lf 141300197728441)) (node (lf 68725987057741) (lf 860264503768612872) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 2885787659) (lf 17248952545) (lf 7305541231908302716936) (lf 2885787659)) (node (lf 128105521160329) (lf 878307492936286266) (lf 1044943972181000240) (lf 128105521160329)) (node (lf 99740291233317385788735498) (lf 7822347321140702724136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925283) (lf 990868890211549196) (lf 1925283) (lf 1925283))) (node (node (lf 12013756563) (lf 3522871) (lf 8560235080896750436360) (lf 12013756563)) (node (lf 12282388627) (lf 1008926176385433690) (lf 8117459212916736180292) (lf 12282388627)) (node (lf 62128917192721) (lf 1008906378532192310) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974507) (lf 120952655151140) (lf 1974507) (lf 1974507))) (node (node (lf 1286173) (lf 3260771) (lf 846758097833033748) (lf 1286173)) (node (lf 1515689) (lf 119852807847952) (lf 1515689) (lf 1515689)) (node (lf 1098995421161226388) (lf 981897974504865868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936101522781798484) (lf 120959097602096) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597575) (lf 17249050845) (lf 1044943972181205062) (lf 1597575)) (node (lf 30239724216359) (lf 981891931620196380) (lf 1044926379994775590) (lf 30239724216359)) (node (lf 5704884293) (lf 8265123215508996046876) (lf 5704884293) (lf 5704884293)) (node (lf 139103322218709) (lf 882780300131205128) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 42332338626565) (lf 3293453) (lf 765686706262540296) (lf 42332338626565)) (node (lf 15772016811) (lf 963875884313002048) (lf 7674728338052042227762) (lf 15772016811)) (node (lf 51132727140421) (lf 9298167911833444024360) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443547845) (lf 1004400583371014164) (lf 16443547845) (lf 16443547845))) (node (node (lf 1286293) (lf 3547567) (lf 846753699786522636) (lf 1286293)) (node (lf 16443187349) (lf 756690501989793808) (lf 8560235114981610897478) (lf 16443187349)) (node (lf 102158438020456222074355730) (lf 9150449853951027707962) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194343) (lf 891803992060379174) (lf 16175194343) (lf 16175194343))) (node (node (lf 121506572230805) (lf 3375481) (lf 8560117993903508357140) (lf 121506572230805)) (node (lf 138001260109979) (lf 1117010363385823248) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510272597) (lf 1117012562409111628) (lf 6510272597) (lf 6510272597)) (node (lf 9298276040563618513108) (lf 936846585403932722) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 4630683653) (lf 2105591) (lf 945870283775557712) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 1134999476013858856) (lf 9003056034351061729318) (lf 6715398561535624495238)) (node (lf 1035945575865442498) (lf 9297942731852075089960) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1827035) (lf 1044957718224109576) (lf 1827035) (lf 1827035))) (node (node (lf 11745222791) (lf 3522845) (lf 8560036922513145774088) (lf 11745222791)) (node (lf 61026049810471) (lf 117658683621452) (lf 8117450199120411656248) (lf 61026049810471)) (node (lf 114912858300615) (lf 9150449847353957941294) (lf 114912858300615) (lf 114912858300615)) (node (lf 1908841) (lf 945837291984273428) (lf 1908841) (lf 1908841))) (node (node (lf 14429642899) (lf 3539277) (lf 7231970430594467725324) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 1134999473395925008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933445) (lf 927847081589702720) (lf 5704933445) (lf 5704933445)) (node (lf 13577380161131920359472) (lf 846770194809847850) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 270359) (lf 3506559) (lf 8560280123490093989908) (lf 270359)) (node (lf 12953559227) (lf 8043537106642709839900) (lf 12953559227) (lf 12953559227)) (node (lf 104575551798932480008470554) (lf 9298122896727891165262) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121131113) (lf 990896933730746424) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10134560903) (lf 8658067569) (lf 1098993765584724050) (lf 10134560903)) (node (lf 31339370061861) (lf 1080959579020197934) (lf 936849882931986480) (lf 31339370061861)) (node (lf 7047094341) (lf 7600923341861002149928) (lf 7047094341) (lf 7047094341)) (node (lf 827459) (lf 860290892316508172) (lf 827459) (lf 827459))) (node (node (lf 1204243) (lf 3162411) (lf 7231970428395444469768) (lf 1204243)) (node (lf 35737416572945) (lf 1135020366734786638) (lf 8117450201319434911804) (lf 35737416572945)) (node (lf 44535523155985) (lf 8855401021365870575662) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117020816129425576) (lf 105015708942372) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 101165808386184) (lf 3473755) (lf 8560181039900245147660) (lf 101165808386184)) (node (lf 66524279136297) (lf 864793387331960848) (lf 66524279136297) (lf 66524279136297)) (node (lf 51132995510293) (lf 9298113881832055013440) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 105015306240048) (lf 16577896691) (lf 16577896691))) (node (node (lf 1826971) (lf 13086851088) (lf 103358119936036) (lf 1826971)) (node (lf 1564735) (lf 837755297698627612) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 9150566962934502342742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315186360) (lf 891820484734795844) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 155655) (lf 14020102025499227619420) (lf 909835989198389318) (lf 155655)) (node (lf 319523) (lf 878304192388087836) (lf 990906273405468708) (lf 319523)) (node (lf 1153027620231151776) (lf 1134992876326453276) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 51132995575837) (lf 666607518017028104) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 10403029131) (lf 3162371) (lf 6124985639985762959368) (lf 10403029131)) (node (lf 1044936279962468488) (lf 954870335869190202) (lf 945870276460675120) (lf 1044936279962468488)) (node (lf 129207314768011) (lf 8265096200508301541416) (lf 129207314768011) (lf 129207314768011)) (node (lf 1876069) (lf 1044957718492545036) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3391803) (lf 6789068428839538032652) (lf 1220629)) (node (lf 16308920467) (lf 1135026963804553306) (lf 8117477227315245695044) (lf 16308920467)) (node (lf 16107839694) (lf 8265096208204882935862) (lf 16107839694) (lf 16107839694)) (node (lf 2072817) (lf 127558314950692) (lf 2072817) (lf 2072817))) (node (node (lf 33537319477269) (lf 3285391) (lf 990873288056373268) (lf 33537319477269)) (node (lf 136902151184553) (lf 138546787221520) (lf 136902151184553) (lf 136902151184553)) (node (lf 5839151175) (lf 981901273039798348) (lf 5839151175) (lf 5839151175)) (node (lf 16712114419) (lf 127550328922160) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1335443) (lf 139104664395965) (lf 936859779543466058) (lf 1335443)) (node (lf 56628540137479) (lf 1116999920441557020) (lf 8560118003799113007142) (lf 56628540137479)) (node (lf 125357547602052) (lf 9150666010240467468316) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135030266232520916) (lf 1004411577682149384) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 9887797105876965343236) (lf 3457297) (lf 882780298319003656) (lf 9887797105876965343236)) (node (lf 102816082649227) (lf 1008913531800387648) (lf 7748524321546269409330) (lf 102816082649227)) (node (lf 12249052440094493458500) (lf 7084369475098456277038) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449927751) (lf 882810540257738772) (lf 7449927751) (lf 7449927751))) (node (node (lf 1745045) (lf 3342661) (lf 936825693676109836) (lf 1745045)) (node (lf 1098981675520901268) (lf 85767007469584) (lf 9003056057440805912656) (lf 1098981675520901268)) (node (lf 133605361361107) (lf 1080966172667117626) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943791) (lf 945847187588923430) (lf 16040943791) (lf 16040943791))) (node (node (lf 121506840682637) (lf 3539321) (lf 9002857866071852417044) (lf 121506840682637)) (node (lf 9224227824150620029082) (lf 1080987063388209168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120967255) (lf 1135030259721961548) (lf 8120967255) (lf 8120967255)) (node (lf 7986667575) (lf 1044940128856637490) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 2056439) (lf 1044949475577888848) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 864786796906020910) (lf 1044928579018031146) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 7822239234749645635624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510321745) (lf 860268902083624972) (lf 6510321745) (lf 6510321745))) (node (node (lf 9346855575561) (lf 3490079) (lf 846751500763267080) (lf 9346855575561)) (node (lf 131403384971431) (lf 123156241842252) (lf 8560181064089500958776) (lf 131403384971431)) (node (lf 114912858267791) (lf 1080959575597350958) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121032745) (lf 1044940126843371540) (lf 8121032745) (lf 8121032745))) (node (node (lf 10134659209) (lf 3490127) (lf 7748479264659274694668) (lf 10134659209)) (node (lf 135802102669491) (lf 95662612267024) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045651) (lf 1008911876090331200) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952553) (lf 891806191083634730) (lf 17248952553) (lf 17248952553))) (node (node (lf 778267) (lf 102265520676922) (lf 828753594659684388) (lf 778267)) (node (lf 12685107357) (lf 9297915703657241051164) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 8265105231896812109908) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 882810542942093372) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13355835527) (lf 8658034785) (lf 1044957723861254236) (lf 13355835527)) (node (lf 57728185999397) (lf 1135002774548742190) (lf 909830483788398640) (lf 57728185999397)) (node (lf 7046995977) (lf 8265006128515753967656) (lf 7046995977) (lf 7046995977)) (node (lf 106994141370981130044981282) (lf 1004410478438940684) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5570207763) (lf 3326251) (lf 8560136001704948105224) (lf 5570207763)) (node (lf 11215908654132681310224) (lf 1008922877850550356) (lf 7674737350748855124028) (lf 11215908654132681310224)) (node (lf 62128917192783) (lf 9150593962542034059310) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960491) (lf 107758515421220) (lf 7449960491) (lf 7449960491))) (node (node (lf 6107127827) (lf 3244381) (lf 8560199054298754662412) (lf 6107127827)) (node (lf 1405189058262908968) (lf 1135009369000722448) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 134705007206611) (lf 9150548936441364922432) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880275) (lf 107764957872176) (lf 16577880275) (lf 16577880275))) (node (node (lf 1564815) (lf 116561319460880) (lf 120952453464100) (lf 1564815)) (node (lf 516143) (lf 9150422815860589019164) (lf 516143) (lf 516143)) (node (lf 53332555817037) (lf 9150666042126304673878) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615723) (lf 1004413780731969604) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1106053) (lf 14020088513050675216444) (lf 936857580520210502) (lf 1106053)) (node (lf 1400995) (lf 89620667269148) (lf 765703199339659302) (lf 1400995)) (node (lf 581699) (lf 9150512887853136592924) (lf 581699) (lf 581699)) (node (lf 105181121531399715726983196) (lf 860278797419986952) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 13624270987) (lf 3293443) (lf 6936642379230459625480) (lf 13624270987)) (node (lf 32438747488267) (lf 1080966176089964602) (lf 1044956066809086000) (lf 32438747488267)) (node (lf 1053962173196812426) (lf 8265105207707556298792) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852564549) (lf 81370236092436) (lf 7852564549) (lf 7852564549))) (node (node (lf 1243039678052057092) (lf 3277117) (lf 76969035464716) (lf 1243039678052057092)) (node (lf 12685090995) (lf 1117015865977405536) (lf 9002947964452679057476) (lf 12685090995)) (node (lf 1728595) (lf 8265105215404137693238) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 105014500917286) (lf 7584211047) (lf 7584211047))) (node (node (lf 51131384569869) (lf 3482023) (lf 7305712375291212873748) (lf 51131384569869)) (node (lf 33539064487979) (lf 1080977167783411728) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116164807) (lf 1135023662652096588) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 860288695843356722) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 872488965) (lf 1056879) (lf 990902981514461258) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 837761900606865448) (lf 7674728331454972461094) (lf 88859811120682653817520134)) (node (lf 5839118407) (lf 6862972514117985091624) (lf 5839118407) (lf 5839118407)) (node (lf 1135028616763703452) (lf 936823495659749384) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 85771370446980) (lf 3227925) (lf 990866690986508296) (lf 85771370446980)) (node (lf 1400973) (lf 1116999922857476160) (lf 7453331383668640809016) (lf 1400973)) (node (lf 1695823) (lf 7822257252446690033710) (lf 1695823) (lf 1695823)) (node (lf 15638257863) (lf 891794096455729172) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 3342663) (lf 6936777489418304241676) (lf 1237015)) (node (lf 1499191) (lf 819747494782369808) (lf 1499191) (lf 1499191)) (node (lf 133605361344659) (lf 8043735281518988918842) (lf 133605361344659) (lf 133605361344659)) (node (lf 8855513644349823500462) (lf 1044926379995160614) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121508719730829) (lf 3391869) (lf 8117450179329202356244) (lf 121508719730829)) (node (lf 35738222026781) (lf 1135039055815114768) (lf 35738222026781) (lf 35738222026781)) (node (lf 991317) (lf 7896161339924160348238) (lf 991317) (lf 991317)) (node (lf 16712130743) (lf 882806688410271800) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 882786900221427845) (lf 2023663) (lf 1098992666073096272) (lf 882786900221427845)) (node (lf 22542605918217) (lf 927837191689322542) (lf 7674728333653995716650) (lf 22542605918217)) (node (lf 4765294601) (lf 9297978760649094119464) (lf 4765294601) (lf 4765294601)) (node (lf 1153045214564942032) (lf 860278797688422412) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 26940249612301) (lf 3227941) (lf 936823494652854280) (lf 26940249612301)) (node (lf 1071961176664227982) (lf 136352529055820) (lf 8560226100085774745656) (lf 1071961176664227982)) (node (lf 8191291231262545068174) (lf 8043708253324154880046) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835915945) (lf 1099000914557960212) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12416458901) (lf 3227987) (lf 7674728317161321299980) (lf 12416458901)) (node (lf 7010591510958326464662) (lf 1080959575597105168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158293) (lf 7822347334334842257472) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731804368) (lf 1004418177033715754) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1319067) (lf 92369915805712) (lf 909818389160312868) (lf 1319067)) (node (lf 16980123837) (lf 7822203199355556839452) (lf 16980123837) (lf 16980123837)) (node (lf 138003542139035) (lf 9150566961834990714964) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283625) (lf 936852082962071612) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 7305658333200028598407) (lf 8657838145) (lf 1099005865245966440) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 100066497495094) (lf 891820483057057840) (lf 57727649128457)) (node (lf 860169) (lf 927833887450169384) (lf 860169) (lf 860169)) (node (lf 1876163) (lf 909804096918732812) (lf 1876163) (lf 1876163))) (node (node (lf 5570256915) (lf 3195187) (lf 8560172030501967134728) (lf 5570256915)) (node (lf 1466419) (lf 981902379597906006) (lf 8117504244514963456060) (lf 1466419)) (node (lf 7583965261) (lf 837769591349788726) (lf 7583965261) (lf 7583965261)) (node (lf 1925323) (lf 111063492804644) (lf 1925323) (lf 1925323))) (node (node (lf 12550643867) (lf 3318163) (lf 747678904554389524) (lf 12550643867)) (node (lf 1515703) (lf 981890277923356688) (lf 1515703) (lf 1515703)) (node (lf 134704470319253) (lf 8855446067257749012544) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 111063492804656) (lf 16309182643) (lf 16309182643))) (node (node (lf 6509830173) (lf 119859854393360) (lf 891810587452260388) (lf 6509830173)) (node (lf 1564847) (lf 7896071240443822080028) (lf 1564847) (lf 1564847)) (node (lf 68725718605909) (lf 9298167939321234718810) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 945863686705791044) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1597573) (lf 16980599005) (lf 990900782491205702) (lf 1597573)) (node (lf 10773348921001831055364) (lf 927848736091652124) (lf 882796790993518630) (lf 10773348921001831055364)) (node (lf 1630403) (lf 9298113862040845713436) (lf 1630403) (lf 1630403)) (node (lf 123709890977949) (lf 74773166424072) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 7453250302387237781643) (lf 3211529) (lf 8117233999950018412552) (lf 7453250302387237781643)) (node (lf 10994736881380117200906) (lf 107215269232704) (lf 7231970451485188653106) (lf 10994736881380117200906)) (node (lf 44535388921869) (lf 9150566937645734903848) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443580645) (lf 105013292957716) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220755) (lf 3440961) (lf 747674507178983436) (lf 1220755)) (node (lf 16443220147) (lf 1117024662070427760) (lf 7674755370644922777670) (lf 16443220147)) (node (lf 102158438020456222141603906) (lf 864793388137316410) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449960495) (lf 882810541465698342) (lf 7449960495) (lf 7449960495))) (node (node (lf 85837127663781805736280076) (lf 3277173) (lf 7453313349478921994260) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 1117009263874179088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 999917328870719638) (lf 1117010363385823308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712114405) (lf 1004410480989077554) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1409392645) (lf 974943) (lf 1044946171204460618) (lf 1409392645)) (node (lf 100616656707719) (lf 954870334661230632) (lf 8560199068592405823526) (lf 100616656707719)) (node (lf 56630687883271) (lf 7822203205952626606120) (lf 56630687883271) (lf 56630687883271)) (node (lf 778331) (lf 990866691188293640) (lf 778331) (lf 778331))) (node (node (lf 3154239495) (lf 3375389) (lf 6789149491433807593480) (lf 3154239495)) (node (lf 26941189349415) (lf 113262784528460) (lf 7305793459875714990136) (lf 26941189349415)) (node (lf 100948774286038799349235726) (lf 7822284274044454305838) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781959) (lf 1004413777510744084) (lf 16577781959) (lf 16577781959))) (node (node (lf 1237127) (lf 3293515) (lf 7453313345080875483148) (lf 1237127)) (node (lf 30239992635415) (lf 954855485616750608) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929206032956583854226) (lf 8265123232001670463546) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323209264) (lf 93464864096298) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 8117414157133615939724) (lf 3539325) (lf 9002902902068126203924) (lf 8117414157133615939724)) (node (lf 1423172670715281436) (lf 7084306414808068325404) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 51133398278219) (lf 8043744299713359953998) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 909832140437930040) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617434119) (lf 1958079) (lf 1044950575089516626) (lf 2617434119)) (node (lf 57727649128487) (lf 981880387217866798) (lf 936846584397054000) (lf 57727649128487)) (node (lf 860231) (lf 8264979106917989695528) (lf 860231) (lf 860231)) (node (lf 1153045214564843680) (lf 105012756086796) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 82209907429028706310520840) (lf 3162407) (lf 7305739390291907379208) (lf 82209907429028706310520840)) (node (lf 62125695688745) (lf 963883583041880142) (lf 7305793462074738245692) (lf 62125695688745)) (node (lf 1712209) (lf 8855392014166615818286) (lf 1712209) (lf 1712209)) (node (lf 136905372803241) (lf 12818186276) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 87970997764232) (lf 3277145) (lf 9002893890470824935436) (lf 87970997764232)) (node (lf 9076653868811560468630) (lf 100060658843664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852433477) (lf 8043735284817523802176) (lf 7852433477) (lf 7852433477)) (node (lf 7852679219) (lf 1044928579018416170) (lf 7852679219) (lf 7852679219))) (node (node (lf 1826977) (lf 102265520603152) (lf 1098969576328445988) (lf 1826977)) (node (lf 1548445) (lf 819740899189112860) (lf 1548445) (lf 1548445)) (node (lf 138003407790235) (lf 9150666041026793046100) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410315284712) (lf 1044957721713770556) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11342520455) (lf 17249050817) (lf 630578717038575624) (lf 11342520455)) (node (lf 89464347826477860678565896) (lf 1008906383028650038) (lf 1044942872669356080) (lf 89464347826477860678565896)) (node (lf 58829979639883) (lf 1008898681950797864) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892547) (lf 1004417075508805644) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 3359031) (lf 9002902895471056437256) (lf 12013707411)) (node (lf 11289920815357227327522) (lf 1080981571400237142) (lf 8560280145480326545468) (lf 11289920815357227327522)) (node (lf 62127843418129) (lf 8265006136212335362102) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846250187) (lf 115461539381284) (lf 16846250187) (lf 16846250187))) (node (node (lf 12550627467) (lf 3490145) (lf 1044916484390027284) (lf 12550627467)) (node (lf 16711622839) (lf 1135012667535654928) (lf 16711622839) (lf 16711622839)) (node (lf 134704470204565) (lf 9298239982621621616704) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389332) (lf 114355585286192) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1319069) (lf 131954482479120) (lf 990895278289027108) (lf 1319069)) (node (lf 96718788228421268288241712) (lf 9298023790048298139676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68725718605853) (lf 12818571300) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 990899676537126980) (lf 16846315739) (lf 16846315739)))))) (node (node (node (node (node (lf 90117) (lf 9298289549712696230074) (lf 1098986074036666436) (lf 90117)) (node (lf 15101075617) (lf 783715955829489692) (lf 936857579513495588) (lf 15101075617)) (node (lf 869299194305118368) (lf 1008892084881031196) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332555702301) (lf 630578720997998600) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 5033271307) (lf 17248952513) (lf 8117197971152999383048) (lf 5033271307)) (node (lf 101166412513416) (lf 102265520750650) (lf 936859778536783920) (lf 101166412513416)) (node (lf 129207314800843) (lf 8043708250025619996712) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990851) (lf 1004423672578670604) (lf 1990851) (lf 1990851))) (node (node (lf 14161240211) (lf 3211577) (lf 9003056017858387312648) (lf 14161240211)) (node (lf 16308953267) (lf 1080983768276009050) (lf 8560181070686570725444) (lf 16308953267)) (node (lf 132506252353743) (lf 1080963973643862070) (lf 132506252353743) (lf 132506252353743)) (node (lf 2072811) (lf 122610311200804) (lf 2072811) (lf 2072811))) (node (node (lf 15944730714125) (lf 3309923) (lf 882786895388868628) (lf 15944730714125)) (node (lf 16711622825) (lf 123151745384464) (lf 16711622825) (lf 16711622825)) (node (lf 9003002017000365523092) (lf 1008919572671742028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936103172250566740) (lf 120952655151152) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1204363) (lf 17249050813) (lf 1044957722384859206) (lf 1204363)) (node (lf 56628540153895) (lf 1008895937198424092) (lf 1098969576328527910) (lf 56628540153895)) (node (lf 97926681115943859833552900) (lf 9150566931048665137180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890928797) (lf 1004410478170505224) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 42333143965709) (lf 3326221) (lf 74770012209160) (lf 42333143965709)) (node (lf 12550758539) (lf 963877535526600768) (lf 7748515314347014651954) (lf 12550758539)) (node (lf 44535388872717) (lf 9150666016837537234984) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 860288693830090772) (lf 1892455) (lf 1892455))) (node (node (lf 14295474325) (lf 3178821) (lf 882782497342357516) (lf 14295474325)) (node (lf 16443220117) (lf 783712100156669968) (lf 9003056051943247773766) (lf 16443220117)) (node (lf 120410953392339) (lf 954865381221695546) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194319) (lf 909832139229970470) (lf 16175194319) (lf 16175194319))) (node (node (lf 121506572230797) (lf 3408249) (lf 7231970434992514236436) (lf 121506572230797)) (node (lf 138001260044443) (lf 1135024762163740688) (lf 138001260044443) (lf 138001260044443)) (node (lf 712789) (lf 1135026961187029068) (lf 712789) (lf 712789)) (node (lf 2023543) (lf 945860937054306354) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 2105583) (lf 945870277333106768) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 819750800632234030) (lf 828755793683021866) (lf 8486322024707362447522)) (node (lf 963883583311200390) (lf 6863008542915004121128) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1827031) (lf 1098953083654234120) (lf 1827031) (lf 1827031))) (node (node (lf 13892706439) (lf 3359007) (lf 9002758780282980319240) (lf 13892706439)) (node (lf 91277957943850287122169870) (lf 117660831105100) (lf 8560172056890246201400) (lf 91277957943850287122169870)) (node (lf 131405666967755) (lf 9298023799943902789678) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121098345) (lf 1004418175557320724) (lf 8121098345) (lf 8121098345))) (node (node (lf 12282159239) (lf 3359055) (lf 7305757406889440149516) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 819750793317302288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433491) (lf 954868679756578880) (lf 7852433491) (lf 7852433491)) (node (lf 16175194345) (lf 882810541734133802) (lf 16175194345) (lf 16175194345))) (node (node (lf 270351) (lf 3539327) (lf 9003001981259928535060) (lf 270351)) (node (lf 1548475) (lf 8264898035527627112476) (lf 1548475) (lf 1548475)) (node (lf 104576584825608357357961242) (lf 9150566958536455831630) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 1044940129259290680) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11208302727) (lf 8658067553) (lf 1099000918718709842) (lf 11208302727)) (node (lf 26940786647049) (lf 1080971124630487086) (lf 1044936275599491120) (lf 26940786647049)) (node (lf 5436383241) (lf 7822284270745919422504) (lf 5436383241) (lf 5436383241)) (node (lf 876647) (lf 846753702135431180) (lf 876647) (lf 876647))) (node (node (lf 1543675923) (lf 3195179) (lf 7305757404690416893960) (lf 1543675923)) (node (lf 62126769446953) (lf 963886881576763476) (lf 8560172059089269456956) (lf 62126769446953)) (node (lf 6510223439) (lf 9150548926545760272430) (lf 6510223439) (lf 6510223439)) (node (lf 1117024664621465768) (lf 105015977410596) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1269787) (lf 3490139) (lf 7674755338759085572108) (lf 1269787)) (node (lf 66524816023593) (lf 102259682131984) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327672045589) (lf 8043744292016778559552) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 105015708942384) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237135) (lf 113260637044752) (lf 107756703318052) (lf 1237135)) (node (lf 532543) (lf 7822257242551085383708) (lf 532543) (lf 532543)) (node (lf 9224371956382669815962) (lf 9298140915524447191126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410180968632) (lf 1004411581708681284) (lf 1153058410180968632) (lf 1153058410180968632))))) (node (node (node (node (lf 155659) (lf 14020102025499227619388) (lf 909835982755938374) (lf 155659)) (node (lf 352291) (lf 864780749122306076) (lf 1044949469739221028) (lf 352291)) (node (lf 1153027620231119008) (lf 7896134290838605381660) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68725718556701) (lf 1004384089891045384) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11476770955) (lf 3187075) (lf 666607514862911496) (lf 11476770955)) (node (lf 1044936279962468488) (lf 963877535123947578) (lf 990906273405468720) (lf 1044936279962468488)) (node (lf 1053962173398212802) (lf 8855392010868080934952) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852597349) (lf 1098983321835044876) (lf 7852597349) (lf 7852597349))) (node (node (lf 1243008891726479364) (lf 3440955) (lf 7231790286609372577804) (lf 1243008891726479364)) (node (lf 102816619585683) (lf 1135026965952036954) (lf 7748569367438147846212) (lf 102816619585683)) (node (lf 131956429430990) (lf 8855392018564662329398) (lf 131956429430990) (lf 131956429430990)) (node (lf 2072805) (lf 134153237332004) (lf 2072805) (lf 2072805))) (node (node (lf 33537050976269) (lf 3375473) (lf 1044916484390125588) (lf 33537050976269)) (node (lf 16711688377) (lf 963883575726948368) (lf 16711688377) (lf 16711688377)) (node (lf 7986667603) (lf 1008922871206674508) (lf 7986667603) (lf 7986667603)) (node (lf 139104664576213) (lf 127558314950704) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597587) (lf 16980353213) (lf 1004417079669555274) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1134996726765027356) (lf 7674692302657953431590) (lf 88858040197222780681601030)) (node (lf 1026937276495052932) (lf 9298239962830412316700) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1008927827197329564) (lf 909801897895477256) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 9887797112474035109892) (lf 3490065) (lf 891787497707962376) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 1080969474624847936) (lf 9002902918560800620594) (lf 8633913991695749628042)) (node (lf 100344237589254090412032012) (lf 7822239238048180518958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6912794663) (lf 882786897200971796) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537312389) (lf 3162439) (lf 945832893065068556) (lf 10537312389)) (node (lf 134152768077972) (lf 1080949679992307728) (lf 9003002015344788996178) (lf 134152768077972)) (node (lf 133605361377491) (lf 1116994970222952506) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 990896932522786854) (lf 16040911055) (lf 16040911055))) (node (node (lf 103914386137229) (lf 3187075) (lf 7453367392674450538516) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 1117015860944044048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 991319) (lf 1117024657037197388) (lf 991319) (lf 991319)) (node (lf 16712130803) (lf 1044957721042681906) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10000375941) (lf 2056431) (lf 1044949469739343952) (lf 10000375941)) (node (lf 1384489) (lf 878307492130979886) (lf 6936777505910978658346) (lf 1384489)) (node (lf 5436399685) (lf 8264961092519480180776) (lf 5436399685) (lf 5436399685)) (node (lf 106390194929471084095471648) (lf 666609717040283660) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 26939175854089) (lf 3522847) (lf 882780298319101960) (lf 26939175854089)) (node (lf 855780147877691534) (lf 123158389325900) (lf 8117477220718175928376) (lf 855780147877691534)) (node (lf 131405532717255) (lf 1116988373153185838) (lf 131405532717255) (lf 131405532717255)) (node (lf 108807751488355205487820840) (lf 1044916484390510612) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12416376981) (lf 3539279) (lf 8560136003903971360780) (lf 12416376981)) (node (lf 101717107859607) (lf 954858784151683088) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995624981) (lf 1080969471202000960) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175145169) (lf 1004413778987139114) (lf 16175145169) (lf 16175145169))) (node (node (lf 778263) (lf 107215269134371) (lf 846767993437601828) (lf 778263)) (node (lf 16980091067) (lf 6862972507520915324956) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 8855401042256591503444) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554793) (lf 882808887433527356) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208417415) (lf 8658034753) (lf 1098999268176199772) (lf 11208417415)) (node (lf 57727112224777) (lf 837769597188259894) (lf 936852081955274800) (lf 57727112224777)) (node (lf 860241) (lf 8855301938875533361192) (lf 860241) (lf 860241)) (node (lf 1892581) (lf 891789696731439116) (lf 1892581) (lf 1892581))) (node (node (lf 3422740499) (lf 3359023) (lf 9002857859474782650376) (lf 3422740499)) (node (lf 11216124835161333678120) (lf 1080980471888609364) (lf 8560181066288524214332) (lf 11216124835161333678120)) (node (lf 53331750412305) (lf 9150666020136072118318) (lf 53331750412305) (lf 53331750412305)) (node (lf 7181262891) (lf 122608700391460) (lf 7181262891) (lf 7181262891))) (node (node (lf 6107389979) (lf 3277149) (lf 8117504218126684389388) (lf 6107389979)) (node (lf 1405189058732695592) (lf 105558217064464) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 121510330785941) (lf 9298122889031309770816) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 107758515421232) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140627507527822) (lf 117658683621392) (lf 127550328537124) (lf 8191210140627507527822)) (node (lf 1581247) (lf 9297996768450533867548) (lf 1581247) (lf 1581247)) (node (lf 68725987057755) (lf 9298239994716249522262) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 936856487451033668) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1138821) (lf 14020102025498824769596) (lf 1004417079401119814) (lf 1138821)) (node (lf 1466531) (lf 85767007789084) (lf 801731996492890150) (lf 1466531)) (node (lf 614467) (lf 8043735265026314502172) (lf 614467) (lf 614467)) (node (lf 105181121531399715726917660) (lf 1004393985495842824) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 11476885643) (lf 3318163) (lf 7305577260705321746440) (lf 11476885643)) (node (lf 10994520702000933650442) (lf 1116999922454822970) (lf 1098999263142838320) (lf 10994520702000933650442)) (node (lf 8634058124478159274122) (lf 9150548923247225389096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852564517) (lf 122605478903828) (lf 7852564517) (lf 7852564517))) (node (node (lf 10182981046450943836164) (lf 3350935) (lf 846753699786424332) (lf 10182981046450943836164)) (node (lf 12416606357) (lf 1135030262339436640) (lf 8117513256112264724548) (lf 12416606357)) (node (lf 50033618231379) (lf 8265123229802647207990) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 860285396503117862) (lf 7584211023) (lf 7584211023))) (node (node (lf 85835946946058649289785356) (lf 3506545) (lf 7748434233061047418900) (lf 85835946946058649289785356)) (node (lf 32439015923739) (lf 963886874261880848) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 981902372551442508) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028053) (lf 860290894866645042) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1409359877) (lf 1056863) (lf 990902975072010314) (lf 1409359877)) (node (lf 100617059377319) (lf 864783498371137576) (lf 8560172046994641551398) (lf 100617059377319)) (node (lf 5302181895) (lf 7084333443002902364200) (lf 5302181895) (lf 5302181895)) (node (lf 1135030266232471708) (lf 945860934235734024) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 1171471) (lf 3277077) (lf 1044909887320260616) (lf 1171471)) (node (lf 1548429) (lf 1135012670153392192) (lf 7748479288848530505784) (lf 1548429)) (node (lf 44535523139655) (lf 8855274920576303972398) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638257831) (lf 1004411578487455764) (lf 15638257831) (lf 15638257831))) (node (node (lf 5838659591) (lf 3162443) (lf 7231925394598193938444) (lf 5838659591)) (node (lf 31339772796967) (lf 837761893560287248) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929206034056162730178) (lf 9150539925943575281722) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 1098983323579875366) (lf 1974385) (lf 1974385))) (node (node (lf 6936696433977169445004) (lf 3416479) (lf 8560172037099036901396) (lf 6936696433977169445004)) (node (lf 68723839311931) (lf 6420223628153316507676) (lf 68723839311931) (lf 68723839311931)) (node (lf 991329) (lf 8043735292514105196622) (lf 991329) (lf 991329)) (node (lf 16577880279) (lf 1004410481391730744) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1105927) (lf 2023647) (lf 990907379560972370) (lf 1105927)) (node (lf 57727112241189) (lf 954858789453594670) (lf 828760191729549360) (lf 57727112241189)) (node (lf 663623) (lf 7084387486198430908456) (lf 663623) (lf 663623)) (node (lf 1013431976714698912) (lf 747674510333100044) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 44533509398541) (lf 3260709) (lf 1044909887320358920) (lf 44533509398541)) (node (lf 8781505959233624260750) (lf 138549404860492) (lf 9002947957855609290808) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 7896161322331974303790) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803301) (lf 105014500835364) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12416360585) (lf 3277139) (lf 7748515293456293724172) (lf 12416360585)) (node (lf 9076653869361651925158) (lf 1116988373152940048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820741) (lf 8043708263219759530048) (lf 6241820741) (lf 6241820741)) (node (lf 1990771) (lf 990885382885965866) (lf 1990771) (lf 1990771))) (node (node (lf 1319063) (lf 95668450738192) (lf 936839987327189028) (lf 1319063)) (node (lf 12953559197) (lf 8855220867485170778140) (lf 12953559197) (lf 12953559197)) (node (lf 138003407855819) (lf 9298140914424935563348) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283577) (lf 945860937725395004) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1122313) (lf 17249050873) (lf 1099005860212703327) (lf 1122313)) (node (lf 57728185999369) (lf 107214598144054) (lf 909834881834975280) (lf 57728185999369)) (node (lf 1663051) (lf 954855485617045544) (lf 1663051) (lf 1663051)) (node (lf 1876131) (lf 1004413776973873164) (lf 1876131) (lf 1876131))) (node (node (lf 5570453523) (lf 3227955) (lf 7674737322161552801800) (lf 5570453523)) (node (lf 32439284424723) (lf 1008923975214694486) (lf 8560226102284798001212) (lf 32439284424723)) (node (lf 5436448785) (lf 7822257256844736544822) (lf 5436448785) (lf 5436448785)) (node (lf 1925291) (lf 111057050353700) (lf 1925291) (lf 1925291))) (node (node (lf 14698127515) (lf 3375457) (lf 81367081975828) (lf 14698127515)) (node (lf 16711622839) (lf 1008911876090232848) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 9150593972437638709312) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 111057050353712) (lf 2007157) (lf 2007157))) (node (node (lf 4362346513) (lf 123156241842192) (lf 936849882931986468) (lf 4362346513)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 51133398294557) (lf 9150666044325327929434) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 945863680263340100) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1138823) (lf 16980598973) (lf 990900776048754758) (lf 1138823)) (node (lf 10773348921001831055364) (lf 954870333855924252) (lf 909818389160394790) (lf 10773348921001831055364)) (node (lf 1663171) (lf 8043744272225569259548) (lf 1663171) (lf 1663171)) (node (lf 139103053766869) (lf 801715506838388744) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1155085) (lf 3178765) (lf 8559955857719852957704) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 927847087293972544) (lf 7674692309255023198258) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 9298140890235679752232) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638241477) (lf 81370236190740) (lf 15638241477) (lf 15638241477))) (node (node (lf 14295408787) (lf 3473729) (lf 7231871351402665394188) (lf 14295408787)) (node (lf 16443138197) (lf 1135039058432458864) (lf 8560199086184591867974) (lf 16443138197)) (node (lf 102157552558725185994768402) (lf 7822284280641524072506) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7449927727) (lf 882796792805621798) (lf 7449927727) (lf 7449927727))) (node (node (lf 85837127663780156267462668) (lf 3309941) (lf 7674674278363839266836) (lf 85837127663780156267462668)) (node (lf 103916399648939) (lf 981902372551442448) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108007568553951382) (lf 1135024762163740748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 909832140035276850) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2483134469) (lf 909407) (lf 1044957722653294666) (lf 2483134469)) (node (lf 127005875314855) (lf 1008898686447255592) (lf 8117504232420335550502) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 8264925063722461151272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 778327) (lf 1004423672310235144) (lf 778327) (lf 778327))) (node (node (lf 5301985295) (lf 3391773) (lf 7231871349203642138632) (lf 5301985295)) (node (lf 26941189349391) (lf 116553870311459) (lf 7453367412465659838520) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 7896071250339426730030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781927) (lf 936830092729516052) (lf 16577781927) (lf 16577781927))) (node (node (lf 1499287) (lf 3342667) (lf 7674674273965792755724) (lf 1499287)) (node (lf 65424633258023) (lf 1008898681950502928) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056095482002) (lf 9298167921729048674362) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577312605488242360368) (lf 860285396771553322) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8117414155484147122316) (lf 3359103) (lf 9002947938064399990804) (lf 8117414155484147122316)) (node (lf 1423205656265465914) (lf 756690504405811228) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 67626206978123) (lf 8265105228598277226574) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577650871) (lf 936853738202202168) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764917767) (lf 9445859000902036996286) (lf 1044950569250971730) (lf 4764917767)) (node (lf 31338833174537) (lf 981891932828155950) (lf 1044932977064558640) (lf 31338833174537)) (node (lf 581641) (lf 9150422822457658785832) (lf 581641) (lf 581641)) (node (lf 843877) (lf 76972189679628) (lf 843877) (lf 843877))) (node (node (lf 82209907429036952849072140) (lf 3211559) (lf 7674674271766769500168) (lf 82209907429036952849072140)) (node (lf 35737416622097) (lf 981897979403911246) (lf 7453367414664683094076) (lf 35737416622097)) (node (lf 5436465229) (lf 9150539919346505515054) (lf 5436465229) (lf 5436465229)) (node (lf 1117024664621465828) (lf 6375735332) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 101165808402580) (lf 3293529) (lf 7453376395475658784780) (lf 101165808402580)) (node (lf 1515577) (lf 954863182198259728) (lf 1515577) (lf 1515577)) (node (lf 5704818709) (lf 8265096213702441074752) (lf 5704818709) (lf 5704818709)) (node (lf 7986896947) (lf 1044957720505810986) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269911) (lf 105564055535632) (lf 93461709930532) (lf 1269911)) (node (lf 2072765) (lf 7822239228152575868956) (lf 2072765) (lf 2072765)) (node (lf 9224371956933029675210) (lf 9298276022413756923988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 1098983325056270396) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11342520453) (lf 17249018097) (lf 6789032397843495747592) (lf 11342520453)) (node (lf 101716168335497) (lf 1080963977066709046) (lf 1098986069003108400) (lf 101716168335497)) (node (lf 99739700883462732043010058) (lf 1080956277062467624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892515) (lf 945860934504169484) (lf 1892515) (lf 1892515))) (node (node (lf 14161191059) (lf 3408183) (lf 9002920909869565952008) (lf 14161191059)) (node (lf 11289920813158002606098) (lf 1117010368419266646) (lf 9003002003250161090620) (lf 11289920813158002606098)) (node (lf 7584096337) (lf 8855301946572114755638) (lf 7584096337) (lf 7584096337)) (node (lf 16846250155) (lf 115455096930340) (lf 16846250155) (lf 16846250155))) (node (node (lf 14698111115) (lf 3514795) (lf 747678905225494548) (lf 14698111115)) (node (lf 12953526441) (lf 113254932774928) (lf 12953526441) (lf 12953526441)) (node (lf 1098999269653364932) (lf 9298276011418640646208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936103172250681444) (lf 115461539381296) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12953329821) (lf 136350381572112) (lf 1044938474622779428) (lf 12953329821)) (node (lf 96718788228421268288241696) (lf 927827290380402716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332555767885) (lf 105014501302310) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846315707) (lf 1004423676336767044) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 155653) (lf 2072701) (lf 1098986069003329604) (lf 155653)) (node (lf 1335331) (lf 819744752848519196) (lf 1044943972181000228) (lf 1335331)) (node (lf 1153027620231151800) (lf 1080949679992700956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68725987057693) (lf 666607515869544456) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 5033517067) (lf 17248821441) (lf 8559919828922833928200) (lf 5033517067)) (node (lf 127555698237606) (lf 107214866579514) (lf 990902974870536240) (lf 127555698237606)) (node (lf 120410416439435) (lf 9150512894450206359592) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990819) (lf 1044940126306500620) (lf 1990819) (lf 1990819))) (node (node (lf 14161436819) (lf 3277113) (lf 666609713080860684) (lf 14161436819)) (node (lf 12550824083) (lf 1080983770423492698) (lf 7674755369545411149892) (lf 12550824083)) (node (lf 131956429430990) (lf 1116992771199696950) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980517093) (lf 127556167467044) (lf 16980517093) (lf 16980517093))) (node (node (lf 33537051025429) (lf 3342691) (lf 936830091722620948) (lf 33537051025429)) (node (lf 2039993) (lf 131948912148496) (lf 2039993) (lf 2039993)) (node (lf 1098999269653250196) (lf 1080977167783411788) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028083) (lf 122610311200816) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1335435) (lf 16980549853) (lf 1098987168514957382) (lf 1335435)) (node (lf 30239724199943) (lf 1008913529384468508) (lf 6936777503711955402790) (lf 30239724199943)) (node (lf 125358554259650) (lf 9298140883638609985564) (lf 125358554259650) (lf 125358554259650)) (node (lf 139103322218653) (lf 891817738707189768) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 42333143932933) (lf 3375377) (lf 828737101985251336) (lf 42333143932933)) (node (lf 15772115115) (lf 981891934036115520) (lf 9002893911361545863218) (lf 15772115115)) (node (lf 51132727140365) (lf 9298275998224501112872) (lf 51132727140365) (lf 51132727140365)) (node (lf 7047274567) (lf 860290892853379092) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220741) (lf 3260741) (lf 891789696731316236) (lf 1220741)) (node (lf 103366442500244) (lf 837755296490422288) (lf 8117504252211544850506) (lf 103366442500244)) (node (lf 133605092925651) (lf 963872580610654266) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194287) (lf 936853736994242598) (lf 16175194287) (lf 16175194287))) (node (node (lf 88521223348365) (lf 3424633) (lf 7748479269057321205780) (lf 88521223348365)) (node (lf 7010609527555859234970) (lf 1008926169741606928) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120885333) (lf 1080987063388209228) (lf 8120885333) (lf 8120885333)) (node (lf 8121147479) (lf 990896933328093234) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 9463472261) (lf 2105567) (lf 990906273606893648) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 878301994572759086) (lf 846770192460939306) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 7084369471799921393704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1827023) (lf 1098953083654496264) (lf 1827023) (lf 1827023))) (node (node (lf 13892968591) (lf 3408159) (lf 9002776794681489833992) (lf 13892968591)) (node (lf 91277957943850287122137102) (lf 119857706909772) (lf 9002893914660080746552) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 954858784151928878) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528037642281) (lf 990873288258060308) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429642887) (lf 3408207) (lf 7453331359479384997900) (lf 14429642887)) (node (lf 93696104730988573316399126) (lf 837765192095219728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704933397) (lf 963875879145537600) (lf 5704933397) (lf 5704933397)) (node (lf 16175194321) (lf 882798991828877354) (lf 16175194321) (lf 16175194321))) (node (node (lf 778273) (lf 10939293712) (lf 9003056024455457079316) (lf 778273)) (node (lf 12685107357) (lf 8855193845887406506012) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 9298140911126400680014) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131065) (lf 1044936275599810616) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13355786375) (lf 8658067521) (lf 1044956072647655516) (lf 13355786375)) (node (lf 57727649128485) (lf 1116988376039227438) (lf 1098979471933243440) (lf 57727649128485)) (node (lf 860229) (lf 7896071247040891846696) (lf 860229) (lf 860229)) (node (lf 942183) (lf 882810539720867852) (lf 942183) (lf 942183))) (node (node (lf 1812111379) (lf 3244331) (lf 7674692286165279014920) (lf 1812111379)) (node (lf 62125695639569) (lf 981901280086278228) (lf 9002893916859104002108) (lf 62125695639569)) (node (lf 7583965263) (lf 8265123225404600696878) (lf 7583965263) (lf 7583965263)) (node (lf 1117024664621449384) (lf 103360468844580) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3959660571) (lf 3539291) (lf 7748542315054057996300) (lf 3959660571)) (node (lf 1405158271937331240) (lf 1008908577555300368) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 64327135043605) (lf 8265105220901695832128) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 105015977410608) (lf 16443662547) (lf 16443662547))) (node (node (lf 1564823) (lf 113262784528400) (lf 111055640854564) (lf 1564823)) (node (lf 516155) (lf 8264979100320919928860) (lf 516155) (lf 516155)) (node (lf 1810525) (lf 9150593984532266614870) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 909834889686761540) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 286739) (lf 114852675792889672658288700) (lf 1004413780866187334) (lf 286739)) (node (lf 417827) (lf 878307490923020316) (lf 1044956066809085988) (lf 417827)) (node (lf 1597507) (lf 8043708243428550230044) (lf 1597507) (lf 1597507)) (node (lf 68725718491165) (lf 105012487553032) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 13624254603) (lf 3219847) (lf 6567707497755597504520) (lf 13624254603)) (node (lf 127555698237576) (lf 1008908582051905594) (lf 1044949469739221040) (lf 127555698237576)) (node (lf 981897982089117834) (lf 9150539916047970631720) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047258181) (lf 1098955282677751820) (lf 7047258181) (lf 7047258181))) (node (node (lf 10182981046450943836164) (lf 3506491) (lf 8559955859918876213260) (lf 10182981046450943836164)) (node (lf 133603213598867) (lf 1080987066810892384) (lf 8117504248913009967172) (lf 133603213598867)) (node (lf 131956429430990) (lf 9150539923744552026166) (lf 131956429430990) (lf 131956429430990)) (node (lf 138554573144292) (lf 134148203995172) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 51129237020685) (lf 3408241) (lf 1098959680723877908) (lf 51129237020685)) (node (lf 16711622825) (lf 981897974504865808) (lf 16711622825) (lf 16711622825)) (node (lf 5839151127) (lf 1080980466318344268) (lf 5839151127) (lf 5839151127)) (node (lf 16980549875) (lf 134153237332016) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7158066364012550996100) (lf 9445872513900345000124) (lf 945866978798223434) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 783718705078321192) (lf 8560136018197622521894) (lf 88859811120685952419553314)) (node (lf 1026937276495052932) (lf 9298275991627431346204) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9298167940976811344028) (lf 1004413776705437704) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 10537246859) (lf 3522833) (lf 909801896485879816) (lf 10537246859)) (node (lf 12684976269) (lf 1080971125838446656) (lf 9002956961756329164850) (lf 12684976269)) (node (lf 12249052440094493458444) (lf 8855256906177794457646) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040927463) (lf 1004410478975811604) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295474325) (lf 3211591) (lf 990868890009862156) (lf 14295474325)) (node (lf 134153036513428) (lf 1134992876326060048) (lf 134153036513428) (lf 134153036513428)) (node (lf 120410953375891) (lf 1135009369000869946) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 1004423674323501094) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506572181645) (lf 3219847) (lf 7674728321559367811092) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 1135030259721961488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794709) (lf 1135039055815114828) (lf 794709) (lf 794709)) (node (lf 16712130791) (lf 860290895269298232) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221601413) (lf 2056415) (lf 1044957723055947856) (lf 13221601413)) (node (lf 26940786663461) (lf 95668450983982) (lf 7231952432688632627242) (lf 26940786663461)) (node (lf 581701) (lf 8855256902879259574312) (lf 581701) (lf 581701)) (node (lf 141302345474257) (lf 105012755988492) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 26939175837705) (lf 3178789) (lf 891787497708060680) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 131952334995532) (lf 7748569360841078079544) (lf 1071961176664260774)) (node (lf 113813078204559) (lf 1135002771931103278) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905372803303) (lf 1044957719029415956) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12416376969) (lf 3162451) (lf 7305793435686459179020) (lf 12416376969)) (node (lf 135802102669479) (lf 963865983540641808) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 1116998268757835840) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952529) (lf 936842187357421610) (lf 17248952529) (lf 17248952529))) (node (node (lf 778255) (lf 10939367491) (lf 882796790993436708) (lf 778255)) (node (lf 1581245) (lf 7084333436405832597532) (lf 1581245) (lf 1581245)) (node (lf 138003542139083) (lf 9150548947436481200212) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554745) (lf 1004410481660166204) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13355901063) (lf 8657969249) (lf 1098999263142862940) (lf 13355901063)) (node (lf 31339370061833) (lf 864791194952532022) (lf 990895278289027120) (lf 31339370061833)) (node (lf 663561) (lf 9150449844055423057960) (lf 663561) (lf 663561)) (node (lf 1925349) (lf 891789698409218060) (lf 1925349) (lf 1925349))) (node (node (lf 5570224147) (lf 3244337) (lf 7305793433487435923464) (lf 5570224147)) (node (lf 11216124826914795094032) (lf 1117009268907638868) (lf 7748542341442337062972) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 9298239972726016966702) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958123) (lf 108864469516324) (lf 1958123) (lf 1958123))) (node (node (lf 10537361555) (lf 3293533) (lf 9002956940865608237068) (lf 10537361555)) (node (lf 12953526455) (lf 954868679756480528) (lf 12953526455) (lf 12953526455)) (node (lf 134704470319301) (lf 8265123235300205346880) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 122608700391472) (lf 16846315731) (lf 16846315731))) (node (node (lf 2214830097) (lf 117660831105040) (lf 134148203610148) (lf 2214830097)) (node (lf 1564859) (lf 864776895462899740) (lf 1564859) (lf 1564859)) (node (lf 53332555816989) (lf 8855446081551400173658) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 936856481008582724) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204357) (lf 16980599029) (lf 945864786217418822) (lf 1204357)) (node (lf 1315073083908046852) (lf 107212853313564) (lf 828753594659766310) (lf 1315073083908046852)) (node (lf 680003) (lf 8265096193911231774748) (lf 680003) (lf 680003)) (node (lf 123709890978005) (lf 765686709819359240) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 13624369291) (lf 3326211) (lf 7453151213295266594824) (lf 13624369291)) (node (lf 10994736881380318601250) (lf 1135009371618508858) (lf 1099005860212703280) (lf 10994736881380318601250)) (node (lf 44535388921925) (lf 9298122875837170237480) (lf 44535388921925) (lf 44535388921925)) (node (lf 6778560549) (lf 860278798225293332) (lf 6778560549) (lf 6778560549))) (node (node (lf 1243039678521843716) (lf 3375425) (lf 936825693676011532) (lf 1243039678521843716)) (node (lf 16443187379) (lf 1135030264486920288) (lf 9002956971651933814852) (lf 16443187379)) (node (lf 63228026216531) (lf 9150566945342316298294) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584210991) (lf 860288695038050342) (lf 7584210991) (lf 7584210991))) (node (node (lf 85837127537679366701088780) (lf 3539313) (lf 7231952420594004721684) (lf 85837127537679366701088780)) (node (lf 67623924949035) (lf 1008922871206674448) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116066455) (lf 1008923970718318668) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980582645) (lf 882810542271004722) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2483101701) (lf 1007727) (lf 1004423676739420234) (lf 2483101701)) (node (lf 96218610196615) (lf 878307491728326696) (lf 8560181054193896308774) (lf 96218610196615)) (node (lf 5839052807) (lf 783718699239850024) (lf 5839052807) (lf 5839052807)) (node (lf 1826911) (lf 945830694914506760) (lf 1826911) (lf 1826911))) (node (node (lf 3154255887) (lf 3293461) (lf 1098953083654012936) (lf 3154255887)) (node (lf 12617859212) (lf 1135014321366990912) (lf 8117414170323392626744) (lf 12617859212)) (node (lf 61028197556295) (lf 9297996778346138517550) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911047) (lf 909832138022010900) (lf 16040911047) (lf 16040911047))) (node (node (lf 5838921751) (lf 3244363) (lf 7305712370893166362636) (lf 5838921751)) (node (lf 31339772796951) (lf 864783491727163408) (lf 31339772796951) (lf 31339772796951)) (node (lf 8043744303020015894674) (lf 9298113878533520130106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129454063665) (lf 1098969576328912934) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8117288054694580748428) (lf 3473789) (lf 9002893894868871446548) (lf 8117288054694580748428)) (node (lf 68723570860061) (lf 6715371533333206204444) (lf 68723570860061) (lf 68723570860061)) (node (lf 1549304248956272724) (lf 8265096221399022469198) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577880247) (lf 891817741928415288) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617319431) (lf 2023615) (lf 990907373118521426) (lf 2617319431)) (node (lf 31339370061863) (lf 954870335063883822) (lf 846774590507466800) (lf 31339370061863)) (node (lf 7047094343) (lf 837761894768394280) (lf 7047094343) (lf 7047094343)) (node (lf 1153045214564941984) (lf 860280996711710732) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 82208726765350394861289480) (lf 3309861) (lf 1098953083654111240) (lf 82208726765350394861289480)) (node (lf 35737416622121) (lf 138551552344140) (lf 8560235107285029503032) (lf 35737416622121)) (node (lf 8781650092566125265038) (lf 8043735274921919152174) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506789388457) (lf 105014769303588) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12416458889) (lf 3293523) (lf 8117450174931155845132) (lf 12416458889)) (node (lf 9076653869361651925142) (lf 1135002771930857488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852499029) (lf 9150512907644345892928) (lf 7852499029) (lf 7852499029)) (node (lf 7986913395) (lf 1004423674591936554) (lf 7986913395) (lf 7986913395))) (node (node (lf 1319055) (lf 107214061027344) (lf 990883183660941348) (lf 1319055)) (node (lf 16980123837) (lf 9297942725255005323292) (lf 16980123837) (lf 16980123837)) (node (lf 120410684874907) (lf 9150593983432754987092) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238713) (lf 990895278490615868) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2751602697) (lf 17249050865) (lf 1099005867393450088) (lf 2751602697)) (node (lf 89464347826477860678582308) (lf 927841589735833654) (lf 936856480001851440) (lf 89464347826477860678582308)) (node (lf 50033081294923) (lf 963862685006004264) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925351) (lf 936853735249412108) (lf 1925351) (lf 1925351))) (node (node (lf 10134659219) (lf 3309875) (lf 7748524298456525225992) (lf 10134659219)) (node (lf 63225878470707) (lf 1008923977362178134) (lf 9002947960054632546364) (lf 63225878470707)) (node (lf 62128917192781) (lf 864791189114060854) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943819) (lf 114362027737124) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550627475) (lf 3408225) (lf 801722100888141844) (lf 12550627475)) (node (lf 12953526455) (lf 1080969471201902608) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 9298167925027583557696) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867109) (lf 114354578513968) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6509830161) (lf 123158389325840) (lf 1044936275599491108) (lf 6509830161)) (node (lf 35738222010417) (lf 8855301932278463594524) (lf 35738222010417) (lf 35738222010417)) (node (lf 68725718605901) (lf 105012756471820) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 1004418178778546244) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1204359) (lf 17249050869) (lf 1004423676470984774) (lf 1204359)) (node (lf 1315106069256880132) (lf 963877533110681628) (lf 936839987327270950) (lf 1315106069256880132)) (node (lf 1728707) (lf 8265105201110486532124) (lf 1728707) (lf 1728707)) (node (lf 121510733455517) (lf 828737104602660872) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 42332338626571) (lf 3244301) (lf 9002677715489687502856) (lf 42332338626571)) (node (lf 12550791339) (lf 927848738507571264) (lf 7748479285549995622450) (lf 12550791339)) (node (lf 42336231399437) (lf 8855446054063609479208) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 860285395295158292) (lf 2007269) (lf 2007269))) (node (node (lf 10537312403) (lf 3506497) (lf 7674593209172499939340) (lf 10537312403)) (node (lf 12685090965) (lf 1135043456478969976) (lf 8117504250012521594950) (lf 12685090965)) (node (lf 102158438002440724053245970) (lf 8265006138411358617658) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449731119) (lf 1004410480183771174) (lf 7449731119) (lf 7449731119))) (node (node (lf 85837127663781805736230924) (lf 3342709) (lf 7748461254658811691028) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 1008923970718318608) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108007568553853078) (lf 1008926169741606988) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 1004413779524010034) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630618117) (lf 115457138689183988937637950) (lf 1098989372571549770) (lf 4630618117)) (node (lf 100617059360903) (lf 1080956280485314600) (lf 8560226090190170095654) (lf 100617059360903)) (node (lf 127008023109831) (lf 8855220874082240544808) (lf 127008023109831) (lf 127008023109831)) (node (lf 778319) (lf 1044940126038065160) (lf 778319) (lf 778319))) (node (node (lf 11745222795) (lf 3473693) (lf 7305658325498614562824) (lf 11745222795)) (node (lf 61026184060967) (lf 116559171977292) (lf 7674728341350577111096) (lf 61026184060967)) (node (lf 100949364644900102929432590) (lf 8265006131814288850990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15503777959) (lf 1004417076045676564) (lf 15503777959) (lf 15503777959))) (node (node (lf 1761431) (lf 3375437) (lf 8117396131735627300876) (lf 1761431)) (node (lf 65424633258007) (lf 1080956277062172688) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 9298239979323086733370) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323012656) (lf 1004400584847409194) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 8117414157133615890572) (lf 3383707) (lf 8117513229723985657876) (lf 8117414157133615890572)) (node (lf 1423205656064114716) (lf 7822176177757792567324) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 51133398212635) (lf 8855401038958056620110) (lf 51133398212635) (lf 51133398212635)) (node (lf 9150697582724241866934) (lf 936849883938816056) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4765048839) (lf 2105473) (lf 1044957723190165586) (lf 4765048839)) (node (lf 57728185999399) (lf 1008901984982138926) (lf 846777889042399280) (lf 57728185999399)) (node (lf 7047012361) (lf 9297996775047603634216) (lf 7047012361) (lf 7047012361)) (node (lf 876645) (lf 860285394758287372) (lf 876645) (lf 876645))) (node (node (lf 82209907429036952849072136) (lf 3309863) (lf 8117396129536604045320) (lf 82209907429036952849072136)) (node (lf 62126769446959) (lf 1008919577168183374) (lf 7674728343549600366652) (lf 62126769446959)) (node (lf 53331750412365) (lf 9298113871936450363438) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150666052579048063144) (lf 105015306240036) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 101165137297544) (lf 3359067) (lf 7674737324360576057356) (lf 101165137297544)) (node (lf 35737953558569) (lf 1080963973643681808) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852433429) (lf 8855392024062220468288) (lf 7852433429) (lf 7852433429)) (node (lf 8255332435) (lf 1098983323848310826) (lf 8255332435) (lf 8255332435))) (node (node (lf 1269903) (lf 107215269134352) (lf 97859890708516) (lf 1269903)) (node (lf 16980091037) (lf 9150404801462079504412) (lf 16980091037) (lf 16980091037)) (node (lf 8191345281055680184474) (lf 8265123247394833252438) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284664) (lf 1098981670956818492) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 92368171745412) (lf 17249018081) (lf 6936606350433440595976) (lf 92368171745412)) (node (lf 128105521160359) (lf 1135007172595253302) (lf 936857579513495600) (lf 128105521160359)) (node (lf 99740291179273090748661770) (lf 1116985074618302504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990891) (lf 945832893937762316) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3424567) (lf 8117504215927661133832) (lf 12013723795)) (node (lf 11289920815357025861650) (lf 1135024766928781398) (lf 7453376426261984362564) (lf 11289920815357025861650)) (node (lf 6510223377) (lf 9298023804341949300790) (lf 6510223377) (lf 6510223377)) (node (lf 15772246187) (lf 122609640030244) (lf 15772246187) (lf 15772246187))) (node (node (lf 14698373275) (lf 3539297) (lf 8560036929110215540756) (lf 14698373275)) (node (lf 1581241) (lf 116553870311440) (lf 1581241) (lf 1581241)) (node (lf 990909030104334484) (lf 954876376337989708) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936103172250681428) (lf 115455096930352) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 15100813469) (lf 136352529055760) (lf 891820483057057828) (lf 15100813469)) (node (lf 96718788228421268288176160) (lf 954848888547278876) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 68725987057749) (lf 107764958093380) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 1044942878508122180) (lf 16846250203) (lf 16846250203)))))) (node (node (node (node (node (lf 286725) (lf 68727329235005) (lf 1099000917779185732) (lf 286725)) (node (lf 303139) (lf 837759151358033948) (lf 1044946171204288548) (lf 303139)) (node (lf 9445602264933595545760) (lf 1116978477548535836) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68725718556749) (lf 860268901815189512) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9597722763) (lf 9482761497348356702400) (lf 666607514057605128) (lf 9597722763)) (node (lf 127554691580040) (lf 927843788759089210) (lf 1044946171204288560) (lf 127554691580040)) (node (lf 129206509461643) (lf 7896161319033439420456) (lf 129206509461643) (lf 129206509461643)) (node (lf 8929278100447367282850) (lf 1044912086343999500) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7748434236364146507923) (lf 3359035) (lf 666609713886167052) (lf 7748434236364146507923)) (node (lf 16308986035) (lf 1117012567442522202) (lf 7748542345840383574084) (lf 16308986035)) (node (lf 15034097870) (lf 1135007169977614390) (lf 15034097870) (lf 15034097870)) (node (lf 1974501) (lf 127550328922148) (lf 1974501) (lf 1974501))) (node (node (lf 18143888187405) (lf 3211625) (lf 945837291111579668) (lf 18143888187405)) (node (lf 12953526441) (lf 136347495530512) (lf 12953526441) (lf 12953526441)) (node (lf 1761367) (lf 963886874261880908) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 127556167467056) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1597579) (lf 16980549821) (lf 936859785985917002) (lf 1597579)) (node (lf 56628540203047) (lf 1080953531236483100) (lf 7674674288259443916838) (lf 56628540203047)) (node (lf 116561454579844) (lf 9298167905236374257692) (lf 116561454579844) (lf 116561454579844)) (node (lf 139103053717661) (lf 891787499385962504) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 9887580933094851559428) (lf 3408145) (lf 846751500763168776) (lf 9887580933094851559428)) (node (lf 15771984011) (lf 1008911880586788928) (lf 7453376416366379712562) (lf 15771984011)) (node (lf 51132458639373) (lf 6863008546213539004462) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047274535) (lf 1004406080929234964) (lf 7047274535) (lf 7047274535))) (node (node (lf 14295408773) (lf 3293509) (lf 909804095509233676) (lf 14295408773)) (node (lf 134153036562610) (lf 864776894657298448) (lf 8560280156475442823248) (lf 134153036562610)) (node (lf 118211795902611) (lf 1008908577555447866) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943823) (lf 945860936248999974) (lf 16040943823) (lf 16040943823))) (node (node (lf 121506840682645) (lf 3449251) (lf 8560136008302017871892) (lf 121506840682645)) (node (lf 9224227824150620029098) (lf 1080983764853276688) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794711) (lf 1117015860944044108) (lf 794711) (lf 794711)) (node (lf 8121147447) (lf 1004423675128807474) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000343173) (lf 2105535) (lf 1004423677142073424) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 837765199141748782) (lf 936842186350526506) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 819747496258879528) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1843297) (lf 1099000913752653832) (lf 1843297) (lf 1843297))) (node (node (lf 927837190347636870) (lf 3473695) (lf 828737101985349640) (lf 927837190347636870)) (node (lf 96218744414351) (lf 119859854393420) (lf 7674737348549831868472) (lf 96218744414351)) (node (lf 131405666967751) (lf 1008901980485681198) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584161833) (lf 1004423673115541524) (lf 7584161833) (lf 7584161833))) (node (node (lf 14429905047) (lf 3457359) (lf 7674692288364302270476) (lf 14429905047)) (node (lf 101717107957927) (lf 864786790262095888) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 981890277923455040) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192074449) (lf 1004410480452206634) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 221199) (lf 95668450910254) (lf 91262686642212) (lf 221199)) (node (lf 16980091067) (lf 9150341751067296202780) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 9150593980134220103758) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121032761) (lf 1098983324787834936) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11208351879) (lf 8658034801) (lf 1044956066809110620) (lf 11208351879)) (node (lf 31338833158153) (lf 1116999921649516590) (lf 882808885621522480) (lf 31338833158153)) (node (lf 565257) (lf 8043645199630836695080) (lf 565257) (lf 565257)) (node (lf 942187) (lf 882782499154460684) (lf 942187) (lf 942187))) (node (node (lf 3422724115) (lf 3309867) (lf 8117414143935113560072) (lf 3422724115)) (node (lf 62126769446929) (lf 1008922875703066708) (lf 7453376421863937851452) (lf 62126769446929)) (node (lf 5436465169) (lf 8855446057362144362542) (lf 5436465169) (lf 5436465169)) (node (lf 1925227) (lf 107764957872164) (lf 1925227) (lf 1925227))) (node (node (lf 6107144219) (lf 3178845) (lf 8117477196528920117260) (lf 6107144219)) (node (lf 11511308769138242404392) (lf 1080966172666970128) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 121510330785989) (lf 8855401031261475225664) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662515) (lf 103360468844592) (lf 16443662515) (lf 16443662515))) (node (node (lf 1826967) (lf 116559171977232) (lf 114354578391076) (lf 1826967)) (node (lf 516151) (lf 8855274910680699322396) (lf 516151) (lf 516151)) (node (lf 53332555817045) (lf 9298167937122211463254) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615731) (lf 909834883244310596) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020102025499227422780) (lf 936857586962661446) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 85767007526940) (lf 1099005860212703268) (lf 1368227)) (node (lf 565315) (lf 8265069172313467502620) (lf 565315) (lf 565315)) (node (lf 105180088500219139439820828) (lf 74773166325768) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 11476787339) (lf 3285391) (lf 6789068426640514777096) (lf 11476787339)) (node (lf 1400875) (lf 1008913531397734458) (lf 1098992666072973360) (lf 1400875)) (node (lf 1053955576127045770) (lf 9298113868637915480104) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7047258149) (lf 105013292859412) (lf 7047258149) (lf 7047258149))) (node (node (lf 1243039678521843730) (lf 3522875) (lf 747674506507878412) (lf 1243039678521843730)) (node (lf 8929061901273685835922) (lf 1080987068958376032) (lf 8560226106682844512324) (lf 8929061901273685835922)) (node (lf 16107962577) (lf 9298113876334496874550) (lf 16107962577) (lf 16107962577)) (node (lf 1957999) (lf 860280998456541222) (lf 1957999) (lf 1957999))) (node (node (lf 51131384569877) (lf 3457393) (lf 7231925398996240449556) (lf 51131384569877)) (node (lf 1531963) (lf 1008919572671741968) (lf 1531963) (lf 1531963)) (node (lf 5839052823) (lf 1117009263874179148) (lf 5839052823) (lf 5839052823)) (node (lf 16443662549) (lf 134148203995184) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1089541) (lf 1056891) (lf 1004418179181199434) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 819747502097350696) (lf 7453367402570055188518) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 6715398561528040243240) (lf 1630279) (lf 1630279)) (node (lf 1135030266232520860) (lf 936853734980976648) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 10537246853) (lf 3178773) (lf 936823494652755976) (lf 10537246853)) (node (lf 1548459) (lf 1116998271643877440) (lf 7231970454783723536440) (lf 1548459)) (node (lf 12249052440094493409292) (lf 7084387489496965791790) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577798375) (lf 891817739512496148) (lf 16577798375) (lf 16577798375))) (node (node (lf 14295408773) (lf 3293511) (lf 1044912086343614476) (lf 14295408773)) (node (lf 134153036562580) (lf 783718697226534928) (lf 134153036562580) (lf 134153036562580)) (node (lf 133605092909203) (lf 7896134307331279798330) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 1044940128051331110) (lf 16040714415) (lf 16040714415))) (node (node (lf 121508719730837) (lf 3375485) (lf 7748515297854340235284) (lf 121508719730837)) (node (lf 1548349) (lf 1117024657037197328) (lf 1548349) (lf 1548349)) (node (lf 8120967253) (lf 1135043453861691468) (lf 8120967253) (lf 8120967253)) (node (lf 16712130775) (lf 882810542673657912) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13221666949) (lf 2056383) (lf 1098992671106433104) (lf 13221666949)) (node (lf 31338833174565) (lf 107214061273134) (lf 7674692304856976687146) (lf 31338833174565)) (node (lf 7047012421) (lf 9150404808059149271080) (lf 7047012421) (lf 7047012421)) (node (lf 123709890896033) (lf 76972189581324) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 44531361882121) (lf 3195173) (lf 909801896485978120) (lf 44531361882121)) (node (lf 1071961176664260750) (lf 131954482479180) (lf 8117504242315940200504) (lf 1071961176664260750)) (node (lf 8781650092566125297862) (lf 7822347324439237607470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789404841) (lf 1098983322371915796) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805747849) (lf 3195219) (lf 7453367388276404027404) (lf 10805747849)) (node (lf 135801968418983) (lf 1008901980485435408) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 1135012667535753280) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419314385) (lf 945849386612178986) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 86441664369572614215221262) (lf 89620666875920) (lf 891803990382395428) (lf 86441664369572614215221262)) (node (lf 12953559197) (lf 783712102170083356) (lf 12953559197) (lf 12953559197)) (node (lf 121510733373595) (lf 8265123246295321624660) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 909830485197799484) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13356032135) (lf 8657969217) (lf 1099000919389798492) (lf 13356032135)) (node (lf 57728186064937) (lf 878307492667850806) (lf 1044938474622779440) (lf 57728186064937)) (node (lf 7047094281) (lf 9298023796645367906344) (lf 7047094281) (lf 7047094281)) (node (lf 1990885) (lf 909832137485139980) (lf 1990885) (lf 1990885))) (node (node (lf 3422773267) (lf 3162419) (lf 7674728314962298044424) (lf 3422773267)) (node (lf 11216124835161333628944) (lf 1135023667417153620) (lf 8117477222917199183932) (lf 11216124835161333628944)) (node (lf 6510223437) (lf 7084387493895012302902) (lf 6510223437) (lf 6510223437)) (node (lf 2056427) (lf 108858027065380) (lf 2056427) (lf 2056427))) (node (node (lf 10537361547) (lf 3342685) (lf 8560280119092047478796) (lf 10537361547)) (node (lf 12416639145) (lf 963875879145439248) (lf 12416639145) (lf 12416639145)) (node (lf 117112149942421) (lf 9150566950839874437184) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 108858027065392) (lf 16846315699) (lf 16846315699))) (node (node (lf 4362346525) (lf 119857706909712) (lf 882803388063301668) (lf 4362346525)) (node (lf 1564855) (lf 7822284264148849655836) (lf 1564855) (lf 1564855)) (node (lf 51133398294605) (lf 9150593986731289870426) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255135803) (lf 1004417079266902084) (lf 8255135803) (lf 8255135803))))) (node (node (node (node (lf 1335429) (lf 139105067245789) (lf 945864779774967878) (lf 1335429)) (node (lf 1315106069458231330) (lf 927831143905607708) (lf 846767993437683750) (lf 1315106069458231330)) (node (lf 1614019) (lf 9150539909450900865052) (lf 1614019) (lf 1614019)) (node (lf 139103322218715) (lf 105012487651336) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 13624500363) (lf 3482023) (lf 7674512142180183867400) (lf 13624500363)) (node (lf 10994736874783047434250) (lf 105564055633984) (lf 7231952437086679138354) (lf 10994736874783047434250)) (node (lf 51132727140427) (lf 8265123222106065813544) (lf 51132727140427) (lf 51132727140427)) (node (lf 1908965) (lf 860280997248581652) (lf 1908965) (lf 1908965))) (node (node (lf 10537312403) (lf 3408193) (lf 1044912086343516172) (lf 10537312403)) (node (lf 12685041813) (lf 1117024659922944112) (lf 9003002007648207601732) (lf 12685041813)) (node (lf 50033618214931) (lf 9150593966940080570422) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449960527) (lf 860290894061338662) (lf 7449960527) (lf 7449960527))) (node (node (lf 85837127663781805736280084) (lf 3178869) (lf 7305739396888977145876) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 1080980466318344208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553951430) (lf 1080981565829988428) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641205973) (lf 882803389875388466) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630585349) (lf 1007711) (lf 1044946177043005514) (lf 4630585349)) (node (lf 127005338443943) (lf 92369916100648) (lf 7674755353052736733222) (lf 127005338443943)) (node (lf 47834057990151) (lf 7600842277067709333544) (lf 47834057990151) (lf 47834057990151)) (node (lf 794719) (lf 1004418174752014344) (lf 794719) (lf 794719))) (node (node (lf 5301739535) (lf 3326229) (lf 747672308155727880) (lf 5301739535)) (node (lf 1433647) (lf 113260637044812) (lf 9002857885863061717048) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 864786791067549742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911015) (lf 909808494965243924) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237139) (lf 3260747) (lf 7231952416195958210572) (lf 1237139)) (node (lf 65424767508531) (lf 92364077334544) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929188018558074372242) (lf 8265105217603160948794) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132323209296) (lf 105014769352746) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8560181044298291658772) (lf 8117414157133615939732)) (node (lf 68723839311901) (lf 6862945485923151052828) (lf 68723839311901) (lf 68723839311901)) (node (lf 1794139) (lf 8855392031758801862734) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 891813887665029176) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764803079) (lf 1958111) (lf 1004423677276291154) (lf 4764803079)) (node (lf 26940786663433) (lf 963877534318641198) (lf 882803388063301680) (lf 26940786663433)) (node (lf 5436399625) (lf 7822257249148155150376) (lf 5436399625) (lf 5436399625)) (node (lf 9445746397716005126304) (lf 765688908842614796) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 82209907356971112272592904) (lf 3326245) (lf 7231952413996934955016) (lf 82209907356971112272592904)) (node (lf 26941189333009) (lf 954876383787122766) (lf 8560280143281303289912) (lf 26941189333009)) (node (lf 8781650092016033906830) (lf 8265096203806836424750) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136904835899561) (lf 93464864047140) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 828750302433935496) (lf 3342675) (lf 8560172032700990390284) (lf 828750302433935496)) (node (lf 9076653869361651826838) (lf 864791188308672528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820693) (lf 7896161332227578953792) (lf 6241820693) (lf 6241820693)) (node (lf 7852679251) (lf 1044940128319766570) (lf 7852679251) (lf 7852679251))) (node (node (lf 1564833) (lf 100066497314832) (lf 1044926379994693668) (lf 1564833)) (node (lf 139101174472861) (lf 7084369465202851627036) (lf 139101174472861) (lf 139101174472861)) (node (lf 138003407855771) (lf 9298167936022699835476) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185273) (lf 1044940129527726140) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9740061023700435124228) (lf 17249050849) (lf 5460866824533992112136) (lf 9740061023700435124228)) (node (lf 89464347826477860678582280) (lf 954870335600754742) (lf 990899676335603760) (lf 89464347826477860678582280)) (node (lf 50032947060747) (lf 981877083783921704) (lf 50032947060747) (lf 50032947060747)) (node (lf 1990887) (lf 936825694683004940) (lf 1990887) (lf 1990887))) (node (node (lf 10403094675) (lf 3326259) (lf 8560181037701221892104) (lf 10403094675)) (node (lf 11289668611578869858322) (lf 1080981569252753494) (lf 9002956967253887303740) (lf 11289668611578869858322)) (node (lf 53331750395921) (lf 7822284278442500816950) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943787) (lf 114355585286180) (lf 16040943787) (lf 16040943787))) (node (node (lf 14698111123) (lf 3473761) (lf 828743699055018004) (lf 14698111123)) (node (lf 12416639145) (lf 1116998268757737488) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206549) (lf 9150666030031676768320) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867093) (lf 114362027737136) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6510092321) (lf 131952334995472) (lf 936852081955274788) (lf 6510092321)) (node (lf 70922862534705) (lf 9150449837458353291292) (lf 70922862534705) (lf 70922862534705)) (node (lf 51133398229021) (lf 105013293342740) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 990899682979577924) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1335431) (lf 141304224719069) (lf 1044943978019749958) (lf 1335431)) (node (lf 1368103) (lf 981874339434151964) (lf 990883183661023270) (lf 1368103)) (node (lf 1613893) (lf 9150548916650155622428) (lf 1613893) (lf 1613893)) (node (lf 139103053766813) (lf 882810539452432392) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 42333143932939) (lf 3260685) (lf 747672307484622856) (lf 42333143932939)) (node (lf 11745452171) (lf 954870336271843392) (lf 7305793456577180106802) (lf 11745452171)) (node (lf 51132458688525) (lf 9150593959243499175976) (lf 51132458688525) (lf 51132458688525)) (node (lf 1876165) (lf 801722103908155412) (lf 1876165) (lf 1876165))) (node (node (lf 10537312389) (lf 3522881) (lf 8560036924712169029644) (lf 10537312389)) (node (lf 16443220153) (lf 1135043458626453624) (lf 8560226107782356140102) (lf 16443220153)) (node (lf 102158438020455122562727954) (lf 8855301948771138011194) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194347) (lf 891817740720455718) (lf 16175194347) (lf 16175194347))) (node (node (lf 86322065875085) (lf 3252619) (lf 8117396136133673811988) (lf 86322065875085)) (node (lf 138001260109995) (lf 1080981565829988368) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798001593970114710) (lf 1080983764853276748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 936853737799548978) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483200005) (lf 2105595) (lf 1098989367538212938) (lf 2483200005)) (node (lf 127005875364007) (lf 1116985077504344104) (lf 8560280133385698639910) (lf 127005875364007)) (node (lf 118211393151111) (lf 9150368779262130241576) (lf 118211393151111) (lf 118211393151111)) (node (lf 1843423) (lf 1044909887320743944) (lf 1843423) (lf 1843423))) (node (node (lf 13892706443) (lf 3490077) (lf 7674593206973476683784) (lf 13892706443)) (node (lf 25841409253391) (lf 116561319460940) (lf 7748515317645549535288) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 8855301942174068244526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9076870068535266164902) (lf 945860935041040404) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282159251) (lf 3457357) (lf 8560117989505461846028) (lf 12282159251)) (node (lf 65424633159703) (lf 1116985074618007568) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820755) (lf 9298276008120105762874) (lf 6241820755) (lf 6241820755)) (node (lf 111225898279995991730552880) (lf 860288695306485802) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 270363) (lf 3473791) (lf 9002956945263654748180) (lf 270363)) (node (lf 1423205656265465884) (lf 7895963154052764991516) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 104576584825608357357961290) (lf 9150548944137946316878) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039929) (lf 945860937456959544) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9597689991) (lf 8658067577) (lf 1098993770618060882) (lf 9597689991)) (node (lf 57727112241161) (lf 1008913530592428078) (lf 882806686598234160) (lf 57727112241161)) (node (lf 663621) (lf 864783492532666408) (lf 663621) (lf 663621)) (node (lf 942181) (lf 860288693293219852) (lf 942181) (lf 942181))) (node (node (lf 82209907429036952849055752) (lf 3424553) (lf 8560117987306438590472) (lf 82209907429036952849055752)) (node (lf 62125695688721) (lf 1080977171206242382) (lf 7748515319844572790844) (lf 62125695688721)) (node (lf 62127843434573) (lf 8265105211006091182126) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080992019110461608) (lf 97862910623780) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 101165808402568) (lf 3391835) (lf 7748524300655548481548) (lf 101165808402568)) (node (lf 66524816023607) (lf 1116992771199516688) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327672045637) (lf 9150539929242110165056) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 1098971775352168490) (lf 7718199347) (lf 7718199347))) (node (node (lf 1564827) (lf 10939367440) (lf 101158828245028) (lf 1564827)) (node (lf 16980091037) (lf 7084387479601361141788) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 8855419057754612645974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 891820491177246788) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1138699) (lf 17249018049) (lf 7231754255613330292744) (lf 1138699)) (node (lf 128104447402121) (lf 864793393975787578) (lf 990900775847247920) (lf 128104447402121)) (node (lf 99740291233316286277107722) (lf 1134999473396219944) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925315) (lf 990896930777956364) (lf 1925315) (lf 1925315))) (node (node (lf 14161207443) (lf 3506487) (lf 8560226073697495678984) (lf 14161207443)) (node (lf 12550856883) (lf 1008926174237950042) (lf 7674737355146901635140) (lf 12550856883)) (node (lf 7583965201) (lf 954863182198439990) (lf 7583965201) (lf 7583965201)) (node (lf 16980517099) (lf 120959097602084) (lf 16980517099) (lf 16980517099))) (node (node (lf 8043618171440365453450) (lf 3162467) (lf 828743699055116308) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 117653516156944) (lf 16711688377) (lf 16711688377)) (node (lf 1098999269653364884) (lf 963883575726948428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724918087124272316500) (lf 122609640030256) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1581217) (lf 138549404860432) (lf 936856480001851428) (lf 1581217)) (node (lf 96718788228421268019740704) (lf 963856087936237596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332555767837) (lf 127556167467103) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 1044942872669577284) (lf 16846250171) (lf 16846250171)))))))
set_option maxRecDepth 524288 in
private def p36582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1112220c4190881110e20c8442891f106c24744918836124229cc41d0a71165e32185968b33190c2cc440587d61012201c3eb0805195631f86548bc719042f145df8c82177a2eec6410bb9178632085e0a683106c9a046538c7e194a328c63f0ca1195e31f865688931064224544986f25122a12c41d28494f9e0fd93e6a6fb190c9be538f87de4e3aa2cc04d26b5261e0278986a8af1c943a8545580ce09124d3c9970efd0b3e12082470d6e0b3a462c8c5039d237e4d388de91fb269c47e545380ce07aa9b4d36905f551463bf89271335513e45a899aa6df05ec9b7444980de1af4224544d84261fdc3f8830ea897030405e802ca8930fbc3d8813b06a949b63108654a3134624936818b22594cee0bc933aa88f150c2ae8559235d51163fa861f105914de20e8536a88707bc1d88165032d510634b86e0a87f07c44be819711832484460509982d61fbc28985c2a1231fdc1d3442b809210aa841c6b30dc11c7e390871f0d0d41f61f7813b06a126964d389a4a0ef41f4841818f032241da841d0990316420a83ed09120fa0634873543da36a151498a45378ee214daa1dc41d082e1602a1cc16f015a06caa1bc6432692509c3db859ca86b08040ad4537820a14daa19c63f040221dc32a43a987da0ea2a18c1d103b6055aa17c2010ca923a648988e8a85b507c0fc81db036d50ae07d8538a853508ca13c063048d509632086430a65508e35d86b710b5508614e83a685f7083417d541f83f2055aa0ec2df198134ce60b8d330762357aa0dc41d01f614daa0cc7f70751505e6a68c07076234aa203c879080d505620e8536a827083c3598242a8230fac0ff83d1080d4d7605a83e70e2a21b428093b30e7e23ae9ae88eaa81f02d416243ab87da0eaaa06c3ed0fee0eaaa05c17103710b461f882d0a8130b34a03c72d0e521a1aa02c20b01020a62205c88508154c2625284a309324c22a01c849107e1f82a00c13d0b354ffe0e881db02b14ff610580850531249e4b88926a7f707440ed815ea7f303a401f855127ef4dfc9fad379022122d64b888b4a7e724a445bc913116d4fc633a867710054d2635e9348a7df0fac4428203080d225e280886d0e2a225a9f6c885040610229f5c71507d20b7c05a82c2a7d326c44d9898ca7cf0f5c43c8408a7cb21941fd53e38c6e21b4280864aa66302b4998806700594f863ac855d01ce044417d93df91de22ba9eec7f310e6216a9edc4190c8a190c2244659910a19629ecc7cf0fae216a9ebc55d02214f560428296a7a70a7c150849091df26ac47753d185b20b8c5a346598c7e080c32c53cf84c6095c8e653cda3c6094490c41618d0e1e14386415d82ba074c0b053cb820a14ea1a0c3e706814eae1f1886d27564ecc48a93c9937a23aa9e3c6370c9606549e2c975117726cc45d53c3827a057a9e0d35d12851fce3f987f10d0d4efe8f3921d04a24342122c20f04894ef6046848ea693083c9a453bb87d6102a9dcc1c701b54ede0b385c4a76b1c5416c873ea7671c5411082c489a7191406284d2a763023424853af8df21a1a9d4c63703ee4ea432593ad923a25e64bd8978a7570f9c1ae93a983ee0ffa9d3c7ef02d60e5a9d2c3ed0ffe1c7c42d53a38c7e188c32a4429809e10a29d0c793105906f6101840a837706ec0e881bca73f1594073811284371a3c10d4899919e1f8e4d688988fbf1f8c42087dea73b099410c539b8ce219ac22253998a7a044210ec207007608729cbc18102254e56103821ca72707fc0ad539183f2056a9c7c7bb028e0d52499c9331356248a9c6c18d01554e2e013801308514e260439387829e05240f553858d2201042b28422a7071d243a1885aa70315440748112a6ff1a4c10e537d8f76051c2cd537b82264de646988b3931222ca9bbc9331356226a9bac7cb0fa2216a9b9c04d08514dc639282d0a6df1fd42ef536d8c7e19629b5c41b0dfa025c24740f581ee03d40f5536991de26ac4cb5367882e1a7c21444d38e5e134a9b2c3f1059d4d8e322872f09ad4cc60cf81a5015a07ac07a820f016200b40cf81a5266124be32284d291bb23744b8892ea6bb26f44c5492b935624ca445c88b1255001e00380010d4e08ba49fc991127d261e20b935c91c326ac4704953827a07aa447c88f12a522364468986925b22344965361926a267c4a848db91b626b4478535f935a236a9aec6a10af210b29adc4170d3610a2165c3f1059524e620b84289127224c49c535991b626b447148d993562362472c99f11c94d5e4bb88a9932222a29aac141028a00b29a9c143027e00b29a8c139026e00b2204c3eb08114d3e3fa81730bbd4d3605a82db01b94d2e34b8750a69301bc1235347920e26f44d743fd87c60ff29a2c71509ea21b431c81f50c96225e4bb8897131e1cf2965d345258212749655345893e129c95d534383f204ec0af534182de05cc248533f83aa07740dc533d88d64b8a10cc20704314cee423883f05460eaa531c847107e05c41d449f993aa2ab44ee82df149527564ea8a6305b627e299cc2dd05ce2d1299bd33709e213ec2728d82a66f4cd46d284fd17094cd627784f309b62e3a4eac2dd05ce2752999c067266301ac0f5532f85ba0b9c5a951bd809a10b2882c5410aa646f283cd079265e00c401a9104a65f41e4843803b20ed41e60198039007e41e2996c1f707f5) (ReplayFast.packedGroup 6 0x11d4a8cc71d0975545e3b5885aaa2b07eca89c8830811544644688cea6834d0426b54f982e253e2449c8931191543ea8784a7093e49caa87d277093a4a12a86c1f902bd542e29185df1092166aa84c8cd2729541e05a871527c9541614e94bb03ba5032a81c16507620662a80c3b710ca0ff2a2ec1ed29fa0ed4a2e54ff816a0b6c06d54fd8c0a218c32554fb853a20fc42183ab03ba52ea44bc2df112d53e614e94f7a976212c1d554f58fda0e62a79c8810cad53c6350842c92a7190c4a954ef90ca53aaa76c8830ea153ae1fe94e9901e266448b54e7823e045c01654e584660d5c0f19370a9c725244c154e1910a5332a6fc0b3038e1d02a6ec523280101360268426a9b7071ca5e54d991ae24a2a6bc6170ca953563f784750b89534e9a98356a9a302ec25e54cf9002178aa66c1ff29970e1c9dd54c98e0e1a1aa2ec7ed0c0a218ca2e54c78a020b9ca4154c582760d52a3fc71328fd530e05b84bd08ba1cfaa60c2db016a52f2a5fc04b016152f61fe948b01b552ee14e9364a97322ec46254b7901e52d646089b8a967094406a54b182d61712a57c1d503c60562a56c13b06ad52ae0318244a953517432553b9a7720662a53c6b30489529634f8424a94707f43128656a9431ac4267549f83fa4db2a4ec1730bc1526e29185daa93301d406e54978d7a111aa4ac1f9024606d2a49c17d100217823a0c399051e4d9239dc74110621ceaa48c1f10c95523e0f7948d90de0ff2a45c8ab123952263129470a90f21c41fe5485831a462aa41c87107fa4eb69d6864aa90304ec0ad547f816e12eaa3ec98f0e7d51ee93b84a3225951e60cc93c50c9551de3fa85e0a8eb10c425e5473923e2652a38c1fd0ca951be030807c92f3192c4bc8992a8db4f8406e546b92862292a34c72526c9519e3979364a8cb1a6c212546381ba4f8439f5461915222f2a2fc1e302bd5176407899912e950f612f91ea88170fac2055437817e07aaa14c11b02b550860fd93ba80c3017c03081eaa81f07fc9dd54098212055a9fcc1cf13054f9606d873d27c322b44ca49b18fd626c29ebc0b701b94f563918750a7a7478c34891eca7a31c9416653cf921e25f2998c04b2661058634e8160a68b17a49a242cf841e0b3a9e6c3f128114f1e1079428a76f08349f053b383e24f1a9c4c08927114eae1079436a753511ca1e535d85ca4d729d0d3cf27994e7e01993d6a73b0b8c9d5537f85b24eca9a6c3e3275149b631f926ca13318e484c532d87d2503a4e1c3f12841270617293d0937f0f8c9f249bd840e4fe24ddc6eb27a926ce20d93d2936318e49db41bd910206f24d6c03f26fd26ae34993948437081c10d499f80824e7a4c8c04500f925ee43993a092e31a3c9ce42f7841a0bda10ac20704290ffe1f183fe85870fa4161429584160a5214cc20b05310a6e105829a852f082c14b4481882612024b1c1f32699192e31b864a86870f9c1a14231841208c2116c209045908be104822e8457082411542c587d20b1223ec41308f90d161f38344842f081c10b429384160a4a17ec20d05f90be610682f892430f8c99643fb87c60fea1fcc3e307f1108e20784228a3b105428e443b882210ea28cc4150a31148620a85208a37105428d45c18c7217022e2c6390b8912ee31e84ba8b7f18e42df48c39242230a48fc921123d243e490890e9203248448048ad924222b20e7c97b039d22fe4bd88be929325ec4a4491392f6258a455c97b1155003e489800e91af244c46b48a39226228a47bc91311ed22464b8889092db25c44b6495b92e2256a450c971114125564b88954931f26444c749479322251a4ccc9b31361257e4d9895e921326cc4844981937a260244ac9bd112925764de895c928726f44a14907937a241a47cc9bd11f126264c4899892d726244b5495993122562488c989122124164c4890492d3267c4b44935933e24d2476c99f11d922764cf889c920726b4481497f935625fa444c9ab111125364d5894c907b26fc41e4985938620f24c1c9c1107926064dd883c8cd32604334497f92fe19a2465c9850cd123264c18668839f23240e748c7918e073a461c8cb039d225646181ce801f225400748919122003a444c889001d516e027857508590e5e1f2839687330f941cc45c38c72170a25cc63d097112fe31e84be896f18f425b44bd8c7a12f223dc41308f511fe209847e8a3f105428f51058ab644129b7c64126dd42461f690908857105c215440787d6101a205c203081550be31f942ea84f083ca1351bd882e46f2a00c643280150661f69418a8571074a15541186fa50429f1c1f527c54ff637593fca7971dc49e553b188364ec29c2c40f27094e8e0fe93a2a73701949cd53a787ca4e9a9dec41b277910a620b8428a6e7105c9b9537187e24dc29a7c61f269d0b361f882cc85a70fc416944d78c8a135a2edc6410bb5109e20b8426885b105c2164425882e1092249c41b0925123620d848c8917106c24544d18c8a1342267c645099d135632284d486a70fbc1a9435787de0d5a1acc3ef06b114ce20e8532875b0fb41d643a787da0e9a1d2c3ed0749091e10782468487083c1214249841e092229dc41d0a7514d620e85348483083c12044478832111a2cfc6430b3d1676321859c8b37190c2cd435187de0d421aac3ef06a90c3e109830e8557084415544458832)) (q (ReplayFast.packedGroup 6 0x58de795884703ae0fac5f78bf90ada19547938bf30bd6147ab1ac1d703be0facb13857317de0f640d956339da6587c3498f330d2a3c6434496092c663cac2b98424ac6706340c78e5105663c5ab18d61f0a7a3b4c34a8f190d121092b15d5ef02b158a62ab8f2aac3f3b4cb04803f272a235446989112c3e3ccc34c96292c4658acb1883bf07b63c5ab18c53d104e3c5c0c58e51237a58be2ad8f18ac4722d4b115629900a58a4b15d61f1e661a647699609007e4e54469890511aa22d4b12853d0ab63c6408591bd2c5558b63b287a0ac57394429e86992c123b4c0c58f17063e3c542a2855b1e4e3c643b287a10f7e0dac13395e51c2158a67699609007e4e5446a88b52c4a0442b13c5732379582e3ac960b1e25588eb11962581d2039c793961d1e25587e7699609007e4e5446a88b52c3e3c4c073855d2c473b4cb10c03f0221587e76996092c3a26f4793561d87da0fbcb0dc1050ee20c3ab0cc6f10e19584634d95eeac170fb41f787530eae0c3c0828f26ac133a54b08960906463ccc7698693063a3c549ca88d3120a582c788826106d5582eb0483231e660c743e28f14ac133b4c1f683ef2c123c4c189831b01f23c54799830f0d261d4cb059611272a234c4c496178f8a1dfab08ced3005e010c9ad8f18ac170fb41f780f9061e1dc4793831b0a863ccab04cf172c220bc476983ed07e20fac34b960b05621bcc7288f11055600ec03f80971e465824b0a88d51142054c19389871e3212740558191076a3cac4128d4eac2b3b4c9ca82150d26098479983211e2958261f683eb1a32127c24e96091e55582e78b9611008e3b4c7878391056a582c9ad8f190d2a010c9ca88cd11a623844888299077201fc0c080b0ac170e4434b8ed307da0fac32e86670dce1bac791808d1a321244b0a93950086582ab0ac8cd11a623bc48882fd07720eec079860d1e4e171c79556119e223b4c70883eb04c6585472880cd2c222cd2b0aced31c2200d4131821511a6244446688e11e2e012c1588f0f07220ee49fe81811e46584e04680b0ac230e04141560f9e2e0fd4788560d8222513c3bf560b92723c62b04d45b1e31581e04080aaac0b0e4417e5603913a2342b00c03f02224de410d55ff807e57f60889379043157ee42388550fc157e63588446abef1d7c079851cabeb4e54af9c77f2be3262446955ef809224e2af6c6a1085557ae3ac877eabd3099478855e784c63c42af2c69b0855578e3b2942aabc304a40ad55df87de0fc4aeec063048154de2819536abb70f943f68980abb321bc0f982e729795366a6c8218abaf084410782ccabab220ca6655178ede545aae9c7ed101d574618481070eca0caaaa9c02d2896554aae7c03f04294d1616f9344ab9b028c0f68198ab971a849b955c9a6ca0b4415082370d0d571e100813d0caa21042ce55c58e2a13fc16f873eab874db40ea892eab831bcc38655bf83b6178aa8cc0bb2a3156f609e8158ab7707fc201489991320862adcc8730f261f72adbc87d0fb956d643e9470ab67522c1ff55b182ca1fb41cb55af87965032ad6c8630bd6192aad5c5e908ea137499255a990fa567e284936c88130f4c20443898712567aad3c6050331569630694b6ab47099c8f555a186fe567e43f93baab3b5674acf91f504c6498aacfc27104d6477aaced0c721be099485254b7876a52da9a9d353005a0c041aa559ba6aa1672accc66d0db5565e0a3859eab2b040c07f81eaab27180430185e9184956462918596ab1f531409d831702b5563630086030bf63062ac5c3cd081156261bd88432775561e0b883c5036556160fe86230ca5560e1f6817103d54d2e41f87fb0ffe4d2c343558187024f0aabfc72f018a1352aafc1352abd0e661cc89099212245aa43c1f7290d52c63f794b08dcb07b443080a32a0d1b8e371866b0dc94ee60f688ab117e4ee2abec0a303da13dca7e957ba6ae036aa97c1712a5d26ce3979467018a0b444d98235046e111c26b553990da07d4a9c48ff826a1ea40e788ff068155e6060823d05a1049e08d81270059231e46380daaaef148c2cd55758a12558e3979562aae70b2c0f18358aae3221432a556f8fd6203aab6d555032d55ae4a38976a8170f24a0553a7920e4e9aab4c1470b3924061a08901130952a643194a8aacf512c1685565883a106c2ee54df8e1e537aab1c0c505a155860b881b6aabf1ea41a05429a852057c0ae812726a150a603c807b26a250a4016555d9186252aaadc17703d5556641f88430bc207744975557a96a0662aaac8bf121952de0b287ed296e0662aa9c29f26c9224e25e84bb0d4a224c23f54fb878253eaa33c0c528cd554610f86c1051553ce0fe94f2aa9f011c030802caa9b0124213554b8d72111a489c91302ce1fac0e7858d0b855526320817303d5551e2bc842caa8b05cc30c81b8a90707dca415543a1fe42bc12990beaa83192c9ab94feaa7f257c4ba553d87fa0664a9dc8bf123954e638980b727c9528e43b94a2aa6f22049b655358e4653b2a7dd4fb053a10240e881d529ed54ce42594baaa63045c0d9548990ee5222a97c29d281953d60b294f4aa5b05b40b7802caa5704f42ce54f5876a53d2463c8a9118d54a64af8944aa4f1b1c03a9462aa4b07e409193ff0365548e21784bcaa4321941d994bcaa3f44b4891849b224d54763d9885aaa37) (q (ReplayFast.packedGroup 6 0xaaa3f1c7e3119e0852b39c0e907da0fbcb0e830f0ece417ab38c0e701d23b74b0e8ef8acdf02040418f432c823f92b36c3ef07e2504c13e827f2ccd59ae15a86f3055559a64159618accf07940eb815eaccb1d2c36d5663acc61a3c3468ee6acc73ff434a8f049e5719d43864f11830a3cac788566187b61c32b2fc88d0d95597634e87a12cb719f4386565987da0fbcb2bc0f9061d595617382df1971594e1ae8d0caca31bc49de564f8a9e15942b08ef91e163bfc3b2964d8d3a592e41287a0ac93156c74756478eca03ec2b89414aa235444365564387da0fbc1f8824104860074b144f11ac863c447fe564581160aaa788cf11203f113480f56439e22119422c8fdeac830fb41f8963f8dfa025c1554f2b830a3cac34d83f107de19ac12480631e2258fc22d8471203d58fe71284591c7958f645a8112ac770b9c16f8cb6ac730054216563796d62d2416e8b84ac6719d424756318b723002b17c011127158a633b830eac2b07940eb8159009e58542164f2b9e5624e278cc68b1e31589e0738110ac2b07940eb812902b1583e31e80bb039d3cce45981109e57013c0248f169e471a3c07395fc9e331d646fd4f1783ca075c0ac4f1591222352789c30f06553c461f783f11e1f1af403782489da73b4c3e387c520e13b4e7e187c11f8d3a5600d82489ca31bc49d846898d3610a20c2c6891d2a061478c8e118d3e10a20d5c01b016106167088f2b0d123a540c28ed3109e0fb40ef83f10086583c253849b1ca23c8c378804b011a4ec415585df1e1e58747898f112c2a234c48880b1030206ac78b83f507223c541de8321100e3ccab07ce111e561a2474a81852c4e157cb0756279da6588e02186951e5f108c792c92911ae4e52708ce111e4a3cbc22f8f189e5f1a242ba8e949e3f54ec0cb4e118d123a54b118f2f28b63c64708844d1e3d38463448e952c463cbca2d8f192c4e01942338e10ac4f588c79786891d2a516c78c81852c4e1564b07cf3306420c8cb078f14ac4f588c79786b1088e161c3448e951da6516c78c80430d2a4e5446a895b0d2e1d2c36d850f0f7e191c2da545b8d36516ab12c08311aa228405556238d123a542328f190aeb013c2ba8426ac17209419355e9809e109a344c6892c1657a2b0fc065088d582e344853d0ab63c64b04c6a10849579e04180aa8d135894769803f27ea1a22793c8b502212f7e3a982fc8d133b4c01f93950d121a5478c95ef1c223b4caf395ce8ef71a84af742bba7ea4e520c2c1851e2e0acc76996091e5e1a3c3bd803f272a235445a96251e4e044cb148f270ef65894769803f2c123cbc347939511aa22d408982bb1e322f7caf4c55d1e653c9e15d8f191ca23b4cb048f2f0d1e1dec01f939511a626240c68f2b17be3cccb058dfb8f8215743bf4bdf830a3c5c3bd831f0d4215cc215961e857739440c28f171da65824797868f0ef600fc9ca88d5124e0fac788826505764e14799831f050a317a15dc1851e2e0f6415d96091e5e3b4c788826507b61a3c3bd803f272a234447688d31312127479186f101460bbc399870d0d3a3cccb0585650d861dfa15dd6091e5e3b4c7888265030a3c5c347877b007e4e5446a88b52c4a0fac0898bb90aca0a1418f8f32830b3b4cb048f2f0d1e1dec01f939511aa228445a962502120fb40eb81df07e20fac1d781851e660aec7898dfb1ca206cc0c58bdf02260e4429e8f0f0de60aac009807f012e02ac34e8f23085a58da6fdc2bb1e2637ec1c882b11e1d37ee3bd82bb1e2606147998ed32c123cbc347803f272a234c48888cd11de58941f683eb05fa0ee43af818f1e4e3cac2b481892c5e346a15dd61d1e4e0aec76996091e5e1a3c3bd803f272a235445a96251ca2062c08542bb830a3ccc76996091e5e1a3c3bd803f272a235445a96250576044c2a7854b1e32062479542bb830a3ccc76996091e5e1a3c3bd803f272a23540c78f2b2c46153c78c81898d42589a0c2c3af1da65824797868f0ef600fc9ca88d31312235445a88cd129a58940848dfb07da0f841f783f107d61dccb05832f065a0d6c178961d1e4e4e042a8851d031606140c487811ca20ed46778caf056223fc78782bb1e211deeb048f2f1d2a58c41908f330f823b4cb048f2f0d1e57a4125821711a6262446a88a11d2a58c41c183211e66582c1898f13063a3c5c1f683f107d634843bd877f07220ed429e8f0f17ee1bcc158812b084e0aac7288f1900fe025c01d80ab093a3c8aaf4ce952c620c84799960b06263c4c18e8f171da65824797868f07da0fc41f596332bd2085c62988d511a60e4445089891e1e1dec3bf86f305620ed429e82ab1ca2004c03f80970076109c0558f232c6f127478c55e9ac123cbcaf48ed2ac6b234c4c4877aac670c843e08f32ac6358247978f150f8e58c476996091e5e3c5413483ed07d658d46295631ac660c6c7898f151da6582479782690d1e085c1918f17119e22341f583911e1e0844b1887950f121e64b1a8a352c6e31ac36587010d461a1ab1bc7332b8158d6b048284ac633b4cb048f2f1e2a09a41f59630ac673b4cb048f2f1e2a09a4423885507d63ccc3ed87c32c630a14636561f821207940eb8156ac135824b128ed3007e04241f5961f0cbe1a2434a86931e323cccb189633022622bc4a696352c722fbc3cf9636ac73075c0ef94590369) (ReplayFast.packedGroup 6 0xec45ed4ea382125a22334c22d0cca0bea176c35b05660c92065c0cb05da3c2c18d83152d0d0bb60658e4d05da0c267008ed485db032cb0e8ef90eae0bb47268ee70a9a0c24b2c8e8f07da0fbc18780e1003a01043348e511c6716dc28f8df792ae23fe45b81108cd33be42a6875711fe1dfc3df840f030a082477886eb1bee249433493850d461a9c24a8f052c263bd26fbc0411e6523fe2a68757081e06141048997131223844a6851d0a3e161c2db8df727623bc447f89ba9bef061410486e70cea19a422386ab1dd90c26b0e8ef90a9a1d5c33e903d1daa38cc1848781132e253428f85b727623bc404286eb1bed0c26b0e8ef90a9a19f481e8ed506121a0c0c283ed07e23b6415982b91dc6201c77f8ea3010a3bc47288eb507660edc658861d17953ad61f683f107d632bc65c83b50c3a2f32751c1850572103c109820907da0fc41f58ea3195e0ed45e681ad015a02bc747802d0082044c0298889115d3a8e0c282b907ea0ecc1db8ee105260c4c4738e8f116a01040894e33ac3a59c47478313062e3b84771867d207a3b5477c854d1f223b626fbc8e1207a3b540c2829711ff0ae476c466191b208ba176c0cb05da1a4477342ed819658741f683ef1dce3c2c3b3830f0636038477c8e8f0a9e0104346865f0cc2061410483ed07de1d9c187801d1e0a39347008ed5022222bc4a6851d0a3e161c2db8e511de20214444805d2bf23bb2065d61d030a032c34a86931fe2400c18a831b1f5e3aa4127803f2cca573c46a88b501e3151408840cbac3a0614b3f8f3f1f5a010c0658e7b1c9203a42a780f11d160c54b398e5e81e33eb479f967f01963924b0e8e7b00863efc0c2824d1cb1032eb0e8185019603c482c82ed11fe09347c348ff80863efa176d61d20b2153c0748043030a41c418a96731f8503c60c280f10f7e37dc47f824d05da0c547c648ff8ab623fa6fbc0432c3a0fb41f785651bee086446a88d3116a26243bf8753061e03849cb84769bef010c0c28209049a51144d640f1ac3a03c429e854f0ac2159482f90530d321d9cb2540f181e237dc3b982b3065d37de17688ff80865994afe4477802a008c05842ed9eba0612078c04301e2599415d40f1808658741f683ef01e21d4c3ab830f002a038400e82ed049657f2176c043030a0444459807d11a638cc128821881e3010cb0e818501e20c44176824d137a3dea176c3ed07d608647df88d511a63f4c45a8989022a1e041da83b718a503c6021961d04960a047df8e3308c6114482090150d62584a065c043081e58740c2820907da0fbc7648ebf2d123a8c18a8ecf0a9a1d5c065830f002a038400e80f104960a0410c8e07119a235402a894d1112249c28f84230b6e11dc7288eb481e307940eb807d02b1032eb0e8ebf2d123a8c18a8ecf0eae1534178818507e20fac33e903d1d2e032c2c08e99049a0ae461c8cb916961b641738cd881973a6433e903d1d2e19bc33b8ea31bee010c0c2820907c2093415c8219119a234447088d9129a23b44dd8eb527621b6c37085b70e660a0428f851920d60bb4703800901e207cc06588ff04555a261ad968783ca075c0ad56859c023a5ab39c24f2bf959960709672ac8b0ed46774fbf9f7e0862b09c6972cc951167df8f7a9f5b3cfcb3f8ffd1cca3eb47544fdb849a3da27dfc55101d24fd27d6c03f2c3a3fc4074818507da0fbc7b4824d0432235445a8fad1e86022c81e867d061e005405881810a8a044a7d6c1851ed2093401f961d1fe2086446688e104120ae44dd8fe5137a023420d8f692c3a084c42783ed03be0fbc1f883eb20060c6434c8767062a3f241878faf1ca21bc400a83f50bbe1a1c0588c33104a1b4430e87a09e7f59fc0c2831b2cb219f43378313062e3cfc7328faf0096093c10b88cd11a223844768f69207a3d0c7e481850412211c15c83f5137641ac7f287331ca20234386944501613cfe189818500863cfc4ce88d704323d76126824f1ec53cfe18996590ea60c6cb0e8f3f1cf63a2c72f854d2c2d3cfe18b83132cb219bc33e86770636587417896851f7e1efc81e8f5d1f5a1f1479f4fad9fb61f147d64fdb8ea61e040258043030a08244d58807119a23847ed82b91f2226ec7e08fb9035a584a7edc7c51ec53e460c283f107d60fd415c812919713d76021818520e23e447ed8f5d049e086446888ed0db61ccc7c683f520d70ae4175503d87da0fc4b224fbfac3a0c6cb428043062e0c4cb2c867d0ea6061442781df1f7e093c10c88d5124e108c3bf8fdb2d0e177c83593b1093640f2b43c1ad02520fb4423885507d61f7469956858ab2150482f4fbf862659643a982f11f223efc3bf5683830a087c1414fbf862658741788f910a9a3efab40c7c30efd59fe232818504a6085c73288cd11a2233c47088d911da2234b3f8e1f008a061435382531c023d0cb4086cb1ed206143538253057208bc175822d00a60d7c03e83811f5d5a067008f43030a1a9c12982090e663da439a82b91fd608bc4dd805d1fca3f7c2608508acff233446c8e65030a1a9c1298055045e3804b3ecf432cf70ae47b44e0187da0fc43799644806f16e423f40319c0200dc0188e649c03387c01e8e00acf33954b208e6eacef03a40884fc788b611b48074f919f8e0c6c7c8566d87da0fc4b354f1188a2118c8074185830a59b478856758cfa)))) (q (q (ReplayFast.packedGroup 6 0x126c24a8e7f1cea1a7441286f30e1a1d2c65a40ef8a7a15c42bb84231cf639fc3af80f309360bf41c8967880b303ac06580590a7a03bc0218695052a0cb41568e5d1c9239840739395119a235446b88ef116a044c0c782271cfe0bf42b4875f1cf50ab60218695272a235445a82ad064a0ef42328467089a3b247038eaf05020f860328990877b14f4b1342ad8d2a010c29e81e510aa0fac74e8f93272a235446988b5124e2444211879b0f3e0ab41de818f076a0ec47d28d7b0ad2166c2d58d6a877b3a7429e8114855b3e4c74e853d07da211c0eb81df055a044c1de80e91f4615a40db8fa50caa18045f242ad8a7a063c7d285692cee3e8a14ac0ef00b203ac06582950d2a010c159853d030a39747248e5f01ce59ca14ac0eb01de016429e80cb056639741f08e4881df016429e80eb019606147ca8e651d5203bc1998faf052a0ab401f80cb11e23e52156c693063e400a14acf95030a3aa407780e7007e3f2415693950cba197c7008f430722573c17e822111e6239414a42ad9f2a3aa4073803f0a7a4fd2077c1851fb6039c01f8669200603bc7e4821501ce14f446688d511de22d417d81130ebe063c7f885691fed03be01f80e7030a0ab4116405981de016467746698d261d6410c82fb11de2332116c669119a086432f865b05f6236c116466991b223bc33442ad855a59f2677c2b31cc9103e18f815a80b303bc07582b31c92032c72e8059055e395202cc0e71bea1a54021840f0ab6016472f83e1863e33bc7454059830a08241f683e107de0fc41f58333049e33cc6558cf704320e4c15c82bf05220f641ed88d511222f6c687805903de540444a89149a1b07bca9e4cef80860614104830913590be607982f897d71a54021939485f31d7c28f40ef81d6032c0778fc91d4a010c34a8f9301ce2fac17c88d497d7061410c824d1ec90be62ad8f2681df03ac06580ef1cca397472480430d2a039c9ca88cd11aa234c46b88ef116a2444192832d05f20bf43a98beb0faa32d62328e8497d71a74b2687a11cfe20140c783bc85f3039c113855b0225089e1c88e5501ce103c1f783f107d6063c1da83b11cfe209467e8cc305ea061410483ed07e2089c11288cb11121b9c03f82aa81df03ac06580ef05f12f7e199836885f33aa47ca8325065a0be4700869d1e860e447b480e7030a0fb41f8824d0572573c61888cd070623bc5ef87a085f33aa40c283ed03ae077c1f88e01104a3d0c7fb81b70722063cb3d8bca81df010c34a8325065a4e5446a88b501de3a7417c855b1d3a06141f683f117d61a7465a88250f421d947d18f6101d20ae40898cb1076a337265ace9d030a075c0ef83f11f4a06dc0c78bd105723d825f5c7d508ca3ea217cce011e7503be0218695272a233447788e105f2156cb42839101de0a541498667132f002c17e40ef81de061217cc69500860be4478d3950613039c9fa42f9830a0fb41f88e011d2e0e4465880ef85723a62075c0cb1dce393407588f11dba32d474783091dc20c8478585590eb21a44771884f07da211c1c88d0d000a03bc0798ef91d461e044cb899b11de249c17c842317d606b4096882d1a692fae77183911dc20c846fc884f07da211c0eb8cef0ad63bfc416865517d6180c69d4cef830a0fb41f883eb1962346c5f182b9057e07bc1c28cee9d470fb41f588071dfe06b42b58be3076e346a686c3910eb20bf447a88f311de255447289970f02201c77f93fd1de239442db85c70a3e3be265acee31dc23b740eb81df0212039c020832d196a06040db8385021622bc47788251a1a15a47008ef91daa1d7cb0248f785fa23dc4654d0d8082039c700869d1daa1e841c887530eca0bf477c88f50a9e58f265ac55b196933be0c283e1067208840e7891d07020fb41f58c5318b621ac1ff4cb59dc606141f683f11c023b541c88cb50ebe3be476c82b919622f2c2b4818f1dfd32d677180e71c023b541c8804105fa23d447988f7116a239465a811327fa3be40c78ef11dfe171c7284cb59dc60fb41f589570a3a32d43cf87950b5634ca65ac18507da0fc41f58e011daa3b641c882b9196a2f2c1db8cae91e30acc726464981ce23fa075ce4d01d634346778edd030a0ccc1ad83ed07de0fac771832511e23be420e80fb1d46192476a4ea380960d6c0c2821f07de0fac108808b005a3b6412a83f5188a01e414148f1830a0ccc3af80f305f623c44818ed904aa0fd41b34d0d9a1a0c8cb244cef8f7e14f4677964f1d1d33be76e8cef1a1b15647854cef9c023b540c2833307da0fbc1f583231dc6192676c839107ea33ba075cedd030a0ccc726884f03be03ac32f86911e1619247478ebf1d6a3be42bb80f31dfe177c17d8e5111ea3bc44aa85b90a3d1926073804102224f7c17d40eb9dba3a8c7478185066637e477680ef01d603cc77c864902520f841f783f107d632ac67b8b5b016a0b6c0f988c68c933afc68684d91e160d6c42381d707de21542b58eff0cae1f743e286491a2d3bb622f8eec9a1b0d6c42383ef10aa3ad478587dd0f8a3432776ce8f030a0ccc1f683ef07e20fac7768ef90ebe0bec4778997025232ac5ad8cf719e63ad405a82db03e63c2ca9087809d6b0fb41f783eb1d693bb60c283331d7e3c2c3ac82fb11de265cb0b4ecf83e6548275fc3ed07de0fac2b88eb599ee33cc19181211dc6) (q (ReplayFast.packedGroup 6 0x1624720902288ff41d423f906911fe308c705905d0aea40042a68eff20763c24349803b1de23c9624e84229de300ec3498f249bef18fc3208dcf108a214c3ec85a91ba1308e09488ffa0ea190c3208ecd0072308c2138df71de210749e585671f56400407388ff27093bc66fb8581113f079c0ec889e9bef026c31f81d903c219043158df70365109e32186410a7a15942a8900120ba109c00a853498473bfc81d81e703b21274800889f8d3e58aa23fd0751dfe40ec041849f08fe3d6c7938c231d9a0634055889f11663cba611cf271dfe40ec24f90750106308c80086910abe3bc449488a3015606441578fd89e4f00e401e8ecd2002308e77f903b093e3ad444e905d0b72211431f88530c821f646ce86410b523682458c63f0c8230842d48c22913b15bc705447fa0ea3bfc81d889d11623cbc766847f00763c2223fc49f1e4e417478485b90d2611fc7c54f2f807206342b18114913b1bac24f8083113a24d401b905d1e4e3b3401c938c9e4f382c2b7853d20023c2401e86911e5d3bfe77f905d0c861904322848d0916008c33e853a91ff23fc49446fd8c7e190431444938c82191404b86fd09253bfe75a85891dfe408a720c6430c8a119c22180651c813c2e418864a8ef326243bc4eaf85ce3aba703c6430c82381a77fc6430c82191422084430cea006c2494ef9808653642114ef1894e108a776d44f0f013b8e09681b69dbb0d541ab83031dab08ec3434ebf893e06345ff4eb58c7e191475a850720993ad631f86430c8a3ad45ce8b7f09ba2e2a75ac6430c8a3ad427584f71afd3ad631f86430c8a36ec2708d949d5f21bc38981f309da3a961ff8ea3a8fa246a74bc0110cd624e273ac0fb0a75395641286289c17190c3208e0a9c871d94a124e33836618aa705c0fb0a69381e20e93ca9c0b19043228dfb8de2122a6fbc63f0c8220ac314499b80ca110a480c60d09f2028c0f68861076e0b9ca6d953c91e320040be83aa91cf21943f594ea8ebb543ca8f447d83fe0e2c9dd42bb841e0a12099c06f292d03b61e39418817321ec3f0402f86ee0d5a006c0ed017252940068049009e421c07487570a7a00bc0098133215a38cc24841338576266c024804f210e03a43ab853d005e11f48538e6f115e253428e81330b1242ac35890b30a3f1a2c6fd447d8092239c027908701d21d5c29e802f055e428410589bb21460ae484f8df70092013c84380e90a7a147409985890d7a42aa15dc049009e421c07487570a7a1a7c0178011116a255473793810a3e14748538181031a16dc2c390b110561c3431781330b12220439090ab08861ac4281875081db00bc07680b9294a14f415d820727ed10e602e822e857703b405c86930eae529429e8049009e00bc0089395119a234c4a689890a3a1dfc2c385890f82424cafc909a81db02e4349802f01da54220c3c6df0dc21c8c9ec41838d6623ca076c00d01725294027804901d203cc8468e0b1c0e03b40048693040e1d5c29e869f005e005c20b8415272a234c4c487810efe201438687c121361d0c3a495170d0e1a8c4bf86930a7a234c4c487810efe1f1442f87e90d4623647028e090f82426c35990892116093411782310e321e9c480400d81721d5ca52853d0d3e0124027802f0022105437386750de2060c006800b01d2421c7038e0b212a1a4c4d588cd11a624ac4bf89890f021dfc40287bf0f821f1484d908f0dc209f484486ab21261114258847d09323a7484b4183a94a02e437887570a7a0124027802f0022060c8439095040e1a4c04195090cea1b9c20a894d12fe222428e8587087239d20c1c0b9294a26f433a87570a7a00bc6fb8132806f020c24f8036826714f402480110a3a161c2c48447215502e602482bb21f642d4103804f213a03a47218e45294a14f434f802f002e004c20b84150de212442db88f111c2253428f851b0cce197c3a98e490d0e43ac15790c50102501414b888901723a5c09991031caa235445a8113030e060c0e7890d0eb923c6a528049009e4274074802f115e4e6215dc049009e427407490b5294a14f401780111d46440c15d88af02210aee041820701d210544a688891d2e0aec32f88f0857703a415d4ea381d24fd472a475d8eba1d7c1cb4e9d8e961c3433a86ef0dda4f64b0948f18a3a161c2c488f09d2f1acc35890c300ba43e2745c6b1088939fe089851f1cf725344574e75888e424a23fc6eb010211fc49d88e91146235c14b80a905ae086272ec5110bca3972737c18b270139863fa85da9cbb176c2dc849f1b11395634793949c93062c9bd93949c031bc42474df98dfa12426fac62902e618ca6b5c6290c6632d60b985e291e70d1c12348f1888e43e2472c13d0b31236e04a8097075519a63dd9596877b19b433584c1088a0ab600d848e852b00ec01a907e81df03bc72e4227849a0862077c0ef06463982077c32100861a549ca88cd11c223bc46a892701de089c14a8e552c82084446c8185109e211c0ef88551cbe0ccc12782ad05f61d4c3af8e7b083a50ac2f0869d0de62094b2686870e1a1b343f042ad8422061400480f3046239ec35186a7083a1d9474286990de61a1a14ac39127fa39bc2a985411cfe39ec3b285c72855089e0218695272a233447788d5124e03bc0c283ed07de089c1c88cf306420ccc72f422780861a542118e552cf2) (ReplayFast.packedGroup 6 0x1a84af789870a2937462c495f686eb0dd40ad4c238eca14ea224c4590891158e073875926d23c622a5c29d2b5d11fe23f854b0ab61574803454b8a8a11fc29e8e430ab63fd223fc4490ac614f433794250d42152caa6847e8ac714f4215853d0892190c3208c2308fe58e429a447f88ba38dc2a8847f1c8d152e2a5906f0aa2415a2a5c5630a96418a611c53d1846390c2ab855d20dd308e2ab854520ad18b60d9862c8893308c23884489b8f1a848de4d15a6f25882611c10d08d620a48094c11916a03c607480f0960f153c79249a7835a18aa224c6430c8a38a42248e1291ff09eca13473584160ae44dd45178ad2390a23cc8c11309003e702800f08f223fc28b89a70dfa1cd24d3c5170c7e190438486288a2f15d4026868f0aee269c3998b0704ca2aec467888d08ca145c80387c10d952c1e2328f6c934f15d423289a6957700ec4b849a78c7e1914235889d8a0a3fba39ac4b30aea3fd4026863f0c8a14147b68fef0e6a034c3218641113923fe00784790aea1bf477548b18a0a40aa44ecb97174e144c5cf454986663c72259c56b1c1511e60078eb908f212cc756844f009912ce41484b288ff18fc320857308fe1522414c63f0c8a141a259cebd093212cc31f86430c8a35fc6c185891d8616842b38d7c8d4b190c322962f088514560f381d902b111e675981e703b204340ac400f813607640f0800f08f23b1c75c81b5093e3b4402688450c7e214c3ec87c11162301c2f68da688f3003c28a84790d4a20a424f889d108a214c32087d911fe269c2dc853f1ba1269e83185551b1d23fe31f88b11b4e048c2f68c06916319046d048298a2a003c23c86a5093e227402687c10c7e190483185b91b3a190c32085a91b251a96026847108b238b4086900c8b7b557425d45178c86191435386a51e3a11247f144798a2a003c026884510a61f6437e8fe9200e15543e0882911623c7423c8f1d03ce190c42986411ba22c1c2bd93cb1f320d640a98d1506663eca23cc6a704121f042aa868b082616e47fa8e0b0a2e11e43a985bc9163190c322844908b23f8a2dec97f134d16ee2de85bb27f120a602684711c451926129821a88f318fc32284791b8e17b40918c108a2f190c3208e748a2b01342388e3b021a116480e44379e5a112480e400f801e19244c388ff10523fec24e803d009a1a3472190570106104c32186410c8a267c6c38d891afa2aec21185150a2e11e4491888912fe014c21b88b0933f390c2a09056905323fc4cf85531051087631f86410be60872414c49f013620a24cfc49f1c86026c426863f03b207843208ff50b7239746ce85fd0bfe368c60083df037123fe721809b205e40d47f484a70a8e20a631f81d903c219046c48d8b0bd617b46c88bfd104e06e2324ce43013607640f086411d8e3ae40da8ec30b72192429f8c128c933ae47638e431d8616e424f884d1cba18fc320821d8bfe3672007c04d001e3b1c75c8083093e14f4414894d1d261a3c01d821d11aa228449380ab084606447568ea70ada0c6476186491d4120a64668e93043b1a3c10e478184d2086a324c5b905f1003e026853d0af215c432488290102082c3c09057206a3fec20a86eb0d1a00f424e8423124624a44a6831b1f4e03cc3af851d001e25fc2c4805311631a8c9ed901c8f03013429e85790ae21924414808104161e048178fe90d1a00f42538423124624a44a688b10cce23fc18d8f9c91ff15c481784150a7a190c32280f30a3a003c2c4805308864032458c94d082a0204105831b1f3a03cc3af851d001e25fc2c480530d464f6c80647818dd622c47fa85b90f0122c6375849f0d1a00f42118923125224ac46b80371dfa25c47bf489f87224ff2414cf471e963d447aa868d007a16e47928923129a0be418d8f3c8f0300dc49b888f05f20c6c7cc46fd88ca0132324c04d055e15e42b8809b0c8607640f08641037211947fa8fe91ff63f342dc819118361e6c4584549831218fc0ec81e10c82261c719447f905218a221ac66d2bdd04363218645133501360868e89009a1a7423f9373200101360269069086a400423fce41089a408a21ac575113d01360868e89009a4004213c69f26e501362f2804d1dfe40ec20f849b0252400483a853d0c861904766858300824e1420e93cb125219247d5404d821a3a243218641086a417420e93cb1c1614d4a128e431f563b3400a801d0cee1d4c337907527b6408c02690690ac63bfc81d8eb50c8a10b4800849b086235f2026c63f0c82013421386290c56400440281810d221e04a27899e886b0434744863f0c8210d483a875708fe41a402686290c5640044028181035a1a442a68ecd00823bb408a447f886a41d477f903b1d6a16e42a48df6886b3bfc81d8eb50c7e190421a90690b7214fc2d38dce886b18fc3208e54821b3bfc81d864108fe1bf4834849f11fe40040868e4320ba16e42a38d88821b23fc800803d1dfe40ec37e90690106104c75a86430c8214f4611905d083a4f2c2b88fab1d9a0834073818d021a22bc4448e41086a408a611c6fd11fe04a4288857c91ff3ad40f3864303b2191447f856d0af241740ac85891336408a47fc6fd0d3a3bfc81d9069093e026c32181d903c219042168987002a3b340da8535031a58c482e46fd8c7e190441286fd200215cc31446fd904a3ad437e856920ba))) (q (ReplayFast.packedGroup 6 0x4386b43846508e24382b43d2e308ce43a2b42c6f705555a0634d9538acff1ad4220567d9af22fd41da8d1eab37543cacd567b953a136c54c5679acee59e458856778b6659dab15c3810519355e6ab85ab2c5559e62d38afaacef16ac57a533583e24cd2b39c6972a7159c630685f91b39593e42c884b10ae210cb27562790b2212c42b88432c4d599637a848eac9f0a3414383772c4d592e42c88572c93022404381eaac7b004400980c6ac7301a422256318c0631cab17cc9f0b4e324ab15c5a31abd355e6b485b11aad589ea118248ac3b338cae48cdaa87f50fc48a542d83f204841c0942d036e01ec03c816d02de00b41098324ac2f2aa454c84dd1539583e0ee83aca7b71b049ed5347a68e574ab02c13106b157f61e893ecabef180c9d95089878a0c1c84455218c3a5482ab9c211041e084cab955e390a23bc49c781471e1254242cf50bfa17e098c8e955df8d5a1b7aae4c7210e462144a75813d2a1e167438f801f088956c61be840aab5f0dc4a7e55a78cee19f439855a383a6166a0a1c35506a6050c12255978a4a166aa5ac60b2969563e1c0951aaae31e543ee556b898e1672ab4c6150ca955760b883c505fe0ea2aadc20f04260d4aaa9d5db0fda0ed44d7880caa8b182ca9ecfa3076a0594ab655398d5a1b6a749c72b1d2554bea878686aa530e0c3c495b6aa4314a4796551faa5641d47c540ed82e203b2038c23500e1546e094815c828b166c2cb81450889543e20e84190b2d5426109841d0ee21a1aa81c371298954061818354a9ff0e143ee54fd86065312a7cc3730fb553ae29294009ea33d44136959ca9b70e3405c54d98e8a4db2a6ad52b18c9531e06381eaa98754a47e954c18bc6076c2cf54bd8fd6059ca5ac80d292f52d40cb547d843e0a12a35c265049a4302963d2d1258e113c95e544fa89e482c126923ca89f099412c91d2a88b09c412b826323ad0dee30f949c837b0dec0de543f8f4e576aa12d46b01ad5066011801d018d504617f938ea7fb051c1ac53f7879e54529fac603014645aa9efc37d281d4f6e0398286a79750fc32553c784660a129e2c86919454eee17f832ca76307442ef53ad86de0cba9ccc4210c1245529cbd39704e209948575397a416098c87f538d88421824257538590e24eb449053818c2e17829bfc04308454dee3e29310a6d3113487953598d5610ea1abc14706ad4d5e02182188cc31984466534fa6ae035a21cc6ab08714d3622d931ea69707bc0dfc3b7137d06760b395572add066e0cd81bf03394cd63028f8d278a0672998c5652c45480e22280c10595376687c806f0e5e3c221cdc39b0655342e6ec8d5d06be342a626cc6b06be31328dec26f04aa475a87dc06b048d43e60378244a1d7427c12c90b2869701ac1a550ada15e42b48ff50c5908621443f0422fa6b208ba1a5c34b048d430e2269202a16b42d4854844d215542d622d846723f942c6100936ca15b114490150a7889a48120e0c9a1135223e448f834303820fea850c72f0a15425eaca853aa12b210c42887d8a12708cc017508d80ca3a2a844c1710751421e1648730a0eb019422241138226002c055506b8cde19ac1a388f3003a0c3a834c16d020d417e10793309d6700d47594ea189fe3a8282ed5d72aa54166a0395c8a0a7212c9a5504d85be541a820c1f3297940f6345968081df032c0774b0780822c1a724c03b1c913c8e01f8f22a07713b4a9c502f83e2569a811c3712b1d1b9627c86e4a02b07cca60500dabbe4f1a78cc6ad1e3139d60fa8e74a00300ec10c4fdb807e0862792c03d1e4939be01c8e6e9fb30fa4b074fd38176546a7e6c3c929f13efe0b594d49f5b07cca7f4fab83ea531a7d2c3e926fd3bc60a18ef09c2714f4709421d8c120872017c13b005d0a5602182949f470ed4ad84f9d879654ba7c9c1ef2a013e460fe95449f1b07c4a7e4f8b84024f0a4ddc87724d9082e10589ba837b0fac0de49ad840e26b2490c87112413dfe2b895e29ef721e4a084f5d8c824d3a7adcf5b1eba2a541d88a2a9ebb0ecc1db8a069eb729fc55983b514153d5627080b703e626fca4580d69ea35674130826f21653d2e2e384909e7f1eecab44f3d8d5a1abc42d4bdf849e2f7a204c1fb08110d063d383409e770a744784f338c3253ca797c64b2ad612f2796c1730bbd3c9e0ed81d303693c6637686970d0d3c2635a84449dff01a40f544e3a66a138c5c184e71b05138e27e84e316f53bf677e84fd09f613bc5c24efd9dfa2ea42788b829dfb13fc2798da49de308e41ab4ecd84da09ccad14ec3816e13ac25c44bf81761c7425f4ebd9de23af4766845d1d853af67788ebd21de11548784ef19dfa3b347788ec29dfb3af48764ef19d9a11bc97f4ec39d864c3a766c4631d993bb6353822e9d9b11a4228931e9d8711bc22b93029d7b3af487f844f21e53af6230844b21ed3ae6234845124693ad60c28253049e3f0a759c2511133226403b40ef81de3992753c18504a2093470b4ea18e2602dc48e891b115625244c794c301b93a4e39386869d13212c4974e7585be02d4280957b27c53976438934c9cab02dc27687130979391e10195709c871d9c3d04e41812a173c2484e3790e61f62719c6412ab511f643f847c8e83058c0ee87409c5b0e140ad4e138a8a15742ad90071c863fd2705c1ef2a0537de3ac82fa8a2b) (q (ReplayFast.packedGroup 6 0x485a624c35f1891345e0f790ea99f333e41ae83631a2d4f4e1d88d26a14b1adc1214d71853a5ab2673cd7105aa0b8c673497990da25e439e50a3a14a428a9b7cc4307622ed292fd6cf18d143ae87596bca2030bfc84850878d6e421a623cc7d18be0d7c62347318d6a131c398507ba1d652326b9d07b08d244da67ccd7306c233e2625cc6918960d7c64f50c7a4c6497c23490c6a1d751ccb4c50c18a8a155c99550b9a6de3802852d44528d643aa84fc9bd22010d1e16c82e3149109ce19783470659097e12f82732166427c12e90a484e709cc134824f218109ce85c90de84bf097c139825b04ce475a12fd3d32392097c8fa53d384d6094491442458d6e091285cc2532171460e9e986930d2a49ea85bd27b0aba460a851d43d21a642dc851543dadc250f48e356e184d6094491056dfa1a609a485150b784d6094c85b56ddadb611b422f90caadb743442339274adb35b5c57685a315f55b5e2d585b115c55b561908158ada71ab4b68c6970dbd35c66b882d919795b3e64e82dd1875118623090d1251a11a493a4461ad9e118423790caad9f434c23192789d67015475956c587625b12626cc4d194558be6348bc307623162aa1d62f0b5616cc648523da47a550ab66c6c90d8e36aa91ed23d04be09ac8e9523da416094491e569d8ee25a72b01d60304295b2eb659281089a49e2b65c45908ca49c2b64d6c921a6119c93c56c988e211948654ea390de3a8ca4756c78bda3622b62c1651a195b0e963846108aa4ae2b60d5950a695afe361873ead7b21bc1ff56ab8f2a0cbab4cc86f0e795a1e842915708a24582977d47329193b761b7955b1db93b561b7955b028e0d5ca808ed49a7734ec250849725b534ee977849525c12f9669d83b3076e2f9269dcd3b0762309ab39c1050b0153f614e817107920eaaa6cc7ed02ca4f3a183c3db053a0c1c848549781360ad29e7d497101d3c4e187832c9de31cb43c696aa9a7f3e349e794f4985b55dc3174be9985a0ecc1db8be8985b30b41d88d3e8dab3c4c197430b908653f410094d910865334a7e82012d0e04ec1bb8851298a556c376802f04761cc44fc8ef12ce6578c1858ced0daa408c15a5437904a19525d4c201108621445d4430b90b2215c185802d02f250dab43d4fd0402210ca6c96bcabc701ec14654fdad0e1c1c3a187230e421bb442883812d3253f4aad871f2bc659e2b5ed6732d330e04b4c56a5ad4a2e1aa97d4eb2a5d5aee5928b78ad6b076c0f1809926a15a1637a84c3091533b642c88570dee0aacb42808f03d5330e67682e7198551e60fa9478ad0f210ca66941cac9f1864a3855c99332574aa3cc0a30c0651e2a63c0a3296d514e23a9162a6a7084415a423180ba08c29a3c12d03752c965928b27076a2d826bad34729e932b6310882c96bb32b45ae46d590a25ad43918d7503f25a1c36a837702763bc4a6381a30e8a53ca36ad6871aea07e405696b50daa1d14a7996990346514a6bac6d526a60804b5a95c9108653346ba53538daa593c0139352ad0f572442194cd0daa5ad46bacd752d0d527630c949cad7327cc55382db14b935d64fa8a5f05b62aa2674c86b1ae92eae6748baaad6f01140584dd38c1a17dc3048dd2ac97217ca5b54c790b2215cb2594c6964b0ecc1db8b24ac9f06acb2780b0ad6b1b5442194cd13f257245cf820126a5593e03d964ea6a721441c0962b05765a64022813b2c964d4ab59d6552d663572676ccc305b633b2b59c2db19b15ac6b588b6ca5a74b443e092d2ad632e5c16e8b4aad5f1bb438656ad87860eaaa29c3770e461c8442c885728a60a1c03c814d298d57262d995c896ab2d545bc56ab8dda5aa63858686ad330a3414280632c4d32b6b4c82e719595a9e146828500f20922ae4c6d51086533499795c92d0f21441c0962b050a0aec03c962729fa5a1aae4d5c913f95a1e383871ea8a7216442b968728a60922b52cd4d19970b6c665534fa69e192ab51d46101ad5a869a8815e96470b74591569f84fe057ab4ec1050a715a66b4c8cfa8dab210ca6696730e8e210c85886d49e270f0c789569b87b24d66090832e9af30b7c5e64cc39af20b7c6614cbb80ba4d625aecb5719762d72b4cc2df195158764318f2eab932ac416d8a669acf074432b4ce193ee0b744ed4cad85b632b265dc2dd16852ec666482db1a952d565aa82dd17612ea6a9584c726d92e563a19672969b2ea45ca8b4c973f32ec5cf4ba997520b7c16d8d6699775a7c173969c975332ec1738ce0973f5a6c5d44b9596de0b745cf46d5a83a1b54b0e8b950b6616c42d5969905b6356cae48d64ad33337cae48cd6972b16cc2d885ab172a57245ce561da83a5a64b0e8ce999d20b6c6b9561d8b5a169cb0e82db1abe57246b4569990a227ec5d589fd0b4e1c7c2d68ba129d62e62a0ed32f283a5a642d9969f9ae20b6c673569985ce0b7c2d98cbca83b50742d98ba8a83b16ccb4d532fad324cbc6bb82db19d54cbe997941cad335a645d7569d85be32f2b4dcb4f05ba2dcab4cd32f16ed5a5e00b8025016106ae00881aaad2b0f6415a553187b254c2a60c84b10a253026bac85f1ae95a4e412965cad231a7438643038f1a0c0c193568f90de0fea13dc35504f60d62b42c0932d095a3643583fa9a3b2fcc68e83b51ae95a2e1d98be0ad131e7c416568780d6589a9a9cef126a5) (ReplayFast.packedGroup 6 0x5d0631c863b2e81568eb7f87af2b452e9e5d397c3280153a6a7483faaf87136442090b0af8354ec1fd573bae761a1abdfc87721615d065cd84f31b254ebe43b9740974f5ee431c93af11022e9abdec46b2f7d4ebebdc97bd09b21074bc886390c6a18ec9b68ba703ae5f04391975f125e1354be184f31b262b149d757c38c6a5d7c20e86390c7627bc5cd93af8b2210f49d7885aae071c8cb81885aaf8318f431c8d8109e62e325d3d7c1174e13c45c057c189e613fc6cf57bf88be3ffabdec4d903aa4db444097bd0c7213c427f8b80af7b18e46cf84f3174d5eee2ac8ffeaf7318dc31c97b7974a13cc6ce57b583c6167abd9d7910849533e0be94ceaf6327cc2798ac89b7f18f431d8dbe9acf21dc6b34dcb972613e46e553819b32366c3bb8d869b8718f431c8dc29acf185c6b39380af5f530426757ad8ff21ff434357ab809e10b26dfcdb11b7e1ddc6e057a98c7618dc6ca84f317392e8e5d1877717415e9e6ce84f11bd95e9604a84909b8b1abc3d986869b87370c3bb8dc4af4715547fc57a188f6063449b896b0c1d5e7e214857eaf3b21f4328579b8aba3b12bccc6f10d0d021631e8639010a1bac24057918d3e5e42b9fc87d2e7d5e5e3e295f488f718f431c847aaf2b1594002542b8ad650aabc9c6390c761d5c28c579188be1a5c2358ffeaf1f0234016578d811600b2bc5c087011a24ba23dc08308f55df6bbe845f20095df6bbe846b2c2241cabc4c18d0c1d5e1e31c863b01d2146abc2c47b1256259abc1c0fb00595e064408650aeff1ebca00577d88da3912bbdc75f05f55de643c84048a6b172c29c85350f6654aa2a3c5472c45089e34a8226aeef18141db8faaaeeb21f4a17577390da192a9c2c1f727095dc63c287911d255dbe1f787b110b50d0e3d1885106865db610f82d0a9931c04a644c6b85c221bc6354df9812e37e2bb3c06f2ecd5dae1008652aed31b4c3668686a6674ccc12457678d7a1112bb2c7b70b395d8e33a866d0dc15d8622690ccaaab0594a7a95552b9957d634995f4aadb0594ab694f4aebf1db43b4885aaebb1ecc42d876d0b3d5d6e700936b017a4d92bacc56729490bae55d826511a223b417557579afa10c46c356399d161ac4b1c806f26e15d563598246aea71d8c3b0885aaea309f4841549985c207cc2739498ae9f0474095944aae9b379c1d98d36ae971a5c36d55c58f5a1eac34353e189fe21bc4b193e12b895aa638196a8a84321fc1bf94208e7b1c4c276873cab6707ccad95749827608043d8944906f2056c18d95b6ae8f07cc05b886f0e2613b4a315745870a0e04371574386f252b2ba0c6210ca15cfe3d787d8ab6756cc06e573d85ce5af29dac5030e4622043a84e378f2638da7d2c48509ad23ae3628867016a4ed44758fa4ae77009424857398f0a38dab9bc09b00b15bde2c9806d088d541e3d7859c8a6314c42f14c6b8e2a02d4a834c3dae5630f459e82db18d54a4e949855324f55ac6b5996b0a3bf477cb7b826904ba471ab9ac24121455cce220967f2e631ae442d572f9e7a1b6ab89d7130dc55cb63598282ae575cac17382dd165d5cae61982df16695ca609982d10e5e59fab93c87d0ca905be08f811707e2512c0f5816f29cd5c96aeb802d2896018c168572398da2cfc1738ca2a45309341309228ae43083c169571f802e007c03e571d83e641ea038c07900e1308e2c28c230af95c6e0f983fcae330f64b8bc121037500be3d1802ead7f219cb5f57158276055a085d3790215574634186852ba200b2b89c2830d661b6ab88c6770db55c3e2d18aeca91707cc06b948b07f55c3633b9638ae170cbc1928767061d5bc627695d8a3bf498cb7891deae13111c034892eae0f019403e57058df2122ab81c6d30d9a1fca224c44900995c0610096ff90fa4db23f1c6d9022b21ec3a8410f8d2a153c07495fe80ef03343f18076800b0454002810eadfb1ac436f56fb840e094402a8f159e2a0852b7ccbb3178a0b745dc56c381d2039c9514bb787662eda8c0c18d03224602a42d485225d497e34f870c9a3b2ee463783b518a530ae1d98c2a97cb2f9468e4ce799ce497a93fd29124fe113c93b56ad8d8e1cea649cc8d0b46324a943d279225e12749435597a57a119496852c7a58e5b0c961844b25911b9616f86e4a10f0a8cb5646f78dee421a674c86919d1549e3d99596a7031fd49c055018f6a5402936c20124d9534638e94d0aa431ed4ad754eb8ff25482844c7fb21110dee3fa837aa1f31ecca7543578f760d5a489c6bd21f116ee31c85ba91ef18e448945bd8c7a16f2106c20d11ed3a7634b8e9c830f19140c3550789fe549a682c4f92a0d311e6238d052df23532682c35d06c63412b7cc36119e95bde910824f23d5376635b8dd8adeb131c78456f38e865b4ab78c25324295bbe17182dd186944ee25384a122755bb63e287c7252949ce250849724e542de85b85590ab64632a39cbbb18aa0ec462f531fa63e4bfc22c930ea63f1194226931ea89f513ca394307860e501aa23c0651e114ea6226846508be4c7a8dfd3a9288e156c2a091bea4cf12549334cc985aa3322b75c69f2bdd5ba60318244adcf076c2ef56e58936458ab71c5f70c06373ab70ccb119720ec45e856ad82f25ab2b67d12f04a64462937d46b24dd5a6625284a724e951ce8f3928d04a64872a35d1e104a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6741803b040e18fc3228f85019a1a9480e841108ba013434c8e05206a020c7d38ffb113602a424c8507208d226e21b889b111237cc763804f2a8d1a9635290579f4e3fea352c6a10d4910de321864500aa015c21b4fa78c8619142348451009a14ac80e4f2d8c8a411c232844b08c6013480e908d1c7537ce07480e71be5381e02682651f0937ce7d38e0720ad37be27a97729bc3010c02091748cc31a7cb0c465b810208be330865d0cb608bc14b466184321984466866311c20a5a330c6610431372e2eb85d10af936fe1c393929b7b244c06297669b4305cc0fe8619036d34e63d785968f2f1e5c3c386869a270fc4396885a94c71c7c3a8440f8646103a31ac319271d14ae3588440839718d429581cb134315ccb0448f9814636020e5c4d92ed6072a41cc17b2f8d202e022978e8397072c271463583965edcbde908d2d7113360fc81588683555c40641cbaf220d0477e84cd1082202c0e58dbd0a56537431a480b86825ea231ac87b10ea1e821a0c1cb099a21dc43e8dbd0a5618d430a83408c6b1364bb54341af221e820e5cdbd099a210426c81cb06b60d046df97408683072c1ad86390c7618dc6ee86350682344c9c7969d26f918d631b863909b2133431a81cb2f222bfc580863b1bba0d6c3df8843108214ac09e952b280210f421f8f7f0ada149ca97815b02ba5ef4bb181d500f624bc243802c868318dc31c863503960d7c6b684cd0c7218dc44197a6839718d44058da1099a14ac3b988370c72072c41986372f4e21d44418df1068235b2405c52b0ee620e4419846b0f910d0641f89a1134623e44cc880b075e0edc1d98c211a72298caae82f10682344a6d0d741099a21dc44086350f7e36f4420852b09b25e443d08da12d725ef421e86da9b4315b42b98dcb0b3518d66de84cd09b237846d086349bc3133431c86371bde21ecbd34da186b636844208dbf827a0804bb5815b285650026d0c6390c7618dc6ee887d1bc118d66d084cd108e210c41f852b0c7218d431b8def26ea1f4c2358fc49b43133431c887d110236846f94dbd9b7e36f4ba04dbf8a561d94266883f108218ec31b8dbf0bbe3cb40ed9089270256fc2cd8dc9183a182482a85450a823b144c38ff8ab7f4e04266883f0a561d946df85df03b6210431d86370b3636529c0c4cd09b220fc29587651b7e177c0e88652a1131e3c2954dbf8a561e3c266852b103e20dc0e288330c7618dc6de8dbf0c663a246f38dc90ee621ec4418de51aca4224ba693811372247cb46835f2a423442744c66f2cb536fe266852b103e19bc33e88810e1936f6266852b0eca2104a0044cd8a5613646de9799099a1d943b08dbf2b7e3a242cd55bf8a561d9431a97c3174d36fe29584cd0eca5e6431a84d9174e132cbe244cdaf221364bcc979b1b7e36f431a86372f6213326dfc41d08361064bd744cd9d2636fcadf97ad0d0e120c49781e9099a216abcdcdbd2f715e666de97a88613573c01f8308aefb18ec5ff55598d3a1e82a7fc17d10020ea21c5c38b08094e0640686071b2937ae358961e899b21242c884cc9bd319cc34287a09b6f2cec27c8c9c9b4313c46d04d9988361a74bcc4ba7aea61d943b081e50b352e8e10095368a5714ac26c90b109b22e9c2958ba3108237a46cc888108d65df431e8deb1b6e5eecb5c908d2f6d36de6db84f11af937ae26c8ba70a562e8c42097b31bd31854abb8dcb83a6194a6cccba30a562e9cbc88d990852109430a85230afd366626c9791174e2e8c420950f1b7e14ac440887d1b3136fe33b867b087a56fa6ccc6db2f792e8e295863b174636fc43e88811bd2366427c8ba09b7f14ac6dec4d921612e8e2958ba72f225df431e863b09b236fc6de8777174619449b6861703aa37046e5892e97475df46de87770a5618ec44088771746366a6e5d79b29fd36f626c852b174e18f431d8dcb1b62185432888811b7a2e2c27c8d7e9b9714ac5d3979109b2372c30a93af0ca2556444096189b9714ac26c863b1b0e42c44408dca9b7f1efc2958ba72efa18ec26c88430ca2185c30a93811b7e1c8c6e58ba38f7e1ddc5d184f91bd55e6e29e842d009e1554bcd85c70aba150c76057c782ee00b2a7fc5590aaa150c7fc85c71fe52b9e1c2815c8f6721cca7f452baf221eccb5c95ef08a611b471341458a5605123d9d7c715cd05163d98144af8f11acbc886b12f7a11b4af78e3e95cf2b9cbc8844520ea5f1aadfce93099e135424181e32eca1a1a573d5bf174e5ea4291979115ce1094b5cc45308be3f82573d5bf174e5ea42958523083a5e44bbe8637087a5ae424185c7084a1a1c5648ae708425e8ab5cd7a92b7e2e9c2919791084a136426997a9087e10f4adf8591174e14b420e97910c6e5ef422f97b72f9224bc0ea80bf2d721b6c36f97cb1ed55ae66fe86350c6e5f3437095d500f63dacb5c802caf9b21ec36c885b2e3e5eb2be5c389173d5f2642187232bbe54e414087dcab7f56fcbd457c7802224e4bdbc46d08be3882744c1db03c63a242f155bf974e1364be297b710a2212c26595bf0b355ede09e84d92f8a10f420c8ba72f22166c42487b3099a24bc2418687002e24e4bde84d92f8a5e442cd8ba70906106431b97b11b8913360ee84cd0bc52e9e31c8637174e5edabe2c5990b2e078c42884d4af8718e431b863b1bba2144a004ba7974e) (ReplayFast.packedGroup 6 0x390e34e8e42a87f21044288750a7fb121c49753e9aa021a1a9c9c8252d214e2e4419456a7031f04947535f90fa1ebc3f052a58f5e166a92ec1f10bda192a6fbc7ef1bed490e4399702a30320249f48738a2eb04ec87d516d8f764ff2890c2a127993fde2b48ff6a20f1be42e68490a1131304bb3506f8da6571282bcdf928ce1232823c6770cde1b6a81ac589253d409e2e69704a03b150c95243bd877a130449c8011002658cc22250038eae57d27fec6a112713fee26084449fef1d942e385389fe31ec4ba14feb85fe51227f2d76901710e1e1c395ba9fbf07b4051904c9f930ec4a474faf82ca0ed40cc419d8bf206726fbc1f10bda5dcca9f85c296f32de45a082e718dd2de617182e516f125fe34b874b0e1908a62e38f7e841323bc104875901ce25fc44482291bed3e9e321951c9f2b19dc33786e09f0b545c1874f6990c24f9243fc2e709da41ea183c70b060d070e23a87ef02d63efc43f89610386251c25d4f4387860ad2796c5851e961602781c75701d25832776d24324a60e4492e4ee787863cea73fc0e91c92197c73f40df808e5e0a06cc0d90386037a763c3db2d5d38360c28e0d04ae3b62754c1db0751343643281670bf23432741c0b72de139962f4847510ff192ca9f85c487330ec4a47816507310e2e43f838a9c9b02d406d44059106101271dc4f728f1387e1ea97789bfb076c0d94cfd8f2a1f7a67dc7b10fc133be54c8a9700593326079977a99531a3c10b4ca78de21242352c2d50d492f5636886d70d0d03be0778e4c9797128c24e9026968f21242cf4b45968a317c65b82d91a952d16b778cc918f52d0e6f48326933f15042ac916c8dbb1a5c38686750cda1b724cbc67b0ce61b72471c6810ce61c32446c67f0ce21c32365c66b088d1a9e6c385ab1b1d0bf633a959885270844b90422f87b259aa115c3f111021c9442d422586020d42069c50329e50346260908c80ef00e40c580aa80630ed468c4007800e3da41f683f10062267c37982b1055639940688ee7007606141268215119a235445a88a101a63e5411281531c3e015403b422587e20fb44cf963f1fca020c20983af030a08240eb83ef07d63aa4a1c818b01ce029c44482db044a2f5a069c3ed07de586c18a83131fe2400c7378ea881a30fb41f88f690062267c37982ab00460ac47328007075e0fbcb858f69030a3b9c126803b000e3ebc10a88d511420fd41f683f1133e58fc7f28083075e0fbc1f580d3014e06447fb80d11f2a0cccb22818507de0fac17883332c1633f2069cee7000e3ebc7b483f500760614126821f07de0fac06982df1fd603447ca8333188a33ec3a5828481a30fb41f7961b063659647f890030ea6150cbcb40319ed20614773824d000e087c1f6884707de21541f883eb00623d0cb1f86f305623f941558e650826020c01d822b01a23ebc1fa8caf195230cc10a822f06660a140698f951fd60c6cb2c86770fba584a115c03b030a09341d783ed03ae0fc41f58ea92872062c10a8bcd17960ecc1178bd505ce1c245e940d19cca00ec7b48185049a0c4c7ca80d1042a08b4466800911b208aa068ce6500763da40c2824d042a233446c88ef05260344190875920050a4e0c2803b05e65bec0a98e1e845f234447688d511420ba41d880a681a339947b4818507da0fc461882fd00123bb47fe82811c3e03345a240319ed20614773824d075e0fb41f783f1051e0ad404d80cb00b23e541c88ca706663ebc19090030d261d6410b88cd11c223bc4cb8292800f3da40c28fc9055e3d0c4cf80071c3e015412b82b31cca00c432d8ee6800f3da47e48007055e267c7a1818505663994773822f007609347f2820b11c2233410a40079f92061410f8ffd000e0a141598e652cde3da4157899f1e860344773451f8982123a068cabb063e2334469900311c2262414b8667063a147c75440079f9233bc7b481851ffa09647e482af133e3d0c0688fe50416238c470935f119a3b9c003897081a359bc7b481851ffa09643538dfd07da0fbc1f883eb2c823d0c4cf8c31185e3b9cb31803b12e2233446788e1111a0a5c3748c33187a2cbcb95870901a21b2c620835f10d650fcb46422fac823b9c01d966f030a0fc47b4899f049a08bc02e8fdf211a2d0c2608faf1fd60a040698b2e845f3d0c0c2899f049a08ba5a1d641133e06141f683ef10aa0fc484686b100ca13042238feb168e0fd47e48cef01a62d0c1998f952c3650025a3c18507de0fc41f58ca9168e0ccc06980cb1f29381e34b96fc9be71a4cb1a8218933f061415c8f4291370dc4a5647b38f2a1eca352c35d0442485223fd181220e063c890443797fa36443028d8a815302a4781443585be231a208c6430c8a14aa054c0a90822109c7fd44118c7e19142838f2c815302a44148f2d1ff502a60548e3b082258447034411815238ec3208645086e3fec2089035086a122a208c0a91c7610dc7fd84110d1e584402644119d06020c0548e3b086e3fec086901d082200ec103821911aa226c6f9889100ba1a9429e847f2bca013244dd611001d1a966f995fe886f3a0c01d86950432235449384371e4a381481a44378a7a15644cf906e815302a481a90570c821914245848d0cda4e2a054c0a920de1a4c741843704c63e1221bc083082610dc01d820704323e9c4668ffb111237cc7638689001d)) (q (ReplayFast.packedGroup 6 0x1c2428393f10caa17242cd45118266558c4cd437980ca01f4023964107e2043443d977f2ebe0de40ea8c4086f3575c20c937128d21af49a482a106f25da4288868686eb381c117806506ea558ca3386bd269245d41b8807d008e0a848fa82af0d3a09ca1bac22f06ea0434032899b088a5d9c78486b916e20b340ee81d524660fc4a37804700920a7462086750cd604f40ad835b190255dc6de8d132aae4fc26ded5470e1932066bb8dbd0d8616c46408c631d5e2ce26dec5b1172d310609e8e2c985b579463d4b71aac63c241684b4990b6174c6184b2f9042206442d451f985a18ca27dc69d2ab90dd628f81332692051c032807d09f6011c0ff837489f72cbc27d851f02664d240a3966f045e5d9ca338dd90d7a083c1f8810d00ca106403e8b970026011c024829d054243e4abb952f0d3a3cb42c296a909a6200c287864d10b52cbe28f81332692051cb37859b045e5d9ca3386bd1b7a083c1f8810d00ca10645978155298a0a84a8485110b6235da288c7990fbd13ee17182e509f62d2410085ad16e513ee17282e30a3e04cc9a481472cde08bcbb394671692166c288820103f22dcc5938b6d09f60a74abb8b6116e205946fb4b498a3e04cc9a481472cde166c117976728ce36f410783f1021a019420c8b2f83d6024c06f837102b5147e11783f1021a0194ab18f0905a207740ea946f009244842848e8e874747ec12c91ca845f08bc1d1923313810e8e1d1822f00ca01f40248047008a0054009971f12260434b208c4116a246f40aa814d169211f4a8994ed2d1a147c0f546a78982380228fd64122e253b44419121021a10241e0870102fe147c59791170d72127442d8dcb0bae166c3534b49922608bc62091bd070a244c032807d008a08bc620804922422d4400a801316923a3e22f944e969346f40aa87010e9a3a3c28f9117093a2d245b54e8f85ae0b846608cb70b66028c65e8bcd2dde1952630cb49196e0b5c5b54c418746423435896412e3e043420c94410e961a5c3a4922924864e0cbe6950120a631821d1c22f00ca01f402480472e3e10641f58185000e270412c824d1e0a3a3c358961f0ab6481c87c94c8845f08bc23e8c3d2c8221ec914806500fa0114009971f021a10643808f432cda59ac15a885b0ff60e8c6204f43845e019403e80471e86075c0f28e2c9e8708bc23e8c3d0e121c04b20887b24525c7c086885b070a0f0c6308b2f0d621f82630d3f11006587c3b6977e98835da47f2875102aa0534b4681ea845f08bc61f8b3f05b648cc6364c3791064f7a618d75f0a712cce6308b36845f48cc11785b32dfa2cea597c7072c821064b0f94c92f5a3e9a25fc7510d625102117d233045e30f4b20806500fa01240238045002a004c086842f04022204b5c86b10d721d4438485031882266cb1e885f0caa50042f28f4312a60fb40c2800700b259b41d784bf165e2c8459982b91ae912fe6188c61186e574c051849d136e2ecc4a484be9e87077c2e5885b02fe0e8c7a1422f80ca01f40238045002607e4ac3822eae072204a3856fd98760b6c63456ef83f25904311861911025ae433b86b10a721d44281899b0d725002b5cd53720e930c662982db186131066208b40acfb59f40d955c9ab923272b46c4c92c7959f60b8966aacdf1ae43dd961eaccb0eccae9565b8b66335ab2cc60503e252a2914c6b90f5e587a8e4c465000d46f691491bd2391447e2e48802a21f448488b849d16a3443c1268b50a21f447c132910ea063129c24e9030ac8b18042fd8c8e8b07174c2c156418e46511ab06c30f0649572659d82df1875540637686ef10b5318662f82db186930de61b82db18c1310662082db18dd4e2e64f8c7d167e07d427b960d271654049e88c6d194a21c4300829d0c96316c4ba83b32b91583659f84f703ea30fc16d80b50e1231b465294ed10c6180438787231e5e3212b05ca3313a20b6c5164f2b8cd63caaaf2c733197e0b9c59b55018e4a5402adfcc6d18b60ecc65255bb853a3d0aaccc2e316d95576a0386870de64d92978c3d90375451e18e82b49a7734ec97892dd094e451aaabc81510321612aa3c81d10421612a8ec7b12b7134f643987e09857218c3028d7497cf59f46158be7076e34f2615c3b118554906ab1966524814ff617182e1170932fe5b58cbf18bd2cae59582db17a549069b582cc8a4f149c0a092a4a47302fc9fe47918f0a1e44343520f8232056a6bbd7231aee0b941718b769aef2ebc1708d769abb07540ad4b97972e357464551a9a41e468c2ac91a8a41f156c2ae92e49abb0b846ae51d985ca0b9c63151d7987e0b7c59f517da36a15548d84bb197622e128bcc21100ca1064022978ca2e344842ad855922f245f41378265239245c419091d8a2fb45e48eb917d24820c84914517984aa096412691c922f20c84907523386fa5472903d20705ae0b545b6520799720b845a551d18c6618bc8e6c5c70b01448689091cd04b24802890c265049a48ca88bd11704ca093491c5117a40e09648e84b758cfa44825a8c259222d27064e08b7516a154fe55582e513b532fe1728d4a96930b8416a8b4896eb0b5c16a8b7496a32d441708cbeaa3b0f34add53e986024e3a8fac419041e1af49f49348a39348a48e4825923e9540643a8750a453099491454798eca3662a2bc72506152cc659a835f1661) (q (ReplayFast.packedGroup 6 0x106420d87230a06133a0b5ca99153a105c20c841b083a05aa04ec6170139103605b84ed0e260b943629462869b0d341234021a4660082203c419083a16621ebc417083a04b42be41fb83f60f5c20343e5907e176a0b4c37f27dd027620d841d1cc1008601087251acd008688b8a9d13ba106c20e8a99013a2a04a678aa508ea00841f280a3141a0f247974021a22e2a746b380211552027454081691532107420d94cf154a11d401384170032106405894bb0c4653f40f18a9f1092167c551851308424c1a1f2c4170832106c8ad844d229d05a654c841d0836533c552847513ba13840b483e5081a458a1f2c02700325c0c05841698136028c50681fd281502760108aa91ace02740b48ab507ca283444083df274628e2206c4170832106c8ad914f0e96113c8b443e591022a644ee8027082e00640c080a301624e649368a9e82d302740108aa913ba445c54e8a991ace009c00c841b0fda5c0c50680b103da028c30683b50142459c45c8475120e1d04ab28aa4813b008455489dd222e2a7454c84170832106c20e8169156a02740f68a0d23ea188c5528a9f08ea05ae21092fd08622394551416993ba2a6401384170032106c31286170c4228340588aa5153e028c23a8421229d02762f283e5222e2a7427080b70c7a106420d841d0fda027450680a302ca0ed4aaa80a1051e22e445e890712ba22544548fbf0262035c5528741059a178c424859f154604d4537823300ea28d204ec5e507ca445c54e84e1016e18f420c841d23ea2a9423a8fbf02d625844b288c3128e04c425c8599095900864ee9117153a2a64270841b083a07d47ce85e5013a2a94a678a8102d22ad443187ed0c9625d445d899900422ac40508a0d0c3a2a7c3bb88088143028c7d740218142445c54e840d096a191c4ee8a9909c2359c0108019083210cc36c8507146a01f403a90f28867359c88b8a9d1f3a17944ee8a9909c207d40b48ab510c6192c4ba899912e6107420d809d154a533c54080b70c7a10cc5379053083a106ca678a8107ca04d444a85a102ca2a7c30e8a0c88671ec4219440d9f3a17944ee9117153a2a6427081f502d22ad4431864b12e6107420d809d154a533c54080b70c7a5874aed840d095b10c4551443390f61fb4404877329f110363d1950e82d3107420d809d154a533c54086411f3a17944ee81f5222e2a7454c84e11ace02dc1f888751eba1fd430d8a0d10b6178c54f80a302ca07440ed8169156221a49a793b300e604240ac41698f5e168455140a1813a2a947ce85e513ba07d488b8a9d1532138405b80270032106c20e893d014212ac206886302d110364ee9117153a2a642708f9d0bca02dc0fa893d014212ac325934f12e6250c2288ec282d32ad47ae861b01622a7c2a091648143445c54e89dd016e2a6427081f51f3a179449e809d154a028c506861d153e1084254409d9f3a17944ee81f5222e2a7454c84e11ace02dc4e5840d08ea24f425684a9013a02843848ab510c656b43f5897312ea39944a1895d133205a476184bb0b7e202435487170eae1a444648433112124f649e893f128625dc78584ba9f3b191c88b8a9d0a0e277454c84e1004e006420d95ab154a320450680b127e93cbe14e82b49acf2ab44ee9117153a1c4c2768a991ace2aa4285886d1e5e223488b8a9d083a3d747ce8aa51502070e2f481c29e5f21b44ee81f515321c4c27680b7004e105c00c8a0d0162180c051934f1e5e11448a84d6793ba2a7455684ed0a12223454c89dd004e006420d94a31ace28340588aa50146514a8fac6191901472e5549175a2ea16cc55851758b4e414e8298aa2a2e30ed4ae951178e5e106420d80c509ad414e3d7950ea0834b5c7f2c46921b93d0e20c841b0e46135a784c419083a2392757c41d0b5a16c42d18b112efe2bd269dc723099d28e651c84192e0634ecae38a1c9a77220401384170032106420d82010cae140c50a80b114321084218914d2602127c97e4c8182e6559251cca1b2e2e37dc0b98ae502e22a240ee816314722ba46408a9f13d221c40fb87ef1a762b5c2758e65157d34ee20c841b09ae1cbc3918a5515d64d1455f4c81aa2a37dc0ee8a3915d205cc5728419083632042688ad72b562afa640caeb1bee07744f48a3915d205cc572841908362afc2859345190128e66fb809b02e22a240ee81d1083227a49f68a9f1e12136475795c72e4e2b8c576813510d629dc51c83b329122bba51ccd3b202a4104aec8a5505c22bac9b8823314713c2669d84190836528ca7984d115de2bac56b83b32de13abe0b181f302e22a241f281dd1a7605cc57286390136231c173970315d534ee20c841b016a02dc69d4e8f818a4d8a6fbc1f9024206da6dec49d157d34ee56b8c81a6c629524bcc11d036d14460fd83cf036d0e6e27a897886eb4d24ab1422f87360cba086c375045e043435e96412bae14449a44c2b96fa0b846a1451f97060b846a44511acde1064ad794c886f30de464f85b119110de62d985ad191904361ba810d045e590428883792ac64234032844516e207540f193d1053a320403e8049008e011435c80bd03ba10bc28f48838b6616b46af451f90ea220c44093d1053a0a3c3a682af248206cc28f8dbd271630ac69d8dd98b6658ba615cc5518fe2eec63c9473185536f6747912099031ae41f884bf10b6) (ReplayFast.packedGroup 6 0x14740b485c1133e189c75789dc933f28942d085a914360dfc51445c18b82267ca4489f58b46286a4cfc5c1133e168c577499f8b56267c5688a1504020e140908dfd2869267e2e086830ce2105c20e899f14522bb43d08121237d267e25b85c1083610744cf86310716533c0b583b31411267e25b81fd0b46260e1c5816b07662a244a2c1212b0d231e2d18ae48b83188c1bf85ab14510dfe20b841d0f36231a0b4c1690b560dfa25bc5c1130612744a2437f82d23c2428e967706fe2bf431096d686ff27b425b837f158512de1db95b102d50dfe05184170832450c226914082d33c2428e841b096e0dfc57d89f515c6188430a8ac315fa2bc40b489fd15b211d44cf914493fb445c2198a5713da1b9457c4169876e05a24fac9f513fa05a24fac417083a27d450692df2532468c2a1831b25c927f61db8afd0f2a2b0c2c5899f814627b21bfc4b70a3a28e41bf93ed02d60edcb87970109b2168c5778709157e2bac43789e90a123f7c88b8a548b17105c20e899f22a6150c8ac437f947212dc28e86210b1600840b593ef040629141bf8ad114ce544c58c86e513f929161bf8b1e947312dc28e85c11306251424e8a3915a21e6c30a8621082e10742c08109148a05a60b4816a948b2b1c0b38ad50fd617940f78865279d28e64a28a0d1b7a1702506c41d147112de784851d083a12dc51a8a0d0b82260c4a2849d157e28e64fa85410ab24a748d2831b25ed28360c0841b083a28e4576838b02d60ec45068a889473060420d841d0b422c441c5816b076228345474a359d5e2b8a506d4cf0c5527d620b841d0a8a156c96f44b79e12179420d841d096e27d457a8af103e2533c30d8a8b15fa1fb47d18863076a54f44838109135e50ec3b9880c93eb12dc28e85a713e927e6983858925f9251620b8419083a25124fac4170832106c20e8b01299e186c5478acb162a0ed42e08983093a251696f858925b112de784851d096e2c4457a838b02d625144c189f501462b2a4a2c417083a0edc2e28b14896f12dc784851d0bca07c44a285a715b2445c52b84b5076e2bf4561870915f21c5416e839a896b27b488b8a5705b63eaca418af909b212d24c1c419083a450c2c4914892bf3c7cb8d494582d60e2cb3c48c582d60e2c57d45bd814639d22c5c3b7163e1e6c0948385065d137e31c81cf118a260c4af858a896f16dc0c08f090a3a179431784b716222bd456584df071605aa26fc4750b82059c0f783b1151e1c2458784df0b7a3cbc52f45c18832106c20e92e70b124bb225bc417083a12dc2e28ad0896f07c40b384dd096e05ac2e0838b0b7a2bea25bc4dd08ea07c40b388710c9625cc4ae8945128612da4a2c417083a2bec2e2c793118d1706010816b0716299a25bc5c50b8220d42c484b68b7b11d41f48fd30e3a02ec4a285bd12be16342e049cba7da05aa4d8c475136123ee4cc88fa92cb106c20e9443032e2a2ca678af0832f07bc0b381968a3b259428e89cb02520c5c7848ae313f2106420d841d0b56113495391f1255244d495586950eae514479249f9882e106420e90352545272e28e8965075e50ec4e5832b06b60f641ed83c3079a286c5778a8902d607bc4df890992123e8a4e5d43b12ca0f6c18886830056106c20e89cb08321074334813b15c6056c10089dd8b4e2ba24e5c30f299e0f14318451d92ca0c8c18f8319082e10744e589dd0b1227e48f79133231e4a5c01d96c301e222bc4a6851d0cbe57fc130925693f3272c22689dd882e106420d92a7253e47c48c891351bc21a5458393f301e1272e20b8419083a4a8c22692a892cb10744b285410ab6272c19183192325272e4b285590a82105c20e91bf062e4ab24b2c417083a25948df8317082e107480e92a292cb105c20e83230632463c2a292a292c3078442d493d8d2a4d5a463c1290b01229e0b883a4912318ec31c85208337066c0f696a290d31a5477c475d883a105c3a0c1290af9196e01d865a86a70bfc1a9835110923aa238bc849107e1f72354c8732ae110161e6840484631aac11845c3a37a477a0ccc3e707d229120b5c16b156a45d45548199080f009c00c9489016106664ee816b156a45d45548199080e189435444078042170c4fc84170836101a0ccc16b156a45d4554809d154a00842e189f9083610740cc91270b7244aa203c75d153106668ba8aa9033200842e189f9225906660b58ab5013a2a9431c80210b8627e45568a4b13ba02d41f485e50c4a188454c8a0d153e13e40f6816701b6231c45288a7080e4f244ae88bb15464fac0cc9099026a0a3c1d78a81220229ba354ca99014628322e1c16b0e122ad22dfc1af0b01162e2c585c2896b106420d8d3a82d705ac8e544ad824206ca0b5c4ad141a47d45528a99096a188c54f85bf08662a7423a816a8b7f201444644b5895a283440297031119101e0988406895b277420e841b096a20144468433153a12b4a678a810042292c05d8a990c1a07b405184e1014222e445e8943115224fca6880d708a212ba25ac805111a2a6430680211496106420d8aa9096a218c0f887231e86277426780b3014613dc3a5957d269e0b5c039962b146912d655481f110c62a6430680211496106c20e8a9d2c2e192c4b98975128626647e98aa5299e45c454044ad954a2a643068021149612c423a89b112c2251cb3d8fd28867)))) (q (q (ReplayFast.packedGroup 6 0x17743fa8632897300640f180bf0186057c06f815a896f062c73f4435972e4764acc8b38886732fc9fe8c2c886321bc752441d8d2e1c3220dcea12e791066280904c882f117495c4407a1b2113c86f43d788a211a496443c586ce0dfe48188ce8683212c41641b1a59644f20ccc3db065d05ae43b926c80570e04b4d4021878a558200ccf0902d60dfc015801902d65dd457485a3004105ae010840700321d72015c5a70043006420b841d00421d0457140218042287400c86830ce2106c20e853d0b5a2bd472382010caa05acb93885d107e21dc0f78afb0bb62bf43d08af1076e182c3bb90c12979008600c8417083a3204010802b2b6a06645788ae315ea179c090910523621514989419982420064ada8c81082e10740cc85a1220a2c0428991af0aae4c4a0ccc021003256d44ee402b80425b62013c71310fd00861eb80199e1200ac2d380191e12163200cc021003206640d84019804e006431180b083633c2421a802a83333c2401585a30682220421980210136009c00c80b1030206c40d4862323ea527ca8985c5033227a426c816b08ea02dc21881f3083212e42339424880f16acb8743418042009c00c858b016100ae0158021004e0064058402b868200840d8802b02d612dcb3c4341804206c44e5802b8042026c2f285c1005604a41bf86210c2a50ec3118afb15fa2bc43b98a1d10d6059c3f581ef076e0d02015c99f0b82080431f802101361a0c01584170cf200641c29749080e19fc0d881ad0346162c02c8ae7064a056c18781e328de1b6486294bb2d4d19fe57e88651586026c20d841d143a18c40f794cf2b4a2a2a2e0d67715f60dfc51a451d83f206cc256c1db02b5008628e84ad0042161c2c6d6791d5e0dfc574451d8b4e12b226fc46b2605137612690bc82d310c4a68409d90de0b7439f4021895a05a404e85a30042188455f402185e216ac2f284350c46185450a8ad1158e2b54a24970114e613644f0813507ce1fac0b381ed00422ae488b8433149e2b3c38a80b510c2137a010c1ed026a0f9c3f581670c7602dc21888f7118626dc4a594d1097a293c4188021076e203a21ac5a3157d027621a84ad013a168c4f44435895a027421a86211119106620b8419083610744fc4435840219fc20b8419083610cc440936d13ca168c21889e90c4218544f8847525fa11944bf931a813b12b426e809d0b460664219888d291218844fa419995ae188c50c409d895a19fc20b84190146027431084f3033216248a6915d08ca25fc8b04199882e106420e915f089a454a04ec4ad014607b40c084dd013a08040b482f1118e18c40b3887726da136431d85ab0b462bb456b9449222e10cc53b819914aa2bac09a80b50869027630a809d23ea27d42d18aef15ae445c2198a550dca2baa26ec4ad0bca106c20e84dd299e185404e91f513ea028c0f680b70c76106420e85a308622a24577915f1cd60594050858d2971137627084ad040214742e085c508ea13742d183d91435137625884170832106c29e85ab0862137497e93192b5211943a5931a8b8b288431188c68a3b138420b84190302028c2e28475118e1884218851d229a4574232874b22c1171620c841b083a456c2c491648a3b2884585851d160912b678484ac8a3b1b94480802114b513765768623145112b620b841b083a12b4571851d15ea137450e91f515e22b0c2c5843315b211d421093070a8a04848d5458ba912223226ec4ad15c605a417885b115f613744f68ac30146108420b841d0b1645048a983230a8a442a28ec4ad0b5a2b8a26ec3af071605ac1db8afd0f2a0e1419344ad895a20ac1bf8afb2cf22bf442f83af0c46185450e8ac315e227b40f680a3033912b6256816b02d20bc425ac12906fa0c92256cac3095a287428e8afb0b8a2bf41db81ef02d2179420d841d118a2bc4a67861515162bd43f684b515b21374a5448c5876e07bc43582f1118a4d2c1ad87c5297a042419248c5876e245c4cc956e8b8b147431096788a3b12b450e81690bca105c20e84b702d614742e28afc8a3b0bc41db8417083a1e6c2c0832702120d6c4b2953b269512de1f987bf118912b63118a452cf105a628e8f0902d212dc50e84ad0c4659e452284ad93062bf4256899f284205ac1d989451515267eb6b8afa895b2b8c4c18afd0d0619c420b841d095a2bec3d0877725ee150497244ad871605ac5618ae3133e260c57e85e5095a47d457887eb08ea2b6488b843313da27540f994ee933f105c20d841d133d12b60fc89831bea12b24c1c62713062b8a4cfd2ed0a824b6a4c1c12129122bd42d78afb082e10743ca91be896f05a428e85c1096e260c4cf8a150c4e2b524cfc1690a3a170425b8983133e28941bf85a91451267e28e81690b8212dc4c1899f100a14f40918a3928761e6c568499f930628542f281f90c3a048c5658ac7287606cc43187eb0ee605c44068a85274e26ba4c1cacb0b422afa4a2c1f9128912de28e81690b82106c20e84b713fa260c29e85a10b4a18a45888b15299e0e2c5048a8e930727f428e81690b8212dc4cf8a39141a2bbc57681f91305283628e81690b8212dc4cf89fd1472292c58f812303f206cc0ed817102b628345494a4b8a3a05a42e0899f148b04b43cd943a947316a45748b15024607e40d981db02e2056c5478a0d86fa28261d9816a93fb) (q (ReplayFast.packedGroup 6 0x493c374922a81db276c4ec89e3075e18941d9935313fe59444ef837b038627ba013c027081a000c10782112bae0b2c42181d501da562c51940ed80061dd401380ed0702084410782cb03c6575c425885710864f4411183f10ce60a0c15d908d2e5e169ca838aa081db575c108820f05960754ac440278eea18dc20680030446083c10880ed097616ec01395d70596214438780b32ae61c4453a45bb800610343ba80ed09760b9c25ec213042249641c89246897721c411182930d8a28f425d83af07660ec458d8a2726a6575cb288acd0e1e0dec0e18b02897702dc0fa8223041e0844aeb82cb10a21c3c42581dd03c655cc53d84bb06b60d7c14182bb162e4234a8385a715ed12ee43883e312424e1448e85e5129212f425d842f08e616742f08af716061ea409a85ba81db000c3ba80ed0426083c10895d727a20b2c425960f15210a4e111820f04224f4456f40ed8446084c17382932906009c54385c515b617b42f58a1701da2b82149c223075e0a4c5439353013640ea3bac1bf0006088c56e840d14761b1458687130c7a084c10782112bae0b2c4f984e910a2210c42580b303ba0754ab983ad14f22a3438894cb154d1c461f38213041e0844173886f03e64964923921d0dd30e4c19dc39506720cec9fc46c5841e08449e8440d8006083c10893d1081910c61ee8df6881b000c11186c5081a13a44fb84eb15bd10360018211041e0b2c0ea824b289e265cad086c50006575c42895730422083c16580b3081a27dc5558a7b05c221c41ae93bf00e656ca206c6c510da1034171953e881b083ca2786c10006084416580b3277e479c90e8073049e498421895b308191b16001824b037e088c1078add161a27cc17284e9277e479c90e944f00e6094c4cb847d2e8e2a9a206c1bf0006088c4ed8a9b154e21b40fa8385081a2aba32bc0b72b6510c60df8003044627cc4f1843113b513a60df80030446195c27489f28caf06fc00182230a0213b456e462593b627641d889ce89d313a44f1441b8a7615fa1d3c1f310de106a149c21304220e941d381dd10960a4a1fdc3fb142e282c013c1f3004d0fee05181ed07f61c4c05b8e831ed22aca1fdcae112022a6a1a3c3b32e35088e062872f052506fe00195d7041e558c10893d105960754421959e800748cc5248211037e280c0f78223000629a443283b7056a0d1c04d8a59149a1714ad28a46868f084415a809b0339088e5268223246629240df8a0303de274c051800314d221941e194b7148d000e3848002844706fc50180030c1a088a0dfc003068e29740df85e52e050d1e0df8003149a1804111c70914d106fe1ec88a7148e000c9198a4913a607cc0df8a5d10e2293427b864b12ea2664384966514d108163f694ee837f0064526923314921a1433986810cf6005cb8186230c4a1864529842d14d22964b9d83b309e6108496e92db0a0611d4528400380062704501400380062594523865724662924530886f042607bc0b283b107b60cb4193810906b60fec48e88bf0409065e3fa882c800729a49198a491382280c1db81ef0cae084c4e581bf123a22fc001832d0212088c52385c514b217e40cb4223a46629241db81ef02ca08160c9809b26a5000e53492331492270450181ef139606fc48d898f122a241c48e88bf123226941db865714c221bc4e38205041e0f0c52381651f4653d44c1838106e20e145168997148629941a386c505e60bd43d387c90eee1dd437480030e22088c79895da8007232446588b511d20a5c00180810222064a374c6e90e71260e9198a4903de06fc48e88bf04260cac08489832885272e4e08a0314d2195c9198a4914c221bc109835b064e0cac1e18a47021248cc52483b703de04a4529860b29b1270632b821307b2267e090832c8caf195c47148a7842608441e488a68caf0f6c4e58a0314c227044cf92331492084c1089091148e275451683471f92246c412881d131e29344f08a5d0cae1364b5649e189ea2776301948293ab272c53089d30496280c10982112122291c0b29233149207bc4e0886f05ce5c6c48e891b117e263c5269697014613e4ae691132262064c3048f230e75272e53089c12466292443783df13a60b9cb8d891d123622ac4c789cb24662924173820f04220ad404d8a4d09f21cec9ed80d8939748cc5248a6113a60b9c437971b1236263c1078a2d28d61cec27c8a4c93831dcc9198a4910de084c10883af2122291c1d88a030f2a2994090832506b60dc41c08a43145a1e9c1a386c50f9226a448f96bd03e6274a4cfc20114ba1e543cf8a650b5e294a4c1c60d149917160be85c492cb084c10883c72121252e4a585410a8a46524a5d19d0ab64afa417c86b2b65204e43882e12b652046409882f10210c1e00c8306928b1acc13f9426886307dc27487130861240e0d688f7811a52fa463c7450e9a5d4a462c6950d1a47aa461c2531e45042e4d6803f02151d76af481588e831d743a0845f26d122364469273250a125493b488da5064a2c24d927490ff00643fd87ff2ed12176518807513b120064e7807514011d763a090ed08a643ba3a0c45b08da119c97f46838ab2150c989467f8aaa154c29f93148cf311fc8c446718e4604522e2c213042220041d645c183de07b44ed45a183e2180c27b80a3269d1636b4b93528b17270461e45138bc6) (ReplayFast.packedGroup 6 0x3c1412e8ee0943f1ebc05c4a1d83c604840ad4a1b90961d424b0c1df12c10e4e4308392874f0b9c1d346838aaa1a0a4d8c5f51361027638a809c94330f2ca824a15876e34320a2c677028928363218ba6844f010c1134a0985ce5d1a501c1f318d527f605b949880e3030403849f99d4e38324fac03b135514c60f9973c845718fc1154225827e08920bbc1770a6127c63d5973893db1c9c91c49e983963aea4f2c1cb1ef127860e58fec93ab072c71849d38396412a4e5c1cb2089271e0e58fa09383072c7de49a583963d324cfc1cb1ded265e0e58e769307072c81448cb8396410a464c1cb20a1204e0e590108dd3006415b8003289516361da94d8883307c49e5439583ea4d3a1c9c2df1a090e4630496e287175114a1e416d82da54c21bdc7ab2a510d1e36c94da867b0c7c06942c187b2034e374858d01a64f9c160833b80060cec16d82df15550cee6708002858308442c682b5067a034c001820f248a485c160833b13ee276c4ef834720f6136427a94a313e50d1e2c680d303ee52244f9433b8b1a034c19d81f503e60d1a19dc20f067a485c108924507163d9c04d858d01a60cec1bd886d10de0d1a1bdc58d01a62aac438948916190cee00182bf07220e541608393067a163406983e9067610645558a7b202a0dec26c94a3161910662c680d3000610649f284d909f2528c56443918426084406990910b1a2a0c4ec833d00061c2454893e70e2a0b7c27c971d14fd0cf606987090b1a034c9f3833c868f5224553433d80060adc1a3833d0b150d1e465839101a6232410982112122000c107881314fe0d1c42e8a330442170c1b88a6c90270cf42c680d32912084c1089091130603b440949838426084406990910006260c54689d9146202d49ce498390de000c1a38221147627440fb935301361062409c003041e29e453589d7145e0d1c05a850104ba50f440948cb81a6084c108909100062a4419e8a3d068e08840768a7a87231634069948911921634109821101a6424400182b702420cf4192858b06e2496c9248391119523262c6821301a623243ca899e9197000c54689d914622a449ae8a6a9193265c19ec58d0426048419e485d87020aea3bac6730cf61b7a388ca7f02ca282a374c70901a50dee31b800307d2084c1078871290e247448a81cf06f62602362c5592be913a6362860509d11b1650f85eb144513a62fc8afe897b24549e4891d07d202d40f9932d096b0cfc0e7440d90ca5c6c7c989ce87f300d4b7d4251910242c2069c25101a50cf61c0832484a309441c1833c8717000c109820f0422492c92a82b924490cf6339868105761b64386425184260e041928327025237a20dfc1cb1fa1034e0df80030426084425a80d304a228cc53f833d13b60b5c1a3822114da0fe41c8838b23b50fe6109821123ba0e2e12783711dd90d1e109820f042248441c89212867b06fc5198003081a4d4c0df8a330d02083c9378a9712fe5164933926a84a30cf425a800305aa094447183470dd22a544ff84f300060b5410784bd0e965c7c8514347837e3d6c00182d507660e2c1fc8a8284a3007c1078017242e4784128807d21910cf625a81bf00060fa415b8213041e08445208a310eea2194b0589d1242e3d9c9229255016a07cc1a382c10726247448a81cf2bb604c419e87a306b228ba1fcc4f313b10e2e001821310ca0ecc4ec80b502420c941ad885d2b65088e0b9861d2929034e25a81bf0d8a088c0698a0b037e28cc00189db05ae083c1c540d3837e083c1fc80d31eb61dd41c5d35311c65c7c851874b1e660e2c27491e504a2433a069c1bf07f24d4c93496511ca25a5c471861901a50dee3d19604844712d40df82230e220fe41bd8b1307662a321bdc71106f617940df8f5b0dd217a43008b0902e637da374cad307662a0a1bdc71104220ad443881f70006026c1bd83b30dd255044ec437b800627fc56980b506f51dd652083b314611c460df821114662acc553886311920ad4001840d0e21088e0df8003044628cc5598aa7119210343ba48c98c022a5a3bac1bf1566218c10882b50e23000c04d8a9713b602d40fa837b89ee55ec325422384462c4c9a9809b10e2000c56989ff09ee4052111c1bf0d8a0fe4001820f10ca088c48e891711562664388837b26a6026c3ba88c913e602d40f980d5242e09448f048c98c0217f455e85e50bd6180456288a782e607e4771477594461804508437b86f628ea1fcc003056e0b54b0542238426083c1fc948706b6088c51d471190ca12d440780030fda28c454682d529061ba654184f713b11b160c0858c8c4b2194b3245bb89c22b4a274ce51243512ee01e9606896b084c10883a502e25a5c15a440d85ae276a1c5c0190d0a19cc340867b2e750dee3008a36837f0e2c0df429382620d42111c35d20fa29e20e1c0250d02123c56685e90c0618045818a2706f62c6a0dfc21306fa3dec25a8b4281db0dc4109820f20f9009e09e95068007009c0018223037e1b14285402780061dd401384e9052613ac36289f6804f1dd42068003004e088c109820f0422575c9e882cb13a221443878843109627dc05981dd03aa55cc1d694cb10da276c0fb89d913ae18dc07681c307b627fc1cb83d9139d0e5e3f681f707ce18dc0b28f8d0c0a25cc9c28907112a0cd41cb41c387ce084c10782112536))) (q (ReplayFast.packedGroup 6 0x15426d89de8177180c2de405b92c611c404e405580b6015439988e280b7034c1ea80030176015416f805b0e2a034c1d782312e3a282a05dc05b0582273a02dc00300aa1ccc38a81c300b6278c4ec81bd13fe21841e7833b02ca000c05d863d01a60ebc109820f0b82276c1fe891d122a3f649e495db02620b143d1833f06b2275a02dc0d307b62b5c001805505be060406983af0052007c012801707f633bc0698055075e000c16f87152e390156069805b05820154104829307862a32149c0d305260e5c1e680d3078629fa1cbc0d3075e000c16d94830c0a180c2f68a830b8a2594584429381a60ebc0018a07145e17141e08a2b141613a416d9482841301544ec81c38786034a02ac2c100b6034c1d7800307d20a4c02a89cf13c627cc0f88165079e18f405d89db290e520c48e85e50c0a17b42ff8949039e27fc4f789e72a3253442c787f508e6526c4f5405581a60f3410481f5000602d4149838f0582070c06983af004a1a0410783d3072e521c48e82b31156123c06e807300aa2b441c5874b277d0e5e1cb8a0a87a71c240e1420980b6034c10483db1625082602d829315ba0b045118ad7154e0594001871d0c7a034c1d7840d0412219448a84bd2bb50a4e160805b0006034c14982db095e0f4c1e68aa6895f034c209c3cd14150f4e06983cd00060a4c16d81c30e120e5ea2e8ab285270b040e1805b0006278c4f9863d01760f3c4ed82d513a20a4c38489fe8527276c4e7816503e2034c1d7800307d2084c1078f8d072e25cc4eb836f052622521e7c3f3144908c61ef80d28413034c1d780030426083c5538add14f221948b6971b15e624744a481688387016c0698209144e070c1e9833a8387034c0e183cf1555070e58680d3075e070a104c05b161a034c1d7820904622c6c2098aab0387070ca41441387aa034a118c0d3075e1814a418412841308c4069405b81a60b0402d8adf037a0824118c3cd0675082658d8a2701a6082458185c515221fb40b2823108270f34555423193ee289c0f680030e3a18f406983af07d2084c1078865081a247448a8fd9130204c43d184bd06b229ea104c9f7144e07b406983af0fd617e456b94ef155506f61ed80d280b71c2402d40a5959e582c16a89da80b71a04107841300b65c7c4e890a31596027e4e8800305aa289202dc41313fe278c16089cf01a61a0410781bd13b6170410483c313b208c44e7816510ca092c4e280d3075e000c10789df0c1a1894a5b858d1aea26dc052809f057225247ec91d329a2016c0718a9e88270b0456b80d30006104c16d8a9b078629fc388800305b6282c0f68ab3016a034c1d78029003e0094340820f002e5a5c677860d01465734aaa88b9117a0ae44a188a9127e4474a6880d7095e25fc2178eb888270b04400820985820094340820f091e5a5c02a8209046325fc1c082848413092c0698213041e0844894921d248e49648f39283010200ec10a84130dd6233446c820924c20aec199908d046249f2104c281063a0c7c9469185251e1a3c10440558496034c1098681041e0844143828312fe0c74894921d248e49648f390d1250641e48c280550102104c0738a9e95a3000c05a8a31148228045198ecf014628da567c003056e0b5cb05480195ae034c1d7800315a20b6c5678865081a405448e88ab12c620040518ab713fa28da56bc3cd01a52b5622691609363530c4d84ad180061a041078a332e3e428c16b8aca959f1a04107971f1482428c565c97f277d2b1e51c8158958b01b477f4ac390da524243cc0a327710f4643c879f07a220b255fca6f03692af60fc943103652ae6061802c956b0dc4a40461f87ba05cc30f8df695630eb40f582c728a9229e30e88a6955b56e471b8a5127b1132e378869f0d6224e40088013088a111c24884cb14ea29dc9c1885b0db621cc3304aa98d2609a481e95f1042d0006000800902212a969de94ce9547214442187da954315aca0d4a9f840e3c5254ec6150caa074cabb439b8c020e6a54cd46d2d7d2a5e1ef81ba8df71acc10786990fa24dd4ba986fb0d0d2a4e359827f0dbd237635a973088731aac02e82b90876237421c40198032557227dc01909f51e4600c8790951f0064ab34a8b80323bc2544c01920dd2a1600c8b7481bf006406f4a8180322f523cbc0190f2d202e00c880a94fb0064b544a7780325eb253ac0191b8920e600c883894c700645314a7380325c92537c0192a5929b600c95c494d30064ba7416f803205ba533c01929a5299600c977094c30064bb44a5f8032532252ec0192d41296e00c96b494b3006476e4a5780323b5252ac0192859294e00c8e9294a3006478c4a4f80324172526c01920b1292e00c94e6824f00640934a498032501a523c0192a9d291600c94288e3f006438f4a4380324f3251ec01920bd28ee00c93dc82c300640b047f380321fca51cc01926a128d600c9354805b0064016468780321a1a514c76d0b9214ea2b1c563041e170c0698a29063a28d2514c20f0b86034c18e917a8ac728e40018213145208842b1803f04a6496c9db92948ac7084c8f591dd0ac647b2514c213041e471c9109213244600fc3e08a289473083c19e85c2946b45cc129918a945f034c4b283df140d28b601f8a298eb257d2512c0d3079a276a510c0d307b603b453e420d81ce1d64106425d830a) (q (ReplayFast.packedGroup 6 0x22cc46981830a2a10440a98ead1c263bac10e80a90a2e3fd40749621115e2534322908d1fc6374418a8f98801f087405485170a2a3fd400785771d5a03a401c853d073210540f381d902b6044445788b31dd6253446982071112014c0c1c04d0c921122029c0530a7a087405485170a2a3fd42088645211a3f8c6e8805d0305003e10e80a90a2e14547fa841103ce18fc32188530c8a0784756800f211a3f8c2c4831b02a610341aa8f991f6623d44a289551e3a374419985ad1a21078610e80a90212026c0f3863f03b20784320840f08610e660418081073110c6412862c882310440f381d902b210c410e8575015110c6711844d0861124e10e80a91c26124c8038ed10a8212cc83144939c26087405485590a863ab42598ff4882318fc322847108b611b402684110a0e404a0c1cf9903063c72218c3f9009a104471484671fc50fe623283f8882715ccaf6418384fa060a206cfb303ce214c1aa8f99128a152466443fb8d661b7a1e9c63f0c86116c711828107a6550a1fcc4590c8619147f184711336388a1e9c24d1ed90f0601d95f487333fa42498f46872f235c49e43918d861b1c5e3438b86c6594a19ac63f0c8616cc15dc5ab1b91087610e83db07b20cd210ec21d0bca07640f082bb1dc60cd215dc84d108a5a2210ec5e503c2087421882ba867b04b4288433b98fe17ac63b4339803601f215dc2bb0c7e190419c8d9d1b5217c46c54339867217f42f38da2867336442f58d88866b0aec31f864105e636a46ce85f918050bce1608c090bd63002160c5ed0c0a368a10ec2bb0c82087416085ff2d8d0b0660085e717f90aee70282bb0c7e191417984970936227470282f3057618fc3228505093e125c16042f3857618fc32282f31fd2128445842f3857618fc32285052056109c2528e7285770aec42b884510521d4215dc2f30c8a190415d848b066a51647f484a10e9640aa19ace730e96129481542f38936127c24b863f0c8a0bcc2838fee85e718fc32284270a0e39e2160c4271cf10aee33a86810cfa297a10ec63f0c82087460a8c030bde308210ec63f0c8208741c88d8a85231eb43d58a5e84eb0fb431f88770fee237212ec6011cb908362e6858284131c1c53186cf14bd081642888430e561c9c0dec09f0fb9042e75a825c81ab0c7c31a40a58c024e1204fc7990f121a1a02ac2db05c230ea014c0bf0186049a012c30f062223c200fc0550006027c16b81bd01a6084c107801f079a0f0c1ec8a95139229fc5038f93122a4f240768a6b0d4a088419e831d2426471c996922322f61a4c38d87190419007e02a8003013e0b5c05a81bd01a60ebc1e683d9014a007c5158a0b0fda103448c891d11be22ac01280d501ba53bc2528a10804b000c16b80d30426083c1c586c101da2814352822106ba0cf418e82752426488c8bd82f30215007e06983d92d2e0a44104809f01a60f341ec80a500aa000c16b80b50052007c012820f002e33bc05180a128c20812148c09f01a60f341ec80a500aa000c16b83af05221fb4a7785e50c1a181430580550006027c16b8563037a1a044718ac912fe1d24328429180aa0a44001809f05ae06f41078ad3014644641108a208523034c1ec9696813f06f402a824b01a60ebc04f89ff144a0f0c1ec88650521081688894b322310156069820500aa0f6c4ff40a583e607b45054055840a0aec00180b5014a015406983af07d2084c1ec83c307b6082454a8a2b03e605941608b1b0e4612b44f287e3163a21acb8d891d039e288419a835f0702494a19ac20f066a0ce41c0921485830e5c56942bb80060b6c104c0d3079a0f6c5594205814a0814001820905b60b0402a80d3079a0f0c19d8a7f0e4612b43f18aaf10be282c0f68029003e009400b8cef0c1a531a104c0d307b2201406989cf13be183451283c311c621944ec91711372247c9a5835b05761b644fd80ed06be275a102c0a501a60ebc104820513ee218451283d907860a464e7840d13b2245c4cc91710c1a277a102c9df2baa276c06983af07b20f0c4e789d90c1a07bc1024209814a0fec06983af0052007c012801704120a441ec83cd078628446778a8303da1fb4a7785e50c0a5e04564429189e6005c339893907f6034c1d78025002e0f641e683c3016244a405196991416281c0f982048413000c05a80d3075e084c014801f004a083c00b83d3139a2b341ec83cd07861c544308a1119de2a0c0f6948f0fda05941cc8291123a245448f88ab2792241c9968fa3041218ec0e5899f1582258c1fc916d05e629c2104c7ed00060fa4109820f2bb6073c1e0820887a7034c1e984f907b20f341e18a2715562a44051860d10ca5b121e9c41305820f4a209c0d3075e104c00143fb87f612b63a5885c88270f641e68a271556028c432901487f7201447143d380061c5406983af0dca5c7420940a593a2034c1ec83db079a0f0c5008a41014a28cc5188f93123a22fc0508a36814b000c15b80a4879f13dc3009482878312d44c2439790de034c1d7800309f2028c80a433f8f5e1f72149c1f9292a048c256423183ea036a0e1c87d2b85015606983db01a60f640e180550462285c2708a108463070c02a82310b762b82118cad70386015427381c30006034c1d78a9b05b6103448e83c3117e2a1c55b80a183da183405042098f46581453841c393c6) (ReplayFast.packedGroup 6 0x21fc57d4b4fa2e6094c8bd417182e605c2555c12b005905c60ef896102e22aaa5a4c125023200b25a1d0e908b2438a22bc45723f92c2610f8243095b061425646f99612001a2f8c7972c1108361cc85f10b06083437c4b2fa61a4c248aa48b183be22c258fd1f921ce09ac97c41798cee05e42e8802d02ea4fc258ec5e90c062f0226fc60109bd2c6e1968537237d0e861d08101061d03be077805882f305ec0bc8802963300b47008176962f0cb4ac3830e962b11c48664497894a125c250914e96270bfca814b11827a1a7c21481588bf72c445dd85fb17792c462ff9630961f21acb624b0d992e17dc5e14335866a5672585c5630f41137e3068bc288a74c7c9d4845309bd2c2622f8465209116ee2dd97650d0d2c1e3db86be8b7f18bc2df8628960b44ec96784a322792c0e39296e896035b3c888485b94da216a57ed27d089a49d257dd1e7243a093c9304af9a742432a57bc45f08a649c244cc03511312bd65e38bb506be2ee2579c66b0cee1e8237cc6f910052bc651c802d01ea056a577c45308be47f2576d0c323fd2bae3cd960895d35d9c79f4ae584863a5c1204ae398a231bc1af8ca495c328a42c04adfa25e448c227912495bb11ac93c4adb94560d5256cca2b29892b5e0f18d5c95ab0e041954ad388520572568c59107312b3e62c87ed19410eb653883ac959b28c48e14acb811a135a562c5630b061602560c85110861f723ffc7fb0ffe2a02535c6b12ec90fe61f6839907f229aa55bc85503ca1672559d2bd0f864c42558d065093640da557d01909364022556ca6d0fb1125624a9166955718944014aa78b06505250dc83f14352a7e3218446953701ac1204a95895a145a548ca2b073129ee1f882cd26ca019c53d4a8d80ce091a4f1c01b13c52a1e0938158950719dca0a43738f620dcc69e4a7fa0fe11948424a7b895a091a53cc381140129c63778a6b8ff61a1a4f1c01113c529a67d387b70d0d291e0e385a0947b28f48a6845922ad290651c95d0947b119456a4a3b947647f422c9200947711948534a37973216ac5c94a3396da2e641af8b5a9463156c2ae8557262d28be31f844494571ee43da8686944f1be41cc4a2582d6143a510c7cd0fa60e6250bd687141711c422c9080940f1bcc3434a059036208c1cc41bd90a2210c0de4a0183aa078c3f18156837b1ca40de459580da16524ffc1f9036511be23792e308b24b62237c44d08ca4baa22ac46f21d21154872446f88de4bac22b92f288df27fc22ac45508de438a4ffc45d25d127ee6b9913e93ef034c4f9c1dd03aa29a40d9434d8d760d324f7c21f030a12f41a789eb8c4a1a1a4f3d2af2562126c95a49e3803a29ca4efc563097a0cb24edc1f912a50c36186868692f301140ea89790dd1276636d89d794da10524e8c81d0ac5273e0aa814d0b1127360aa814d03d527261b78f0e938b569c52849b990f643143a849b7895a09224d3c0b90fbe1a74536495594de07aa47ac0f90059237651c939091b33454ae74039831a00e446a41139072177a01cc039116a228408948c7969e0b545b948b1909e17822dcc6931fb514662dc865d0cbe00dc9b08518915f02540488504913b47cc930824d244d222623e858a90ff095413091d28baf175c4b0485d94ee178242dc3ed10fe0e6242bc17902ea00b22cac5952a951c9e0258149029e162439380b1033e0182429c6972c3121362b69608908b0fbc09d81ea90530e3443e82010f6204ec7f8969f0fc12006478969c8fc7046409286e88f4729d4acd42a9855205e4a7b475d8e96381a393c01f0b12012c52580b08e371854abb88410ca91c6643b94d68e235b540af46fb8b2217242e586fa8dfb55343ae46fb8732190cb7a46eb84021b9609e815a8d8f1a549bf406b80d6019c0f546a58f1e13ea340c09303d519ce1c187de8c930e340ae46458f4219143b087630e8e1d3c1cc4645ae221e82007c00f1561190e0078ac48c83003c37d463f801e237231ac00f1559132e00784ca8c5b003c4634625801e54022f8c00f169117ae0078c308bcf003c59745c5801e3e122e0c00f1a2516f600796c08b77003cbae458f801e5cba0b7c00f02dd162600796488b07003cbaf4563801e5d4a2a4c00f2e65145e00793328a2b003ca374511801e5dba282c00f270d13a60078f3c89c3003c74e44bd801e545a25ac00f2b0512ce0079594895f003c5234061801e0182256c00f2845124e007900c8893003c51e4431801e4f6220ac00f147510460079374881b003c9c143f9801e4e921e9c00f271103d600780f48733003c42d41eb801e07aa19ac35b1d9a3d44b6f42f383de0ec4be0944284f707e4793815a843b003cbaf9096840f29b43ee41e7801e2b1422241e1ab260bca0ecc6770ed20d6413d94aa801f076422f800e83b30764226800e83b3003c37e84110c8a423480986450c7e1d2c282418380c609fca53404d876e4e12007c00f2dd61042007c00f03060e141fc804d0822003c0c18371128a3c74322864313363f8c1e98eea8307079c0ec95e0815319dc33786de801f003c2498183070a18fc32183350151060e0078493200e211431f864310a63ecc3ee87c501533754029c5a71b99003e10e80a903ce18fc0ec86410a2a003c734805302b615dc4d34053843a02a428b85151fea10440a98eeb1d5a03a4709803f2c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2edc8704c2f85b60d7c6174f099e124b0c23890d69e13119423390de9a471624058425b84b610841c5437f93760dfa664cbfd1a860ec46914c6b94d61a1c53a8cc88a67160c29945af975a2f942d78be884db0c9cb2b832e84b7096c12a826d2175096e865825b24312c165828c6b21ad112608e84489e0731b416d8c3e9dff098413690ae9df31c945454ef78a4a1602778c69b2f553bb60f192a49a435c242954be997d234821bfc61527e10dae1b5837f04313bae096832e86a704cc1a94ee388e243b22cac59509ad324635884d6990f321c64885a31911321e2d385ad190d3b86a9595429dbb0754a2f4b3196622cfa76ad1e721a2099c9304ed189d21a1a761c72f1d853b363d78446946310845184ec3818a0b4a75dc39f14d1395634b908280d7006c0bf806a8287050ca0947838d2e1aa43d686de8efb586c2bf465f8f06197c3be473d8e7a4f0472a4eb9a6fa4d242cb85990d7643ea582c467089a4362252c4a5160a4af275aca53099d3ab664f8501167d17562ea857e9a433ab469083b51af528863e9856314412b365668a309a5b063c8864be39a5a353c1d88c08975b2eb45f18d61076a346a753c45f267936dea26882c9a6b34a46a583b31b592eb65f183b7076234d25b2c3c32775125e5d683b316c9125624a84971d4e36da757c625083928864018a2093e327c435a8afa86eb1c0c1ba4ead97d22fda754c81d102a2a42753c4a72dc92a3e0ed8a8e9d4b4a3422c927c997f20e42f14a2da51a4e0451640fd81fa32fa750c79f065d33ee43e8cfa8fb7215442387da873b59ac1ce82b49ccb093491a41b1a59606c4732849b22713a76b668c7b0d8631f274bc62f184539fe8838e7e8deb1bd42484a6594ca4252749d1cd0b09289e3c996908deb1bd45134e7f8ba615f26dbd151093e4c12638cdb709ee13d459e44ed98e231ec2768b369cf309bc130920a84a7094c9114e77ab820ad273ac415140a034a56ece7515ba49d273ac45f1ce711949464aa1954247ca735c0f92ce539a626884cf2afe07540f18cec8f2f1f4c3cb4bd38de62f4a732d2cb226d38de71b92c3089a4b22721c623268d38de22c8465257138c6702841c87470e8c132824d245938a6260963320e9388e312870c9c272adc5344a9187de2a426fec873040d2f369208dfc93e327c453e43758e162bea171c3752afd0b5616a8bcd05c65be224cc499223a127491b4e0d873a59d41874e058cea19b436f4a2da30a479c94792590aba28b26fecdf929fe58fa16ac2d517e905062ce859702823fda6f4c2af065937866318c8f076e2ef26ebcdd725252bee4398afa9ae70c7c6b94dd78ab2155493b4be397c630641d98bee9b9b075c0d94c29a43e4a4412991e8978b011c53946c99aea49e21c8c39118521b245e242d985b23732675d6ed24c61f049324baf9c860c9216ccbaf05b20b945a94baf99d60b5c5d74dcda3ae328a6e2ca4905a12f4e1e682b485ab5be416a8bd2979b5be416c8bcc9b7b19ac33a96609aeb486412991e29ae75a4437982b495fb19f4337966095ef212435f47978f9a18943cb47b98b020cb408280250a751ed63da87b914bd2a3e0e981b28973075425c4019803e006227dc01f09f505be0fc816e892b136424a49c590822bf24b2c743138907663b881d88583180c160430792ca0c1a545d5d7151d2a1600f8a8a94af19b4542471f8c1a1c7a3ddc7bb14ad293600f8a4c9487007c521424f849e2bda154c0bd05511dbe276947e80e304e403843a18ede0e820bbc7f902ed1c1638286ff003e1a1a256c21f0959359e35d839892bf07b44af4c3d90c246022a8c5511e0514d642897c8896f00fc25b4103820614d260ac3b52ad91c7e1da9554893348c4917849922351afe383801f14be1c7c35f45fd8bfa30f460a4c61855e519a599cc61166535769c7823f2a110bae1fa82ea854b05d41524acd8aa62b32518ca3122f934760fc943911b90e2e1c58cf706c2357a68ac8dd01612b362ac8acc8fc71f8c56b4d11a40e3442689c0150a2934466318b3905b630e2686d6232461341602280b10673004c19c4ce999d2218c6bd4adb81a6292c4ff435195b6083c1a845e18bc617842b38632892f1254992916b093a4c3224ac497092933be86d826323e52a8613292d090bb178c550885c94cf556c5334ce18bc6159c42e4c6b88b64ae2252cb0518d6129489b4cc98b06166a624cc8d1892318a152c0d3054a0eaa65fc10103d5317615a8c5d2cd5093e0c2824f04aa3b62640c87b0fb92bde57b818498df07845864c5d873e0c92629c701134d2f5e5fb836117ad16ee09e952b10aa16ea5dbcc5d176d310e6298c4306be316a635cb052581317668e83b7076231725dbcbc9176e2ee261ec6090c1a375a618c305074930b630681ef174d2f561d98ba790ca53a21d4d0d508ce49ea186c5b11b4d0aee15d8dd4854b0a9418683a88ba317443174b99946a166a5cbcbbf076e32525c9c3d913fd17f6323958d0bf9230e7c38f611d32230c76c4b75800e11947c340538b5a16cc0294ae195c216122fec4370bfa17fc6044b2f800e40c402c4495965e4c2424a4b6d85e23e8a574cae906ad29a6534839896b70dc412043c786560f1c1874afd841e2124515849295f729b4556881507312bde7b1824d1dc1227657b8afc891b0254246487f913a) (ReplayFast.packedGroup 6 0x5d820c3c0191556208c3ea91830f9e1f5c3df82af1e7e1a5c159801f100a20ac40d850f0a12375c32a81d7140a13a40c3873114a2092c85a8753052a08641d4877911a50e0e4118019055e3cfc1c14b55a196116c938482395560bf44bf8aab0d2e1b6c00c86af172a20ac4118a052022143a555ce4d2d922aac287962b2b62162a555c019055e3cfa4f9c00713e6112c2318e2493e7001c7888e2e8fe7001c2338e1680335d1400c8c8b27da58ac2c596c88697330c5aa411da8ce3e9a00cc0191c9901aeb9480c1018a110a00ccc8b16f207f43f9806b07e2007c7958e890a12519cab180c505620a741a5801909f630d4835806f02660cb44f9811c8fe707f41b78287046a08dc3f9801f1d121424a3380c5056213ec5554f3fa8ce14225bccc8b2c5601ac9f6850928ce0a74b648b7921c101ae00f85092aea519c7de82b100d51fce11b83f1003e1c2c38188771f7a1fcc79f85090c2e26cc3978a6887070e0c4444fa79f4e5d9c33592029917143c7264b398b1630e46458c73177a2ce4631871509f207b4875501390ee1c643fa81d709d140460eb865494eb29d4a95500d94d6541cba550099b5217dc6f8425784ae09348574e69ac7e39a24f9c29f13e63fd2803c815103a163a7fac12b146a069a047c08f09ad3cf60c68191234d2c7e37482ca8cf32c7c83b867904e23cf27f7cca5193e18145e34fed9f4e244a7f4d36b056930d606295491fbd2ece5d980a318693f9663e80bb187d3f8e0f2871098f72f1c0518b3e950f080454345a5a65e2d342d296b095a3160c56844ed8b1613b463d8715186901ae183887706e20fc40698201056a0b24163829f1ece0cb4090812502321c64035802c9c471934711411d85620b2408e4aab856a2c5c0b6829f15550c1e1838a189fbf519c6fc8e8e9fb3049c4ef411d823a06ea56dcdf515b618ca08ec11d0256293a7e9ce891e561a746cc96af09ad3f4605680af00593ece05680af1f653ef640a881d0f1a3d1a5add62b16b527264e489129f6707e45258ac68893087c0c280af015a07e42248ac694cb29941854faf82664df47874fab93920a1a122c4d1099e030c1224b7997ce2edc5bc82e516493e9ea33976714865c341654a978c4e2a5a250c4a128f64a2a250d699224612848944fa183ba07540d9426ba72e479c946826b21a13e6637493648123024470043599cd60d62726ce4d1f3211947cec47121dd3e66726930f08ce43fa703ce070e813e364898241214a019c26b4f859572135a58bc16d162d2ae605f8ab88e63189439883989ef3019c26a4f6d94a63d327b4c4d5017e329a1a0c84306813d9e07e85c4961b2c745864f5d94b605627add0b91bf537962d885a31bc93d3621e8b069e8f12b453e4e3d800e119c2328e3c979b39045e64f4398ae166a726c46d08be11ac87841a7834e06840f54d1790321db488f4b3d89e213cc59e4c258d5e179a568d42b0b922b4461244ed89da2eec62f8d1718f515562aa8e4c9e7f034c38587f310593cf68e0818b22dd30962c1941a8d071a0c305860918fd1a0e5e48607177519fe33f86828bdf181c30485ef184915562a9855525c93c7609e859b1bab21046ea4f09a1ce119c97046838d064c5c2a0932a9c9b4bec2ac92e08bfb05cc2ee43a1ac860e8221bc5fd086d3756424885114d10e861218a9b074212b26adc0a301b131be2848452961f2ce40518b0e98cf00f488a4c579092214442a8a6898931bc4bd242bb80a60aea400c8012c3523ae6628b7d19fe363c6c688eb18e530ce653862b09292f769a3812d0ad24eb257acd4927a6300a12dcaf504b62ee600f8c5295eb096c43d801f0d9a1d0c3808a5f15122bd43ee4b3588422cca57ad6670ac5279e5de8b391912323ca2e8c568f6b29dc2f1425b803e2af412d44bf93ce2bd21c5c38b1891097e5dc80a31669096e25f87b5080a0a2c5ee8c4704be096c5988af5014629fa12dc4bf051610143da8bdd188e546c12d4bdd897e3c223dac01f0f6a52b25ebcb371e3213f463c49e797ae0d8c1ae8bdc84bf1c2425f825f1c9a026c00f840505161c0438382b127a2279c7988ae315ea0574623810911ee30cc6258c438402220432a4c338c1a2cc40f6886309ee3e34a5b95f7266a30cc621816707ea319a4f3c2b127a20acc25f828b080a097c72690c71666356c0ae88f7297e279c5db9493267650bc6374d5ba5ae3f949604c67a926319a619c97d123e25dc4548f93186534266ad8d0906be3752726c4bf02ba10141598709035639347c582012a6e110c8708f092d960fd40948d569c9b04a43194c339866393459a4abd9e3a2af225fc74b097d3cce32181eb03ce02fc0164abd87b22af278ec1211e393cc651594ac897f0a0c3a18749097e1d0255ec12115793c7605780ad1472507a340c08f0d01115e78e845721513c76225846321552c3e5de8c8d18ae2c3c63148cf919e1a3cb2f42ad8882110c33a82ac94ff29fc233847122ad101e253904087af3c741eb84068a5714ac223801b0186329c4974f278eee2ce278fc5ab18e93b363d68ecc979b13140f54b73925e3ad406184469597021c5654497892e2dca04bc09717992d060d694be96432cd459083b716813c76961841721ad3c6627984ef16753c5604881ea865312f42b183288e0b274440a863f0e090f1e1e3832e9e17)) (q (ReplayFast.packedGroup 6 0x33fc6c7835f1a8535e695992b70a9a4aba6bac20f00de00b26b9c095091d145e10f81852e2a50c428b45d98bb212426b3d40d061d3576516859e9a5b01ac7ef4d259c9a57e43a04d17852a57e4b644cf995ba0434229447f9612176423f4ce78f361b52246c5cf09190b4e09982d31d8659fa614ca391851330e55a815b026e1b52614c12702b52d164cd90750f6e500216ac2d5168a180c6734b57a1a6116c9404b4396ae2d0c22d91032136427c8594b5788b211c487a800d21012d4e0f580fd16ad2d0e9919321236e26f4902481b9e3e31f233ccc290cf24834126923e8cf3099412c91d48ad72d0c238845b25d5041e0f18107157109c61388678843b0874a0c853a84432d7c1108b52891315ac3178a7710361224534422184422cfa57ccaf9274242a412690ba95c3330c93a4359918a478c3479278827f0fbc1cc8ae1027e0d62677c57d064215ea5f9d75b0de23a542474bf1a8d22a3416645a997ee2fcc2d48bf093d7277c3de89ea99db075c7f14ce1825204843194cc78d3a2c2a661c55b230932b66a48b8305b6331a5bacf1d16ea29a2645c6370c7618f46dd4b9997323cc2550ced51dfe33ba134c2691cf22a82134d28d23ce09a49304a47948e38ea637c2d71981315e16d8bb287ab1c241ea8827048d2c3e5de8c731a222c3a4b8c8d712e12b6640e88150e061a7456c8f310ece3d1a625c4ad04910a9601182a50555309e42f880897b7137c5ed8bc885832bccb1687b483c30b040f08c03184e17d46104c49a77a3fa25c8c21f030a1d343a28b910b89052e0a8804b029604846914c35895a297a23fc243214a4fc46b3427184e211fa5edc60319412e664f78ad8972308ec4f74b7988fa091a5bac76d14bd2dc638189d696d315ccb26485b876a3492369c78b102a20747a3467b8da6216a0bcc67b02f10e8e1d1926e8faf28b4a97445788ae42b235bc1ab0fad0b0616086b696c3083c7de4b57812638325aac87719592cb600f8dc4964b0804b5c453380ce14ca395c72b1e99295e3778d169483007c52b48f5842623d2503c211140d1a163428a4090bb29dc42e4b198d0a2c6258dc53d1635003e1f6800e953313fc54c485b90f6216a0bcc67502f127be10989ee8d4b007c35246458d321912577c0d314f92bb65778aec963f35741ab4b11add62c42568ccf9189517b664c85ed193d09c683b82711e7a34b48a542d9a9f60b62400c8010de654220dcca6f0371065e43b8617032d299e6248f15194d08f6abc823d10a2299a559c2df16c12966a1c967c945b210462b4a25a5a61f143e393288e372e6451a871a94332acc98748ff97b6305c1af8bee8efb04ec5158a588ee315ac568436186c60d845ab46dd8b1633aa35bd671201113b6b5d8b2516d20ec45964455802a013c78944498d3e106e2148a96820b1dc40828b1e873b2e246a782e71b590e461738d78848f0e140bfc0192dd6091c157838102fe006434f835b06e20f6cb308afd07b236f476383110dde299436e8661003e1a7ca5793ff26ca33842c5824321460e444978a2d167a13b21c8cf170d3e143c10095bd02b21ef409b8e230835091e00c96eb07021b8c1b88449048e0e040bf80190d3e29942138939056a004400a86f30e1a05ac54b8efd073a44a4946918524d6062c1c8439da146162c6bb8307073a376422a444980321a7c2138a251ced091e1b8838114ca087c0c2817f065a091c03188ff2bba0d3435b8f2b1432179c3be424786e2087c0c2801f048e0ac4a57844903560b3a123c37100321a7c15a8ae512720a7400880152c52091a59cd3491d1e3e32512ca2508490916269891304892c7e55c8a53125d2aae9478807251517ce2f98da294cb529400c4533858e090211ac235149d0dd6527824882ff384400cd745246600641b883751e5623fc0bf85332ac631ba299c38102fe14ca278cced09ad136e27884db09e62e420cdc0a3033527ce16682d105623e824f8cab909a923ae04b82b4910f49d443491e6903720e43da4779853e2c7a398c0652de91c6e4208f4282ff05fc00c8381021a2b721cecb712ac65c34398417f870a00641c09707008a00541b89349021a0ce40aa814d02a6143c26c806506ea0d6c79585090d4e55d422384c91ae656c485b839d07860f645ba895302fe1c6c59c88eb250e11946ba439d865a59b41ce89528e63047414e82af1e25169672882b48707119480f43758e061c2c00c801f02aa3dec1ba88590b4a143c1c189f108a5169642c8843003e42c432a850910361cc439785338b165b2a1c1c50f1dfa114c3f99447021a1cbc18543758032055400f87030e1614cc1c183750a1e1be2299cf7b003205540a9801f0e061c2c3bc84532d96143c284887702d61c6432a8fdf0b76169441285332d611de67bd801902aa054c00f87030e161de443b816b21621954412873107e2001c2328f871d9241c42ae96b08ef300642878efd0ef21fca427c6b52c3d208eb1a82169037007c28484c70e5e2994b6547f39ce649d2299c533237d169600f83f1109e384c2d247d7803e11dc405477987020432398c0652dea20644108a690c7e587a1d4c401110d0e0e43994371559061e08e8f0e80332aac0c38e07071a2aac0c3869700320bf436d8b950d621abc4f98a050839061e55588230f9e1f5c1c181870fe63aba14acb5508ce) (q (ReplayFast.packedGroup 6 0xe040fc8153067205b4ac3810283530094b758019070a1c1c38087450e9a023c283837109b20df41c0815502a607f415783c328ce11fc0d490b7043a16144f384370cf1087631987692d9506a619c801f021a2ccc2dd81a91e5a47445188d1083fb00940a6815302aa0e041be96eb00320e1404783710e8a1d3428396eb003e0ad41cf832d13be558c5a98a5f0992131439596cb03532ccc8879542834736dc19640c780be031a047c0252dd600643a6808f008a0e04100814d0caa14540d18d22811f0094b758019070a56c428187070e021d143a68709003e023c18f862d0f4207f462482b514be14f41c082010caa15a45a28f1d03520874b658a3b2242443cb11421d88de2c845db96cb053a3c0c2d58b9718c906a6100865506e2124caee8f2f06fd052e5e78b2905b62fb2047c381011d040e2e2966b178a0cb2047c0252dd600641c295b10a061c1c38087450e9a1c241b8835b003e0ce41008153029a380432a808f055e0f641e181a90c62052c9e8810314be2c942c191bf0439052e9d5849326921f9452b91bf13d65b2c6ab82e1146d040e00f93d10296266c10e91bf0206344c553421d9a225b2a0d4c6550e0e1c0400f8581158a18546098bb327a229a410e408f8e9a080432a85030e0e1c043a287092dd60e7c19689df056a297c58b808f0c62052c4cd85370d7e533c42485c50202178a0a5cf1d0df62c1a047c5811cd61854b0d8ebb0a750096012808f0296141c1c082b128ce572c00c870906420c5418f837106fa4ffc1d281a91bee06ac1208a9a8353007c13880af015a06a4563427183565cd413842ab919e0852151c43d0b3909ce2328467062509c631794ff1e15052e012808f2b960064316874d0e120ac434e95b107020e14ae58321062a0c7c3d093a303560dc4a5793ff059e0e9454d408f8702009434e814b0a1e1c243a6862d0e8a1c0400f8a5f04e2023c1c2832125e20c7c28782b5003e297c3a687090a0e1a743d0857d06e20df415590a3167212b42e98df8811f023c1c2831f2a4a1e82047c31f056a141c18a86330c5e15a43cd94ff04e60a1c11b808e84e718bc283801f06e23c74aa190a3167217342564271804a0c7c0a5850f0a0e1a74190831513422bac426838125e21c04384801f06fa0dc478e9543056a428c1388b3926921ef42b585a9054613b20a5c0250d3a052c00c87090c5a1d14380827303fb0c8418f8fa1151e390c7c881fd096a28843d04273ab620c7c15a832100a2007c1c08201158e006c14f8b5b214629fa121cb351a21052e34e831f134258243cf8e77027f1d34a1740258702090c0a5842700321d34159874513be0cb4158813f04e600941a48506804b2ce4a338e51048200740124349a95e0804a3483a0827f090c21380190e8a0ac4166814b0e9a0acc4ef801f0e021c1c343832d0756141c7b68b1b2d922a543dc8349027d2a561be8d10875700643a687070e02428c3a289df0d0e1c24196835b2b620eac5b28a9127e21f945d98da113d62edc8d443ab8e8a1d34a5793ff040233847b38af7075514ce74784d703ba07540f18b4715290e7e19682b5073e14cc07e49eb9bc231cc6318bbd185a323a22ac72b14ed0e7e4ef8c35056a0cb44ef8273073e0c3a121c371070211549a4814b295e0df41c2801f048e1d343a287010e0e16ec57289eb003e1c1c9a487010b7652bc15783c328d20b3c6098243003a19dca0a91bf1a225b224f5c32d056a27ac58d84ad073e2ecc7b3820105752b963a2874d26ce2b9400a94bb28d217146f44455829652bc1c0837d070a0dc400f82470e9a1d14380870726e2115415783d90786428c5a180511bb216ecaa1874d003e140c1008f5d0caa37ec2f28e930b8e46fc5874dd98e8a1d343b4837919c34ffc100864319c12d0e85187450e9a007c9b394a5002237642dd8b429bb3428c00f8ce10a0e550c3ebc43d0fad338628182012b7a110a22ac37d048e052c38387010e8a1d3438493ff07020e141b8801f13fe0ad44ef90a314be115453fca7f21c111563a2874d13be0cb400f936708aa0e7c534863f16874d9c3a6954304021954bac8b428ed316045d987690731304e5628c351767161452b85808627113487b414b82960c4a54dd0a31e151556a5f8b4128e10c4e18e801f17661c243a687450e021c1c15a8aad1536428c1258c130a0e0df42148313063a3384094837116720a8c090855485470a8ca7f8ca69827048400f8aad285e428c28197672b6210a4189831d003e04a42dd86311aae53fc87096c909db0b842764bb3848e006428785751c8d2a6e54d95b102fe1c24383842907022eca0cac1ed014606525d9c31d21c2048453fcb21176e0a7453f96c917662ccc16d825e95370df40bf87090e0e0e046708429063a5c64155d0e12d922c845db829d1e0616ccb7e408f9f5658fc04782aa88ff2ce423f8a9a96af17d46e98c128d971b2c49c4b158d3e00623decb5708b22c523b4c5910d721da43de4dd78a5a00b23baca4b02b5179e3718e050eea1a5cb798e3114da179a28bc66b0a2d095e12b90be9b8b04dc90748c3830a42dc4614dbb87860a8c15a485d90ba18c25d6d5c7020623922d7c63f088d15562aa8bad086e3c222aac5af0aa917b62f68bc69b47135c2ecc0950bb225826c7d19b257a153c9664d0f9ac2343c1af8dda99ff) (ReplayFast.packedGroup 6 0x12f415780971a420a0434b89df08521d0208dc1fb04e1041e0b881a30e961d243a18697003e1c0410485830ac6041c0fd8f1d023507eebcf857a823709c40b841078e86068c3a4874b02e2007c10484bd0b061c0438482570d9e1024720840d080a09442448485043a0a0c6f5807b09aa27c451c810703f6046c319448982e21d2c367801f0e8610243a481a30412158c25e82571c022fcc14188af06550876099957f0439103638087430e92068c3a58171003e08242c186971e39102634b874b02e2068c3a18749003e08242b184bd081210a419544098e9605c436787430d2e1c240d18749003e08242c18563097a102415983268813007c128840914ee1ed46b581d102f62912204c62f0c5216fc091851c880b14ac196cf691bf5095e12b81710d9e1d243a18697003e1c045cc425786de05c2121cdd50b2d05c60d18701081a212438482570e961d243a18697003e0cb40b882430e8206a419c8153008e1c9c1288149029e12bc2028a7303ba17645998495034e1742121c6970e861d243a581a304ae1c04121832d803e5b7444e832d1bd505c60b88243821a090a0b8c1a30e02103438482570e961d243a18697003e1d040d4833904a216ec0b88aa708121224319874b0e825adc42481a30e921d0c34b801f0d9a298453b85630dea30cc0f091bf1a765d5c2ca931c8813068c380840d0e12095c3a48743003e10245308563070a1c5a204c4090d2e420c7ca8b0b237e34445218499855e27ca0b8c7490e861c0412b874b0e82068c20688490e122b1424c817107b207e44ff80450a29126612b874b0e82007c380874903461d0c5628a610e12103434b85bb03521a1c359853d04a20ce4b5b8e971cfe2bb469d84e32a86093424c8d0c8913094402942578e96094412b440d8e921a5c00f840d09d22a2437042578d2e5844121801f0e0229d434b89390022584412184290e961d0ca57815d09aa138c2448257070a550a244c6b311e65d54a24975083471a5c0d196112c29068e3a5874903ae4db40f48743000e068c26a84e3089a403a0d1c1a3091237ac12141a389121d2c0f28743003e2adc5358a5f2a4e115c00381a308be3dda244c6cf0e961d243a1801f14be12242658e2f08ce3f1c22b800689971d4cb758281000e3eec77a8043089a403c6f58a0d209e1f143624489803e1b3c52f874b0e92075c9b681e90e86138c26a845708be001a121c6b10e961d0c00f8a5f0486115e3588697127252940088e8b088e549c0f181e5099624ba121c7430e92007c3588a5f08ae244c121825a88af0fc422b806b0b063ae2121c6b10d2e1b843ea874b2dba007c3a187010cf61c2452f8749121216041218489088e14ac00d94eb297e0c74b354489aa4e14940f2806d19de568c097831d025a12247ec42438d621a5c370801f0486001c218858314ee5dfc29545818b02233a484c47d0dc1160635885811dee14a429548cf848634440038583237d230e0a3818690471f5437147bd8aae063c00247b98d2600d413382188ed30064193472b8562047237fc27f00c62642374c7e305a11afe2e38df88c4f156c5f585c5a6f200122e0c4b10a11163e53485ae88371fb41da965886930b6c66241fb822e41a2028c3490e120f7c06994890e161c0c0288825103a20542878efd089205b40fd841b2e962e542c786af0b823aa44b081d7030a3eec0db831b1eee3e7c1998b5c88371e1454040518892106c05785c500a1112622494a48b8b0d2420d83df008e0a0419745a9a5ea47dc96e86911045106e1ef935b02da4d621a4c7092912106c2d4870b02da0ac40fd95df0a1e3bf41fd82cd0b163ddc1a445a98d2e16a41ef8627268d16a620d8709291205b4aef850f1dfa0d2400381a31eed077e0ef8dcc88375194a2c869b0835112621384488b2b2df427e8d8a85a70b4c74745858c7618e46c9457d80765894800456b83c6165229dc04702b504ae29e94150cfd0146095805082df05240b7453790ea1a6440a86ff0e86274476844dd8e5e134c6fc936488c7014c09394ae88af558cb1c444b95f2095c231844b08ae1374b6e425784ae4efa276c3850f361c5a25ac6530caa2204284447f84fe558a23ac4750edd10de03d86e887830f0443693c4878332744338c9e87575bac00c43a187824b1216ec9091f25027616e92ef01390e7e72f84a71f81029e01d9603014d0a9637982af042229c415243498dc61c2c36f86af10e60e6440a87dc865b04f463543138d2e2762167c6b11ff50aee30a8523153a195442493b084e31b64029874b04a1014e15d80531bc908767878f790491040e012874b2e8900960128103084e026c02c81531c79040e012810303fb5bac34f9614820700941c0810283470fc41f582428207001c0f281d702060c74188831f02b2230c0868382820759b419c8e3c804b00943a5850f004a1d2c00c84e126b61a24a32887707b600543cf8621048e0db40d14025804a023c081850f0a0e1d143808045070205540a6807d2e0e1454691805f2681040e0128103070a1a741908315063e5bac0478371003e00640b685070e9a1d14380862d1616297c0fe80c52ac629344e293491b4627320fec3710702055419c95dd14b259ac39594ff1d2e06a600a801d00f9040e01296eb020605b6384801882070094b7580190e8a1d341b881a907b2)))) (q (q (ReplayFast.packedGroup 6 0xaf600384a7093a3e047b8882b10a508b60008323108e215418e80970d2e36f43ee86da800300041918f0520e2000418b8fa91f0e061410f83ef07e20fac126831d050a3f0c3ed8333189e0f6c0948c4518a21fe47934001830a001c7c38f05044e235445a88cd11de093476489e3007a0f641ed822d20e215941578f570572000432d422d830a3e1c782824d1bfe087c1f783eb0ee60c6418f8fa9050a3f0c073833305ee08b417d8bb5188a314415e875b031a0fdcaa949e393be3a12077c0ef13bf014c02c41438d66050a4ecc4e90fc1134655c84d0886b10d477c8d109387156c00349bb85c22d8a4d3c09700310b1638a82c493235484343497992f2462c04b91732dd6422c01a8e9913421494a329759091214f48c387bf200525e6b758471211514de02485369213116c842490384ce57fa47bc8b311a626b240fc64d103e18ca44cc2630013226400488d891e7235401f8c108e9307743a4477d812e269a076c0ed0ef90b4e06282d28da7083c36943d380a60f4a2b5c8510ad50a8e3db82a2919f02fc7d2417582ea30c2458c707162921d65298b7290b3238c7e947f986c630ba3ecc7f916311d264bc933e8373034c0dc4743812e4032364cb511601084e89086c8820b084c082470590ea1c12393c6b11a410dbe1b78ae88d8b01eca1c86c48e2f025c3a846f981360e52012c0250ea11bde100956885230a441a346f58e46141a366c3e710be1e9c41e46c582462372145c6f705151aa658a870c8d1b0ad43798f7b0e1919ee04b95348bd7166c2cc86b9088917a62138018819f434c067928c8bb311b423590d28ba31744905868d23fd17463478695261d16fe2df886f10ca36b22dfcd4b10c2353a2d2c0451b7e01f22cacd4b1b560d7c6814583808a0e0403e458196920cba29dc045050a01f2201c58b0032100a117c32b045e586a292c5250a7646d229cc4c120e9149629c8525213a160c29c869b1272005c0098011084a149484e85810a1e2a1c09e95f90b2914e629c96eb2139165622d91b88b0711b48dd453b8a76119c84e45818b02025c8e245818a7642743608538849f093c5c4453badd646d42928465238914e623891c48a6f018c03e452b93c601f2292d611236a149422f91ba8a4b1494b0891b48a4b1494140874b089a46e46f586eb0a1d14968c6810d089a46e2265c4c12ca1080e4dd8203048d12be37885c71e965a1401185390bd619bc410874d2c31123ea608cb509ae2124bda445588aa29a2244c697172a1b6c6128f2a822b425408a4383812e39321aac5ab16fd09c614284ad2d4d093e66682db1a9d08866fc85a483cb078c1aa8a8c83af28d46ae41a3aa72324436d411780a61c9a085cbf507222c9a03fd6372c762ec2029c2b300a6109c03f809b01961da2075c9f902a6093a03fc859108e025c3a8807f020651f40c2407f90b2211c04b875100a6026c081810b10b2211c3a884d9030a0fb41f7885507e20fac3ec8ed318b6088461f8c6d1e0602d47b18ecf0e122b8a029cced01d601fc02981531f863d8c08684591f6903ae03f805307de0c6c1f883eb06b6042c07595fb16620c8c0948121022e04347818ab7185e355a08bc18507da0fbc1f58f611eca0ccc9b78c4481d70d6cb33407f80fe1f54b33807f0faa012c0299707156e093c0758129190d03ae42381d70caa0ce45a0407f80a6211c025832100fe5c1c55b824f06721554aa1407f8642599a029c24b0136261c00380eb00a614f42bb886908ca01fc37c83831c7a2ac40468e2880ff261c003809b01d6092c029853d10d211342b8857703ca21542cd832103ca075c0af81231bd61adc55740538642061410f82852d0601e400f8987000e092c04d80eb127a234c482831b10b207a442381d710aa01fc32a811700a65e2c26a80df0345014e0c2885500a5045e0eb88470caa01e408b88b109123dfc286908d11ca09c208bc01f11ee045c405448990b207a442a88b109ae3dfc0d1d4011bd501fe34c9683130e001c125809b01d624f44698905119a24ac18d8185035a240c2448b4100fe20940d185090e1a5a4c31884b10dce1efc2db84811f722f7c7cd4489830a21640f4884710aa42c44978053a11a54ac02982710f7e4cdc7cf8bdf1f75115e11d8f30881b1a7429b90068813007c7d9440587b250e21e4c1f902420e140ad81f9003e0f24ac39439015e28e219dc33b194217d463c433b8bd20cea13ec01f095e297212bc9ef064d082641c853883f7431457d4171aa66270a018c03117c605c40fd8209282d05c60fd8171282d08762d58d44841316c40b58cc883f700c45f183af01a61e54384870b0e0629b412386a882e316cc57a403180625a2c5f64031876e00c208dc1d503c614ea083c45320ea393204bc74b04a21d0c3a4874b02e2007c1048701081a041c14086d90d2e025c08d893908ae0044009848f08c6135208dc74303461d243a58171003e082425e840d012e158c2c1810704fa1a5c08d81fb158a09c20fdc903063a23aa04bc171020e025c3a1874903461d2c00f82090b061c2414086cf0d2e07ec10e8a770f6a32d40bd93ff297e451a10ec62f043a109cb4a421d8c5e18a42b18583158a16fc0d682b483f71d0c3a481a30e9605c400f82090ac6160c20686970235025e20681710d9e1d2c3a1810704fa068c3a4801f0412) (q (ReplayFast.packedGroup 6 0x8cc6a1872f0a1216b4b808d48846708d454542258fc6293210ed0930466214414182d1044a10da0fec1fd04020b9c919800f005e08742d58d451f160d266e2807900f6293a10ec8510e5a1cbca8f821c845704840b4cabd07b205a20fec2e7246616cc6a4407f9a92353c68c841b17d9003e00792330865003e61b800f00fe07f42d9851e83fb003c03f85b318f10136302804c801f01fc3df802f001e4ed472a9562801f08ac01788810e4a1c1c00795ef012e00947a8400f805e56c4383807f0f7e0d54623822b11021c94007834903fa4d2401283d6801f00bcad887010e0e1c241aa800f071e08ac440872500fe1efc08681a90a56011c04b81fd284e124c4e2867727e254ac37b94152ab20d3a1aac22b00fe1efc00f87070e0228ac1aa908311350d56017801f0e021c1c0fe823f13210d26b1c874b2106112a148c2011569003e115802f2b621c9400f8349053a52ec16681dd03aa078c0078290869f46fc6154291ab620a441a4c9bb1a310a4601795b100fe1c9414e82cd023a2fc435d829105c254ac10e4291aa560d52115c02f0e4a01fc3df834918aa0a74166811d04562fc435d8290845700bc39294bb03c607540ee829d059a007c007c23f001e1fec52f400f847e08ac1a7800e86930d2463b888100fe1bdc2d88c72869356c462f807f0f7e1fbc1a48c47040212d42f28b3703e61c245ea8c7e869316dc1c7802f11021c9403f87bf003e55e438487070e022a4440193f10eda1114334881a852354ac40d407f80fe0a4404b8432852311f463e8b8705ca0b846d58c371a99052e6038d2b28ba36ba03fc02f00fe052c63e8daf170e0b941708dab1a9a1c94a7695b129f64fdc26c8da71a56106c603414b8522052a199ca6d01710a46017824f8e02007c3838a6d10f61c9401287e080ff1c2403f814b88fa10ca03fcdab18fa0b945c3402fa46601fc0008b3306920ccc01780970e12093cb158381052201e4142814b076e1c0438396eb01da5a9c78785b3195a220410093b5096a26dc23783c306fd0fa644086f68523048cb1583d9070205a603d8258805f32dc1f4833306922ccc148830b02d210bc1f583ed195a220437b816b276a1c5c6a3824f1a825d9c26c863910be1fac38e94d1128e1b3441e802f19e90fb62d9834887d70d241f58b330d9e05a41998b252b1d05a6199801f02d20fb46a290f90f6e297a1f6c5ab069105a604b816887d716cc656416980020d24599829106161c24127885f196e0fa419985b3195a220437b952b276a1c5c1cc85851a8a350426c87e50f4a1c74a718168874b0f645ee937c86930a44b52433385220ccc6a685b11a850cce199834916f90cce14885b106650a4600f8b33052201fa1d1c6d918a50cce6658b8685ef1c1c380887b012e007c55642ad8e461c5a129c4c1055908c600080492bde553419c85150cda1a842488e410ba9084e851833303fa084cb7592788427092c851833904a608c433c82b30d92129c0fe88c52146170c17b855b066647ac01f84231252228c109924902a61b24a4284ba84630bdc2ad81fd066647acb1180012146092c2e1841f0672094c15986c9066605340aa81fd09464a1c118944e84a7428c17b81fd066647ac1d186270302062cb5b86c884270ac485185c305ee084c129855d02a607f4364833323d637a418883a3073f062c2e289f48667170c081846b289d094e0fe91ed04a64a52109c2f7042600fc199435980925c1a109d0a303fa47acb75846504250cce85181fd06665bac1ac433386660e8c17b90a3272a235445a87bd0cf2104c17b90a303fa084c2ad86270222062cb6580e122f21b22199c31f0b850bde85185c302a607f45a7918a857b58fc2784259803e34720fec1fd04265bac851422d8ab2156c29241fda146092c0fe810d089a08b2118c6f1179a3802116ce65240907f6851824b021a099412c8459239d07a60008699012e4e4c41296af1e561bbc208974a83bf096c2c541858f363baa0b8c7ed10ca03bc1ad8ba681df574c2c689af0212241c5b6832a81d7246c4c7891713321ce4345881081970a741d281dd02e102ae03c807b10ad01de9f48d7480b307e4716405385be02d4118403d8e4a4282003c6f50a1d00060fe91c9000e0fb41f88001007a01dc0298e85093a016481b407780ee014c01e8001000e0fb40f4885507e20ad44d3963f0de61a5c04b903117964e4c28785092b6e068a03bc001019603bc04b876880b358fc15a403d8002016401e83331eae014c74283f107da58fc81b8fd707d601dc0758f052cc615f40c0803080ef000402c803d06660fc41f68f572c7e40dc0298e8501063f5c00381851d9201dc45088d5044e3c12029c09b13bd00f602c80011e6e0fc41f6963f1ee2001c0ef80531cb200f4041822d030202ac45088d5000e03ac17b422d9eca0fb41f5803083bf3d941f683eb00625cdc0ef4059845a0a3c000949700b108b6147800100a60ad2000c001057a08b4199c3f107d6025c03f42fb80f201ec016422d857a08b400080590136001c24e818507de0fc41f58697134e0bec04b8b5d06660e7cb348fb885f70164003849d10aa0bec5978bcb1f3620ac3a583191e56143cadb974a85f71bc434b80972cc10af6116800105f6016400384a31eee1d2c15e42fb845a3a640038ed91386588a17bc93d1db1) (ReplayFast.packedGroup 6 0x30e41b78caa85cb336c5a585b319ae08045d18cd910ce13fc36182e52d6232e40f985c50ca65efc2f28cdd198a240439d8bd1131a265430c8999123e33541ff87eb0f8a20222e2ccdb0b66335c5d182e52d6216ac669813d0546080437e85c518721b8cb6494ab0425171666d85ab19a616cc66b82e5174633644338381198a171465c8ba32d6204f45d482011696000c7c5815b00f601e40848599099207ac0fe8163015620e45e896e119aa17dc4af4599827a166425c84d685cb336c2d98cd7174616ac669813d0402196437e85c529c2331466d8cd90d862d2c27f8c390dc60b9403a96ad132622ac06c809b250d171609e8201098213145d681ea876732e465896e10766522466e45c38f3a1e3452645bf90c256922dec82701a610322d7c7c31be50e9e65c8cd9199e0e9c5a54287850e272414645a9816e1dbc74180831125000600089d88b3b00044e644af800212ba22ac00108a909f6000827c83f700040fd440d80021032244c0010911165600089ce8b1f0004457458d8002163a121c0010485023e000808e862700041894589800216ba299c0010a6515f600085e68acb0004663456380022dc22a4c00114cd147e0008d228a2b00047fa450580021dc20d3c001034d13ee0008f1c89e300047b344e980022f32272c0010e0913860008f3289bb000473a44bd8002281225dc0010f2d12ce0008a6889630004585420d80020832251c00115e112160008a9e88f30004517444b80022742222c00113b510de00086fa886700044eb4431800219120f3c00103cd10b60008642882b000431f4413800218d2208c0010c590fe6000862487e300042de43ef800216221f6c0010ac50fae000854887c7000428a43ad800238ca1cec00112a50e660008504872b00042744355800213821a7c00109790d2600084b280c300040304341800210c219bc00108290ca60008410861f00041cc41eb800207aa183c47126990bceabb85232dcd0b2600082c90c810aa609088dc80b3048402c423582421472112c89b188d04be00a812f19cd01fe2c582b10a1201fa0e0c117051906160098023046505be0098184805f241ca6f400f801e0e04017414b8e021c1c392801f053a52ec9e881dd046e1a1c1fc876b075901fe08e8ebc805f01fc007802f01eb025c146402f801e01ec03c802f003e03d40b7807f0e4a08cc01188dc81eb00bc00f800f01ea02f403f809703c601ec142823703ba01e40e08a5e81eb0004007802f00fe025c142823700f61c9400f946902962204100823314be0abc07a8328829701fc384800f00fe025c142814b287e003c01782372dd601ec03c801f044a04f42ce940120ea137426984851bad0896017806b08a5052e03f800f2baa025c01793c728d2007c379877d02965bac3a6822500d638da112c001005e007c007807f28d21bcc04b8285046e1c943838b74843b00043408af082970a3cb75802f053a0abc0188ea7029608741af8d1917da352469f8d4e843b33c45ec8d011a7e341a0a5cb870296369a0fec00103f225520e0cb492ba10616011877882d300040ae807b15e103f627f84e516f501fe919800f005e0874038807f170a03f40b483db06aa3a84192832f0b2a3634b0d87670f3a0c3c5268015018a10b46c2850909ce363a0b4c0fd00fe2e149198d4b03e600bc00780711a52087400f8d35073a05a40e08c05030a3614a339563051e53d44838915137e16543cd8ae704fe19ca0e0c1f9157a0f64362416980fe003c07e801f1b1a07040b48c04838300bc007923300e201fc694839d0fda34d42df8b851a9607cc30581851b0a519c14794f5182a241c4d7855d10190616017800f00e201fc69480fd0962061437585091b2e5c042d58daa830b2e1499b945d1b4903f6017800f246601c403f8d29043a340c6a58b85021204640928121025208cc0188c051b1a1c3c3978d850c7a03f42df81c1073903f6017872f0e5a003c125880507b61c2c5428aef064e5eac40087530a12139c0fe8d7880ff00bc007923300e20874125807f16d62d8c5ac886f01fa042408c8125024204a4119803116522df4387872d0e5e07bc5bd863d030a07045c483db0e160d0457797ab0bca1d4c179850909ca07f61af85a8838307bc1f187ed2a8a182c1799443066e11e20c2c165005e1dcc542839d0fda52d207ec02f001e48cc10e807100fe2d645b580fd07b60d547508325065e2e1cb048b7d2c360d7c4a540fda466003c017807100fe2dac437821d16b22d8c1ce83b30fda03f43b98185170e1e9c361835f0f92268c4d481c11332247c10f880d1242558c2f28b830a125daa0c2c02f001e1e243cc822481fb2d8c3f683b310de0f8c5ac800f005e00ac56a8b2905e2586c0b281ef1f46242c4868907121e23f448a968f06be2e1cbbf8b7f0c761ea409a8985039e0d1438780b32ed901c600f83c3060e0a747448f2b055205d408e8071169200b4197807b14f213ea03fc2e72466003c01781fd1a9a08d41a7807f04020d24573407f8002003c91982e703fa353411a8355069e13fc017801f1a9221b403f81f9157a0f6452a943900e601e403d8185064a17945398adb01fa026c059839486ab0f6cb55434fa4660b9c0fe8d4d046a003c27f802f003e1cb43978729013e1424015832f2e020f6c03f4235801e00bc08c81250252))) (q (ReplayFast.packedGroup 6 0x9ee213801905664fb40cb858b169a10740eb420d884e0064159850f0a124fb4a33858b169a075c10682830d665d2c13bc87d067d08362878427003206fa0ebc28d037f045c375408f856201740df874b011e3ce47c4814d884e3b6c7b580431356233449580851ee6132c2278f6e811f0ac40df808f0a0e519c213800f0e9a1d2c3a2809b038a20cc31d863705661c1c3808709029a23c40eb8b9d1a6e379c66f95a505b630749fb8d6483af007c2598a2d08aa29dc35e8acb041a09dc05781d70a5a174c7c2427797ca5adc870420d9596544c9fb81d303aa11dca5f859f041a135a0a6c6390c6e2e9467282db05ae35b4a668c96811f06fc213874d0e961d1400f805d0c7a18e431d850305661c1c380870927da023c5c68db91aa65cfc25982db05c2370c6688c831b6606140a585551765023e38487010e0e0acc0df8503001e1d34158809b0c7a0714419863b11e2593c0478c0b1a5e56946e0408f83561d343a2801f096628b453b808f0d7a54aa047c4270e960534047825a837f06fc440842713c20ac44d2805d133e010c4d588cd125602144c182ad2ca106fe4f2842713c20ac44d2805d0c6e0acc384899f037e010c4d588cd125602144c196511ca21c8ca3388f104ee025ca76802b17c909de3848277092e015602a8c6905ae32f213bc67b2ca1017613b8e8d05623d7c78688c904ee3a347c78427200a0174722826308a224f481288cd099624ac042903e84f3141c813864d08f109de13b903f00ba391413d900504f2017472288c90d4e130400d8e8b08d241ca13dc277207e23241de902500ba116c72242778c720aa48028e11294a149429e8f0d04ee127c836975920c25e1c25b89511fba24d4157827a80bb0af4464805d052a41cc149903f2dd64014786804305623d7c0428f8f12e224ea15ece8d052640fcb7590050553127413b414d804a0804b5b83ef029a14ea14ac6b10e96143c3ae974b050248a4adb429380ba2324b75900501a21194839405d9e1a409446496eb200a18f431d829320e61a5c3a58a931e6a0174355843b1262235c1138f8e85274094b75844f200909ee0428f5e84f31144812421984c6086213bc00f1f1d093631e863b049a10e20fec6690a65069ea00952b040221f4bba84372e01068656086ed0f225aba0c1c17303f204f41ce84e90992123a091c34f065502b63e195110f01009605681230032094444087450e9600920adce8f057902b60fc8a1d03f20684056818303fa056c0ed81a7008a2e4a0d3c0ad030606840fc81fd02b604dc00f84050059060e00f8011003604e40d388dc815b007c0c180ad0022006c15440ad834207e425a8183036a007c0fe815b04f604dc02280ad005907f600f811f029207f20dac1f9003e078c02f80bf0ee9060e0fc81a102a6060c0ee805f0b0606d20c1c1a1029a07e42ce81730a92060a118c01f00f601e40fe4183ae06391c12381a102a60534bb581f9096a195442184d704e6011420781ba824706840fc954d0092048c31195852746060c25a8843029a09cc13b8079018608c426b427783f20684aa68623024601240c1801f0b062afa139c01f099201940fe4123824657a20d9c2730366116c22c90f083673b8c98141a18242133409c93ff03f20f6420481b2832704840ae83d90a3a011412c4183803e07e431193a302461b94149883f108605740ad8045027204dc614880b293a308c25a86cb159501660d08385034211f402c8193052a344465c8c3903420d741b18cab03063fc20c9c0590d8232e41bd8cdd10ca2d2c0f982951a2230e403a81a100060ffc48c891d122e237c455899904ee27f410f8ccf1fe208140c987730f120ca43f2827917a20f240fc812107b23714b06427990ca06841db880d0bca1814bba8cd6832732e414a8d1106f6337402c819303422d2c64095b72d36336466b977717a1064e3608865169607cc14a8c3900ea06843df87b10f5e1f2c6558cd306ba0ffc48c891d11be23f445f82792abe0bc4b4d832706562f441d783c302123bc4658816501420bd40c996230741016614a8c390342500c02c884105c9016665c81a10fc202e443e8cd900b2335a1bdc29518720684439837b1a7a500c172c7b105c90dee0d0829506df1ecc38487ad2da10a560d08003052a0e8c66c42959696068423e8cb903e659541b78cd710fa5dd42f2829517a20f24a44964f076633744738cd4852b068423e8cb900060a5466e837b0f661eb453e436f834211f465c80598342169c66987af027a2d2c3d98cdd2eee01645e8436383420d7465587b128924d0c58987b305e22f4465882dd19b90b965848212852b2d2c4808cc481bf163c06f41a199b6596c0d08cdb05ca171461b850883430b9466d81a11a225ac4185870711020a545e89489096200aa14accdb05ca32e40d08d111696333c27380b704025ac466284b50bca0a542d58cd306c61c2466e4363814608041db8f5500e6560214acb4b06b60d7c1fa8cab156a048409d810917a2057c039819a834332e410083a7110219540d085ab19a50686662886b169607cc66780b709ce04f437e836307fe56cc48e8073115656f406d80a317a2068414a96c9085a3a2a1b1c36306be0dba1d3ccb9199e2d2c66c83a70d8616ac1ad8a0919a601cc7c545c58cb2094465c83a70b560d8c1af8cd306df) (q (ReplayFast.packedGroup 6 0x3f8213cc4c100ca09e21e4c4591ffd0f1e31c863b183616140518b9a8773302c6bf80a317150ece24f8fe686c711ec9bb95e685f318e417c845b12a23ac449a83bd1d6e127c23d42ef930e3f8216fc6f12c324e4c40a8827103a034c1ca94791b323d6c261844a852f261c0064263801a0a5c7258263130e399a131c01f052e392c4cb844d1cda11942338e871c06011c06881530292053c032908d2e0e098c73884c904fe233410e8e5b1ca6238439a8e5684c71134736970704c6393a15cc75f01e6224214bc2b9052e39c2154c6f10b7a25fa14bc2a91cce0a5c4cb42b98552399c00682b91d0207a417742b98552399c24d82b885530aa429e800d0ada1a8473e80e92f0e255c45b95ef1c0600cc08842a98742399c17783a11cce0b7c740855705520ecc1b142a987420aa473343b3932e03447388e4f09361b1c494875d11ae098a1d0d60900190b7e16f8e670742380c1d98362874f1a743a596af074d0ece4cb87311cce265c006882505de0e9e3a58431083a0e8e377832887430b7c2338e6685bf268400642b9801e396a077c08d011603ba0f3c467089a38fc71384c10d6212340f3429788ca3a1c23382971c050aa62338e02852f11340688e6c84f725ac49286c7133d098e125893c842318f431b8c8b0a4636d2107c63b0c6e3652106c63d0c7632ea053c0830c7a18e424f9785014d05362b797aa81df3d140428fe6815b003c4f240a78c7218dc24f9788811f25642da405daa3a0f1a02bc00f1d3500e631c86371c5638e424f97a0801b01740478039014e053400686f1077a4d9c0098e01194e005ca5280570d3e57bc31d82f5015a140c30a96191c8e065c6308b4c815b143c3a5863b0c6e2e740668e2708b238fa02bc14d041e1a7caf78e03077a39b402b86f10c7a18ec9b38e110026392c7278e01135a130c466888b08ba10ec74386a30e960c4c4bf400d814e01740478e11294a14f40068e4b1c9e39c44d688cd11aa24ac4a688b5010a5e4c72b8e7d055e159c73187bd1d010036053805d0072529429e8e110d3e57bc0068e2b1d6e03bc779400d814e017401c94a526ce003c34f95ef093e02b40068e350ace38e2056c0cd001e127c70894a50a7a083410885671d8a02b478042119d8202b477d420d810618f431c979312ae254445b88d7126a0214240865d041a3a441319000841b39bc4d68ee5055e3b5a0a6c9970d3e529421496eb0a7a27a44ea899f01df0334056c6931131029e01c808f00ba083415480a7132e278434880ad13061bc407789d3001e0ab434b809709120e8420e40ef814e11944f040ad893a11ec4998f24814f029c15c82a9015a11947e240ad814e084401c800f093a129c15c820d00ba02b483390391e0e1bc40a688cd129a5e4c82d85c7091613042269020815b1194053c2b904220aa4106803900ba07144198fff1f621a2c13787c3001e09ec1d782af1dd23d1401d814d1552020446688d30cce19944708989052e5014056865f05be029c30680ee84f7017401c821105523ec415c8fff041a023c31e86391f9609ec7fc8ee9056a053455488cd0cce1d5c4958ff30d7e3f9c041848084f718e431b8807032209ec4b78610857300e43a5869704220aa402e82b907462e5436d86b10d5e003c38684891c3e014425e83a7094e113480d43a79f623fe47e587c507ea06445fb43a385721d2c34b82a90e1a0e86439837b8fba007c53642b980720844154805d0de21bcc15c8fb11fce3d14042827b12750ae601c800f0de2084424e8467089a38ac14a900a8423023c73382110e960dec37886f31c0a39c472b824b05710dee047803904221d2c34b820f05520dec358974b15820c4c386437b811e399c1b1c44d1cd90bd651695908573021449d88d7127a393a108c08f05e9083e108820f0006395c15c8e5285eb399c177c4651d0d0b962388e2085af129c15ec46520cd0ab64cb89cb094e2782154c01902062784149c465012e274a0fec4b308aa173453b85c90d7a07f2106c05d0ab22784081803900ba023c2ac89e10526003c733853d0c763ec41548fcb07ea08340518ee904c2053446888ed05de1ccc287864d08162dbc3e2833f16ed083602e85591dd2017404780390ab23ec429e8e6705260aa47e583f504c205344698905122208341dc8777071e0d9c19882ad1fe6586c19342ad8a860172154c9e1001e17940e5883710660ebc157882b1dd23d1401d8261029a233449580851fce12a437884af127e25fc7f989b51ffe1d5c40785ae852701742ac97a284f7235c0a68ee8841b0fd41df414d8d2609848004039811e017431c86371cb6279476d8039029a3e0c24f84a71ee63dac37896eb077a1a7ca5284291c323dbc29e8e9b135a063446a896d08ba18447c4880512fd05364f2814d1ed6396c01c849d1ee608343a584651f1108364f28509098211347b740398d2600ec01c8f83029a3dac5f589e5119a2354495892708f6108c7b9853d0a9a12bc7be414d8d3e10a4bac8979137a3df201cc14d1ed61a7ca5284290a7a3a6c01c89ac829b157cb11408f841a3b6c02e82b313ca0ac479c808f084e05342878f6b1f122fac34b88cd125602147b98e51032e5862106c2b3011e0ac431d8637084e006410689a5133e27844e08beb04c22334495808513061bc4b288e5128ce09ec5cf83872b91) (ReplayFast.packedGroup 6 0x20dc0e481c5106639842fe8da9032306446014253828a03cc047800d0c7618dc2bb8571055a176c2ee884903b655dc6ca414581e6023c00686390c6e05142bb82ad1b39069e44782b8828b18e431b80f31b9e00dc2108d9c82834d8415c40f384c618f431c8025028203cc5c688f9181903ce006808f0546080407987652836069c38c955881e7003404782a30282080408482530c2e03cc0a2813d034e23943d0939b0e21094ea6780251cc2176c129884928010a8e2bb857107ca1bda0a0c08f00ae00dc006850305760a8c2bb8571055a0502151c2bb011e0b7c0128201001a1c641728ba905f203ec15141a78f5e069a151c13d0546007c19081250b32138421f883885f3007c4729401087e21240928cbe85cb04240068773106e07240e288330c76591c6c3977d1b36533c42d94b485bf0aec02b8503011e00dc131800d093a0ab430b869d27265a4cb5786ef06520b5e23290388577015c28180250402098c0068f7f078e5dfca0088410caa15dcb4941418c76524c2ed8091107e05046cb42ad806e098c24e84a720650aa623283a72071094e0068773106e18f40e481c5106618ec6d88c0b1b82064469741d391ca083a048c2bb108202420a0ce470c76351400781cb107651c4bbe803108ca3a8a047c14100ae003434e86f10452023c2b88253012e007c1548f430486074c26086550a0d0aa601b82630c7618dc15482d71b290aa602b82630c7a18ec281947107710a4e31e86390c7618dc6ee85031b71094e00686f12d221e7c006408f801a015c378808f04531a7440e874d0e19023e01b8057001a08a4261808f015a1bc434e8253104e205406984b284a7015c006822909861bc434e870d12fe1d3400f856506420cca114d36b06460ad2047c6f100ae003434e808f0a065a4400f8877104e20542258687095a23aa0a0c057001a05041148503104a1bc4b484229801a15dc01b80ad00ae0504260800d045223920a0c00d0aee08a412980f3028234e43b0964c84a7094c13dc50700ad094e02b81bb891a409c327864d085a11e20c8c3b5296903ce01b863d0c7636c42108d7e815b18ec31b8d9508423722047c31b0019015e006805713d200dc31c863b0636271c04788cb01e6094c28d895711ae0642047c057011e02b4069800d104a1a744f485770eca3dfc0dd962d0b920b944e942538a8200da0c8cbeb133d02b6006832313d1023e01b841f055a02b202bc00d00ae232c3b2803704c618ec31b82530ad20644b2689830f7e127423d89370ab6023a129c263006e107c31c8637055a272c2b0818d04f6183a0ddc465006d06463788f4b00463fda02bc263006e003434e8057104a02b424e898305265862053c46513a5015e01b854f2f0e25444b4841f04c618e431b82ad2f12272a01ccf01014e3bca01bc00d006e1a844c395ef02ba098c01b8057001a1a842128573130e06440dd800d0d4257bc01c89d508e2274a01cc00d0d4210942b9853d2bde21344c38039062a094c420942e84a700342b9853d0b2e0ef418f82a905be029c7048ec105f23a7a01cc63b007238fc8338ecb08b63afc8108253207100e623884591c12389c12980388323003401b86a1084a15cc4c382630c7618dc0c88d95037630740518b9c832300dc00686a11272005c00884250ae621344c3826303222124516831d05e606ee18f81ba863b177c2ed81db090617aa179c6390c6e367461080a31749064601b800d109a500202bc00d006e015c35086f1084a4d6c04b80170cc2289c2064057801a00dc350826300ae06444c1874b104e497cb5786ef06520bf20c8c00d130e0bcc74d89a103223b12179c00d13420e8429e856d014e4154bc38951126a02141578f5280af003401b86a1130e098c4d08425109a14f415482df014e127c02b42df8c723adc7e78ef3096e40b2154c6391e023b147ea84b720a9020e34c86f1055258643e88161102a0e5201bc00d006e3ffc34c89e101061d2c16f42e594a20ca2041c26301063dac7fc8fe70323127c00740378106098c01b84711c4214f47fc89e1001a18ec22c8fe100ca06447f3849f08f6029c49d8eab11ae15c40238ff300fa146412590011dd1064637884c10a72094c283848b0d720aec048c83f05e500de0418ff913c2098c23884591c423f8401b8ee9007602447f3849f06c606340c88eab063a3f2a048c6f1098235cc048859c806f11647f084711c421b0404182630766259c49589e10e6201947fc800d0d3a0b94413881d102a139406985090b120c3c2c684c10b221b9c7f380371fe50b964f08731001a0fbc3a682e4876727842388e2108b23f8439886c1001a0ecc272874d07dd0ece2388e2108b23f8436080830766098a1f7c56524521f821d9cff913c2003431c863705ca20144138fcb0a12064426083b30c250b9600689e11e56597420a961e81072784131800d0c7a18e441283ef1fce020c17293931e5600643738fb1090224dc4ac81e91ffe11c422c87c71c423f84b0f84092d2610569af850e881318ec31b853d0b690b964f0874b1ffe0b944f0800d0822007c34e84090dde1a1c7b5874b1ffe11647f0810d0d7a103e3a58103050910264f0874b1ffe007c3a6800d082211647f0841514bd0fbe006882513c21a74b0c874b1ffe11c41f78e20880b1a643a78329072a1b821f7c27908b2))))) (q (q (q (ReplayFast.packedGroup 6 0x28e4b5b802504e6141a025c0d108e23ffc358800d0d3201cc00e810902ba1f541c086e0803b00dc006801d0096572c755404b803a00dc0258069029e054414b80ef1dd238847d8893b006a099c46b821480d300dc0d294be809700740258037003e01a4047819f085a292a047c01d006e52fc034c037001a021c0468089073a0c6cb238069011e06240778ff302823e5a047c63d0c7218ec31b85dd183636e45cd8ddd174619547238ddf10ee358c2c289011bc501a60069647006e18e431d8637035a00942fe8ddc809700e4177800c803b00dc006801d0eca023c2b8941b00d208040588037009600342b882010eca506c00f80fb005a0c849e1827d00ca2eb2058c08701120e72034c037001a007c07d8f7f009601a418d80b103a206940ff832329fe034c016808d011603cc49d88e911ae2fac76f8ee51de6227c76b40f3806e022c046800d0c6e03cc5f2882528ed03ce7e780851e81034e0d5803680d300dc006801f01f63dfc0258039010e2ae4016821100d2154c5a0901a816300dc02580d30112067c05840d3801a15c43b2839d2835023e04780391d6227a400e80370c6e0114032970708ca3b2c358908d1bd60a0437f96f72ac61bac74d85a50e962e7a00ec01d01a603cc2328eca81e727a401c8eb10d6237acbbf961281a70074047c4671c1101b634c86b10db50076232846701a600740478e3e803b00dc006808f003a02340458e2b1c2a021418d8937034e386a00ec0391c4e1ac400f8037169252fc036801d0096067c0d284e081a700dc01c90171c6a01941e980ad803e2d22047c117006d00e6226803901a20f2201cc00d00721d9404b8083811e209c04180d314a1023e4718f2b00ad020e2de88150651015e52886992e960e8c3434039807203447f9805708a238d202bc0970072003434c803705622a4c7a78efb1e5209347be4039889a0034041853d0a8a00e405682b900ad020e2268083129e24b4106808f01a300343509373006d02b64a7892d089a00344c3820d011f3c6c01b845b08b2388437f8ffe81071134bc382b908b202b40478082815b00dc75594591d95023e006857906363e5a041c00d0072015e18d89871f2d00e601b800d1b8e3aaa01bc0f3006e00e402b8083015a193c23281e704f240840f4800c810700e40478057006e020c232844d08ce3b2c75880d11c11020e01b8083057a02b4006805700721bc41149471023e00dc13186390c76129c0c68bfd180202445ff40838072015c0068097003e020a08fc08f023e00da01cc08f006e051401c811f8ab6154c762403984c60514156811f08f624ac491808f006e1b1c01c8e90823f0514156808f006e098c31c863720663adc08f818d0c1e25ac49286c71de5051605681450c2e18542f2808f006e098c0c1849d001e11940c8855b1d3506461318037093a003c0568057001a1dcc41d88370c7a35f46c88c3d0a0636320c1c057015a051430b8615006e0aa4006414584c600dc0a2849d001a07a416b4145815a015c01b81cb107618f431c81c5039a20cc0078d810a06367c5c0846508ce518a08fc08f006e156c75b40ad823e02b41798262823f18f431b81451b0618ec6ca800f159206bc08f85e5015a015c0068773039620ec41b883303060644263843d03a6533c69381c90c3636a41da880d136a263c3c7879b1b4e5afc52f8da48393003402b80ad023e18ec31b81451b2a064431e8d83098e074c0c18d8b0c66207c28987f5039225820e9c5690b92164440f830e832318dc0a2811f015a015c00681910ad217246c5881f000e18dc31d8d95061e07263d7830c832305140e941838c6e051431e8d83023e015c2e384c103a505160d7811f015a015c131800d0c7618dc0518183003e06440a28b9c835f015c28780ad0c6e288c31e8c0f0c76307408f8057001a0516391869d0e9a1d2c38081fc823f02b402b803704c618dc0c181af023e051460141af80ae098c01b86371706051625384650e96419a08fc2630146003c0a282630146047a0c8c63d0c6e303c6c180a3171d060e2878056828b06347c1411f801e023c74d40ad811e4bc400688250bca09ec01b8773039620ec41b8639106618dc05686291be215a440489b5131e047c6f684650e6d047e31b86390c76377457f800d0d3a015c208870114be10f412140ad801a09ec02b80370c3a02b428788250d3a1d3439180970962040c50f40f3889a00da047c05701e6141c12980f3011e047c156800d006e20946fa8633028a015c05681af01a61a740c187b5087a123a0c1c8250d3a06bc06982c10f5e1d942e48a53054614541878099054e08a208fc00d03061d94129941b028a03cc04780570c7a18dc6c18d8b041e047ca3b81db03221d94a0d88512ad506460ee863d0c6e360c26b85910bae21cc186411f81e618dc0a2808f041e524c69382531b1604240068773106e07240e288331b52064400681830eca094ca0d80fb01e618f431b8d83159205140b9811e841f00340c1876504a6506c07d80f30c7a18dc6c18ac9028a172c107811f0c650a8e06180bf1495047e222811f1571083e412800c8307094c0a280f3011e04240068637041e362c1518183102e178c0ed8637254a0c320c1c109011e03cc0a2863704a6362c151863d1b06083c02b8d6b0c661ff40c142a3a99e18dc693800d0ee6) (q (ReplayFast.packedGroup 6 0x13740c382a112fd0626055908f08e246820c1c0ab08ce423a04ec1832212467c8bb917f013a46841328189232a129c2a988688313060c884917f013a46848cf800f093e06248cc409da2fe060c884919f02b2466c05586970e9602749b394a5001e004c00b849f23321bc470086610922130c2628a971c3e0c4c3fa86770d660e54596828310ee0b5204ec0ab013a423a0c6c0830f163a220c4c0ab211e05648cd83bd08ba465a0c1c427232a467c0ac919b0156423c8bf800f093646642658451232d0566236908f015702ac09c415582de4902055d6eb232a025c055919b02aa1ac414a87312e960ca43b1808282ab11348cb4139add6465423291a0826b007c335867508ad02dea8483508157117c8ca409d88ce465203ac0a3001d016e04b8288804f016c5ff85ab004d016e013815901562fb2013c027070a301a018c7ff2805009e603802708fa2fb2013c027180e169c09c8bfe804f301c60180272b622fb2013c07500622eec013809d17f602dc02d409d80ea1704b80407580622eecb8084d916522e8c5fd80752b622fb44fe88a51152250c48d809d016f0d740c4409d965207cc05b800f07fe0554418947517fd00c6bba887d001e0e340c18bed027200c45d18347012e212433983eb13425b2a018c38d03062fb409c82010062302438c80eb13660272075c5092e0100c60c18bed071a5c04075803100e204d2075c18317da3014437882917b20e3409c8bff0f522ca40f983e72eea179443e800f07fa245448b899901d601a440687150e261dcc5e78bfb0ce61f7406286d70f562932075cb2903062fb40f98c0510de003c1fe891b131e24744a4838d2e021364bba85e5141e284c41a87e70fda1fac3f4873f01d62f8436085a9218a2fec04e80c52975060e100838882b30df42058158815702ac0acc5b3180504e63d78027012e02e2055cb29027a003c10080ab17462fec25a813902aa01cc0ac8575012e5b2209cc35b06be2ba45ec40ab81561bac2d8812917f902ae6028b29001e0d6c298891b131e13fc361873a804f30140139701015604d604e8508804f0e14601813912fa247c5948027085e04d45fd8a112efe12e41f9886f001e5c6c0188a11040a225ca5d8bce82732ca460187af27c616b45fe94dd2b72078209ac86f001e1cf2055d7010a125dd443e82012efe009c39785051881027643e8b29180a2f3c5018bbb071a5dd45088205013a009cbbf85050dd502765948c05179e280c5dd970109b221bc0f98a11001e02acb8d809d123a22ac2388962815708041c68dc510fa0fcc00783af006204d4039807900f602ac9f0802d157207ac36087e12806236c2b5413584025dd40ae815f0aea04e468b405bae0213646028b290a62247448d88ab131e04d402d8bce826b2ca46028531123223f443e8bff0e5e03140c1830f0a222f6409a834283135d245ec418397fe168c2768bfc82ab07cc00780b709ce195c9eb882f1062229460389432a46009a02ac055118e2cea0a8cb69104a3a220a2c0cd1d650506397811d288e0a2a08fc601192d04562838339004a5ada077ca0b1212458202fc05f09ad02160428914814f03bc2d385b3014e2e8416d8ce281e7053c10e40ef81de16ac5d540ef814e2e7416d8cde81a7080442240d187222c8a058cf0305c231ba053cd650b6635a2047c2312a190236263844080070adc0018a48801b00340e74085801a225203fc00d130901a6006898080a3007c046805100fe578c146828500c629bc0fc83df00d220940dc81c1036d01fe04681f9010a014422483df00d2007c9f39489001e209440e88150e121c0c56c84030a1e0b8c6248495056201fc3a4849305950236224816c810b0144224801f02da1c0c38581fb0e12522477e80510a1e4a342248069104a0f7c52a84611d3a0ce4446861f194d01a61ee8069010a08d2034c0af00d202169f3806d8e12091a034c12107ba0962025c173067900e604b8bb900720bdc34e887b003e1f543c48a628073007c38081030ef900de04b8114803b1a641f68686801b003401b804b08ce383a006c037011e386400e808f006e021470e803900d238fc358800d0d322754025855b083e18f431c863b0c6e098418495cf021e236470d88cd11aa38d400595091256256c37385b509021efc715806d2112096a042c03900d200dc0478e3f0d6200344ea87d52c2500de01b806988ca012a01bc03700d23c1a01bc039006e02140468e2900d2029c025408580d200dc022803900965c1c125846520720ac47ac8085072e24ea034c03900ca00dc022801d0096156c0069707049601a44f28edb059e3dcc434849b03d23e0a034c037008a00e4032801d02125c1c6f5813d0b4a0a04375827f211a558c31b8097173d00e601c8f6f007202c47db808f1c4e00dc025846520421bfc790801f008a00742ad825501a201e47778695044e57fc46680e1125600b4405808b00d1034601c80b1011e389c01b801f008a007408483391a2902c601c808f1c4e00dc025846520421bfc00686991026007c022801d0ab6107c08482810faa05542ca83e303525d8c3718f6f0f461d1c61b8405086a372c149408f88ce012a034cf49010a402a025c039006e003402595cb1fc1012e00e803701a2012c71080452e0e01a449d88d71dd2092cae7406993c200dc00f804501de) (ReplayFast.packedGroup 6 0x70c75a811d03220a1a082c00f000a5bac04b85d881fb13040dd850681d303a408b82ec81d31adc68280e90502045c04b82b301e3020c19740e99a0a03c421396b70112021c04581ab003e092c08b859d02724b0c29d810f02c238dc96a811d02661af40e480e9030d03c6213868f0d82341412596b7022e022c04380890b3a027471b81611fb6119446692bb249a238410582b72d6e022404381ab0b3a022c00f8d050a7604cc35e8f0f03923ebc074c1d703b2297c28740e78e2a229445593c913260b14aa8873e81cb039430686091ac103965fc860717dd038e30585f91b11037eb0c84948193143499b8004812b0c0c53e405fa8220f0c1a940178022005c0098b48808706bc0d3403b80be010c01d915080bf319c8ff402d957200b402f892e810b18cc08940778b1e2d2202fc09503d501061ab80772b3500fe07e8d8509ce2e12019c3f90d5100a648990a509a9003634c81a68017019402f400980522b5a002c00b251a0014004928f01be46148f3868f001a010429e856d251203a418a82692bfd0036005928d007e496401980df230a479c073800d000a0024947853d0ada4a24042835924fa374473d9620810b479c005928d01be46141358f228083002c946800500124a3c23895ed21a10036005928d001a00fe23890d0801b0034019c009251e57b4002400d8016037c8c28009251e00142b6928901d214f4125928d2c02479a005c0df230a0014b0890d10066002c004928f23ce2a84ae788d5116a03c4426928880170014b0890d100124a3c3ea86a108b607a2002d27523ce1a54b6e8add01be2b84004928f230a00141408315063e496493580e71c9222741f09128800b479c004928f15ba1a64b6e80df230a49d40208ae1001622cc08880f1000a0384073928924b20c6493587bd03164a2c8948ff7008a0414846889c8017234c49e824b039621fa004c0092dba002456e800b0496002493a91e701be461444e83e1001a4cc2005c00b001249d406f91850aba221c23390d10fe6227414083e1001b128404b857c8017002493a91e70d26037c8c2803f0aba49843f987c508ce434400588870b720dac46a88d3113a22d44ad89891bd65e5432f8587076e27742da400b80121fcc125887f012e1accb684009829a0024005961104d1002e06f918523ce00fc0a692610d261f142a892890ee60cac178855d1eea16e41b595ff119a2354469800b01ca038c47088b513122414002865f0efe0da416e81ef1f26199c3aa83311232247411788fd001a491c1a282bf0535002606f9185029a49843e291e70d2600fc2ae8f7521a22a8423880090f72240c1b5928d11aa234c07280e303e6516445a89892252001432f80c9010a3e4a0a6c0df230a479c0a6824b0b72235445a820d21a2083c9cf926b01ce07f2106d1e70d26037c8c2814d049616e4479928911a6262401f855d0ee6584494687c1041a197c9359759155505360a69259062249ac10790d12c220d64752420f81be46148f3855d08e24a34a2c839f225105368f380df230a039c47b80df230a479c2ae962081bf384456e80df251205342a0853f043649d20a6c0df2512479c10a9261041e4a3c3ab86930f8a05343bf90d1133a011cb0888d724ea24f444e824b2e0d083e06f8699041e49d4226927d0d62119c8688deb2efe069a107c20f251615dc34c97aa8437516c9454215841e4a2c2ba89a683d307a493e420f8d125b74344927501be4a248f385e5041e151a0a6c6930f8a57cc3dc40df8d2e037c0a9814d2db5037e06f856f1de1037e34b80df0423025c04140df803e5b7444e8065211a14d425c80df125d083e08b84a0841b086c46989892bd607f6188925883d31ac40d341e7925e3bb443a41d386420df412381292bd2054c1c1416da1fa11c499340ed8e1604d40b681cf050a20ac410882501da095a0e7c697034d05b64108819104a2b0428840ed8dda03b20b0d59708be11ac961411b8236058439283aa82c3046c0a9810d0a560b3424c8049053a0abc00c816d186e025c1098bb708dd046e08d96eb02c1073636192f282c35bcc392872d1482007c0e68161154507363928843281e5bcc1098851295a04346bb81cd0156313417385ab29a90736b79810d258e1c94aba41cb812e0fea041c083208e1e14744405d80ba5d2a0e4c8c302650716001936482030ebc08083248123185404841c18cea19b40d3413d827a542a0dcc28f0e3d06361ca81a6825f1a6caf78ad280bb5cb437140078d3610943a5818d025e0174003850f2bfa05fa003c69b1272005c0038a510e96004ca2c87cf068212f419b87f70fea1ac42848fdf2cd5017609780070d3610943a5818d12720054214805d0d3657bcb89412f8d3624e400384250e96063492f835505fa143cadb87b1025d001e34d84250e96063449c80170cee19f482387ab1d121fc421980072b6e0f545aa411f867631dc08f8c9a836f59146508607191102966528c9f18da029463e41af8d2e0a320d6ca0105a102ae59883610155069e04b86da834b55fc734419f899e24bc39385271571064634d968129421b6a0c4c1330505060e04b824e823714ac08d82d082b3099415540ab967e2ddc1ae8b5e813b060c8ca809d02b2466c34f80ab211e24e4bac801108b6465cb7a81890e9615f435895f909120a0c3d7937d1f5e))) (q (ReplayFast.packedGroup 6 0x411c136403d824223fc08c812514660b9c51985010c8e0e2c67f80bb00b208cc01e8004821734cc1af8cf281e7007c11540d18cda19f43788eb4813b027408540af99522facae791b2813b03445954091a67232cc16d8b6680db07ac1a482088097011c0a480f2805f374c09c40278d62073a010c06d00a201b40108025036d00862f280211c8e01b401085e50096047a010c0910c0201b42f2809d023e008401c8026804304b46348b3b193a0b9c638886503e607e411188a70042026c1d78acf18b20e4caec971b20f630ec0178914813b0094036409180da009403685e5023e328409e85a7192901b6057806d17b6179404e8bc90bea024204ec0af00da18342fb809d193502be0368683177a1834647409d80da2f6c2f2809d0b6e02460488164813b01b43068bdb0b6e058c2f28091aeea16ac026406d87b6059c04880af02d61794586860919121fd44bd806d009a1c2478c86e30a1e073464e406d8fea17944bd818f2c5e53fc17f81290f3e2b44036809c815f05ac0488167161a18240578c8882d702445e181678bca50ca048c5e5163a17ec0488027804e0132048c793012215ec708857e812314a400f87f5082621443d680b0804f009c00f87bf0b66550c87c8091161a137ca6e8ca10f6e29f2048c0270f7e550c2f2813d00a2047a013c5e52eea05ac012804d0b56024401385f70bea2f22013c02518fe17e4013409182c605943068c77012231d20b2cbbf01222f020b1cc9b01223252069d3fb1dba034a0b0c0b30df23e8209ec1730279055e4388ce8811f0e040474135836a3b72093c011047903fe3848a6480a7140402940018f5a0002050c0ff0141023635a808c806b00d410c40cb86ee04d2060c2e118ad02f667c8e4c81631c2c2b140a59e322f5a050c59315065bda026c04d193e56c40508d77014a31b40508ca310de013464f80bd29122f1c0f780cb07fa247463e80b10bca21e459f40b18196013464f80bd29122f1c05880c1191a182421094a525c1032e0268c9f017a52245e38877016202843718c6d147e0ec462d87f718fa032c41687030e161e343cf96090d0e323413a860924fd032e05e804d193e52245e38c6d0762316c63e87f7014a028465185e50c42185c64c8167167e31ec06581950212049c454891b0a620d6c3758c92824f3eb406c8c3f00e64ffc6b840cb814a013464f80bd29122f1c63683b118b631f42f28621191a185c64c8c7b167e10840508ca3117222f445d8943115224fc48b84751f5a03642558531190a30fc039847306b60a747c582d2816302840268c9f07b602c2060c04d02d6327a05ec0a1009a327c058c025031502960508ca309fe2cfa050c04d193e02840128bc681432cfc63681810e1232941db8c7d18f6029439280b1019602f406081e30166219459f804d193e28fc27980a1024e2a1ca1a807306b6522a065d4bb26ca06e462d40b18c1a060463d8865142a5b140b040a58e12329463e818118f631b41db8865167e30fc2799014809b02945e3804d18b605940b18ca5076a218c0658b3e809b31f40268c3f02c632940528bc7167e02ec05a8ca32afa30dc058404d82c6329443180a50c8e3fbc5e38a3f29f60a74636818b076e2cfca339469190a07540f180c1017a13ac026948306b60284093815718fa01cc5234163814a2f1c323870919460f040c883cb167e3ab40c981ab18da06ec2a58f3b02c607440ed8c990bda497472e897512ee0d6c45d88a918fa356c0ca8073281106ee3848ca3167e02947f28bc683572cfc0c88709194602945e394fb1fc9064e16c8d76832331f40528bc7032232342ff8c5b0e12328c0f88def12ea22ec63d8e0b1ef631b20c8cc5b18fa191c3848ca3032231b47568b3f014a2f1c05d8603187e2b0c4b98e1f12ba0db40578c9929623efc2398c851672558a0c8c0a5178e059432387090782328c1d88c7d09ea180c20c938502120d6c1ed8ea0819738ec63e40af8fea186c1e840a5967e48cc63680cb00a232940528c3f015e0f3c63e40a5a46631b40fb80cb014a328c0288ca50e2a0e6c63e40cb814a48cc6bb40a5814a064a057ca3f075e56fc0658fcd060a03047e889f6814b4fdc59f8051194a31f427b864706b631b4052825d075e56fc05880cb053a1c94add8305015e3e62050c191178e2cfc0628c8509ce07746468709001e1a0c6528c7b271a30dc4a0893f18da23044da8865076e02844078c5b0fca35c20c8c02506f1062e6528bc7194631b459f890118f9058662d8ee7193105363c48799149904e62f78b571831038e01380e30be63642097c50f0009044e00796ca82230804af485170849043e2058c370a1d04161948511061e1eac36a40cf825e2bac3ef4037806e1a7c21496eb0206057201bc105001e001434f80370222109201bc427006e044c34f800f1e56043c0d395ef1d3a033c8974037801e001409c814d006e3bf432c8246829b04e400f87d30f9a1f540b0814c8273007c09c814d10f6025ca1f81618ea20fe439085f0829b529400f800f000a1a7c51387870ada19d437686f103ce00fa09cc00f000a04e40878efd0fbe15f4bce4139812e1f7a089c113020a003c002869f166e3bf401f8425275e38c433082450425044e082810e82234ebc77e410f801e001434f801f1dfa00fcaf78425275e5abc74495c10cc2) (q (ReplayFast.packedGroup 6 0x6407f820300321e7c07f401980ce006433088b10042080479596af085224e4b758b11295e004422384d70a1256a425a865902a205fa010c02100ce00642f488b1003e529449c8011069a00f4123868d07aa1004019403d91621b4c79595c1006612ec1d482b48043019c287802100ce0eaa010c06b007a019c02a923d000a003c2f48019004226849049327247645ac87e868f028901ae033806b1ef6091a035c06700321aa42138bd3048d01a6032858880cf040c0148055812e1b8c4118b78807b3bf404b8efd09b200a200ec01d0fa20032014c01f0e021c1c61b806900e200a4033800f276a19c405e94a500d60154277826b007901aeabf87d700d501c6b7580bc80d31c1c380943f137201a4128807104262c0c031805904d201f4271801715ae1352038c251014a00140868ee080d31c1c5698e4c80cf025c081825109c601a434f89390026380438494a5084e019c9ff8a1b00fe0f64038407fa7fe5494038c5e10c5e07840b6406982063932014c097020601a49ea8881005101a6128806880530e0400280a504260dc4171802880d3138c00240678206074a014c24100ce00a202dd61f27f6121202cc913269204cc58f937c80af025c0214053839e1e2402b40519bd60622021c01f00860a0402886970d5a0684a9c405180a2020c02182810d2e007c029870310ee0c4c10390130d5e122425e86550ca208840ea81a30a11014e02980510106010c1408697083a3cac744961903820804adb922904ee007cb9396ff0a12135c0ee8ad700122172029c02500a3014402182810566045c078405180b211f4029804300b21b5c140827f003e016cab1816f148210745368a8100a256e403d80790fb218aa02dc01f00860a0402c86d70106014c02d850f1dfa00145cf80692d5e57042d685a72d622d3403d807914b61d0c0cf8e8a80d31b4436b8281003e21cc41580b100f60cfc15a884f12ca134415281a480b71bc46fe961880a7010c02c80830dae143c1408053003e584406f849510e61bc410340598a1e3bf40218005050209fc02996110d2e122424a805902aa507202cce1f01bd010eb0880190085014e77e800f025d010e3718e050f06107201ec5b3009900ae021803d146600ac684802511fe07b41c5835b19fe028c0298d0b00b201c468d85bf1a1e0f6c02d8a79017658aa02dc02b1a12014c6858a33004a23fc0f68cff0146010c01e838b06b601640388d1b0b7e343c1ed8d5f10ce33dc1f387a700e601e4361805b0e6e264c4c588ab00d2035c3f780b31ab2170c0cb405b87b6007c3878713030a35442c08b612ac501660298d0b19fe010c01e8d5f146600ac684802511fe07b402c96b301b602d438a80731531014e0158d09004a23fc5198cff0146014c5198059016a00ac68488810716025c021803d19ee0f9c6af87a7004a23fc0f6835b276a039c3848d5104e201cc687871d0fca035c42f88ad00fd014e0158d0911020e2c01288ff146633fc0518043007a357c0f687090296343c072964b1a35010e51984f319fd00f601e8a330056342401288ff03da007c1c5835b05ce0b6c1fb83f51a16016404b80e7050a1c244409457276a33fcaf18079046e343c2b2975b0296293c0518a5f0c1a06740b881771a6100f601e807307160d6c141962b0d66010a01ec02b1a12009447f8a3307160d6c01e8053012e039c14293b52ece553467f80a315bd014e01e8d0b146600ac684802511fe07b467f89011ab6343c45288a92792246c7e4948d02160f6c6858a33003e0e2c1ad87f700e2421c02c805b05f602d438a82c3051e05d201eca330056342401288ff06b6026c06c88a912363e4c68783db0e12342c08f81172d6e11dc19783250112022c3c68d66805700ac441803d01de33fa015c38b0c8e28cc00f835b00f200ac1ed87091a16014c04781850b02170c06280c905ce16cc6af408f80561c246858a3309fa01cc0fa80592d6602d438a80dd153222a46af89770221014e1c5802b0c8e0d6c421884b0e160634215884b10861c2413881410e5e1434229402b94660e2c27e807b00f201cc323801f02ae014c0158725030a28e4056810107b2023c52a85e502c104061c580790056014c3928185015a01ec119835b012e0a1411b864702ae28cc039801f11fe297c67f86850202291a015c38b00a6025c3238157146601cc1ad80592d4e02d4579802b11fe168467f40539a1628cc27e864711060b9c097403d9466007c1c5835b02422af407388ff1a16014cbbb803d14f2343c1ed85c3065d048651981f5003e0e2c039807b09fa04444ba8977117622a47d680d901ae016417383f50166071c68594690e120a7c6878a39205e023c47f411194660e2c27e887103ea0d6c32585b301e6305c3018cfe81cf025cb1540539466016405a838b06b6342cb59850100a5016e5198059016a0e2c1ad8cff0222342427b80ef00b6342cb59805390da039c02940ef9466007c1ad80a3157a23fa02dc35b0716016c787809701dd044667f8a3307160d6c0128f8b11fe028c06d8d0b012e016c0998111142d036e519802511fe028c0f68059016a0e2c1ad965509f2036c073886710de357a08fca3305ce21bc1c5835b0136047c02c80b519fe13e40738fac823f007c1ad8abd11fe28cc1c5873314f20a3467f80711202343c1ed80bb8b86) (ReplayFast.packedGroup 6 0x114c34f96eb084a54dc3be82f508c500de18390f308b243fa007c00f0e0e0064569800f002a008e1c1874b0365004e25f80a31479003e01b874b2dd6005408980370e965bac00a80191c6e5b2c01b85070e9a50bc01b800f0032007c3a58285009e018c283864f002602b40638168802700dc283864f0bca003c00c8701003e1df402c87090e0e1d143a6874b050a0054b75804f0072018c20580730026008c6dd8025009a16ec5c88be906ea312c237867706fe409c0bc82af2ab200ac04c832b0166168c0848c1f03362e8201cc059006e1d2c00c800f050a018c283840b0e9a1d14b7587010e0e1c2400a801f00720acc02281bf004a0134b5b847706ea06142568c4308de28a45f483f5154a35545fb8d7b198226c46b74059806e1d2c00c800f050a018c10f824b0a0e1d343a296eb0e021c1c00a801f00b20acc02281170402009402696b70a3e11dc1ba8087026212b451d8c4308de1f942f283f5015e03a446982f109e22414488832f071e0d941dd87730f4e0d1447d8c2680b300dc3a58019001e0a14031874d0e8a007c0278059078636ec056805f18ba12b202cc04f0f7e1d2c00c828500c6141c205874d0e8a1c043838709003e01341248c4b27e20fa42d8802a809f1d2c00c828500c61d1400f818500cd013600c80cb1731003e00c80370a0e102c3a2874b2dd61c043838015003e04543be8201004a38dcb658a3b147a0984007825f07ea11bc157804d015628ac811404d80ea030201bd6eb0162005604b8019002a0a1404b8015006e50fc3808707003e006435e806f02665d9c52f8723051a01ec02684fb0a5e0dd2026d4e5028e07649be40378e9a1d143808707003e00dc35e806f0266297c2c6876d09f500de20780158032007c380877d002a1c1c04b8059006e1d143a68213009a02940329707021a0ce41f0858d008e33ac3b18ad7165a317201bc0970051005604b80370052025c0278015026500de04b803700d2006404ac133050901a601b874d012e006404a8133133601a410993b52806550a04ac0190e0e0abc7f68094813738440ae40378136025c0278015806e4df400a409b812e0064052806501363b3405c40a580321c1c3808059012b096c708809481371d343a2801f00325c1c08680470dd6026c34e84e507da1e8438087d70a0d026e3a68745012e007c00c8ceb065601341a782130d7a297a027c019012e0a1201bc593012e1af400c8707002a1c0405b401580320a141578186800f13640038efd275e5292003c69f26ce1c3437796af006e013c02480151dfa006404d800710fa041204dc28d066a2cf204ac0192dd60572048c385019d02060118013151501d63f1936480cf02b411b805f8e9a297c208812280bb010c14140518032017201dc0fd03650036708800c805f00bc071401d8f961e2416481e503890036052801d001a00ec35886970dbe060c0d34035824a23d200ec05f014a00ec1ad8051001a0254a33829f0542134c39780a5007601d4877800506b602048ff809b006a23344a686b1003e161c00e9311012235d4070806701f203ec950930b0eb214842db905680cf0d6c040800d012a519c14f80a5012235d4070803b23fe1ac400f872f0542007412591ad00ce2362048c0a5007600341ad807501210256052835b2ece0206052803b001a0a0c03ac47f2119003601d8097008648cc002803b014a017c1ad807505063c3c19891ff04c2026c877803511a624141b487bf0d6200349bd4075821a244c0ef405f80324af201dc05f007600a400c87010e0e02941428f0f0f7604ca02fc03b00324af4399930f014a001415b811d0e560abc8a892dd05d647fa01dd30f014a001401d82b700be454400c92bd023a09bc15792dd23fe17441fa821711a6234448888ed05d20334877810d00ca0a14040880500ea0efa040c2c7046e0abc14f8019003e02b42c086a5029a2eba02fc03b0e56029201dc0b50176032400c80a5016a0a147878133271e47fc987800500be0abc159925122a200ec0408abb119a238404a932f02b24d7c3318b9f06e60f6414c834b0836027204ac0190632286202fc0c90032029405a82851e1e04cc9c7833104760a3403285d123fe4af4125801f000a4b741fa821711a6017c04a8301120a2f9c1b38fd1074a1efcb2e8a188193029400c80b5050a3c3c19885d123fe4af4125930f000a1b0c06492dd07ea0f1410b40c9800a02d405d80a500320a14099930f0d864cbc78780d50ce502ee1e68386816b4c3c0528005021a3e72052c0a50163025c22940a588a6010c97f845b21dd026e34982112621024600b815c811f1f7c10982cb0dba0132003c007039e025ca5293af1e55022e0488caf1566024468f40899c6e010c5824083894a06c404480830e9614242608b0481070224041840713f502262528089011e12940d880430115023e25281b109821d2c71b408b8112130471b40898a1204fc283408383621294041825b21120f5a041d0d725861424260841680ff1424bdf4071829e011c0a9801f0b1e1314251406b808e054c7bd806b00e201ac0a9836f0fbd01c603e80630dc6084c0268ceb0236162a035c129008e01f403188250f2a50cc371821306f1019e11693110aba46b202ac12b0cfe03ec566403d8f62504a019c38506de33f2010cb4915ad00661c0802100ce)))) (q (q (ReplayFast.packedGroup 5 0x1e004800d0dc60024003400d801a002400c80270cd61a7434b869f035e0a14b53850f00c6114c0838187018a0abc010832e804f002400c8051050a143c0134051801a002400c850f004e578c49c84532ece04cc03786bd1e1e061c0148375030a1bcc503852f00e5009e0048019004e010c0ae8e110e810106004801900ba0572014c72f2c4d003602880090052001e2878019017a107c003800d000a05740018537023500a6004850f0052006402882850472032caf193c7127200642298e4d088e59bc9c78053008100a600c8051050a08e406595e3278e04ec004869d0d3e3bf4014850f0616114c0838a25088e4cbc9f481ff00590146004805080bb4cdc285800d083e1d02029c0092ece3ebca84850f13d9013e34b80090032013c359894507f6014c3248ac1024a024408c82331e1e021a00fc6e90e5a007a027c009009e002400c805c80a3010c028404f800200a201bc0190fbe114c3bd8036806b0024014401d80120212001c0092466162a000c00911120e1400094672ac6007401a800305c500d6150823f009d000e00180012ac600d401dc0090a1d00d643e942f19f642c4a0180911672124c01d4001803a000c8629403006a21f467d800114f60a8402740358012142c00190c5006a043476e976705a100d600180cf08a5007600187de802f0c9c01a832e80070024001801d002e03e404a96d31f310256001801d062e0c6c004829f053a00d409380a904d90076004804315cd000e04a832b0d321e2400e80030dd1025600480170d2e5bcc1fd852b0359021e2878740810b143cabf401f803e06f200ac01f002901de00f82fa80a7007c029406d803e01b2020c01f008101d600f8076805b007c0164031803e00c2039c01f0e3501a600f81fa80cf007c65f405f803e27c202cc01f1571013e00f809e809b007c102404b803e2a02022c01f107100f600f8a5c807337ac04a401d80721acc00e4039807a050a014cefd025d001e00480068043007c025401580f6080403c84a2801f00640ae40098032007c3848097001e136400a8a1b005200e4271872309aa008406181352bc612e400480848073003c26c82508043003c26c80150e460cb469d400f801e1c8c00a803909ae030c05f801f0032008201cc00f00720134b7580150e965b2c37887070032007c3be80450a061d34391804f299a007c2dd80a6809b006407a804580721d2c00a8019008a5bac71b86f100721d3400a801f001e011439187070b7600643be96eb0a061d2caa196cb04c228ea022c04500721d2c00a81b2808b006404d4039812e003c00a8d3b0e460cb426a80c3017e075400f80d10032) (q (ReplayFast.packedGroup 4 0x14b238af32a3d0016284800d008628949978004800f054c0048149008e08040128007216250bc2848013002a01ac094807d00c65c1c0ee80430c6205f42e7815b00164314010808e802b001ca1790b102a6002428481dd0086009400a817b0126519c0948631003e2064138401382a6001c08790b0800f03dc0ee81530012010c0a48117008e080401288411086221443e8035005a193400384d70b1e01c403b8063295a384400982250111004e04180130155001e094804700ca08040a4815310ee21040ee8017000e016c036859a805b017c032802c806b21dc0238009008608040128509096a15d40948631008a0194229401b80b61ac435c87e08023004400d8201007900c60048858804f0024b4940218012597200fc01901d900760048afc802f0024795400d89b600fa003c0091d11000e00196c88003006400380010e1621cc381806904220dea000c03b006a001c0008019001a007400f80172ece010413f8036803b003400c8007006a0004079803b08fa00245cf834b013a106c0458feb0062008410890c500390086003803500020064004847d001a2e7c1a580f3013a106c0458feb009e1f7a00ec00106521e6c14295e329e23c3c2294017800e006402680350002007c3f19467003a0614037814d055e005a006c0091df9) (ReplayFast.packedGroup 3 0x242ef802f21ba119c960400987e2028446740078056001c0d9848501422bcc33f4007a08e10c402a4003840200140088e111f16000ca9b84430045000e00280111c223e2c6928007000a38447c581b3011a04cc1428201000a049401e8e110102000a003c00502520804092803d000e122476e8f8b0402009443e970100361f7c56095b70f56002428488cf09ae18c4243804b0065001e1008005024a00f401281291f16001c43e970100361e54318800b001b0024284400b809a233a003c129004d0016100802502a6011c004800700c20e640948dc50fc601d402c8509096a03ac03f8659216218c4420883f00ce))) (q (ReplayFast.packedGroup 2 0x26000805700161bac01c828500f208040028453001a003c09b8009018a0eb4696400f80f200a403d801706e9002e14880008013005c12440078006003a002c003003206644129432800700640928e11025200147c58201004a3b740af93fb01a600f40019775188650cca17976b096a391c41f8843000e) (q (ReplayFast.packedGroup 1 0x40028057004a1bac0048d050016003c229800d00220cbc19282b50d3a1d9c00b8a0680230014375800f0352007436a8ad70061003e0328017088d) (ReplayFast.packedGroup 0 0x4003800500060002002c019000a012400082012bde3ff43378cc2800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36582 : (runProg 6 (evenMask 217) (s36582,get4 s36582 0) p36582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h72 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3166 127),Z6560,(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4122,(R Z7254 u82 82),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1645,(R Z5160 u102 102),Z1645,Z1645⟩,⟨Z2362,Z5954,Z2362,Z2362⟩⟩,⟨⟨(R u1 Z200 1),(R u127 Z3298 127),Z6722,(R u1 Z200 1)⟩,⟨Z1016,Z4472,(R Z7536 u88 88),Z1016⟩,⟨Z1897,Z5285,Z1897,Z1897⟩,⟨(R u113 Z2536 113),Z6087,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3579,Z6871,(R u65 Z449 65)⟩,⟨(R u90 Z1264 90),Z4696,Z7737,(R u90 Z1264 90)⟩,⟨Z2050,(R Z5621 u102 102),Z2050,Z2050⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6219 u82 82),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨Z671,Z3771,(R Z7084 u88 88),Z671⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z4871 u72 72) u102 102),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R Z2186 u108 108),(R Z5791 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2990 u26 26),(R Z6386 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u118 Z3217 118),Z6591,(R u65 Z27 65)⟩,⟨Z922,Z4172,(R Z7317 u88 88),Z922⟩,⟨(R u36 Z1723 36),Z5183,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2386,Z5991,Z2386,Z2386⟩⟩,⟨⟨Z260,Z3378,(R Z6749 u82 82),Z260⟩,⟨(R u86 Z1053 86),Z4530,Z7590,(R u86 Z1053 86)⟩,⟨Z1935,Z5309,Z1935,Z1935⟩,⟨(R u113 Z2575 113),Z6120,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3620,(R Z6948 u88 88),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1330 90),(R Z4751 u72 72),Z7784,(R u90 Z1330 90)⟩,⟨Z2109,Z5661,Z2109,Z2109⟩,⟨(R u127 Z2837 127),Z6259,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z704,Z3858,Z7115,Z704⟩,⟨Z1492,(R Z4892 u72 72),Z1492,Z1492⟩,⟨(R u44 Z2243 44),(R Z5809 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3012,Z6423,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3249 127),Z6630,(R u1 Z44 1)⟩,⟨Z964,Z4250,Z7396,Z964⟩,⟨(R Z1812 u100 100),Z5221,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6020,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3458,Z6776,(R u79 Z343 79)⟩,⟨Z1142,(R Z4598 u102 102),Z7648,Z1142⟩,⟨Z2004,Z5462,Z2004,Z2004⟩,⟨Z2647,Z6147,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z551 79),Z3679,Z6982,(R u79 Z551 79)⟩,⟨Z1364,(R Z4783 u72 72),Z1364,Z1364⟩,⟨(R u44 Z2138 44),(R Z5717 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2885 u54 54),Z6307,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),Z3885,Z7167,(R u15 Z727 15)⟩,⟨(R u86 Z1528 86),Z5068,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2317,Z5827,Z2317,Z2317⟩,⟨(R u44 Z3085 44),Z6478,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3266 63),Z6671,(R u65 Z116 65)⟩,⟨Z981,Z4358,(R Z7505 u88 88),Z981⟩,⟨(R u36 Z1830 36),Z5260,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2512 49),Z6058,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨Z406,Z3517,Z6829,Z406⟩,⟨Z1199,Z4646,Z7693,Z1199⟩,⟨Z2034,Z5496,Z2034,Z2034⟩,⟨(R Z2697 u100 100),(R Z6186 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3738,Z7006,(R (R u76 Z617 76) u108 108)⟩,⟨Z1403,(R Z4838 u72 72),Z1403,Z1403⟩,⟨Z2154,Z5737,Z2154,Z2154⟩,⟨(R u113 Z2940 113),(R Z6350 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4016 u72 72) u102 102),(R (R Z7204 u82 82) u88 88),(R u79 Z750 79)⟩,⟨Z1553,(R Z5129 u102 102),Z1553,Z1553⟩,⟨Z2345,Z5855,Z2345,Z2345⟩,⟨(R Z3122 u108 108),Z6535,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3198 u54 54),Z6570,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4144,(R Z7274 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1656 u88 88),(R Z5164 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2366,Z5959,Z2366,Z2366⟩⟩,⟨⟨(R u65 Z225 65),Z3317,Z6732,(R u65 Z225 65)⟩,⟨(R Z1020 u82 82),Z4488,(R Z7546 u88 88),(R Z1020 u82 82)⟩,⟨Z1917,Z5294,Z1917,Z1917⟩,⟨Z2541,Z6092,Z2541,Z2541⟩⟩,⟨⟨Z459,Z3591,Z6889,Z459⟩,⟨(R u90 Z1271 90),Z4706,Z7744,(R u90 Z1271 90)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5634,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6224 u82 82),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z683,Z3823,(R Z7091 u88 88),Z683⟩,⟨Z1438,(R (R Z4875 u72 72) u102 102),Z1438,Z1438⟩,⟨(R u44 Z2191 44),(R Z5797 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z2995 90),(R Z6391 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3222,Z6603,(R u65 Z31 65)⟩,⟨Z937,Z4184,Z7340,Z937⟩,⟨(R (R Z1761 u100 100) u102 102),Z5190,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2395 u102 102),Z5996,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R Z270 u22 22),Z3395,(R Z6754 u82 82),(R Z270 u22 22)⟩,⟨Z1063,Z4540,Z7599,Z1063⟩,⟨(R Z1945 u54 54),Z5432,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2606 49),Z6130,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3641,(R Z6952 u88 88),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 Z1337 90),(R (R Z4759 u72 72) u102 102),Z7831,(R u90 Z1337 90)⟩,⟨Z2115,(R Z5677 u102 102),Z2115,Z2115⟩,⟨(R u127 Z2847 127),Z6271,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z712,Z3864,Z7127,Z712⟩,⟨Z1496,(R Z4898 u72 72),Z1496,Z1496⟩,⟨(R u44 Z2248 44),(R Z5813 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3037 63),Z6438,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3253 127),Z6642,(R u65 Z65 65)⟩,⟨Z969,Z4326,(R Z7408 u88 88),Z969⟩,⟨Z1817,Z5240,Z1817,Z1817⟩,⟨(R u44 Z2465 44),Z6030,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨Z354,Z3465,(R Z6795 u88 88),Z354⟩,⟨Z1168,(R Z4606 u102 102),Z7657,Z1168⟩,⟨Z2010,(R Z5478 u102 102),Z2010,Z2010⟩,⟨(R u36 Z2667 36),Z6158,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u76 Z593 76),Z3686,Z6986,(R u76 Z593 76)⟩,⟨Z1371,(R (R Z4804 u72 72) u102 102),Z1371,Z1371⟩,⟨Z2142,(R Z5721 u102 102),Z2142,Z2142⟩,⟨(R u118 Z2896 118),Z6315,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z734 15),Z3927,(R Z7176 u82 82),(R u15 Z734 15)⟩,⟨(R u86 Z1534 86),Z5072,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2327,Z5839,Z2327,Z2327⟩,⟨Z3093,Z6494,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z3270 63),Z6692,(R u65 Z127 65)⟩,⟨Z985,Z4366,(R Z7514 u88 88),Z985⟩,⟨(R u36 Z1834 36),Z5264,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2524 49),Z6064,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3525,Z6836,(R u1 Z415 1)⟩,⟨(R Z1203 u22 22),Z4660,Z7698,(R Z1203 u22 22)⟩,⟨Z2038,Z5504,Z2038,Z2038⟩,⟨(R u49 Z2713 49),(R Z6195 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z631 15),Z3745,Z7013,(R u15 Z631 15)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z4848 u72 72),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2168,Z5741,Z2168,Z2168⟩,⟨(R u113 Z2952 113),(R Z6362 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4024 u72 72),(R (R Z7211 u82 82) u88 88),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2350,Z5860,Z2350,Z2350⟩,⟨(R u63 Z3126 63),Z6540,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3202 u54 54),Z6575,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4154 u102 102),(R Z7293 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5170,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2371,Z5966,Z2371,Z2371⟩⟩,⟨⟨(R u65 Z233 65),Z3325,Z6737,(R u65 Z233 65)⟩,⟨Z1037,Z4502,(R Z7561 u88 88),Z1037⟩,⟨(R Z1922 u102 102),Z5299,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2549 49),(R Z6103 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3602,(R (R Z6903 u82 82) u88 88),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1315 90),Z4716,Z7753,(R u90 Z1315 90)⟩,⟨Z2083,Z5639,Z2083,Z2083⟩,⟨(R u63 Z2811 63),(R Z6238 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z691,Z3830,Z7098,Z691⟩,⟨Z1452,(R Z4880 u72 72),Z1452,Z1452⟩,⟨Z2229,(R Z5801 u102 102),Z2229,Z2229⟩,⟨Z3002,Z6402,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3234 63),Z6614,(R u1 Z36 1)⟩,⟨Z941,Z4206,Z7355,Z941⟩,⟨(R u36 Z1770 36),Z5210,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2399 u102 102),Z6003,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3415,(R Z6760 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4548,Z7635,(R u118 (R u86 Z1112 86) 118)⟩,⟨Z1977,Z5447,Z1977,Z1977⟩,⟨(R u113 Z2623 113),Z6135,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z512,Z3651,Z6960,Z512⟩,⟨Z1341,(R Z4771 u72 72),Z1341,Z1341⟩,⟨Z2128,Z5688,Z2128,Z2128⟩,⟨Z2855,Z6283,Z2855,Z2855⟩⟩,⟨⟨Z717,Z3874,Z7133,Z717⟩,⟨Z1503,(R Z4902 u72 72),Z1503,Z1503⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5817,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3051 127),Z6455,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R u127 Z3257 127),Z6651,(R Z87 u82 82)⟩,⟨Z973,Z4338,Z7446,Z973⟩,⟨(R u36 Z1822 36),Z5246,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2501 u108 108),Z6038,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z367,Z3491,(R Z6799 u88 88),Z367⟩,⟨(R Z1180 u88 88),(R Z4616 u102 102),Z7670,(R Z1180 u88 88)⟩,⟨Z2025,Z5483,Z2025,Z2025⟩,⟨Z2682,Z6168,Z2682,Z2682⟩⟩,⟨⟨(R u76 Z603 76),Z3701,Z6994,(R u76 Z603 76)⟩,⟨Z1388,(R Z4810 u72 72),Z1388,Z1388⟩,⟨Z2146,Z5725,Z2146,Z2146⟩,⟨(R Z2910 u88 88),Z6328,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z742 79),(R Z3982 u72 72),(R Z7180 u82 82),(R u79 Z742 79)⟩,⟨(R u90 Z1539 90),Z5095,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2331,Z5845,Z2331,Z2331⟩,⟨Z3108,Z6507,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z139,(R u63 Z3274 63),Z6706,Z139⟩,⟨Z989,(R Z4434 u102 102),(R Z7522 u88 88),Z989⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5277 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2528 113),Z6071,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3555,Z6845,(R u1 Z424 1)⟩,⟨Z1235,Z4676,Z7714,Z1235⟩,⟨(R u36 Z2042 36),(R Z5589 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6202 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z647 79),Z3756,(R Z7037 u82 82),(R u79 Z647 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z4854 u72 72),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2172,Z5747,Z2172,Z2172⟩,⟨(R u113 Z2958 113),(R Z6370 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4032 u72 72),(R Z7218 u82 82),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5142,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2354,Z5865,Z2354,Z2354⟩,⟨(R u127 Z3151 127),Z6546,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u118 Z3211 118),Z6586,(R u65 Z23 65)⟩,⟨(R Z887 u22 22),Z4160,(R Z7310 u88 88),(R Z887 u22 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5177,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2378,(R Z5975 u88 88),Z2378,Z2378⟩⟩,⟨⟨Z244,Z3352,Z6744,Z244⟩,⟨(R Z1048 u22 22),(R Z4520 u102 102),Z7578,(R Z1048 u22 22)⟩,⟨Z1928,Z5305,Z1928,Z1928⟩,⟨(R u113 Z2569 113),(R Z6114 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3616,(R Z6918 u88 88),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1321 90),Z4724,Z7769,(R u90 Z1321 90)⟩,⟨Z2104,(R Z5654 u102 102),Z2104,Z2104⟩,⟨(R u63 Z2821 63),Z6254,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z695,Z3847,Z7110,Z695⟩,⟨Z1471,(R Z4887 u72 72),Z1471,Z1471⟩,⟨(R Z2237 u108 108),(R Z5805 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z3006 90),Z6412,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3242 63),Z6619,(R u1 Z40 1)⟩,⟨Z951,Z4228,Z7374,Z951⟩,⟨Z1785,Z5215,Z1785,Z1785⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6015,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3451,Z6767,(R u15 Z317 15)⟩,⟨Z1130,(R Z4592 u102 102),Z7643,Z1130⟩,⟨Z1999,Z5457,Z1999,Z1999⟩,⟨(R u113 Z2634 113),Z6140,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3668,Z6974,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1355,(R Z4777 u72 72),Z1355,Z1355⟩,⟨Z2134,Z5698,Z2134,Z2134⟩,⟨(R Z2881 u54 54),(R Z6295 u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z721,Z3879,Z7144,Z721⟩,⟨(R (R Z1521 u22 22) u26 26),Z5062,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2300,Z5823,Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z6462,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3261 127),Z6662,(R u1 Z102 1)⟩,⟨Z977,Z4350,(R Z7494 u88 88),Z977⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5254,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2505 u108 108),(R Z6046 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z376,Z3498,Z6820,Z376⟩,⟨Z1189,Z4628,Z7688,Z1189⟩,⟨Z2030,Z5491,Z2030,Z2030⟩,⟨Z2691,(R (R Z6178 u82 82) u88 88),Z2691,Z2691⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3729,Z7000,(R (R u76 Z613 76) u108 108)⟩,⟨Z1393,(R (R Z4829 u72 72) u102 102),Z1393,Z1393⟩,⟨(R u44 Z2150 44),Z5733,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u49 Z2921 49),Z6339,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4002 u72 72),(R Z7187 u82 82),(R u79 Z746 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5118 u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2341,Z5850,Z2341,Z2341⟩,⟨(R Z3118 u108 108),Z6524,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R u127 Z3294 127),(R Z6714 u82 82),(R u76 Z175 76)⟩,⟨Z996,Z4454,(R Z7528 u88 88),Z996⟩,⟨Z1885,(R Z5281 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2532 113),Z6076,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3572,Z6855,(R u65 Z440 65)⟩,⟨(R Z1257 u26 26),Z4684,Z7727,(R Z1257 u26 26)⟩,⟨Z2046,Z5604,Z2046,Z2046⟩,⟨(R u113 Z2743 113),(R Z6210 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3762,(R Z7050 u82 82),(R u79 Z658 79)⟩,⟨(R u76 Z1430 76),(R Z4858 u72 72),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2182,Z5751,Z2182,Z2182⟩,⟨Z2986,(R Z6375 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4040 u72 72),(R Z7244 u82 82),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1628,Z5147,Z1628,Z1628⟩,⟨Z2358,(R Z5887 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z6555,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3175,Z6566,(R u1 Z4 1)⟩,⟨(R u79 Z794 79),Z4130,(R Z7258 u82 82),(R u79 Z794 79)⟩,⟨(R Z1653 u88 88),(R Z5161 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2363,Z5955,Z2363,Z2363⟩⟩,⟨⟨(R u1 Z201 1),(R u127 Z3299 127),Z6727,(R u1 Z201 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4478 u102 102),(R Z7539 u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1911,Z5287,Z1911,Z1911⟩,⟨(R u113 Z2537 113),Z6088,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3582,Z6882,(R u65 Z450 65)⟩,⟨(R u90 Z1265 90),Z4698,Z7738,(R u90 Z1265 90)⟩,⟨Z2064,(R Z5622 u102 102),Z2064,Z2064⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6220 u82 82),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨Z676,Z3773,(R Z7085 u88 88),Z676⟩,⟨(R u90 Z1435 90),(R (R Z4872 u72 72) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2187,(R Z5792 u102 102),Z2187,Z2187⟩,⟨(R Z2991 u26 26),(R Z6387 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u118 Z3218 118),Z6592,(R u65 Z28 65)⟩,⟨Z926,Z4174,(R Z7319 u88 88),Z926⟩,⟨Z1737,Z5185,Z1737,Z1737⟩,⟨Z2387,Z5992,Z2387,Z2387⟩⟩,⟨⟨Z262,Z3380,(R (R Z6750 u82 82) u88 88),Z262⟩,⟨(R u86 Z1057 86),Z4532,Z7591,(R u86 Z1057 86)⟩,⟨Z1937,Z5310,Z1937,Z1937⟩,⟨Z2594,Z6122,Z2594,Z2594⟩⟩,⟨⟨(R u76 Z498 76),Z3632,(R Z6949 u88 88),(R u76 Z498 76)⟩,⟨(R u90 Z1333 90),(R Z4753 u72 72),Z7795,(R u90 Z1333 90)⟩,⟨Z2110,(R Z5673 u102 102),Z2110,Z2110⟩,⟨(R u127 Z2840 127),Z6262,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z706,Z3859,Z7118,Z706⟩,⟨Z1493,(R Z4893 u72 72),Z1493,Z1493⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5810 u102 102),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3018,Z6426,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3250 127),Z6631,(R u1 Z45 1)⟩,⟨Z965,Z4318,(R Z7399 u88 88),Z965⟩,⟨(R Z1813 u100 100),Z5235,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6025,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3460,Z6778,(R u79 Z344 79)⟩,⟨Z1153,(R Z4600 u102 102),Z7649,Z1153⟩,⟨Z2006,Z5463,Z2006,Z2006⟩,⟨(R u36 Z2664 36),Z6148,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z555 79),Z3680,Z6983,(R u79 Z555 79)⟩,⟨Z1366,(R Z4800 u72 72),Z1366,Z1366⟩,⟨(R u44 Z2139 44),(R Z5718 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u118 Z2886 118),Z6310,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z728 15),Z3886,Z7169,(R u15 Z728 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5069,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2318,Z5830,Z2318,Z2318⟩,⟨Z3086,Z6482,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3267 63),Z6672,(R u65 Z117 65)⟩,⟨Z982,Z4360,(R Z7509 u88 88),Z982⟩,⟨(R u36 Z1831 36),Z5261,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2514 49),Z6059,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3519,Z6830,(R u1 Z408 1)⟩,⟨Z1200,Z4652,Z7694,Z1200⟩,⟨(R u36 Z2035 36),Z5497,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2698 u100 100),(R Z6190 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z618,Z3739,Z7009,Z618⟩,⟨Z1412,(R (R Z4840 u72 72) u102 102),Z1412,Z1412⟩,⟨Z2155,Z5738,Z2155,Z2155⟩,⟨(R u113 Z2943 113),(R Z6354 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4018 u72 72),(R (R Z7205 u82 82) u88 88),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5131,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2347,Z5856,Z2347,Z2347⟩,⟨(R Z3123 u108 108),Z6536,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3199 u54 54),Z6571,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4146,(R Z7275 u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1657 u88 88),Z5166,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2367,Z5960,Z2367,Z2367⟩⟩,⟨⟨(R u65 Z226 65),Z3318,(R Z6734 u88 88),(R u65 Z226 65)⟩,⟨(R Z1021 u88 88),Z4492,(R Z7548 u88 88),(R Z1021 u88 88)⟩,⟨(R Z1918 u102 102),Z5295,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2543 49),Z6098,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3593,Z6891,(R (R Z480 u12 12) u26 26)⟩,⟨Z1273,Z4708,Z7748,Z1273⟩,⟨(R (R Z2080 u72 72) u102 102),Z5635,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6230 u82 82),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z688,Z3826,(R Z7092 u88 88),Z688⟩,⟨(R u76 Z1439 76),(R Z4877 u72 72),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u44 Z2192 44),(R Z5798 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2997,(R Z6392 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u118 Z3223 118),Z6604,(R u65 Z32 65)⟩,⟨Z938,Z4186,Z7346,Z938⟩,⟨(R Z1762 u100 100),Z5191,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2396 u102 102),Z5999,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R Z272 u22 22),Z3397,(R Z6755 u82 82),(R Z272 u22 22)⟩,⟨Z1075,Z4542,Z7604,Z1075⟩,⟨Z1946,Z5436,Z1946,Z1946⟩,⟨(R u49 Z2610 49),Z6131,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3642,(R Z6953 u88 88),(R u90 Z502 90)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4765 u72 72),Z7839,(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2121,(R Z5678 u102 102),Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z6278,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z714,Z3866,Z7129,Z714⟩,⟨Z1497,(R Z4899 u72 72),Z1497,Z1497⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5814 u102 102),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3045 127),Z6440,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3254 127),Z6643,(R u65 Z66 65)⟩,⟨Z970,Z4328,Z7412,Z970⟩,⟨(R u36 Z1819 36),Z5243,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2478,Z6031,Z2478,Z2478⟩⟩,⟨⟨Z359,Z3467,(R Z6796 u88 88),Z359⟩,⟨(R Z1176 u88 88),(R Z4608 u102 102),Z7663,(R Z1176 u88 88)⟩,⟨Z2015,(R Z5479 u102 102),Z2015,Z2015⟩,⟨Z2669,Z6159,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z594 76),Z3688,Z6989,(R u76 Z594 76)⟩,⟨Z1375,(R Z4806 u72 72),Z1375,Z1375⟩,⟨Z2143,(R Z5722 u102 102),Z2143,Z2143⟩,⟨(R u118 Z2897 118),Z6320,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u15 Z737 15),Z3930,(R Z7177 u82 82),(R u15 Z737 15)⟩,⟨(R u86 Z1535 86),Z5090,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2328,Z5840,Z2328,Z2328⟩,⟨Z3099,Z6495,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z3271 63),Z6698,(R u65 Z128 65)⟩,⟨Z986,Z4422,(R Z7515 u88 88),Z986⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5265,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2525 113),Z6065,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3536,Z6838,(R u1 Z420 1)⟩,⟨(R Z1204 u22 22),Z4664,Z7702,(R Z1204 u22 22)⟩,⟨Z2039,Z5506,Z2039,Z2039⟩,⟨(R u49 Z2719 49),(R Z6196 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3746,Z7018,(R u15 Z634 15)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z4850 u72 72) u102 102),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2169,Z5742,Z2169,Z2169⟩,⟨(R u113 Z2953 113),(R Z6363 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4026 u72 72),(R (R Z7212 u82 82) u88 88),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5137,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2351,Z5861,Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6542,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3203 u54 54),Z6576,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4155 u102 102),(R Z7307 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5173,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2372,Z5968,Z2372,Z2372⟩⟩,⟨⟨(R u65 Z237 65),Z3326,Z6739,(R u65 Z237 65)⟩,⟨(R Z1044 u22 22),Z4508,(R Z7563 u88 88),(R Z1044 u22 22)⟩,⟨Z1923,Z5301,Z1923,Z1923⟩,⟨(R u49 Z2550 49),(R Z6104 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3613,(R Z6906 u82 82),(R Z484 u26 26)⟩,⟨(R u90 Z1317 90),Z4718,Z7755,(R u90 Z1317 90)⟩,⟨Z2084,Z5643,Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z6242,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z692,Z3831,Z7101,Z692⟩,⟨Z1464,(R Z4883 u72 72),Z1464,Z1464⟩,⟨Z2230,(R Z5802 u102 102),Z2230,Z2230⟩,⟨Z3003,Z6406,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3235 63),Z6615,(R u1 Z37 1)⟩,⟨Z948,Z4210,Z7359,Z948⟩,⟨(R u36 Z1772 36),Z5211,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2400 u102 102),Z6006,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z300,Z3417,(R Z6761 u82 82),Z300⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4550,Z7637,(R u118 (R u86 Z1122 86) 118)⟩,⟨Z1978,Z5451,Z1978,Z1978⟩,⟨(R u113 Z2624 113),Z6136,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3661,Z6961,(R u15 Z530 15)⟩,⟨Z1343,(R Z4772 u72 72),Z1343,Z1343⟩,⟨Z2130,Z5691,Z2130,Z2130⟩,⟨Z2859,Z6290,Z2859,Z2859⟩⟩,⟨⟨Z718,Z3875,Z7134,Z718⟩,⟨Z1504,Z5058,Z1504,Z1504⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5818,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3056 127),Z6456,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3258 127),Z6658,Z88⟩,⟨Z974,Z4342,(R Z7489 u88 88),Z974⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5247,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2502 u108 108),Z6039,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z369,Z3493,(R Z6803 u88 88),Z369⟩,⟨Z1181,(R Z4618 u102 102),Z7672,Z1181⟩,⟨Z2027,Z5488,Z2027,Z2027⟩,⟨Z2684,(R Z6170 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u76 Z605 76),Z3703,Z6995,(R u76 Z605 76)⟩,⟨Z1389,(R Z4811 u72 72),Z1389,Z1389⟩,⟨(R u44 Z2147 44),Z5727,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2912,Z6335,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z743 79),(R Z3990 u72 72),(R Z7181 u82 82),(R u79 Z743 79)⟩,⟨(R u86 Z1540 86),Z5099,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2338,Z5846,Z2338,Z2338⟩,⟨Z3110,Z6510,Z3110,Z3110⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3291 127),Z6707,Z141⟩,⟨Z990,(R Z4436 u102 102),(R Z7523 u88 88),Z990⟩,⟨Z1871,(R Z5278 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2529 113),Z6072,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3557,Z6849,(R u1 Z426 1)⟩,⟨Z1247,Z4678,Z7715,Z1247⟩,⟨(R u36 Z2043 36),Z5591,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6203 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z648 79),Z3758,(R (R Z7039 u82 82) u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1424 90),(R Z4855 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2179,Z5748,Z2179,Z2179⟩,⟨Z2965,(R Z6371 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z766 15),(R Z4034 u72 72),(R Z7231 u82 82),(R u15 Z766 15)⟩,⟨Z1606,Z5144,Z1606,Z1606⟩,⟨Z2355,Z5866,Z2355,Z2355⟩,⟨(R u127 Z3152 127),Z6547,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u118 Z3212 118),Z6587,(R u65 Z24 65)⟩,⟨(R Z888 u26 26),Z4164,(R Z7312 u88 88),(R Z888 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5178,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2380,Z5979,Z2380,Z2380⟩⟩,⟨⟨Z247,Z3372,Z6745,Z247⟩,⟨Z1049,Z4522,Z7581,Z1049⟩,⟨Z1929,Z5306,Z1929,Z1929⟩,⟨(R u113 Z2570 113),(R Z6115 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u76 Z489 76),Z3617,Z6922,(R u76 Z489 76)⟩,⟨(R u90 Z1324 90),Z4726,Z7773,(R u90 Z1324 90)⟩,⟨Z2105,Z5656,Z2105,Z2105⟩,⟨(R u63 Z2824 63),Z6255,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z696,Z3848,Z7111,Z696⟩,⟨Z1478,(R Z4889 u72 72),Z1478,Z1478⟩,⟨(R Z2238 u108 108),(R Z5806 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3007 90),Z6418,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3244 63),Z6620,(R u1 Z41 1)⟩,⟨Z952,Z4238,Z7379,Z952⟩,⟨Z1791,Z5218,Z1791,Z1791⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6016,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3452,Z6769,(R u15 Z320 15)⟩,⟨Z1132,(R Z4593 u102 102),Z7644,Z1132⟩,⟨Z2001,Z5458,Z2001,Z2001⟩,⟨(R u113 Z2635 113),Z6143,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3670,Z6975,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1356,(R Z4780 u72 72),Z1356,Z1356⟩,⟨Z2135,Z5704,Z2135,Z2135⟩,⟨(R Z2882 u54 54),Z6298,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z722,Z3880,Z7157,Z722⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5064 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2303,Z5824,Z2303,Z2303⟩,⟨(R u127 Z3063 127),Z6466,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3263 127),Z6663,(R u1 Z103 1)⟩,⟨Z978,Z4352,(R Z7498 u88 88),Z978⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5256,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2509 49),(R Z6047 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z377,Z3500,Z6822,Z377⟩,⟨Z1190,Z4630,Z7689,Z1190⟩,⟨(R u36 Z2031 36),Z5492,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2694 u100 100),(R (R Z6179 u82 82) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3730,Z7001,(R (R u76 Z614 76) u108 108)⟩,⟨Z1394,(R Z4831 u72 72),Z1394,Z1394⟩,⟨(R u44 Z2151 44),Z5734,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2927 49),Z6340,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4006 u72 72),(R (R Z7188 u82 82) u88 88),(R u79 Z747 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5120,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2342,Z5852,Z2342,Z2342⟩,⟨Z3119,Z6530,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R u127 Z3295 127),Z6719,(R u76 Z181 76)⟩,⟨Z1004,Z4458,(R Z7530 u88 88),Z1004⟩,⟨Z1893,(R Z5282 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2533 113),Z6078,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3574,Z6862,(R u65 Z441 65)⟩,⟨(R Z1259 u26 26),Z4688,Z7729,(R Z1259 u26 26)⟩,⟨(R u36 Z2047 36),Z5605,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2744 113),(R Z6211 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3763,(R Z7054 u88 88),(R u79 Z659 79)⟩,⟨(R u90 Z1431 90),(R (R Z4868 u72 72) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2183 u108 108),Z5752,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2987 u26 26),(R Z6378 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4042 u72 72),(R Z7245 u82 82),(R u79 Z787 79)⟩,⟨Z1629,(R Z5157 u102 102),Z1629,Z1629⟩,⟨Z2359,Z5891,Z2359,Z2359⟩,⟨(R u127 Z3163 127),Z6556,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3177,Z6567,(R u1 Z5 1)⟩,⟨Z811,Z4138,(R Z7262 u82 82),Z811⟩,⟨(R Z1654 u88 88),(R Z5162 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2364,Z5957,Z2364,Z2364⟩⟩,⟨⟨(R u1 Z213 1),(R u127 Z3300 127),Z6728,(R u1 Z213 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4480 u102 102),(R Z7542 u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1912,Z5290,Z1912,Z1912⟩,⟨(R u113 Z2538 113),Z6090,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3585,(R Z6884 u82 82),(R u65 Z452 65)⟩,⟨(R u90 Z1267 90),Z4700,Z7741,(R u90 Z1267 90)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5623 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u118 Z2790 118),(R Z6222 u82 82),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z677,Z3774,(R Z7088 u88 88),Z677⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z4873 u72 72) u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2188 u108 108),(R Z5793 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2992,(R Z6388 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u118 Z3220 118),Z6599,(R u65 Z29 65)⟩,⟨Z934,Z4176,Z7321,Z934⟩,⟨(R (R Z1759 u100 100) u102 102),Z5186,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2390,Z5994,Z2390,Z2390⟩⟩,⟨⟨Z265,Z3392,(R Z6752 u82 82),Z265⟩,⟨(R u86 Z1058 86),Z4536,Z7596,(R u86 Z1058 86)⟩,⟨Z1939,Z5312,Z1939,Z1939⟩,⟨(R u49 Z2597 49),Z6126,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3637,(R Z6950 u88 88),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4756 u72 72),Z7799,(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2112,(R Z5674 u102 102),Z2112,Z2112⟩,⟨(R u127 Z2841 127),Z6266,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z708,Z3860,Z7122,Z708⟩,⟨Z1494,(R Z4894 u72 72),Z1494,Z1494⟩,⟨(R u44 Z2245 44),(R Z5811 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3024 63),Z6434,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3251 127),Z6639,(R u65 Z62 65)⟩,⟨Z966,Z4320,(R Z7400 u88 88),Z966⟩,⟨(R Z1814 u100 100),Z5236,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6027,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3462,Z6792,(R u79 Z346 79)⟩,⟨Z1154,(R Z4602 u102 102),Z7651,Z1154⟩,⟨Z2007,(R Z5474 u102 102),Z2007,Z2007⟩,⟨Z2665,Z6155,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z556 79),Z3682,Z6984,(R u79 Z556 79)⟩,⟨Z1367,(R Z4801 u72 72),Z1367,Z1367⟩,⟨(R u44 Z2140 44),(R Z5719 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u118 Z2888 118),Z6311,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u15 Z730 15),(R Z3895 u72 72),Z7171,(R u15 Z730 15)⟩,⟨(R u90 Z1532 90),Z5070,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2319,Z5831,Z2319,Z2319⟩,⟨(R u44 Z3087 44),Z6483,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3268 63),Z6690,(R u65 Z118 65)⟩,⟨Z983,Z4362,(R Z7511 u88 88),Z983⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5262,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2515 49),Z6062,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3521,Z6832,(R u1 Z411 1)⟩,⟨Z1201,Z4656,Z7696,Z1201⟩,⟨(R u36 Z2036 36),Z5499,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2699 u100 100),(R Z6191 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u15 Z621 15),Z3741,Z7010,(R u15 Z621 15)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z4845 u72 72),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2156,Z5739,Z2156,Z2156⟩,⟨(R u113 Z2946 113),(R Z6358 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4020 u72 72),(R (R Z7207 u82 82) u88 88),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5134,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2348,Z5858,Z2348,Z2348⟩,⟨Z3124,Z6538,Z3124,Z3124⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3200,Z6572,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4148,(R Z7287 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1659,Z5167,Z1659,Z1659⟩,⟨Z2368,(R Z5962 u82 82),Z2368,Z2368⟩⟩,⟨⟨(R u65 Z227 65),Z3320,Z6735,(R u65 Z227 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4498,(R Z7549 u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z1919 u102 102),Z5296,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2544 49),Z6099,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3595,Z6898,(R Z481 u12 12)⟩,⟨Z1280,Z4710,Z7750,Z1280⟩,⟨(R (R Z2081 u72 72) u100 100),Z5636,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6231 u82 82),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z689,Z3827,(R Z7094 u88 88),Z689⟩,⟨(R u76 Z1440 76),(R Z4878 u72 72),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u44 Z2193 44),(R Z5799 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u90 Z2998 90),(R Z6398 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3226,Z6607,(R u65 Z34 65)⟩,⟨Z939,Z4194,Z7350,Z939⟩,⟨(R Z1763 u102 102),Z5192,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2397,Z6000,Z2397,Z2397⟩⟩,⟨⟨(R u86 Z281 86),Z3399,(R Z6756 u82 82),(R u86 Z281 86)⟩,⟨(R u86 Z1110 86),Z4544,Z7622,(R u86 Z1110 86)⟩,⟨(R Z1948 u54 54),Z5440,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2621 113),Z6132,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3644,(R Z6955 u88 88),(R u90 Z504 90)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4767 u72 72),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2122,(R Z5679 u102 102),Z2122,Z2122⟩,⟨(R u127 Z2850 127),Z6280,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z715,Z3868,Z7130,Z715⟩,⟨Z1499,(R Z4900 u72 72),Z1499,Z1499⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5815 u102 102),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3049 127),Z6450,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3255 127),Z6644,(R u65 Z68 65)⟩,⟨Z971,(R Z4334 u102 102),Z7424,Z971⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5244,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2494,(R Z6034 u82 82),Z2494,Z2494⟩⟩,⟨⟨Z365,Z3488,(R Z6797 u88 88),Z365⟩,⟨(R Z1177 u88 88),(R Z4610 u102 102),Z7667,(R Z1177 u88 88)⟩,⟨Z2016,(R Z5480 u102 102),Z2016,Z2016⟩,⟨Z2678,Z6160,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z599 76),Z3697,Z6992,(R u76 Z599 76)⟩,⟨Z1376,(R Z4807 u72 72),Z1376,Z1376⟩,⟨Z2144,(R Z5723 u102 102),Z2144,Z2144⟩,⟨(R u118 Z2899 118),Z6323,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u15 Z739 15),(R Z3939 u102 102),(R Z7178 u82 82),(R u15 Z739 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5091,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2329,Z5841,Z2329,Z2329⟩,⟨Z3101,Z6496,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z3272 63),Z6699,(R u65 Z129 65)⟩,⟨Z987,Z4426,(R Z7518 u88 88),Z987⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5266,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2526 113),Z6067,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3547,Z6839,(R u1 Z421 1)⟩,⟨(R Z1205 u22 22),Z4668,Z7706,(R Z1205 u22 22)⟩,⟨Z2040,Z5507,Z2040,Z2040⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6198 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z645 79),Z3747,Z7026,(R u79 Z645 79)⟩,⟨(R u90 Z1421 90),(R Z4852 u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2170,Z5743,Z2170,Z2170⟩,⟨(R u113 Z2955 113),(R Z6364 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4028 u72 72),(R (R Z7214 u82 82) u88 88),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5139 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2352,Z5863,Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z6543,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u118 Z3208 118),Z6578,(R u65 Z21 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4156 u102 102),(R Z7308 u88 88),(R (R Z885 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5174,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2375,Z5971,Z2375,Z2375⟩⟩,⟨⟨(R u65 Z238 65),Z3327,Z6740,(R u65 Z238 65)⟩,⟨(R Z1045 u22 22),Z4510,(R Z7565 u88 88),(R Z1045 u22 22)⟩,⟨Z1925,Z5302,Z1925,Z1925⟩,⟨(R u49 Z2551 49),Z6106,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3614,(R Z6910 u82 82),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1318 90),Z4720,Z7758,(R u90 Z1318 90)⟩,⟨Z2095,Z5645,Z2095,Z2095⟩,⟨(R u63 Z2815 63),Z6246,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z693,Z3832,Z7108,Z693⟩,⟨Z1465,(R Z4885 u72 72),Z1465,Z1465⟩,⟨Z2235,(R Z5803 u102 102),Z2235,Z2235⟩,⟨(R u90 Z3004 90),Z6410,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3238 63),Z6616,(R u1 Z38 1)⟩,⟨Z949,Z4212,Z7367,Z949⟩,⟨(R u36 Z1774 36),(R Z5213 u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2401,Z6007,Z2401,Z2401⟩⟩,⟨⟨(R u15 Z308 15),Z3418,(R Z6763 u82 82),(R u15 Z308 15)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4552,Z7639,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1989,Z5453,Z1989,Z1989⟩,⟨(R u113 Z2632 113),Z6138,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3665,Z6962,(R u15 Z531 15)⟩,⟨Z1344,(R Z4773 u72 72),Z1344,Z1344⟩,⟨Z2131,Z5692,Z2131,Z2131⟩,⟨Z2878,Z6291,Z2878,Z2878⟩⟩,⟨⟨Z719,Z3877,Z7136,Z719⟩,⟨Z1510,Z5060,Z1510,Z1510⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5819,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u127 Z3057 127),Z6458,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3259 127),Z6659,(R u1 Z91 1)⟩,⟨Z975,Z4344,(R Z7490 u88 88),Z975⟩,⟨(R u36 Z1824 36),(R Z5249 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2503 u108 108),Z6042,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z374,Z3495,(R Z6805 u88 88),Z374⟩,⟨Z1187,(R Z4620 u102 102),Z7675,Z1187⟩,⟨Z2028,Z5489,Z2028,Z2028⟩,⟨Z2686,(R Z6174 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R u76 Z608 76),Z3704,Z6997,(R u76 Z608 76)⟩,⟨Z1390,(R Z4812 u72 72),Z1390,Z1390⟩,⟨(R u44 Z2148 44),Z5730,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2914 49),Z6336,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z744 79),(R Z3992 u72 72),(R Z7184 u82 82),(R u79 Z744 79)⟩,⟨(R u86 Z1541 86),Z5101,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2339,Z5848,Z2339,Z2339⟩,⟨Z3112,Z6519,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R u127 Z3292 127),Z6708,(R u36 Z160 36)⟩,⟨Z992,Z4438,(R Z7524 u88 88),Z992⟩,⟨Z1873,(R Z5279 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2530 113),Z6074,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3560,Z6850,(R u65 Z434 65)⟩,⟨Z1248,Z4680,Z7717,Z1248⟩,⟨Z2044,(R Z5599 u102 102),Z2044,Z2044⟩,⟨(R u113 Z2738 113),(R Z6206 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3759,(R Z7040 u82 82),(R u79 Z656 79)⟩,⟨(R u76 Z1426 76),(R Z4856 u72 72),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2180,Z5749,Z2180,Z2180⟩,⟨Z2976,(R Z6373 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z767 15),(R Z4036 u72 72),(R Z7235 u82 82),(R u15 Z767 15)⟩,⟨Z1617,Z5145,Z1617,Z1617⟩,⟨Z2356,Z5879,Z2356,Z2356⟩,⟨(R u127 Z3153 127),Z6548,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u118 Z3214 118),Z6588,(R u65 Z25 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4168,(R Z7313 u88 88),(R (R Z889 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5179,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2381,Z5983,Z2381,Z2381⟩⟩,⟨⟨Z251,Z3375,Z6747,Z251⟩,⟨(R u86 Z1051 86),Z4524,Z7582,(R u86 Z1051 86)⟩,⟨Z1931,Z5307,Z1931,Z1931⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6118,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u90 Z491 90),Z3618,Z6925,(R u90 Z491 90)⟩,⟨(R u90 Z1326 90),Z4730,Z7778,(R u90 Z1326 90)⟩,⟨Z2107,Z5659,Z2107,Z2107⟩,⟨(R u63 Z2826 63),Z6256,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z697,Z3849,Z7112,Z697⟩,⟨Z1490,(R Z4890 u72 72),Z1490,Z1490⟩,⟨(R Z2240 u108 108),(R Z5807 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3009 90),Z6420,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3247 63),Z6626,(R u1 Z42 1)⟩,⟨Z960,Z4242,Z7380,Z960⟩,⟨Z1808,Z5219,Z1808,Z1808⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6018,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3455,Z6770,(R u79 Z340 79)⟩,⟨Z1136,(R Z4594 u102 102),Z7645,Z1136⟩,⟨Z2002,Z5460,Z2002,Z2002⟩,⟨(R u113 Z2636 113),Z6144,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3671,Z6978,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1357,(R Z4781 u72 72),Z1357,Z1357⟩,⟨Z2136,Z5706,Z2136,Z2136⟩,⟨(R Z2883 u54 54),Z6300,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z723,Z3881,Z7159,Z723⟩,⟨(R (R Z1525 u22 22) u26 26),Z5066,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2304,Z5825,Z2304,Z2304⟩,⟨Z3068,Z6467,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3264,Z6664,(R u1 Z104 1)⟩,⟨Z979,Z4354,(R Z7501 u88 88),Z979⟩,⟨(R u36 Z1828 36),Z5257,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2510 49),Z6050,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z378,Z3505,Z6825,Z378⟩,⟨Z1191,Z4634,Z7690,Z1191⟩,⟨Z2032,Z5493,Z2032,Z2032⟩,⟨Z2695,(R Z6182 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3733,Z7002,(R (R u76 Z615 76) u108 108)⟩,⟨Z1399,(R Z4835 u72 72),Z1399,Z1399⟩,⟨(R u44 Z2152 44),Z5735,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u49 Z2929 49),Z6346,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4008 u72 72),(R (R Z7202 u82 82) u88 88),(R u79 Z748 79)⟩,⟨(R u90 Z1545 90),Z5125,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2343,Z5853,Z2343,Z2343⟩,⟨(R Z3120 u108 108),Z6531,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R u127 Z3296 127),Z6720,(R (R Z190 u72 72) u100 100)⟩,⟨Z1005,Z4466,(R Z7532 u88 88),Z1005⟩,⟨Z1894,(R Z5283 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2534 113),Z6079,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3575,Z6865,(R u65 Z446 65)⟩,⟨(R Z1260 u26 26),Z4692,Z7733,(R Z1260 u26 26)⟩,⟨(R u36 Z2048 36),Z5607,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2745 113),(R Z6212 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3764,Z7065,(R u79 Z660 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z4869 u72 72) u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2184 u108 108),(R Z5789 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2988 u26 26),(R Z6379 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4044 u72 72),(R Z7248 u82 82),(R u79 Z788 79)⟩,⟨Z1630,(R Z5158 u102 102),Z1630,Z1630⟩,⟨Z2360,Z5915,Z2360,Z2360⟩,⟨(R u127 Z3164 127),Z6558,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3196,Z6568,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4142,(R Z7269 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1655,(R Z5163 u102 102),Z1655,Z1655⟩,⟨Z2365,Z5958,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z221 65),Z3316,(R Z6731 u82 82),(R u65 Z221 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4482,(R Z7543 u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1913,Z5292,Z1913,Z1913⟩,⟨(R u113 Z2540 113),Z6091,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z455,Z3589,(R Z6887 u88 88),Z455⟩,⟨(R u90 Z1268 90),Z4704,Z7742,(R u90 Z1268 90)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5624 u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6223 u82 82),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨Z682,Z3794,(R Z7089 u88 88),Z682⟩,⟨(R u76 Z1437 76),(R (R Z4874 u72 72) u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2189,(R Z5796 u102 102),Z2189,Z2189⟩,⟨Z2994,(R Z6390 u88 88),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u118 Z3221 118),Z6602,(R u65 Z30 65)⟩,⟨Z935,Z4178,Z7336,Z935⟩,⟨(R (R Z1760 u100 100) u102 102),Z5189,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2393,Z5995,Z2393,Z2393⟩⟩,⟨⟨(R Z268 u22 22),Z3393,(R Z6753 u82 82),(R Z268 u22 22)⟩,⟨(R u86 Z1059 86),Z4538,Z7597,(R u86 Z1059 86)⟩,⟨Z1942,Z5431,Z1942,Z1942⟩,⟨(R u49 Z2598 49),Z6128,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u76 Z500 76),Z3639,(R Z6951 u88 88),(R u76 Z500 76)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z4757 u72 72),Z7827,(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2113,(R Z5676 u102 102),Z2113,Z2113⟩,⟨(R u127 Z2846 127),Z6270,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z710,Z3861,Z7125,Z710⟩,⟨Z1495,(R Z4895 u72 72),Z1495,Z1495⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5812 u102 102),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3025 63),Z6436,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3252 127),Z6640,(R u65 Z63 65)⟩,⟨Z967,Z4322,(R Z7404 u88 88),Z967⟩,⟨(R Z1815 u100 100),(R Z5238 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2454,Z6028,Z2454,Z2454⟩⟩,⟨⟨(R Z349 u72 72),Z3464,(R Z6794 u88 88),(R Z349 u72 72)⟩,⟨Z1167,(R Z4604 u102 102),Z7653,Z1167⟩,⟨Z2009,(R Z5477 u102 102),Z2009,Z2009⟩,⟨(R u36 Z2666 36),Z6156,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z557 79),Z3684,Z6985,(R u79 Z557 79)⟩,⟨Z1369,(R Z4802 u72 72),Z1369,Z1369⟩,⟨Z2141,(R Z5720 u102 102),Z2141,Z2141⟩,⟨Z2891,Z6312,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z732 15),Z3915,(R (R Z7174 u82 82) u88 88),(R u15 Z732 15)⟩,⟨(R u90 Z1533 90),Z5071,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2326,Z5833,Z2326,Z2326⟩,⟨(R u44 Z3091 44),Z6490,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z3269 63),Z6691,(R u65 Z126 65)⟩,⟨Z984,Z4364,(R Z7512 u88 88),Z984⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5263,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2518 49),Z6063,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3524,Z6835,(R u1 Z414 1)⟩,⟨Z1202,Z4658,Z7697,Z1202⟩,⟨(R u36 Z2037 36),Z5503,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2700,(R Z6194 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z622 15),Z3742,Z7012,(R u15 Z622 15)⟩,⟨(R Z1416 u26 26),(R Z4846 u72 72),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2167,Z5740,Z2167,Z2167⟩,⟨(R u113 Z2947 113),(R Z6359 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4022 u72 72),(R (R Z7208 u82 82) u88 88),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5135,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2349,Z5859,Z2349,Z2349⟩,⟨(R u63 Z3125 63),Z6539,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3201 u54 54),Z6574,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4153 u102 102),(R Z7291 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5168,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2370,(R Z5963 u82 82),Z2370,Z2370⟩⟩,⟨⟨(R u65 Z232 65),Z3324,Z6736,(R u65 Z232 65)⟩,⟨Z1023,Z4500,(R Z7551 u88 88),Z1023⟩,⟨(R Z1920 u102 102),Z5297,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2545 49),(R Z6102 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3596,(R Z6901 u82 82),(R (R Z482 u12 12) u26 26)⟩,⟨Z1287,Z4712,Z7751,Z1287⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5637,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2806,Z6234,Z2806,Z2806⟩⟩,⟨⟨Z690,Z3829,Z7097,Z690⟩,⟨Z1447,(R Z4879 u72 72),Z1447,Z1447⟩,⟨(R u44 Z2198 44),(R Z5800 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u90 Z3001 90),(R Z6399 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3232 63),Z6608,Z35⟩,⟨Z940,Z4202,Z7354,Z940⟩,⟨Z1765,Z5209,Z1765,Z1765⟩,⟨(R Z2398 u102 102),Z6002,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u86 Z290 86),Z3412,(R Z6757 u82 82),(R u86 Z290 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4546,Z7633,(R u118 (R u86 Z1111 86) 118)⟩,⟨(R Z1950 u54 54),Z5443,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2622 113),Z6134,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3649,(R Z6956 u88 88),(R u90 Z505 90)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z4769 u72 72),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2125,Z5681,Z2125,Z2125⟩,⟨(R u127 Z2852 127),Z6282,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z716,Z3873,Z7131,Z716⟩,⟨Z1500,(R Z4901 u72 72),Z1500,Z1500⟩,⟨(R u44 Z2254 44),(R Z5816 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3050 127),Z6454,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3256 127),Z6650,(R u65 Z70 65)⟩,⟨Z972,(R Z4336 u102 102),Z7437,Z972⟩,⟨(R u36 Z1821 36),Z5245,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2495,(R Z6035 u82 82),Z2495,Z2495⟩⟩,⟨⟨Z366,Z3489,(R Z6798 u88 88),Z366⟩,⟨(R Z1179 u88 88),(R Z4612 u102 102),Z7669,(R Z1179 u88 88)⟩,⟨Z2024,Z5481,Z2024,Z2024⟩,⟨Z2680,Z6166,Z2680,Z2680⟩⟩,⟨⟨(R u76 Z602 76),Z3699,Z6993,(R u76 Z602 76)⟩,⟨Z1382,(R Z4809 u72 72),Z1382,Z1382⟩,⟨Z2145,(R Z5724 u102 102),Z2145,Z2145⟩,⟨Z2902,Z6327,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z741 15),(R Z3978 u72 72),(R Z7179 u82 82),(R u15 Z741 15)⟩,⟨(R u90 Z1538 90),(R Z5093 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2330,Z5843,Z2330,Z2330⟩,⟨Z3106,Z6503,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z3273 63),Z6700,(R u65 Z130 65)⟩,⟨Z988,Z4428,(R Z7519 u88 88),Z988⟩,⟨(R u36 Z1837 36),Z5267,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2527 113),Z6070,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3553,Z6841,(R u1 Z423 1)⟩,⟨(R Z1208 u22 22),Z4672,Z7708,(R Z1208 u22 22)⟩,⟨(R u36 Z2041 36),Z5587,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6199 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z646 79),Z3749,Z7031,(R u79 Z646 79)⟩,⟨(R u90 Z1422 90),(R Z4853 u72 72),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨(R u113 Z2956 113),(R Z6367 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4030 u72 72),(R Z7217 u82 82),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5141,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2353,Z5864,Z2353,Z2353⟩,⟨(R u63 Z3140 63),Z6544,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3209,Z6579,(R u65 Z22 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4158,(R Z7309 u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5176,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2377,(R Z5974 u88 88),Z2377,Z2377⟩⟩,⟨⟨(R u65 Z239 65),Z3335,Z6741,(R u65 Z239 65)⟩,⟨(R Z1046 u22 22),(R Z4518 u102 102),Z7568,(R Z1046 u22 22)⟩,⟨Z1926,Z5303,Z1926,Z1926⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6110,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u76 Z486 76),Z3615,(R Z6914 u82 82),(R u76 Z486 76)⟩,⟨(R u90 Z1320 90),Z4722,Z7765,(R u90 Z1320 90)⟩,⟨Z2096,Z5648,Z2096,Z2096⟩,⟨(R u63 Z2820 63),Z6250,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z694,Z3842,Z7109,Z694⟩,⟨Z1470,(R Z4886 u72 72),Z1470,Z1470⟩,⟨(R Z2236 u108 108),(R Z5804 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3005,Z6411,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3239 63),Z6618,(R u1 Z39 1)⟩,⟨Z950,(R Z4218 u102 102),Z7370,Z950⟩,⟨Z1783,Z5214,Z1783,Z1783⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6008,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3420,(R Z6765 u88 88),(R u15 Z309 15)⟩,⟨Z1129,(R Z4590 u102 102),Z7642,Z1129⟩,⟨Z1998,(R Z5455 u102 102),Z1998,Z1998⟩,⟨(R u113 Z2633 113),Z6139,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3666,Z6972,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1345,(R (R Z4775 u72 72) u102 102),Z1345,Z1345⟩,⟨Z2133,Z5694,Z2133,Z2133⟩,⟨(R Z2880 u54 54),(R Z6294 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z720,Z3878,Z7142,Z720⟩,⟨Z1516,Z5061,Z1516,Z1516⟩,⟨Z2295,Z5820,Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z6459,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3260 127),Z6660,(R u1 Z92 1)⟩,⟨Z976,Z4348,(R Z7491 u88 88),Z976⟩,⟨(R u36 Z1825 36),Z5251,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2504,Z6043,Z2504,Z2504⟩⟩,⟨⟨Z375,Z3496,Z6819,Z375⟩,⟨Z1188,Z4624,Z7682,Z1188⟩,⟨Z2029,Z5490,Z2029,Z2029⟩,⟨Z2688,(R Z6175 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u76 Z612 76),Z3706,Z6998,(R u76 Z612 76)⟩,⟨Z1392,(R Z4827 u72 72),Z1392,Z1392⟩,⟨(R u44 Z2149 44),Z5732,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u49 Z2920 49),Z6338,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z745 79),(R Z3998 u72 72),(R Z7185 u82 82),(R u79 Z745 79)⟩,⟨Z1542,Z5116,Z1542,Z1542⟩,⟨Z2340,Z5849,Z2340,Z2340⟩,⟨Z3115,Z6522,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u127 Z3293 127),Z6713,(R Z162 u12 12)⟩,⟨Z995,Z4444,(R Z7527 u88 88),Z995⟩,⟨Z1880,(R Z5280 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2531 113),Z6075,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3561,Z6853,(R u65 Z437 65)⟩,⟨(R Z1256 u26 26),Z4682,Z7722,(R Z1256 u26 26)⟩,⟨Z2045,Z5601,Z2045,Z2045⟩,⟨(R u113 Z2739 113),(R Z6207 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3761,(R Z7041 u82 82),(R u79 Z657 79)⟩,⟨(R u76 Z1428 76),(R Z4857 u72 72),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2181,Z5750,Z2181,Z2181⟩,⟨Z2977,(R Z6374 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z768 15),(R Z4038 u72 72),(R Z7241 u82 82),(R u15 Z768 15)⟩,⟨Z1624,Z5146,Z1624,Z1624⟩,⟨Z2357,Z5883,Z2357,Z2357⟩,⟨(R u127 Z3154 127),Z6554,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3215,Z6590,(R u65 Z26 65)⟩,⟨Z917,Z4170,(R Z7316 u88 88),Z917⟩,⟨Z1712,Z5181,Z1712,Z1712⟩,⟨Z2384,Z5990,Z2384,Z2384⟩⟩,⟨⟨Z256,Z3376,(R Z6748 u82 82),Z256⟩,⟨(R u86 Z1052 86),Z4528,Z7588,(R u86 Z1052 86)⟩,⟨Z1933,Z5308,Z1933,Z1933⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6119,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u76 Z496 76),Z3619,Z6929,(R u76 Z496 76)⟩,⟨(R u90 Z1327 90),Z4732,Z7779,(R u90 Z1327 90)⟩,⟨Z2108,Z5660,Z2108,Z2108⟩,⟨(R u127 Z2834 127),Z6258,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z702,Z3854,Z7114,Z702⟩,⟨Z1491,(R Z4891 u72 72),Z1491,Z1491⟩,⟨Z2241,(R Z5808 u102 102),Z2241,Z2241⟩,⟨(R u90 Z3010 90),Z6422,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3248 127),Z6627,(R u1 Z43 1)⟩,⟨Z961,Z4246,Z7392,Z961⟩,⟨Z1809,Z5220,Z1809,Z1809⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6019,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3456,Z6772,(R u79 Z341 79)⟩,⟨Z1141,(R Z4596 u102 102),Z7646,Z1141⟩,⟨Z2003,Z5461,Z2003,Z2003⟩,⟨Z2645,Z6146,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z550 79),Z3675,Z6979,(R u79 Z550 79)⟩,⟨Z1361,(R Z4782 u72 72),Z1361,Z1361⟩,⟨(R u44 Z2137 44),Z5707,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2884,Z6302,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z726 15),Z3884,Z7162,(R u15 Z726 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5067,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2316,Z5826,Z2316,Z2316⟩,⟨Z3071,Z6470,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3265 63),Z6670,(R u65 Z115 65)⟩,⟨Z980,Z4356,(R Z7502 u88 88),Z980⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5259 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2511 49),Z6054,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z379,Z3510,Z6826,Z379⟩,⟨Z1192,Z4638,Z7691,Z1192⟩,⟨Z2033,Z5495,Z2033,Z2033⟩,⟨(R Z2696 u100 100),(R Z6183 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3735,Z7003,(R (R u76 Z616 76) u108 108)⟩,⟨Z1401,(R Z4836 u72 72),Z1401,Z1401⟩,⟨Z2153,Z5736,Z2153,Z2153⟩,⟨(R u49 Z2932 49),Z6347,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4014 u72 72) u102 102),(R (R Z7203 u82 82) u88 88),(R u79 Z749 79)⟩,⟨(R u86 Z1546 86),Z5127,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2344,Z5854,Z2344,Z2344⟩,⟨(R Z3121 u108 108),Z6534,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨Z194,(R u127 Z3297 127),Z6721,Z194⟩,⟨Z1006,Z4470,(R Z7535 u88 88),Z1006⟩,⟨Z1896,(R Z5284 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2535 113),Z6086,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3578,Z6866,(R u65 Z447 65)⟩,⟨(R u90 Z1262 90),Z4694,Z7734,(R u90 Z1262 90)⟩,⟨(R u36 Z2049 36),(R Z5618 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u118 Z2781 118),(R Z6218 u82 82),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z669,Z3765,(R Z7083 u88 88),Z669⟩,⟨(R u90 Z1433 90),(R (R Z4870 u72 72) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2185 u108 108),(R Z5790 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2989 u26 26),(R Z6380 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4046 u72 72),(R Z7250 u82 82),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1631,(R Z5159 u102 102),Z1631,Z1631⟩,⟨Z2361,Z5943,Z2361,Z2361⟩,⟨(R u127 Z3165 127),Z6559,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36582 ok36582)
