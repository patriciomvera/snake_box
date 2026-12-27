import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s34856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 7453286321284087955464) (lf 57349)) (node (lf 10805813397) (lf 1080971125167358006) (lf 8117540263416377835562) (lf 10805813397)) (node (lf 1630405) (lf 16107044908) (lf 1630405) (lf 1630405)) (node (lf 16712081641) (lf 1062954525352886292) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268778631) (lf 3293509) (lf 8707610877302113878028) (lf 10268778631)) (node (lf 3691307015) (lf 8264825971336519286800) (lf 8560262135479863541828) (lf 3691307015)) (node (lf 1974497) (lf 119859653066816) (lf 1974497) (lf 1974497)) (node (lf 1974511) (lf 1062972118746890278) (lf 1974511) (lf 1974511))) (node (node (lf 1187983) (lf 3441009) (lf 8560090972305744085012) (lf 1187983)) (node (lf 32439284424723) (lf 10200907800) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 8855446079352376918102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943288) (lf 1004418178778546244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48930482233365) (lf 1008895936929988632) (lf 1098986069003108388) (lf 48930482233365)) (node (lf 16845856947) (lf 1008892084881031196) (lf 16845856947) (lf 16845856947)) (node (lf 942181) (lf 76972189581324) (lf 942181) (lf 942181)) (node (lf 974959) (lf 1044956066809110620) (lf 974959) (lf 974959)))) (node (node (node (lf 1335431) (lf 3490077) (lf 7969876220142187741192) (lf 1335431)) (node (lf 516111) (lf 113262784528460) (lf 8117450195821876772914) (lf 516111)) (node (lf 1908873) (lf 1008901980485681198) (lf 1908873) (lf 1908873)) (node (lf 16846250155) (lf 107758515421220) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3162451) (lf 8560117989505461846028) (lf 11476787339)) (node (lf 7046897701) (lf 95667175669776) (lf 8707854105766852788298) (lf 7046897701)) (node (lf 981902380672499858) (lf 14362001484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 1062972119015325738) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422773267) (lf 3187075) (lf 8560280123490093989908) (lf 3422773267)) (node (lf 1515669) (lf 7600923333064909127704) (lf 1515669) (lf 1515669)) (node (lf 53332555817037) (lf 122610311200831) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641107641) (lf 1004413780866187334) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88520954912905) (lf 13087506460) (lf 1062977062656868388) (lf 88520954912905)) (node (lf 1564735) (lf 9150566931048665137180) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1004413776973873164) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 6124949611188743929864) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 9003056017858387312648) (lf 4630683653)) (node (lf 8191210140627507527822) (lf 1008919579315667022) (lf 7969876246530466807864) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 9298023804341949300790) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824868412175078228012) (lf 127556167467044) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017453136196747268) (lf 3490139) (lf 8117477196528920117260) (lf 81000834017453136196747268)) (node (lf 1053937981793255562) (lf 8265069165716397735952) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191327264458147414166) (lf 1135030259721961548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028083) (lf 1098983324385181746) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182728842672787832836) (lf 107212047745040) (lf 828755793682972708) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 117657945423896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977949) (lf 860288693024784392) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 972888583004946506) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 360483) (lf 8117396146029278461990) (lf 1269787)) (node (lf 1581217) (lf 100060658843692) (lf 1581217) (lf 1581217)) (node (lf 7852564517) (lf 105013292859412) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 8559955857719852957704) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 882782497342259212) (lf 9597689991)) (node (lf 12953329817) (lf 1008923977362178134) (lf 8560280143281303289912) (lf 12953329817)) (node (lf 61028197556295) (lf 113262180548666) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 882796792805621798) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3260771) (lf 801722100888141844) (lf 5301985295)) (node (lf 16040452267) (lf 9298275985030361579536) (lf 16040452267) (lf 16040452267)) (node (lf 14564384921) (lf 119861129461846) (lf 14564384921) (lf 14564384921)) (node (lf 16712130743) (lf 1044940129259290680) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 1080971122617221136) (lf 1062947375842476068) (lf 5838675991)) (node (lf 12953526455) (lf 10469343260) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 990896930509520904) (lf 1827031) (lf 1827031)) (node (lf 16980599021) (lf 1044950569250971730) (lf 16980599021) (lf 16980599021))) (node (node (lf 15944730714125) (lf 11678277678) (lf 6789203553321033809962) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 113254932774956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257863) (lf 891794096455729172) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 6789149491433807593480) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 90119) (lf 3178773) (lf 8560090965708674318344) (lf 90119)) (node (lf 14832378013) (lf 13087752250) (lf 8707908131370195288106) (lf 14832378013)) (node (lf 1908935) (lf 1117010363385823276) (lf 1908935) (lf 1908935)) (node (lf 7315742763) (lf 1099000914557960212) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3227975) (lf 7969759128750899150860) (lf 1138699)) (node (lf 819750800901554310) (lf 7600761199080276983824) (lf 8707908145663846449220) (lf 819750800901554310)) (node (lf 131956429406352) (lf 138551351017536) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974509) (lf 882810541734133802) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 3539313) (lf 7969822183543728963604) (lf 10805715085)) (node (lf 11289920813158002606098) (lf 1116976278525018136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733373595) (lf 8855446081551400173658) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955257345633878072) (lf 990899676537126980) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48930482233353) (lf 89620667007004) (lf 990902974870536228) (lf 48930482233353)) (node (lf 9224227823600260169882) (lf 113260167282716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942147) (lf 765688908842614796) (lf 942147) (lf 942147)) (node (lf 115457138689183988937637950) (lf 1099000919389798492) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3440927) (lf 8707754990291166740488) (lf 1597579)) (node (lf 1319063) (lf 1597516) (lf 8560199075189475590194) (lf 1319063)) (node (lf 43435877294091) (lf 119858445107246) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727060930667) (lf 122608834625572) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 3293523) (lf 7453367388276404027404) (lf 13624500363)) (node (lf 1333122668064702472) (lf 9150404794865009737744) (lf 8117540285406610391122) (lf 1333122668064702472)) (node (lf 1761367) (lf 16643981388) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 882803388063408178) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 3416479) (lf 765703198936973348) (lf 10403094675)) (node (lf 134152768077972) (lf 927825091357147160) (lf 134152768077972) (lf 134152768077972)) (node (lf 51133398229021) (lf 1004379691844468744) (lf 51133398229021) (lf 51133398229021)) (node (lf 136904835801273) (lf 1004421477447696454) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119307280490633) (lf 1080953531236483100) (lf 6789167522324991524902) (lf 119307280490633)) (node (lf 516143) (lf 9298275991627431346204) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 972854491702034444) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 7305541231908302716936) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 6272559594774731063308) (lf 13221568645)) (node (lf 6509830173) (lf 1135020368882270286) (lf 7969885253729721565240) (lf 6509830173)) (node (lf 51132458688581) (lf 123157516910646) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168874) (lf 129749620613156) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 702640716170477700) (lf 3277149) (lf 8560235083095773691916) (lf 702640716170477700)) (node (lf 59926403964965) (lf 131951059927056) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777753) (lf 119860592590926) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 1004410481391730744) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243008891726479364) (lf 837759150552727568) (lf 972870983906312228) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 136349643374616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155868) (lf 882780300131205128) (lf 123160135155868) (lf 123160135155868)) (node (lf 16846250171) (lf 1004423676739420234) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107127819) (lf 117658683621420) (lf 7453367402570055188518) (lf 6107127819)) (node (lf 565315) (lf 1080963973643681836) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1004393986301149204) (lf 15638241477) (lf 15638241477)) (node (lf 17249018049) (lf 765686706262540296) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 972854491231846412) (lf 11208351879)) (node (lf 8265006124671490523280) (lf 1080987066810892384) (lf 9003074058645175894072) (lf 8265006124671490523280)) (node (lf 12322920488879339913230) (lf 138550948364346) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 909832139229970470) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 3211625) (lf 1044916484390027284) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 85772107743256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136904298930329) (lf 138552827412566) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577650871) (lf 1062950674377728056) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893319) (lf 107212584615960) (lf 909828284765110308) (lf 10268893319)) (node (lf 136902151184567) (lf 819740899189112860) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695256) (lf 1044909887320743944) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050845) (lf 1099000918718709842) (lf 17249050845) (lf 17249050845))) (node (node (lf 10477894764999764770828) (lf 1080971124630487086) (lf 7305739408983605051434) (lf 10477894764999764770828)) (node (lf 56630687948871) (lf 123151745384492) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 1004413777510744084) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 8707610875103090622472) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 7453313342881852227592) (lf 77978150488493595035746308)) (node (lf 14832345229) (lf 107215269232704) (lf 7969822200036403380274) (lf 14832345229)) (node (lf 1777861) (lf 1135030259721961516) (lf 1777861) (lf 1777861)) (node (lf 7181262891) (lf 122606955348004) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033287691) (lf 3162443) (lf 6789203536828359393292) (lf 5033287691)) (node (lf 8486322024707295297670) (lf 819734300642869264) (lf 8707773038774536716358) (lf 8486322024707295297670)) (node (lf 63227757748243) (lf 9298167925027583557696) (lf 63227757748243) (lf 63227757748243)) (node (lf 1990771) (lf 1004411579963850794) (lf 1990771) (lf 1990771))) (node (node (lf 1187977) (lf 3309941) (lf 9002839851673342902292) (lf 1187977)) (node (lf 16308953267) (lf 819738700165857304) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855771) (lf 9298240000213807661152) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456473) (lf 1044957722250641476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84628054252200188107210760) (lf 878301993364799516) (lf 1044950569250865188) (lf 84628054252200188107210760)) (node (lf 1532061) (lf 117658213859356) (lf 1532061) (lf 1532061)) (node (lf 1925349) (lf 828739303625916428) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 1099005865245966440) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3178789) (lf 8707773004689676255240) (lf 872488965)) (node (lf 1269911) (lf 131952334995532) (lf 8117540267814424346674) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 138550143057966) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930661) (lf 115455096930340) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 24740152582149) (lf 3490135) (lf 8560172032700990390284) (lf 24740152582149)) (node (lf 58827831877675) (lf 8043645186436697161744) (lf 8707908156658962727000) (lf 58827831877675)) (node (lf 103367511432038939215151174) (lf 1080981565829988428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 1004411580500721714) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 3383707) (lf 891803990382395428) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1008889885857775640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 105012487553032) (lf 68725987057693) (lf 68725987057693)) (node (lf 9187586568371679461560) (lf 1044957722384859206) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 119309428072601) (lf 107214061027372) (lf 7231925408891845099558) (lf 119309428072601)) (node (lf 1564847) (lf 927837185984806956) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1044912086343737356) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 8559919828922833928200) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 882786900221427845) (lf 3162419) (lf 7969660049559096819724) (lf 882786900221427845)) (node (lf 4362346513) (lf 15033172003) (lf 8560199078488010473528) (lf 4362346513)) (node (lf 51132458688525) (lf 9150593966940080570422) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211047) (lf 134155384815652) (lf 7584211047) (lf 7584211047))) (node (node (lf 85771571798148) (lf 3440993) (lf 8707836057283482812428) (lf 85771571798148)) (node (lf 1351139264859242508) (lf 9150548910053085855760) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 66526963769369) (lf 138552290541646) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 1004413779926663224) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657349) (lf 927831143100301328) (lf 828760191729549348) (lf 86321931657349)) (node (lf 66524816023607) (lf 9298122867041077215256) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499295900) (lf 1004411577682149384) (lf 138553499295900) (lf 138553499295900)) (node (lf 68727732084845) (lf 1062960569982378058) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 131952334995500) (lf 8560199068592405823526) (lf 14698127515)) (node (lf 1614019) (lf 1116994970222805036) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 1004400583371014164) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 9482761497348356702400) (lf 891787497707962376) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 1098955282677268492) (lf 13356032135)) (node (lf 417827) (lf 1117024662070427760) (lf 7969903274725300846660) (lf 417827)) (node (lf 16040714439) (lf 963875879145537600) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 972882534013272102) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 3342697) (lf 6789149498030877360148) (lf 1187857)) (node (lf 16174817425) (lf 8855139800492854706200) (lf 16174817425) (lf 16174817425)) (node (lf 51133398278219) (lf 131956428636256) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440295513) (lf 1099000916973879352) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429642899) (lf 878304192119652376) (lf 1044936275599491108) (lf 14429642899)) (node (lf 16711622809) (lf 102265050841116) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450662432) (lf 1062972116733624328) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980484317) (lf 1044953873624399960) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164980977407000588) (lf 927841589735833654) (lf 8117396148228301717546) (lf 10478164980977407000588)) (node (lf 12027664488512300269574) (lf 13825065004) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 972858889748545556) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 7453250292487068925960) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 8560117987306438590472) (lf 1335429)) (node (lf 778273) (lf 981890282822516800) (lf 7305793456577180106802) (lf 778273)) (node (lf 14564237449) (lf 102266258800686) (lf 14564237449) (lf 14564237449)) (node (lf 15906726059) (lf 105015708942372) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3359055) (lf 7453313345080875483148) (lf 9597722763)) (node (lf 3825524745) (lf 9664036880) (lf 8117540281008563880010) (lf 3825524745)) (node (lf 12470512453668770955282) (lf 963883575726948428) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332435) (lf 1004423674591936554) (lf 8255332435) (lf 8255332435))) (node (node (lf 1812111379) (lf 3424633) (lf 8560199058696801173524) (lf 1812111379)) (node (lf 16443187379) (lf 9150404799263056248856) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956933029675162) (lf 122605479125012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283609) (lf 1098986074036666436) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 119307280507029) (lf 107212853313564) (lf 1062968266563715108) (lf 119307280507029)) (node (lf 2072769) (lf 136349911810076) (lf 2072769) (lf 2072769)) (node (lf 1925351) (lf 1004410478438940684) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 1099008059235991647) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 8707836055084459556872) (lf 1409392645)) (node (lf 1237135) (lf 13826023502) (lf 8707908135768241799218) (lf 1237135)) (node (lf 129207314800843) (lf 105565330604086) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 122610042732580) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 3293529) (lf 8560181039900245147660) (lf 42334217805837)) (node (lf 129205167055019) (lf 1008885487811264528) (lf 9003074085033454960744) (lf 129205167055019)) (node (lf 135804250415315) (lf 1117012562409111628) (lf 135804250415315) (lf 135804250415315)) (node (lf 1675407239156768882) (lf 1004423675128807474) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 7748434236364146507923) (lf 878285499884830736) (lf 1044926379994693668) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 113259898847256) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839492374438441861148) (lf 1004393985495842824) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615707) (lf 1098987168514957382) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969822190145161576596) (lf 10939367468) (lf 7305739406784581795878) (lf 7969822190145161576596)) (node (lf 11806492703664705568800) (lf 1080959575597105196) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 1062926485121916940) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 6567707497755597504520) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3326259) (lf 747674506507878412) (lf 2617368583)) (node (lf 10805813393) (lf 16107044931) (lf 8117540271112959230008) (lf 10805813393)) (node (lf 59928551661581) (lf 864793388137316410) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 1004400584578973734) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3539297) (lf 9003056020057410568204) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 9298140877041540218896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248956297240) (lf 8265123242996786741326) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 7986667575) (lf 1004421476508172344) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 981874338628845584) (lf 945853783786012708) (lf 1237015)) (node (lf 4362543129) (lf 9298167903037351002136) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 945860934235734024) (lf 778327) (lf 778327)) (node (lf 14020102025499227619420) (lf 972892981051457618) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698111115) (lf 138549404860460) (lf 8560280133385698639910) (lf 14698111115)) (node (lf 1613893) (lf 1008911876090232876) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1004403881905946644) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 1044909887320260616) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1677860873) (lf 3178821) (lf 7305658327697637818380) (lf 1677860873)) (node (lf 10773348923200854310916) (lf 7084234350616960499728) (lf 9002920942854914785348) (lf 10773348923200854310916)) (node (lf 1974479) (lf 7896134310629814681664) (lf 1974479) (lf 1974479)) (node (lf 1657395039200723048) (lf 1044940128051331110) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784716) (lf 3342701) (lf 6789167512429386874900) (lf 1224996691971784716)) (node (lf 131954281660560) (lf 837753097467297816) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626072694859) (lf 138554572243056) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077753) (lf 909834883244310596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7896026202252887867526) (lf 927848735823216664) (lf 972885277557686308) (lf 7896026202252887867526)) (node (lf 11585104751532957909018) (lf 927827290380402716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248821465) (lf 860268902083624972) (lf 17248821465) (lf 17248821465)) (node (lf 1056863) (lf 1062968266563772504) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 981884785264377910) (lf 8560172049193664806954) (lf 121506572230805)) (node (lf 14430101703) (lf 1117005965339246636) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044900) (lf 1004423673115541524) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326221) (lf 8707628889501600137224) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 7748434226463977652232) (lf 90117)) (node (lf 121506840682645) (lf 1116992774085738550) (lf 8560262121186212380714) (lf 121506840682645)) (node (lf 15637995717) (lf 16643981356) (lf 15637995717) (lf 15637995717)) (node (lf 1117024664621465828) (lf 1062930883168428052) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10268778629) (lf 3342661) (lf 6789167508031340363788) (lf 10268778629)) (node (lf 6912663591) (lf 9150269686876188377104) (lf 8707836088069808390212) (lf 6912663591)) (node (lf 1843345) (lf 123158187999296) (lf 1843345) (lf 1843345)) (node (lf 16175177961) (lf 1098983323579875366) (lf 16175177961) (lf 16175177961))) (node (node (lf 88520417976457) (lf 3457393) (lf 7231952420594004721684) (lf 88520417976457)) (node (lf 63225878470707) (lf 963853888912719896) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 9298167937122211463254) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950812216) (lf 972885284470063172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759285257) (lf 1008913529116033048) (lf 1044943972181000228) (lf 31337759285257)) (node (lf 12550758555) (lf 1080949679992700956) (lf 12550758555) (lf 12550758555)) (node (lf 876647) (lf 122604942032908) (lf 876647) (lf 876647)) (node (lf 974943) (lf 1044957723861254236) (lf 974943) (lf 974943)))) (node (node (node (lf 1597575) (lf 3522845) (lf 8117450172732132589576) (lf 1597575)) (node (lf 778255) (lf 622627) (lf 8560172053591711318066) (lf 778255)) (node (lf 1044953874094915720) (lf 113261375242286) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15772246187) (lf 122608700391460) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3195219) (lf 8707691942095406694412) (lf 13624270987)) (node (lf 7046733833) (lf 7084369458605781860368) (lf 8707908148962381332554) (lf 7046733833)) (node (lf 1089988771729391762) (lf 14630469708) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 1098971775352168490) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 3219847) (lf 8707908119275567382548) (lf 5570453523)) (node (lf 2007225) (lf 105563317338136) (lf 2007225) (lf 2007225)) (node (lf 68725987057755) (lf 127558314950719) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185305) (lf 945864779774967878) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 101715631349909) (lf 963877533110681628) (lf 1099005860212703268) (lf 101715631349909)) (node (lf 532543) (lf 8855446047466539712540) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 945832893937762316) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 6272523563778688778248) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 9003074032256896827400) (lf 4630814725)) (node (lf 2214830105) (lf 1080977171206242382) (lf 8117450199120411656248) (lf 2214830105)) (node (lf 1053955576127045770) (lf 12214435894) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 127550328922148) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 3539291) (lf 8560199054298754662412) (lf 86321394720907)) (node (lf 1053944578863022218) (lf 117657408552976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798002144061571222) (lf 1117024657037197388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114419) (lf 1099000916571226162) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 878297594512916496) (lf 882798990016725028) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 119856968712216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 828737104602660872) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 972888576562495562) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 1335340) (lf 8560118003799113007142) (lf 3959660571)) (node (lf 2105537) (lf 12214255660) (lf 2105537) (lf 2105537)) (node (lf 6778560549) (lf 81370236092436) (lf 6778560549) (lf 6778560549)) (node (lf 17249050817) (lf 8707529810309797806088) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 891789696731217932) (lf 10134560903)) (node (lf 15100813465) (lf 1080981571400237142) (lf 8707854095871248138296) (lf 15100813465)) (node (lf 43435743043599) (lf 117660227125306) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 1004410480183771174) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3309923) (lf 828743699055018004) (lf 9731956875)) (node (lf 11745419407) (lf 702645107706527768) (lf 11745419407) (lf 11745419407)) (node (lf 136903762043033) (lf 123159664394326) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577880247) (lf 1044936275599810616) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 1134996725959720976) (lf 1098976173398310948) (lf 3691175955)) (node (lf 12416639129) (lf 1008892084880769052) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 990866691188293640) (lf 1827023) (lf 1827023)) (node (lf 16980599005) (lf 1044957723190165586) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237069845) (lf 11677491246) (lf 7231925411090868355114) (lf 51129237069845)) (node (lf 11953940561512599404548) (lf 622636) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 1004411578487455764) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 7969741112153366380552) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 8707664918298619166728) (lf 155655)) (node (lf 10537312397) (lf 1080971125435793466) (lf 9003056036550084984874) (lf 10537312397)) (node (lf 1630345) (lf 1008926169741606956) (lf 1630345) (lf 1630345)) (node (lf 7449960523) (lf 105014500835364) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885787659) (lf 3260743) (lf 8117333081340843999244) (lf 2885787659)) (node (lf 1035927981531652258) (lf 85771570872336) (lf 9003056050843736145988) (lf 1035927981531652258)) (node (lf 1728595) (lf 8265105220901695832128) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 882798991828877354) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 3178869) (lf 8117396136133673811988) (lf 10805715085)) (node (lf 11289920815357025861650) (lf 1134990677302935576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139035) (lf 9150593986731289870426) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 1004423676336767044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 48932092846089) (lf 107212853051420) (lf 1044946171204288548) (lf 48932092846089)) (node (lf 1581243) (lf 7896134290838605381660) (lf 1581243) (lf 1581243)) (node (lf 942115) (lf 1004400582834143244) (lf 942115) (lf 942115)) (node (lf 2105595) (lf 1062977068226936936) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3473695) (lf 7969903241739952013320) (lf 1597587)) (node (lf 1319055) (lf 119859854393420) (lf 9002920932959310135346) (lf 1319055)) (node (lf 58829979639883) (lf 123156980039726) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712141) (lf 111063492804644) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 7748515293456293724172) (lf 7453250302387237781643)) (node (lf 1400875) (lf 102264245534736) (lf 8560280160873489334360) (lf 1400875)) (node (lf 48934106587207) (lf 16912449612) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 882810542271004722) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 3506557) (lf 801731996492808228) (lf 12013707411)) (node (lf 1499191) (lf 10201169944) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 860268901815189512) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360920) (lf 990900776048754758) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119309428007061) (lf 1080971123422527516) (lf 7969759143044550311974) (lf 119309428007061)) (node (lf 1581247) (lf 819750793317302316) (lf 1581247) (lf 1581247)) (node (lf 1597603) (lf 1004421473555382284) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 7453115184498247565320) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 6789068428839538032652) (lf 10000375941)) (node (lf 2214797329) (lf 14362894422) (lf 8117459206319666413624) (lf 2214797329)) (node (lf 59928551710789) (lf 131953610063926) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554371817700) (lf 129757338239012) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79174300680324) (lf 3318163) (lf 8707809035685718540300) (lf 79174300680324)) (node (lf 59926403964941) (lf 136349106503696) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769431) (lf 123159127523406) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 891813887665029176) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243008891927830532) (lf 864780748316999696) (lf 990885382684229668) (lf 1243008891927830532)) (node (lf 1515577) (lf 138548666662936) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 1004410478170505224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 1044946177043005514) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 119857706909740) (lf 8560172046994641551398) (lf 6107389979)) (node (lf 581699) (lf 1116992771199516716) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1004396185324437524) (lf 16443613413) (lf 16443613413)) (node (lf 17248952545) (lf 801715503818375176) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 990868890009763852) (lf 13355835527)) (node (lf 303139) (lf 1080987068958376032) (lf 7453376426261984362564) (lf 303139)) (node (lf 13893198023) (lf 9150593969139103825978) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 1004413778718703654) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3228009) (lf 1062930883167944724) (lf 11745222795)) (node (lf 12953444497) (lf 7895909108658213191704) (lf 12953444497) (lf 12953444497)) (node (lf 16711884953) (lf 123159932829786) (lf 16711884953) (lf 16711884953)) (node (lf 9150697582724241866934) (lf 1062972119954849848) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282175639) (lf 878297595049787416) (lf 945857082320945188) (lf 12282175639)) (node (lf 136901614297241) (lf 100066027552796) (lf 136901614297241) (lf 136901614297241)) (node (lf 12986944728738600517664) (lf 1044957718224109576) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139104664527069) (lf 990910678095855704) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127537679366701088780) (lf 837769597188259894) (lf 7453313361573549899818) (lf 85837127537679366701088780)) (node (lf 47834057990151) (lf 131948912148524) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 945837291984273428) (lf 16577781927) (lf 16577781927)) (node (lf 3227913) (lf 9002758780282980319240) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 7748461248061741924360) (lf 1106053)) (node (lf 8117288054694580748428) (lf 927847087293972544) (lf 8560118010396182773810) (lf 8117288054694580748428)) (node (lf 1908933) (lf 1117024657037197356) (lf 1908933) (lf 1908933)) (node (lf 16040960235) (lf 105015306240036) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885902347) (lf 3195211) (lf 8560090967907697573900) (lf 2885902347)) (node (lf 3825524773) (lf 864770297587662864) (lf 8707908146763358076998) (lf 3825524773)) (node (lf 12470512453668972421186) (lf 9150666030031676768320) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986913395) (lf 972882534281707562) (lf 7986913395) (lf 7986913395))) (node (node (lf 1319057) (lf 3342709) (lf 7453367392674450538516) (lf 1319057)) (node (lf 8929061901273685835922) (lf 100065759117336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 9298276029010826690656) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 1062957277017636932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054252200188107194376) (lf 837759151358033948) (lf 1062964968028782628) (lf 84628054252200188107194376)) (node (lf 2072763) (lf 119857237147676) (lf 2072763) (lf 2072763)) (node (lf 1990885) (lf 1004403881369075724) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 1099005860212703327) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 9002920909869565952008) (lf 1409359877)) (node (lf 1269903) (lf 131954482479180) (lf 8560262125584258891826) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 837769591349788726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930637) (lf 122609640030244) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740957921293) (lf 3178841) (lf 8707745985290935238668) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 8265006115321614434320) (lf 9003074076237361938520) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151126) (lf 1117010363385823308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867123) (lf 1004418177570586674) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 3506559) (lf 909818389160312868) (lf 12013756563)) (node (lf 101717107957927) (lf 1080947480969445400) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 74773166325768) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445854497302006923448) (lf 1062958376529264710) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119309428007049) (lf 100060054863916) (lf 8707664934791293583398) (lf 119309428007049)) (node (lf 1581121) (lf 11677319212) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1044940126306500620) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 8707493781512778776584) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3227955) (lf 8559955859918876213260) (lf 1105927)) (node (lf 6509830161) (lf 15033983072) (lf 8707773031077955321912) (lf 6509830161)) (node (lf 59928551710733) (lf 9298167919530025418806) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 860280998456541222) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3473761) (lf 8560280119092047478796) (lf 1171471)) (node (lf 1433647) (lf 9298122862643030704144) (lf 1433647) (lf 1433647)) (node (lf 1549304248956297302) (lf 8043744299713359953998) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8121147447) (lf 1004418177973239864) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537345173) (lf 10939924496) (lf 882803388063301668) (lf 10537345173)) (node (lf 3825655833) (lf 8265123213309972791320) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 909832137216704520) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 1062972121162809418) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 131954482479148) (lf 8707773021182350671910) (lf 12550627475)) (node (lf 1630403) (lf 105558217064492) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 828743699524943892) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 909801896485879816) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 6272640659568023879692) (lf 7305658333200028598407)) (node (lf 1368227) (lf 1135039058432458864) (lf 8117477227315245695044) (lf 1368227)) (node (lf 13893165199) (lf 1008911876090331200) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323242088) (lf 1004421475300212774) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 8560036929110215540756) (lf 10035172900632860393480)) (node (lf 12886327440) (lf 9150287705672744402968) (lf 12886327440) (lf 12886327440)) (node (lf 51133398278171) (lf 136354475212896) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926621122665) (lf 891820484734795844) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159239) (lf 864780748853870616) (lf 1062950674377408548) (lf 12282159239)) (node (lf 136902151184537) (lf 864776895462899740) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305049) (lf 1098983321566609416) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513900345131228) (lf 1044953867785855064) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164982626875768844) (lf 927848737836482614) (lf 8560118005998136262698) (lf 10478164982626875768844)) (node (lf 12027736546106338197510) (lf 981897974504865836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032807) (lf 1004421474092253204) (lf 8121032807) (lf 8121032807)) (node (lf 3178765) (lf 7969759126551875895304) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 8707691939896383438856) (lf 1597573)) (node (lf 221207) (lf 1008911880586788928) (lf 7453367409167124955186) (lf 221207)) (node (lf 15637979273) (lf 864786791067549742) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 101161445556260) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3440975) (lf 7748461250260765179916) (lf 10403029131)) (node (lf 7046897703) (lf 1008885487811002384) (lf 8560262138778398425162) (lf 7046897703)) (node (lf 102158438020456222074355730) (lf 981897974504865868) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 1044940128319766570) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 3449251) (lf 8707773011286746021908) (lf 3422724115)) (node (lf 1466517) (lf 9297978751853001097240) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029609626) (lf 12818571300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 1098986069003329604) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094462601) (lf 927848736091652124) (lf 1098997064119549988) (lf 101715094462601)) (node (lf 16980123805) (lf 138548935098396) (lf 16980123805) (lf 16980123805)) (node (lf 1990887) (lf 891789698409218060) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 1099008066416705644) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 8560280116893024223240) (lf 2483134469)) (node (lf 1564823) (lf 963883583041880142) (lf 9003056040948131495986) (lf 1564823)) (node (lf 120410416439435) (lf 7896071254737473241142) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623630630988) (lf 120959097602084) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 8707754992490189996044) (lf 80999653353768227677749252)) (node (lf 129204361715851) (lf 1080943082922934288) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116164759) (lf 1135026961187029068) (lf 135804116164759) (lf 135804116164759)) (node (lf 1675405039932162148) (lf 1044940128856637490) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1220629) (lf 734172510832263184) (lf 1062940778772611108) (lf 1220629)) (node (lf 100617327796375) (lf 7896134288639582126104) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788972978204) (lf 860280996443275272) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8389615675) (lf 1099000917913403462) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822186296669536392) (lf 13086851116) (lf 7453313359374526644262) (lf 7969822186296669536392)) (node (lf 1441222253865320480) (lf 1116988373152940076) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693637) (lf 1062972117002059788) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 6789068426640514777096) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 765688905285795852) (lf 4764852231)) (node (lf 12953329821) (lf 16107724912) (lf 8560262128882793775160) (lf 12953329821)) (node (lf 59929625468941) (lf 105565599039546) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 860288695038050342) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3162467) (lf 9003074034455920082956) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 8855446040869469945872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101272279) (lf 8855419053356566134862) (lf 15101272279) (lf 15101272279)) (node (lf 16712130803) (lf 990896933730746424) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910035) (lf 1008895936393117712) (lf 972875381952888868) (lf 1677910035)) (node (lf 8120705081) (lf 9150666008041444212760) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 945830694914506760) (lf 778319) (lf 778319)) (node (lf 14020102025499227553884) (lf 972892974609006674) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698373275) (lf 138551552344108) (lf 8707908129171172032550) (lf 14698373275)) (node (lf 1459221259950268482) (lf 1080969471201902636) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 6912794663) (lf 882810540257738772) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 1062924286098178056) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 7453232280287582666764) (lf 9739988966106397196292)) (node (lf 1368103) (lf 83572547584016) (lf 8560235113882099269700) (lf 1368103)) (node (lf 1695889) (lf 9150512907644345892928) (lf 1695889) (lf 1695889)) (node (lf 1657395039200706664) (lf 1044926379995160614) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784712) (lf 3285391) (lf 8560054943508725055508) (lf 1224996691971784712)) (node (lf 131954281660560) (lf 864774695634173976) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033349713947) (lf 138555109113976) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528305946681) (lf 1004413780731969604) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1253401) (lf 13087473688) (lf 990899676335603748) (lf 1253401)) (node (lf 11585104751532957843482) (lf 10469605404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272225) (lf 666609717040283660) (lf 15101272225) (lf 15101272225)) (node (lf 1007727) (lf 1062972122102333528) (lf 1007727) (lf 1007727))) (node (node (lf 10537361549) (lf 1008906383028650038) (lf 8707746001783609655338) (lf 10537361549)) (node (lf 15503909063) (lf 1135020364117164076) (lf 15503909063) (lf 15503909063)) (node (lf 16712016103) (lf 1044940126843371540) (lf 16712016103) (lf 16712016103)) (node (lf 3375377) (lf 6789203534629336137736) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 7969795155348894924808) (lf 155653)) (node (lf 10805813389) (lf 1135007172595253302) (lf 8707836073776157229098) (lf 10805813389)) (node (lf 13356277897) (lf 16912449580) (lf 13356277897) (lf 13356277897)) (node (lf 1925227) (lf 1062972117538930708) (lf 1925227) (lf 1925227))) (node (node (lf 10268844169) (lf 3162439) (lf 7231889365801174908940) (lf 10268844169)) (node (lf 100617059360903) (lf 7084252365015470014480) (lf 8560280149878373056580) (lf 100617059360903)) (node (lf 1974417) (lf 131954281152576) (lf 1974417) (lf 1974417)) (node (lf 16175177961) (lf 1099000915765919782) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 3482023) (lf 7305739396888977145876) (lf 9731940489)) (node (lf 63225610002451) (lf 1008889885857513496) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003542139091) (lf 9150666042126304673878) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643491687329514818043960) (lf 972885278027612228) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48929945329673) (lf 1080971123154092056) (lf 1062958370958917668) (lf 48929945329673)) (node (lf 16845856939) (lf 1116978477548535836) (lf 16845856939) (lf 16845856939)) (node (lf 942183) (lf 860278797688422412) (lf 942183) (lf 942183)) (node (lf 909407) (lf 1062970465587028060) (lf 909407) (lf 909407)))) (node (node (node (lf 1204363) (lf 3359007) (lf 8707745983091911983112) (lf 1204363)) (node (lf 86441664369572614215221262) (lf 1335372) (lf 9002893911361545863218) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 9150512897748741242926) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 108864469516324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3227987) (lf 9002839847275296391180) (lf 11476885643)) (node (lf 7046897673) (lf 100065222246416) (lf 9003056054142271029322) (lf 7046897673)) (node (lf 1089990970752647314) (lf 15033172044) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 860288695843356722) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 9003056024455457079316) (lf 82814444134824463330082835)) (node (lf 16443187349) (lf 8265006119719660945432) (lf 16443187349) (lf 16443187349)) (node (lf 53332555816989) (lf 860264503768612872) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956185273) (lf 1004418178912763974) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119307817394325) (lf 1008895937198424092) (lf 1099008059235991588) (lf 119307817394325)) (node (lf 516155) (lf 9150593952646429409308) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 1004418175020449804) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 6789032397843495747592) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 666609713080860684) (lf 9463472261)) (node (lf 2214830097) (lf 1080977173353726030) (lf 8560172056890246201400) (lf 2214830097)) (node (lf 1053962173196812426) (lf 1116992771199696950) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 127558314950692) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720901) (lf 3178845) (lf 8707773006888699510796) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 119856431841296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061472918) (lf 1135043453861691468) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028069) (lf 882810542673657912) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1243008891927830546) (lf 819744752043212816) (lf 891806189405683748) (lf 1243008891927830546)) (node (lf 9076653869361651925142) (lf 123155503644696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 1004403881100640264) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 1004421477716131914) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 548908) (lf 8707691956389057855526) (lf 6107144219)) (node (lf 12953526433) (lf 963870381587218476) (lf 12953526433) (lf 12953526433)) (node (lf 15906709733) (lf 122605478903828) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 9002677715489687502856) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 909804095509135372) (lf 11208302727)) (node (lf 15100813457) (lf 1080983768276009050) (lf 8707908139066776682552) (lf 15100813457)) (node (lf 12322920488879339946054) (lf 123157785346106) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040911023) (lf 891817740720455718) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3342691) (lf 882786895388770324) (lf 9731956871)) (node (lf 16040452263) (lf 7084252369413516525592) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 131955757547606) (lf 16711950553) (lf 16711950553)) (node (lf 16577781975) (lf 1044957721445335096) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 878287699444989976) (lf 882806686598234148) (lf 5838921751)) (node (lf 16711622839) (lf 1116978477548273692) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1004423672310235144) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 1062964968028889170) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143888187405) (lf 13087653934) (lf 9002812842170206535722) (lf 18143888187405)) (node (lf 125357547602052) (lf 117653516156972) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 909832138022010900) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 8117315064743311228936) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 9002812823478508863496) (lf 155659)) (node (lf 121506572181645) (lf 1135014320964337722) (lf 9003074050948594499626) (lf 121506572181645)) (node (lf 14564253833) (lf 1080987063388209196) (lf 14564253833) (lf 14564253833)) (node (lf 7449960491) (lf 122606686879780) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033271307) (lf 3293511) (lf 8560054939110678544396) (lf 5033271307)) (node (lf 1035923583015338118) (lf 8264843985735028801552) (lf 9003074065242245660740) (lf 1035923583015338118)) (node (lf 63228026216531) (lf 8855446067257749012544) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974505) (lf 891817740988891178) (lf 1974505) (lf 1974505))) (node (node (lf 1187981) (lf 3195253) (lf 8560117993903508357140) (lf 1187981)) (node (lf 12550856883) (lf 95667712540696) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855819) (lf 9298167939321234718810) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554777) (lf 1044942878508122180) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054144109948558278664) (lf 878297595318222876) (lf 1062960569982205988) (lf 84628054144109948558278664)) (node (lf 12953542813) (lf 8265069172313467502620) (lf 12953542813) (lf 12953542813)) (node (lf 106994141370981130044981282) (lf 828739301478432780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 1062977062656868447) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 8117477194329896861704) (lf 7158066364012550996100)) (node (lf 1564833) (lf 123156241842252) (lf 8117513246216660074546) (lf 1564833)) (node (lf 50033081278475) (lf 131953073193006) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722712109) (lf 122609103093796) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1155085) (lf 3359063) (lf 7969876222341210996748) (lf 1155085)) (node (lf 32438747504683) (lf 105562780467216) (lf 8707854113463434182744) (lf 32438747504683)) (node (lf 48934106488855) (lf 981902372551442508) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315699) (lf 882803389875388466) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 3539325) (lf 828753594659684388) (lf 14161191059)) (node (lf 31339772796967) (lf 963853888912982040) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057741) (lf 666607518017028104) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445854497302812360888) (lf 1004423676470984774) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349897) (lf 1135014318951071772) (lf 8560054953404329705510) (lf 101715631349897)) (node (lf 1564859) (lf 837765192095219756) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 990868890211549196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 7969624018563054534664) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221601413) (lf 3440943) (lf 7231790286609372577804) (lf 13221601413)) (node (lf 4362346521) (lf 14630469667) (lf 7969903268128231079992) (lf 4362346521)) (node (lf 42336231399437) (lf 136351656640566) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573168868) (lf 134153237332004) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 85771571798154) (lf 3375457) (lf 8117540246923703418892) (lf 85771571798154)) (node (lf 59926403915789) (lf 138548129792016) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287348761) (lf 131955220676686) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135043461982863588) (lf 1004411580903374904) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657363) (lf 89619861962768) (lf 1044928579017981988) (lf 86321931657363)) (node (lf 4362543159) (lf 8043744270026546003992) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520860) (lf 891817738707189768) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9298289549712696230074) (lf 1044946171204460618) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 123156241842220) (lf 8707745999584586399782) (lf 10537361555)) (node (lf 614467) (lf 1135007169977434156) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 860285395295158292) (lf 15906676933) (lf 15906676933)) (node (lf 17248952513) (lf 828737101985251336) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 1044912086343516172) (lf 11208417415)) (node (lf 319523) (lf 1117015865977405536) (lf 8707755023276515573828) (lf 319523)) (node (lf 16040714443) (lf 927847081589702720) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946281) (lf 945860936248999974) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 3260777) (lf 1098959680723779604) (lf 11745222791)) (node (lf 16174817455) (lf 8043483061248158040088) (lf 16174817455) (lf 16174817455)) (node (lf 1117015867454570648) (lf 136354072559706) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 1098983324787834936) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 878301993096364056) (lf 972878680487821348) (lf 14429659287)) (node (lf 12953526425) (lf 9297978754052024352796) (lf 12953526425) (lf 12953526425)) (node (lf 106390194929471084095537184) (lf 1062954524547579912) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980549869) (lf 990910671653404760) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478164982626875818004) (lf 864791194952532022) (lf 7748461266753439596586) (lf 10478164982626875818004)) (node (lf 56630687883271) (lf 136347495530540) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 1004418175557320724) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 6789167505832317108232) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 7969822176946659196936) (lf 1138821)) (node (lf 270363) (lf 12886237248) (lf 8707691962986127622194) (lf 270363)) (node (lf 1613961) (lf 1135043453861691436) (lf 1613961) (lf 1613961)) (node (lf 16846266603) (lf 122607492284452) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033385995) (lf 3244363) (lf 9002812825677532119052) (lf 5033385995)) (node (lf 2617548809) (lf 79169937834000) (lf 8560235117180634153034) (lf 2617548809)) (node (lf 12470404365078690807826) (lf 9298276011418640646208) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679251) (lf 972870984376451114) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 3252619) (lf 8560172037099036901396) (lf 1204243)) (node (lf 1515699) (lf 8264961083723387158552) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675210) (lf 9298276037806919712880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775325369) (lf 1062957271447494724) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84122774184073) (lf 878304192388087836) (lf 990910671452045348) (lf 84122774184073)) (node (lf 16980074653) (lf 123155772080156) (lf 16980074653) (lf 16980074653)) (node (lf 1876163) (lf 882810539720867852) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 1099005867393450088) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 8117540244724680163336) (lf 2483101701)) (node (lf 1564827) (lf 138551552344140) (lf 8560280139982768406578) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 102266795671606) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930605) (lf 118760074313764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143965709) (lf 3211609) (lf 9002893890470824935436) (lf 42333143965709)) (node (lf 90068884532266470469812234) (lf 9150449830861283524624) (lf 8707908158857985982556) (lf 90068884532266470469812234)) (node (lf 103367511432038939215052822) (lf 1135024762163740748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681444) (lf 972882534818578482) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 3539327) (lf 972868784883023908) (lf 14161240211)) (node (lf 101717107859607) (lf 1116976278525280280) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861196) (lf 122604673597448) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445854496202495295672) (lf 1062958370959122502) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6789122479188201341064) (lf 102265520603180) (lf 9002812839971183280166) (lf 6789122479188201341064)) (node (lf 1441187619047669792) (lf 963865983540641836) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047258181) (lf 1044912086343999500) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 9002641686692668473352) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 8707529812508821061644) (lf 2617319431)) (node (lf 6510092321) (lf 16107044899) (lf 7969939296925250109496) (lf 6510092321)) (node (lf 59929625468997) (lf 9150666024534118629430) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 1004396186532397094) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973579) (lf 3490145) (lf 8707854071681992327180) (lf 1140973579)) (node (lf 25841409253391) (lf 8265123208911926280208) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549291054346977304) (lf 8265105228598277226574) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 7986896951) (lf 972882535221231672) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268876933) (lf 13087408144) (lf 891810587452260388) (lf 10268876933)) (node (lf 8120639543) (lf 8855446045267516456984) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 909801897895477256) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 1098989367538212938) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 136347495268387) (lf 8560262118987189125158) (lf 14698111123)) (node (lf 1663171) (lf 927847081589604396) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 860288693830090772) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 972852292208590856) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3522881) (lf 6789149493632830849036) (lf 1122313)) (node (lf 1400995) (lf 5756068777307456864272) (lf 8560199085085080240196) (lf 1400995)) (node (lf 8781650092016033906830) (lf 1116998268757835840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 990896932522786854) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 8707610881700160389140) (lf 10035172900632860393480)) (node (lf 16107700398) (lf 783709901133545496) (lf 16107700398) (lf 16107700398)) (node (lf 67626206978123) (lf 138553498501216) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621122649) (lf 1004411581708681284) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14429642887) (lf 89620398833688) (lf 1098979471933243428) (lf 14429642887)) (node (lf 1116998273120780440) (lf 105563585773596) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17248821469) (lf 1098953083654496264) (lf 17248821469) (lf 17248821469)) (node (lf 1056887) (lf 1044957723592818776) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 13087719478) (lf 8707691958588081111082) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 1008919572671741996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121032805) (lf 990896931314827284) (lf 8121032805) (lf 8121032805)) (node (lf 3244301) (lf 8117333079141820743688) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 9002839845076273135624) (lf 1138823)) (node (lf 221199) (lf 1080969474624847936) (lf 7748515314347014651954) (lf 221199)) (node (lf 1908953) (lf 105564793733166) (lf 1908953) (lf 1908953)) (node (lf 16040943787) (lf 122607894986788) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3490127) (lf 7969822179145682452492) (lf 11476770955)) (node (lf 7046750217) (lf 1116971880478507024) (lf 8707836091368343273546) (lf 7046750217)) (node (lf 120410953375891) (lf 1008919572671742028) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 1044928579018416170) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 3506553) (lf 8707836061681529323540) (lf 5570207763)) (node (lf 2007219) (lf 102264782405656) (lf 2007219) (lf 2007219)) (node (lf 9224371956382669815962) (lf 122609640030271) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238745) (lf 1099000917779185732) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119307280507017) (lf 10469269532) (lf 1044956066809085988) (lf 119307280507017)) (node (lf 2072733) (lf 8043744272225569259548) (lf 2072733) (lf 2072733)) (node (lf 1892547) (lf 1004411577950584844) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 5460866824533992112136) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 8707854069482969071624) (lf 4630618117)) (node (lf 1826967) (lf 981897979403911246) (lf 9003074055346641010738) (lf 1826967)) (node (lf 129207314768011) (lf 8265006136212335362102) (lf 129207314768011) (lf 129207314768011)) (node (lf 110016824881924623630630956) (lf 120952655151140) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 7748542315054057996300) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 1116971880478769168) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116066455) (lf 1080987063388209228) (lf 135804116066455) (lf 135804116066455)) (node (lf 1675407238955417700) (lf 1044957721042681906) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 15944596496403) (lf 878287698908119056) (lf 1098969576328445988) (lf 15944596496403)) (node (lf 135801968418983) (lf 8265069170114444247064) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441746460) (lf 1004396184519131144) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 16980599027) (lf 945866978798223434) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969822190145161576584) (lf 113260637044780) (lf 7748461264554416341030) (lf 7969822190145161576584)) (node (lf 1581241) (lf 837769590141796396) (lf 1581241) (lf 1581241)) (node (lf 7315693605) (lf 1098955282677751820) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 7231790284410349322248) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 801717702841630732) (lf 4764917767)) (node (lf 15100813469) (lf 16644595832) (lf 8707836081472738623544) (lf 15100813469)) (node (lf 12249124504285601103884) (lf 12482871354) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194343) (lf 1004403883113906214) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3195235) (lf 747678904554389524) (lf 5301723147)) (node (lf 11745452199) (lf 9150593946049359642640) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509721) (lf 9298140911126400680014) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130791) (lf 990893079467360312) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910023) (lf 1008913528579162128) (lf 990889780730806308) (lf 1677910023)) (node (lf 66524816023577) (lf 9298239960631389061144) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 1004418174752014344) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 1004421478253002834) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 107214061273134) (lf 9003056034351061729318) (lf 8043618171440365453450)) (node (lf 1459208065340948484) (lf 1116998268757737516) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040927463) (lf 882786897200971796) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 1098953083654012936) (lf 3260675) (lf 3260675)))) (node (node (node (lf 84122371432583) (lf 3227973) (lf 7969741114352389636108) (lf 84122371432583)) (node (lf 3691372583) (lf 7895891089861657165840) (lf 8707809066472044118084) (lf 3691372583)) (node (lf 16175079631) (lf 9298086860234290741312) (lf 16175079631) (lf 16175079631)) (node (lf 16175194349) (lf 1044957720237375526) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971768328) (lf 3375473) (lf 8707628896098669903892) (lf 1224996691971768328)) (node (lf 16107700368) (lf 83567984345112) (lf 16107700368) (lf 16107700368)) (node (lf 104575551798932480008470554) (lf 8265123247394833252438) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 70926621024345) (lf 945863686705791044) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 48929945346069) (lf 963859940656201752) (lf 1044942872669356068) (lf 48929945346069)) (node (lf 12550824107) (lf 963856087936237596) (lf 12550824107) (lf 12550824107)) (node (lf 9445746397716005191840) (lf 1004384090159480844) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1007711) (lf 1098997069152944216) (lf 1007711) (lf 1007711))) (node (node (lf 14832345243) (lf 1008913531129298998) (lf 8707755008982864412714) (lf 14832345243)) (node (lf 127008023109831) (lf 14362001452) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145189) (lf 1044916484390510612) (lf 16175145189) (lf 16175145189)) (node (lf 3408145) (lf 7231925392399170682888) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 286725) (lf 3424531) (lf 8117369107938839773192) (lf 286725)) (node (lf 121506840682637) (lf 927848738104918074) (lf 8707854088174666743850) (lf 121506840682637)) (node (lf 1777863) (lf 1008923970718318636) (lf 1777863) (lf 1777863)) (node (lf 7315742795) (lf 1098983322371915796) (lf 7315742795) (lf 7315742795))) (node (node (lf 684626317392527492) (lf 3211591) (lf 7305676342096147333132) (lf 684626317392527492)) (node (lf 127005875364007) (lf 702640711807500304) (lf 8707854102468317904964) (lf 127005875364007)) (node (lf 16175079569) (lf 136352327729216) (lf 16175079569) (lf 16175079569)) (node (lf 17248952557) (lf 1004403883382341674) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940489) (lf 3506545) (lf 7453313349478921994260) (lf 9731940489)) (node (lf 63225878437907) (lf 1080947480969183256) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 9298276023513268551766) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445145505848) (lf 1004421477313478724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092846101) (lf 1135014318682636312) (lf 972888576092618788) (lf 48932092846101)) (node (lf 16845856923) (lf 1134992876326453276) (lf 16845856923) (lf 16845856923)) (node (lf 942187) (lf 1004393985764278284) (lf 942187) (lf 942187)) (node (lf 909375) (lf 1062972122370768988) (lf 909375) (lf 909375)))) (node (node (node (lf 1335435) (lf 3408159) (lf 9002893888271801679880) (lf 1335435)) (node (lf 1319067) (lf 622659) (lf 8560181060790966075442) (lf 1319067)) (node (lf 50033081294923) (lf 117659421818926) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 108858027065380) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3277139) (lf 7305793435686459179020) (lf 13624369291)) (node (lf 1333122668064718856) (lf 7896026197850478526480) (lf 9003074068540780544074) (lf 1333122668064718856)) (node (lf 8929206034056095482002) (lf 16107044940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 1004403883919212594) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 3391869) (lf 9003074038853966594068) (lf 10134659219)) (node (lf 2007189) (lf 9150449835259330035736) (lf 2007189) (lf 2007189)) (node (lf 68725718605901) (lf 630578720997998600) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956054201) (lf 972886377539240006) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 101715094446217) (lf 1008913529384468508) (lf 6567806593440074252326) (lf 101715094446217)) (node (lf 516151) (lf 9298167905236374257692) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 972882532268441612) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 7231754255613330292744) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 6124985642184786214924) (lf 10000343173)) (node (lf 4362346525) (lf 1135020366734786638) (lf 8707746009480191049784) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 8265069186607118663734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957302051044) (lf 129755190755364) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 702640716170477700) (lf 3244381) (lf 9002920912068589207564) (lf 702640716170477700)) (node (lf 24741897609229) (lf 123154966773776) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 117661569302606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 882806688410271800) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243006692703223812) (lf 878301992559493136) (lf 945849385739436068) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 131951596797976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499295962) (lf 882810539452432392) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846250203) (lf 990902975072010314) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 1597484) (lf 9002839861568947552294) (lf 3959644179)) (node (lf 17248559289) (lf 1008906378532012076) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 860278798225293332) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 747672307484622856) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 945832893064970252) (lf 13355786375)) (node (lf 15101075617) (lf 1080983770423492698) (lf 9003056044246666379320) (lf 15101075617)) (node (lf 12322920488879339945998) (lf 131953878499386) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 1004411579695415334) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 3178857) (lf 972858889278357524) (lf 11745239183)) (node (lf 96218744414351) (lf 702645109854011416) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101272217) (lf 136353804124246) (lf 15101272217) (lf 15101272217)) (node (lf 16577781943) (lf 1062954527768805432) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 89620398571544) (lf 891813885987192868) (lf 10268893331)) (node (lf 106115288719513) (lf 95667980976156) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555800609) (lf 1044940126038065160) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249050861) (lf 1062972121699680338) (lf 17249050861) (lf 17249050861))) (node (node (lf 51129237020685) (lf 1008913530592428078) (lf 7231952432688632627242) (lf 51129237020685)) (node (lf 1630279) (lf 119852807847980) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 909808494965243924) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 8560036922513145774088) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 7231952413996934955016) (lf 286739)) (node (lf 14832345237) (lf 105564055633984) (lf 7231952437086679138354) (lf 14832345237)) (node (lf 15637995657) (lf 1117015860944044076) (lf 15637995657) (lf 15637995657)) (node (lf 8255266859) (lf 105014769303588) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885804043) (lf 3342663) (lf 9002776796880513089548) (lf 2885804043)) (node (lf 1035927981061849222) (lf 9150287701274697891856) (lf 8560199086184591867974) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 9150593972437638709312) (lf 50033618214931) (lf 50033618214931)) (node (lf 2105585) (lf 891806191083634730) (lf 2105585) (lf 2105585))) (node (node (lf 10805715081) (lf 3277173) (lf 8707691946493453205524) (lf 10805715081)) (node (lf 12282388627) (lf 7084369463003828371480) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 9150666047623862812768) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 1044942872669577284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107210772) (lf 819744752848519196) (lf 1098989367538040868) (lf 84628054252200188107210772)) (node (lf 16980123835) (lf 9150512887853136592924) (lf 16980123835) (lf 16980123835)) (node (lf 1892581) (lf 860288693293219852) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 1062977070374420584) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3522847) (lf 8560199052099731406856) (lf 1089541)) (node (lf 1826977) (lf 123158389325900) (lf 8560235103986494619698) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 136351119769646) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 59930564993069) (lf 115461539381284) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 15944059559947) (lf 3424599) (lf 8117450174931155845132) (lf 15944059559947)) (node (lf 32438613270539) (lf 7896071233846752313360) (lf 9003002018643323879512) (lf 32438613270539)) (node (lf 65426780905495) (lf 1008923970718318668) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 1004410480989077554) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 3359103) (lf 882796790993436708) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 981868287690899480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 1004384089891045384) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445854497302812229816) (lf 1044943972181205062) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119307817394313) (lf 95662008287276) (lf 8707628905994274553894) (lf 119307817394313)) (node (lf 1564855) (lf 95662612267052) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1004423672578670604) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 8117197971152999383048) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 7453151215494289850380) (lf 13221666949)) (node (lf 6509830169) (lf 14631329882) (lf 8117477220718175928376) (lf 6509830169)) (node (lf 59929625469003) (lf 8855446061760190873654) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 134148203995172) (lf 1957999) (lf 1957999))) (node (node (lf 85771370446980) (lf 3408225) (lf 8560262104693537964044) (lf 85771370446980)) (node (lf 1351104630041640972) (lf 8265105194513416765456) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526426882073) (lf 136353267253326) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 909832140437930040) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 107212048007184) (lf 1098971775351734308) (lf 10268876947)) (node (lf 35737953558553) (lf 8855401009271242670104) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 891787499385962504) (lf 138553297944732) (lf 138553297944732)) (node (lf 2072701) (lf 1044957722653294666) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 123158389325868) (lf 8707755006783841157158) (lf 10537361547)) (node (lf 680003) (lf 12482723884) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 801722103908155412) (lf 16443547845) (lf 16443547845)) (node (lf 17248821441) (lf 882780298319003656) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 1062926485121433612) (lf 13355901063)) (node (lf 352291) (lf 1135030262339436640) (lf 7748542345840383574084) (lf 352291)) (node (lf 13893197967) (lf 12885524544) (lf 13893197967) (lf 13893197967)) (node (lf 70926084186217) (lf 1004418176765280294) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3309929) (lf 6272640663966070390804) (lf 13892968591)) (node (lf 16174669969) (lf 8264843990133075312664) (lf 16174669969) (lf 16174669969)) (node (lf 1794139) (lf 138553095848026) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 1098979471933562936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 837759151089598488) (lf 990893079265738788) (lf 12282159251)) (node (lf 16711688377) (lf 837755297698627612) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450695200) (lf 1062924286098661384) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980549853) (lf 1004423677678944344) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875817996) (lf 107214598144054) (lf 7969822195638356869162) (lf 10478164982626875817996)) (node (lf 12027736550504854511682) (lf 138546787221548) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 972882532805312532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 7231889363602151653384) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 8117396129536604045320) (lf 1204357)) (node (lf 270351) (lf 13087801408) (lf 9002839868166017318962) (lf 270351)) (node (lf 15638143173) (lf 100067235512366) (lf 15638143173) (lf 15638143173)) (node (lf 15906726091) (lf 101159298072612) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3391821) (lf 7231952416195958210572) (lf 5033517067)) (node (lf 7046750245) (lf 927820693310373904) (lf 8707809069770579001418) (lf 7046750245)) (node (lf 12470512451469747699730) (lf 13825065036) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679219) (lf 1004421475568648234) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 3375481) (lf 8707745989688981749780) (lf 1543675923)) (node (lf 12416606357) (lf 8855256894083166552088) (lf 12416606357) (lf 12416606357)) (node (lf 8191345281055680184474) (lf 105012488036360) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 1062972120760156228) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715094462613) (lf 864780749122306076) (lf 1044953867785797668) (lf 101715094462613)) (node (lf 1581213) (lf 131951865233436) (lf 1581213) (lf 1581213)) (node (lf 1876131) (lf 882782499154460684) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 1099008064269221996) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 8560262102494514708488) (lf 4630585349)) (node (lf 1826971) (lf 13825064995) (lf 9003001997752602951730) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 864791189114060854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722466349) (lf 118753631862820) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 3277145) (lf 7453376395475658784780) (lf 42334217707533)) (node (lf 102816082649227) (lf 9664299024) (lf 9003056064037875679324) (lf 102816082649227)) (node (lf 119311441748167) (lf 1008926169741606988) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250681444) (lf 1004421476105519154) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 734170311808974864) (lf 990883183660941348) (lf 14161436819)) (node (lf 135802102669479) (lf 1134990677303197720) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839366271999406604316) (lf 860278797419986952) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056315) (lf 1062972120894373958) (lf 2056315) (lf 2056315))) (node (node (lf 7969714099905612644488) (lf 105564055535660) (lf 7231952430489609371686) (lf 7969714099905612644488)) (node (lf 1441222253865320504) (lf 1008901980485435436) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047258149) (lf 1044957718492545036) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 666607514057605128) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 9002677717688710758412) (lf 4764803079)) (node (lf 10805813401) (lf 16107462768) (lf 8117513249515194957880) (lf 10805813401)) (node (lf 51132458639373) (lf 9298276005921082507318) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927727) (lf 860285396503117862) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973575) (lf 3514795) (lf 8707908114877520871436) (lf 1140973575)) (node (lf 61026049810471) (lf 9150566924451595370512) (lf 61026049810471) (lf 61026049810471)) (node (lf 1549304248486510616) (lf 8855401038958056620110) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 7986798647) (lf 972878680957845560) (lf 7986798647) (lf 7986798647))) (node (node (lf 702645114753925252) (lf 963877532305375248) (lf 909824986230177828) (lf 702645114753925252)) (node (lf 66524279136281) (lf 9150593950447406153752) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 1004413776705437704) (lf 778331) (lf 778331)) (node (lf 14020102025499227619436) (lf 1099000918181838922) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12550627467) (lf 136347495456812) (lf 8707836071577133973542) (lf 12550627467)) (node (lf 1728707) (lf 12885426220) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 828743701672427540) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 990866690986508296) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1140924421) (lf 3547567) (lf 7231871351402665394188) (lf 1140924421)) (node (lf 1466531) (lf 684626311150501904) (lf 8707773037675025088580) (lf 1466531)) (node (lf 1843407) (lf 113262583201856) (lf 1843407) (lf 1843407)) (node (lf 1657395039200723052) (lf 1004423674323501094) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224988445433233416) (lf 3309933) (lf 9002758786880050085908) (lf 1224988445433233416)) (node (lf 16107552912) (lf 819738698689380376) (lf 16107552912) (lf 16107552912)) (node (lf 51133398212635) (lf 136355548954736) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528306077785) (lf 909834889686761540) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905047) (lf 107212584878104) (lf 909834881834975268) (lf 14429905047)) (node (lf 1531963) (lf 8265006121918684200988) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 1099000913752653832) (lf 15101304993) (lf 15101304993)) (node (lf 1056879) (lf 1062968272133914712) (lf 1056879) (lf 1056879))) (node (node (lf 10537361557) (lf 963877534855512118) (lf 9002839863767970807850) (lf 10537361557)) (node (lf 98531217821735768159698950) (lf 1080977167783411756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 990873288258060308) (lf 8121098345) (lf 8121098345)) (node (lf 3293453) (lf 8560054936911655288840) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 7453367386077380771848) (lf 1204359)) (node (lf 188431) (lf 1135012670153392192) (lf 7969876243231931924530) (lf 188431)) (node (lf 1777801) (lf 11677564974) (lf 1777801) (lf 1777801)) (node (lf 16846250187) (lf 107764957872164) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3539279) (lf 8117396131735627300876) (lf 13624254603)) (node (lf 3825508361) (lf 1134986279256424464) (lf 8560280153176907939914) (lf 3825508361)) (node (lf 1089990970954113218) (lf 1117005965339246668) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1044957720505810986) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 3539321) (lf 9002983966861419020308) (lf 3422740499)) (node (lf 16443138197) (lf 864774696439644184) (lf 16443138197) (lf 16443138197)) (node (lf 1810525) (lf 118760074371160) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 909835982755938374) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119309428007063) (lf 10469531676) (lf 1062970465587003428) (lf 119309428007063)) (node (lf 138551351525532) (lf 8265105201110486532124) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892515) (lf 909804096918732812) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 630578717038575624) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 8707908112678497615880) (lf 2483200005)) (node (lf 1564815) (lf 1008919577168183374) (lf 7453367412465659838520) (lf 1564815)) (node (lf 1053962173398212802) (lf 9150449851752004452406) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016382146554406048989228) (lf 122610311200804) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 7969903243938975268876) (lf 81000834017446539126980612)) (node (lf 1053944579064422562) (lf 7896134284241535614992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798002144061571270) (lf 1117015860944044108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1675407239156768868) (lf 1062972119552196658) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 15944596496389) (lf 89619861700624) (lf 801734195516096548) (lf 15944596496389)) (node (lf 135801968320663) (lf 9150512885654113337368) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218715) (lf 860285394489851912) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 1004418179181199434) (lf 16980599019) (lf 16980599019))) (node (node (lf 7969822190145161560200) (lf 113262784528428) (lf 7969822193439333613606) (lf 7969822190145161560200)) (node (lf 17248559289) (lf 864791188308672556) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 1099000914021089292) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 8117233999950018412552) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 828739301008506892) (lf 4765048839)) (node (lf 10805780625) (lf 16913031292) (lf 9002983986652628320312) (lf 10805780625)) (node (lf 1695823) (lf 1008908577555447866) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 882810541465698342) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 3228003) (lf 765693303332306964) (lf 5301723143)) (node (lf 11745452175) (lf 9298167898639304491024) (lf 11745452175) (lf 11745452175)) (node (lf 16711885015) (lf 9150593980134220103758) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 1004423675531460664) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 1080953530431176720) (lf 1044932977064558628) (lf 3691192343)) (node (lf 8120639513) (lf 9298275989428408090648) (lf 8120639513) (lf 8120639513)) (node (lf 1827035) (lf 972852292678778888) (lf 1827035) (lf 1827035)) (node (lf 16980599029) (lf 1004423677276291154) (lf 16980599029) (lf 16980599029))) (node (node (lf 1286173) (lf 927848737299611694) (lf 9003074048749571244070) (lf 1286173)) (node (lf 11953940561512599404548) (lf 1135012667535654956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 1004410478975811604) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 6272640657369000624136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 3260741) (lf 8560036924712169029644) (lf 9731907719)) (node (lf 3154436103) (lf 8043465042451602014224) (lf 8117540277710028996676) (lf 3154436103)) (node (lf 16174932113) (lf 117660629778496) (lf 16174932113) (lf 16174932113)) (node (lf 16175194345) (lf 1062954526560845862) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 3408241) (lf 9002776801278559600660) (lf 9731956877)) (node (lf 1466419) (lf 927825091356885016) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 8855419057754612645974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 945863680263340100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 31337759301641) (lf 963877532842246168) (lf 1062957271447273508) (lf 31337759301641)) (node (lf 12550824091) (lf 981870486714155036) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 105012755988492) (lf 843877) (lf 843877)) (node (lf 1007679) (lf 1099000919121363032) (lf 1007679) (lf 1007679))) (node (node (lf 88521223348365) (lf 1080963977066709046) (lf 8560199070791429079082) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 15033172012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 1044957719029415956) (lf 16712016101) (lf 16712016101)) (node (lf 3440913) (lf 7305712368694143107080) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p34856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c442541eb8aaa15bc0f59361919e2076494881ca6bf09849aec16d03794d663db85550ca611a433c92f111314d5e39f873d0b59034630d8668819b033400a80d0a69b09cc1465347813e110a966c27325994cee2e3871f0c054ce610e80f8a667195433c53278caa09f416d5319813e111297cc5c50c2e191a975c55504aa4aec2b7925f90e6235646b88d4a4b30e9c1a692baa4ab012c97b802ca49305ac13083670379484632d87a6915b046c0a4489186b20d4c61b47e98bb6017c1fa47e3906609e649187e8821f16bc087925b0b9245b4920826b00861f8c13c810f24b645b42e2925d0b924904999909d0b2e16542c88ed51db20b249938891269a47bc8df82c107060a5416f9015008a040c9a3810504824b4404347e390721f8c44088aca213011408380c8915b043c92d85c926324902453c10d019522462cb859105924c9c97c91ee8e6b17c421147318e6a1e34398483f8f7e1dca3eac8f51069162645689311025043e0879015054645b21edc75308b61902087c10f082a4902087d2eb24be229c34a92550b12161c0878089004a16bc2ca85932422496488483db10f21f54448883f213a027c99d924c907f484492c810f22120f6441f9338a4234bac92f88a70d2a495408780250b2a164c908924d013e140c84e84a7007a12a4975925f0d2a495428185890b0a16bc2ca8591087e117c235924907c20fbc9a5c88510f14846087801524224274083821101a14cee21a84ef09494ce697585f10ba148461ec92eb0be2113441f85d0a213115c2249338914f229c884925d0b9a49040879211213a115c92c93378d124ca63b88648a423005404f8105249a0344224821124b1229e884925d0b9a49041e4916d04d6043c0448025003a16bc2ca858f1db24c9443c87d51122236c41f909d013e027492691ef0c22163421a84330bae13bc22f91bf0baa49241ff85970b2a164c2c7828f094a4c6a41fc5af021e1734920932511021f8c41c916d26960074908924d26ae21e43ea883f22da09ac044801d0b2e163c1638611052e0acc45391bea42309ac05491ef058e09e2884c62725d617c420a85d0914f0b4c146410f821e1f7e99d91be821f4bac92f93370b2e16548b69359248201240169211021e442401f85cd24ba09ac2d785910b1e4ca414691ef05a618241648279106220dc3ea87df107e0acc04b88a72499484634a869724aa04dc90848a7914e11129a6c5970b220b249a6410fa2da4cdc2cb858f1daa3b6414b91bf051a0b8c087533184d600ec9985359a6b220e43f1888126334c648b6535ba13a11349265359a2da010c13593370b5e09e499491ef058e42749a2c04526894d5e99491eea6ab09ac13c535387920f8a9a8c609059618fa9a7c25703714d3616191eea69717348b6804324814d2606381f503fe09029a3c06300c2004c081838304814d1608380caa6870f7c9a0c641267f21f447ac91511e94cf633582f68207081408180c6a6770a5c8b65337a2da019499d52eba66e45b42e79241008609ac2d792eb04f14cae995883e821f165c2ca8047005a4bdc0d0810f010d4bae975916d0b9649742cb8591059247bc16082dd26770a5c8df53298b2e163c14b9328a5d745b42e7924100860f242e5925d0b5e4cec1ef916d0b9649749938089003a09ac2cb858f10f21f5441f8297237e0a3416e82d325d647ba99dc44b08b24ce6926809f21394cde41c87e3110245b42e792412633010c1e485af07c1229e453890f26321af43a99258a66b1f7c48786bca66745b4166803b04d616bc13c8459079216bc41c87e311020f8a998c2cd04f14cbe374817706894cb6448932b924221e2994d1bf05ba0a32993c2c9059a47bc04e909ca64b0f241ed53238342065412053218b7e01041f1531f823a052298ec5c104f14c6e374817709854c66277850324aa0f3c34a811d09314c5e3ac80fb124e24a43fe531582924c4e41b880d91f62032413c501044a22f44948826a6231c2c38b87a6a61f058436881910e0e4c3640c88d712394c2e30c85ad00520b0a984c7410a314c1e04e80c6a60b09d47e453038e221c8c3d352fd87aa4bf2980c5e3066a01b414752ff8c0e113c32052fd8c4602a422152fb813a4be616e82c0a5ef04a40938240a5eb158c3338474a5e705ac1b181b4911b232c44652f1926223f2977c921112122163ea8884a5db248441f4893910e224a003c00700064bae30482b2a5d305b412052e78fbe229a474c5d507e51f663ec88e890ab1f7c42a48878fb2221a972c895122a2292971c3d107c9460e2009182a5c3224449088f2a5bf0f442e783e4a5bb41842e4906ca5b74114190905e90a7214c420c91510814b66127855500f215bc96bc0fd25ab234c400c9051001193612c80c5042505d60b881750059192632685910c914b4e0b9816f00594b460b4816700594b3e3a081d10a314b36038828e8443088410e873b06f61d6c431893112490eee1d183baa59702cc07942e784e60b9c15e52c995962b1c2658ac2a58f4b1c921844d249d4b1e2288457247d4b1659a8cbf099a32ca961c25702d606f2960d2c124a6116491f52c188a6113492352bf809a0f921eec3c907b94af695e92bf006200d482252bfa57a3edc01d8f9ca57b00cc01c803f1f3d4ab695e90d108ae4ab295ec45908aa433295dc2550771) (ReplayFast.packedGroup 6 0x156c233482590ee209243ac87710e9219e43b886690c321dc430480590ee2012112c8d70449208646b8820913b235c44e486991ae2302401c8d71005206646b8818802321a4008483b90d220ea3fcc8690ff11fc643487f090b321a442c47e191961f8245cc8cb11711fde46587f69153232c45448fb920a240a092c91b024922be48d88ae91c724a449348bd925222f244bc929112d211e494884691bb24c446e47e592621f9245dc93111752266498889890c724c4431485b9262216a470c8fb121d232647d88c8916f23ec45b48c7922a231a44ac91511291fd648a87f4916b248c45a482d924220b23e9c9210fa5228649088a08f1324d43c448df92661e2246ec92f0f111636470858c91b7237c2c6482f91ba1632416c8db0b1920ae471858c844b20b4112482990560892412c82f0449201e41482248fcb20941124125900e0492008c7e500211f863f080108fbb1f7400847db8fb600423ebc7d700211f4e3e98010a853013c9714379874a0de21bdc3a506f513fe2ab84fe8963156425844b38ab212ca25ac559096911962ad846488d3156c2344431879a10c221ac3cd086910be1e6842e89330f3c24c456d8aaa15b22b4c5550ad115ae2aa856aa81b09d4a0643e587a20f92a02c55f28094fee12a93faa613157c98453d78aba4f5a9e5c27327954afe1e892bea7ab0f5c9ea540384a64e3a95dc7bb25754d961ea9364a6cf0f549b353718d5e4dc298cc3d526314c861e49320a66316f4998534787aa4d1a3f4c3cb0fd14b3e2a192ce85d30ec417444758ac611d215ec27505790b0613a82c0857f09d415f45158abe1452223c3d5088d11061ea8440887f0f5421f4343875e0d0a1a3c3af068d0d261d78348893f0f5c24f4389875a0e22147c273051d0a2e139828a852309cc14842c384ea0b0a173c0a105cd129e1eb84a689430f5c250428984e60a22263c561098d13162b084c4898715842614341875e0d021a2c3af06890c4e13b8312858b09d416243ff87a60ffa221c3d5088511161ea8444894b0f5c25244bf8ac212fa260c561098115f62ae857c8a3b157c28e45198abe146228bc55f0a2d146e2af851aa7fb0f4ca0153dd86d64ff29e4c3d727914ee613a93b88b5716ac9ee531b8ac24c6a997c3af265d4c061399300a84f013c96f542586124e1c0a4542391a2205648d8814a8434b3414785e30845507e179848505e90a362f6828ca83b01041f0541b829250669d083e0907b246c41e48b191ae22c242ec91b10b9505ea0886baa82b1aeca09c3e128232204488540f823630faa06c2df01420b02a05c80f122150262f585e30e590f962e683e4a80f098c27381bca80b0764984540380e217b41ff540181da03ac01643e187920f829ffc59d00464d329fec3af0dc205ac1a253fb8aaa1eec2b644a387ae128a9fcc24727ef070c0f640e383b2038c12053f5849223640f6882390ee208a9efc25527bd15c62aa8570a7e7197432d85aca7e30ebc0b58340a7df234448cc91b12312c3e1af835506b62c3a9f6c5e30c054fae0328047010d4fa616e82be8cff0b9433f82f4a18f112c22c90c6a7cf1e343ca8772987f0f24020814727420f82251c6af09452c6661f8b18a7cb158437283fb09894f8e2b092cd27961b9426244a3826e128a9f0cb4900f22b2a9efc5550f7615b492f83baa7bb1674011828ea7b7157427382630f8215f29ecc227046206d29ebc4e704c615f2472c6090116163415988e5108b21a44224c3f86b20d4c61f4b1996320d3459353d5825a12929e9c01b0046021a9e8d3c727954f3e00f8086a79b15842ae84eca797019414753c98abe158424f53c78bd6179c3d3430984e20c229e2c25703694f0e1eb812d094548463df9210a7830f5c25147ef91961fba9dfc25f03794ef64bb835914214bc613985e30515212e978884aa777036416d53b98c4602a416146658cca198c2d653b78956135a9d9c26f01160ad29d4c42308e20ffa857c2cb27514146828818b030a412a828d09d03064142854d0a9276642bc22590d4a76742a49d9844921654ed62da83e0a767113c854d0c52182115485453b19fda43e40c291eea75f1e543c58732a50f11442269286a75b00f41f153ab844e08c40db43e38b760f8a9d4c4590b7618241e4826f011600f415a932b07c522064658880a74f089c11881bca74b047401f931d26274c4c0a3480f9196203a9d1c3c908ae079c99088ad2743220c408c86910214e7e22a84571f654e762cc859b0e994e6e2c885930e994b362f692cca73317142f19356a72f1eac39c86330a4e1d6c33b9395924e24a447f53938caa18d433b53918f5e0ee29c7c5550f6e15ba9c6c5bd0c1209bc045933105664e2e9768830a7131a5c08d814706124e1e4288808a70b4d5c3de87a6a7070f4c2b1856107fd4e060c5818522051c4e38987250f4d4dfe0c28146a6fb0ba405180ef08854dee04b82b2a6f314fc6024851924221429bad37526ef18d431b8cc0a6eb2fa43198c10a6e74dcc14f8299225d4dce8db829522c906fe0df85c10b7a4a320dfd17f0b7246020ddc1bb045206fa9b8c137094d0cbe1d3832e87bf00dc1ef807b04f309e443d536f899a2caa95dc3a325754db601b83dea6d70f4c03580ef07fd0a36139807105ca0a329b4c4cd16954d9e04f8440a6cb07440e78440a6c7)) (q (ReplayFast.packedGroup 6 0x15baa9cc25d0af954de1299326aa6b094c2b855338db2059419855318a6207baa97c1610da212ca5d4c53329152db65d4835516d954b62e183e09a0f13442668d06861f4b4c016830f068954ae3298676a4ab027413a9254aa53406c0c2910eaa4f548c9ba8c0ca8c309240e2852528c215b2950c357254154961ab815f0da60cc2a91d3751a2218e465e55218bee4992a8fd51f24ca1bec95c551f8dee1bfc934551d899e338aa22c5f72889546e0bb84c6a94b093ca5255198e7251f2a8bc24f032154563688702a543057ca845273a15224d493984592541544e26892c4826304d40988240a53b4a74868844d2505544631b86331829543e5858633160d2d7631b8b5ca55b4ab493f550da92a05ac18d81b8aa1714b42978b9aaa131ecc12784d129490cbe0b2832ea96f1864160546584aa51929bec5330c661eac12494b726fa51f2a66c8dd29994ce6122880310424ce2a83c0b5048a5416a5b9503a5aa03e2414c82901f15406129855501f61fec40087e511a605f42b85437808a031a0f4d43703d14fa62aa84cd02c24fa42b854ff8f2e1462a7ec621058553ee12494b6a9f31ce43ad54f79032217aa7ac633291553ce298852d170953c60bb84c490c305b4262478990c21e22110c2ad044151f63d6947ca9df0f5c1ea8516865f1b6419754ed8f56091431a80b3274953ae412889ea9d301d407d481f81f6207c0f64823904607baa73c82110c9522e0e1873b291607ba92cc63524b14df6469877b26f953961528678a9c702fca70c7f91105537e3f0884287cb01341f254dda7a2021aa6dc16b037150fea1f8466917b22f446754d9a8ce4aeaa6bc24b00f203eaa6ac3bb03de52864108872a64f036c07c415da9420f820adc15d02b60c2442a87dc90971954993884b0ced534e0e681cf005953460af8190a99f1a8c9e1433b84820cec1744829900220a2a66c8fd0ced528e0c89423a94603ea0c9c5712846064aa65c6410ff223e2a64c7af2959531e3d79490a98b196423346a98d521e9a16cc65905b1530e43994c191aa15c2a5fc7d3297b20c49aa543fa87e03e2a5dc0d901f152e63ce82e8a96f14c43d6856ea96b234c47d8801119a4d8c06c8655266624a414e80faa967070c39d837aa963186415f52e98ac24ba2a57c3bb0eb6238c43654ad84a202dca4854ab82a2053401654a989ba4d72a15c2552855529ea268676a94b15c4a118190a91f1ee4a4754a3902a1ffaa50c83b1105527e96a8570a93b4d8c3fd54478a62511aa4dc2470a6250aaa4cc74b0a39511e12480b32806511c469821d100203e2a4bc5510a35195e39d81c3074a14c43d682490aaa23344678863103a238c1bd837903da07bc3ad875926da022c3048697023602d431f88f325da214441682b306121b5c32b88dca92b05ac1a2549380960322a48c3bb28ce03e2a47d46f291b514c33b548b8eb6208e411892ca11342241669204a91307bca43c81f01f1072e0e58500a90b08ac11c81b6a90705ac1a354818bc651fe032934ca8fb50bc2b7547b8bc64d32a3cd467077551de0b08190a8eb1ebc1dd53a3900620849d180f2a8e7074428d5471843a51a63298466a8c71f5432054478492518a92cc7ab28d2500a33dc73b24b2195415688fd26c6218ca2382d884431cec3ad8221124a4d8c16c46758cf61ddc33a546f848e51aaa34c8cf11a6238c47d9468a8db120c17e546b8f720eeaa34c75b0ef619daa33c80310e551963dd83baa8c7500ca30d36103dd50ae3dd942aa8bf200407d545d8ca6513433c545b91f619e2a2cc1c303dd5046a0886bea8af027c067545583de4d842b7545390ea2422a28c7d310f1513e05c863705a15136a208570a897211c3fe5449903221caa23c21d06f551163298678a88715bca20c8d5120d50fe44c87faa87b196416d543b8bc64f2aa1cc0fb100a19e2a1bc0fd103f200440f5435a5ce21faa19d3950eb550c611c81bca85f1d6ca16c8e3119d50ae1dd887311aa15baa10c88110554fa63f288cca7c701e405980fca5af094c05b92d70add4f46030806304814eee3f0882aa76b17143015339a67207ba9d6d2d728054e9607c8677100b201448453a3843a07ba9ccc01d010d4e4e2df9414a72317149f6538d87f213129c4c0db01f54dfe3d685310ad94df647d8676a6f7219c46c536d8eb216e43ad534980964d22472c26f11c94d0e1e49342a63b09cca10530f84e64f42985c271271107ae12481ea87bf0f241ef52fb87aa4df2975c4cf261d4b2e13993e2a50f00cc9bf52598f564e4a908c27526150f6e2dc83da96330e8c9754b0f848a4b2a071c55f01c524d62299286926711649d64931806e4ed239fc73f242124be13993e892530ea49dd4927961e2c62491c273273124861d19390923709ac9d243e387920f8a48ac2cd2719243e1e4936c920b01049d149038c224dea474c3cb11d1235e01f931c91971eec92c4103808a040a456c0411159230613a92fa85b30ea416c42b584de0ad2159c26f056510de1e684368adf15542b743ef87960fba1fac3cb07e90cc61d3833085b70ea416d4433879a10ca185c27106150ee61d183b8876f0e8c1db43b587460ed243bc04107b9125e1e7849687e30f2c1f843f387960fca1fbc3cb07ed124e1e7849289370f3c24d4495879e125227ec55709f914062ab850088cf) (ReplayFast.packedGroup 6 0xb12acdc3b1075604341794d4d88be0fca619c08b017d0c1e1838c331a9a554c6a34d4d9a9a3586aa98d6c9a9b1e6c6a995971a9a1824acd4d4d8f36354cace869d1a99354eaa98d529a9b010c1d783b105120a2caa98d4d003a16646ac8885088a21e4281935308aa3582acec79b07925674138882f110e353672f83af07620a24145955300a600742cc8d4d1aa6110c22f88e88f3710943cd95a4ab3b397c1d783b10ba6175414880651a991e6e3cd83ad0f4a0ebc1d8959d0b321894148801d0579569622595a3808656869aa959f907222049a9559d875a0ec416482bf2b37554c69d4c33860e554c698430784e2397c1d683af07620a8c144828b1c3e38947238053003a16642cd85d3079200dc1628e0f0c120c14715844308be23a4442888710f220bc487869d2b3638ba182c609079209c41d683af0896025c9a98879105a1f4c18383051865566e1d783b108aa116471d8d7f0a06027c2528445003e16641485597875a0ec431180a9058939a635b83af076239a42c7828aab0718244165513a98232bca898b2cab03184421954c189524b1426584cf1661217ea60885eaa5b50a40db4e699cd21ada776c11b1cf23b86a0592869cf316cc73c4e83a5ce222a73fc4cf09a22b3a568cad11506133456e47d7910e1f5a73cc6972b1939d634e882c9cd30ebc1d892e300260a22732c7e11071397e1d783b10bda01c41484e5b9cb6397c7be86f91ee1397e37f86fb1f21396e76a8ee10dee3bb2729c3af07624bc2705c6010e5536162cc801d05211ade70586b71cbe104c73c84152b011e4e00e80c88d6f1e4c73a86b708aa115c73f8d851b8f0ec41d586891a6f043417c46b79c16010c2e18d371b8e1adc9a9887f11c20c841938e5b1d060d6c73486ba8f27394c69b8dc71c161e4c73c8e651cbe170c0219355107222047058e71808654b2732c5c928511e4e7298e0b0b6e1e4c2088e5f00864d5441c88811cc939b623592fc9ccb382c02185b707c11e4eac18e6d0be2394c69b8dc71c1608ec3c987a11ce2130cacb8e5f284e3a0c39584010dee3994accc4ab19cd565e2db9592ab07382c2db8e531a6e371cac194292b26397aacac5d507dd560e69b8dc71c1616dc2c993c32b06397c7298e0b2b27010c0ae9354ab1f22041f0558384761e8420884010989558628193189caf025c30884349a6f560c705803f1a6e39d4ac98831107220dc428880f11c205240a395611cae3a0c3b783231cb6061cac78e709caf1adc1238e690d7a1aec3d7835d0772396c437831510ba395ca928308ab1f560c705803f1a6e39d4ac98839101e05240ef958eaac3558470555939ca6382c01f93552ac3170c2db8e5f082639e2729ce0b075a0eacab08e5305920b1c73f8d852b131dc4ac2c211073d34de705826b07620eac69b8e832b0a235cab08e5305920b1c17982f51cfe361434281052b11561669b8e831cd2382c2e09583007e20e441b880f11c25612ab8c6850c9134deab88d371c160a7c1918e5aaae3382c01f83b10756105472f85c32ae220e49aa95611ca60b1c17981051b0955c670585c32b0600fc407888102924d4c22a8e7f0eda55c2ac8c21303ce2e52ac2c1490d7a1d3cab846b78d6e5612ac7c5730aa1563637b86baab1711649a9557b8b9e4afa35bce0b2ac2394c1638d8507620eacabd86b6ab13560473c46b78d6e39e47059581854634da35bce0b07620eac35b95611ca60b24a318e7eaac3382cabc95752ac155c60ef83ad07560e7a35bc6b71c16170cab846b7ab023a0c35b83ad075e0eac62d8c3906060c7472b55878d461b3235bd5811d06382c35b803f26aa20e4407883110a2560c1d5814706460c7472d8e57030e0c2473883570e3a321aac2c3ab17ad56067348e0b0d6e00fc9aa883711c220e440795809cd31a5c7348e56ab031adcac183af0756560461c5583823a046c736957f1cad560635d8e0b007e051cac083571cb55606705803f075e0eac35d81470dda05ec1ba557f875a0ebcabec1370d5e0c4aab8c4131cbd39a61d683af0d221a5418981371cd91ade6e395711cfe382c1938e830b8255f435b8d85059a39a2abec3271d060eb41d5874f0ea60e7c1078e748d6f371cab88e7f0636395c1938e830d2e382c2e083211cb60eb43c983af0f420eac1059579073e394c3a782c9177e0d5435b8bdd12261cbc41d841726aa010c72f557187620eaca31c68505e939a67348e0b266255c4a314e698c1239a4729556daada02faab8c4591cbe1724ab8557b820a0bcaabcc3ad076255aaabbc355177d0d3e5ee834f179555d61d683b1296155ce0a3940b0d7555c622c94291cbd55be04580c09cd30eb41d886050c0e0b140548e68aadb1fd441a556b813a0af2ab4c5d500ae0fd225bc4b72785559e34e8123092d55969aa86bb2ac7238441b55619cfe0b346c2555f8d2e1aeaaaec11105e5556e34682f4aab30ec41d581112aaf1a3417d55558d464f52aa9c3af076255460328288aa9f195433b552f899e54baa48c3a50e762372356c7b904a25242354c6ad0d511d6e39d875aaa9b02d412281eea9d317c4a748422a98b0384a62458da5ce1632aa5c16d036d063e0b087b3049e063c40a88d10ae155260ed874b0a31551e3e3872eaa8b1f1ca9c5543a8ce0ee2aa0c1c32a7f1cec1bc553d8dce0d22a9dc7ad0a46))) (q (q (ReplayFast.packedGroup 6 0x1ad4717c6330bf138ae2cc934c9c33188c2224e1382f613b2707c2dd269938060468453017d37ee0d8819f0481370604686071b8137d62ea8de580ae0fca6eac60905964eca6e6c333051d370622984329b2b20440a34d47a6264cc269dc6e92a35349601d80351f4d346e01280ce982f50d49a949e38a064f52394c5c30086346a0aec3ad0756562208fc15d023e376a158c02501950abe1828293052e0a547628f0d0e52351a08fc11f1b2a34943cd8eab060a365460b832d1d8a55e4744811b075a0ec460c832306063c642e083b113c60eb460c803f060a2ecc15882af1a75349660b827d0609305eabc8c171d11057608f879b02ba0c1414b82951b6655646924d3b84da0a0414193ba9a6f091ca6a4c35821a03320aec30502ba0a5cabc8c351d3505760ae95a91d7630d61d883ab0d1a34da0aec305052e30d469d815d1f2230d46e68dc0924307bca5089209b9b0ec41d582c928c63e5a0aec11b0b86010c1e4830504da0eb41d8869702ba235c60b8281050609f460c82af05624eea69dce070d2e56a46fd8c171a7637946e082c91c02371e34292f89b83305c18283b11aff09f45d94d3b8b86010c18283ad0756184469d93530896112470095891be934ee2e183c904da21e4141882c986b34ec61a8dcd060a305c19683231ba930d62e18043060a0eb41d58d7f1b82046c60b832d06463b9c3b6839f03be08440a48edb101a112443f9352982f0eb41d783b1186a305c1568bc29b830c1419182931d4935fe2e180430592112cad04d3b9a760c1419182931d9d34ee6bf8d3b060a0c8c1498ee69a771db469d4d4d824635326c7c5c300864d526bfc2c91af3170cac94d4d8d3a126269dc5cb1a63185c3254d1b860a0ec41d59355052e34ec179491f90ea247a381c7b50e06247c43a83b8975b1ed41dc4aa584fa2eb208fc79b1c3e047c70c8e13075a0eac19083231b82393408d80410d2e346c488880f0292077c552839e9a3716fc02083ad07561af43a7839f03be506a552ce4d0d2e16fc020874f0243504c35e405984da023c02c8010823f384c182832d023e16042dd85bf1c8e39341d683ab0eda0e7c19381df1b82046c0209424823f384c6988305065a35fc68d8d4d0242047c08683a1075e0ec41d58c1718722a9406c8251105135366e08d7f021a0c1419683af07620eac1938e4d0d2e0c24428890b0d7a305c5528c3901b20944a634d319c260c141968d7f023601046a68e2f021a34c40a38809101a214443f830926a61a446e38e4708aa112c71d8e2b0a0612941088d669a63061c0c18e35083e34c26a6c04102360c14196869d0612345eac788568f37345c6bc8d172afe363c6bf8e1f1c1e35346e083ad075e0c4c08a8e2f0d2a390435d80410f3621fc1f0479b8dda0104406814702f61e6a720c0412825383eabf8e2f0d2a0f242d085932b4a383c99f8e471f1656c435e890b1142126427793191c56184472055b38fa62022ad8c74f2b613906182826d105a175c72095858d0a191a99fd33f1f173e2cac2533fa67e561618d8dc0a67f1684abf8e2f0d2a4cfc48886bd0e9e561299fc695267d56161d683ab0ea6561471d533f9152220424c932109de112c98c8e2a9b1f345c6c785bf1c3d363e68b8d79863a393268bcd170b86170418e8f189a2f345cad94d738c1218fa6b6c01d0195359e00b8025019135669a9933f0c7d35061f09435092d345e18282931a2d34ae1ab835d1871345eadd831b2b52345a394c3af075606cc39483749a2f0c1414a8d171af204146954d179a2e0c546c74d17860a0a5468b81051a820c646b94d17860a0a54021957f1a764d540828d172b72356269dd579060a0a541d883ab020a0bd46b38d3b0d0a0b246b655bb860a56d66ca95b3052a56d2adcc695023a0f3c182826d074220c441c88371142203c470849709324c7c0a386bb0d7a133c36881610e7214ac0e282430f521c1c975891d00aa21a411287d301221402adbc2931d8956d60828d46ab670ec41d582f2ab63164c2d0864aab4b0eb41d895a4ab5f18cc9d255ad8df21aeaad5c10d019156a614b8304ab3b0c6c6ed43db8c120f6aacbc4f108691f563ea863ea65736541638e889ca7061c0a346b78d464f02182c6b71ca60c127c5c11b023a384cabf8e2e84f309e41f04ef78116023474495971ded3cce0bd8c3e9d1b22344154e69a6564d4a72fc35706ba2efa6c2c2bf1b0a0af2182ce69060a389671285b70b6a387a712cf0d0b863902182ce690d6e0c141d883ab1ac31a2417a4d538b961b342d086429a9b0eb41d7812b062534fe1a68c4c8f370ebc1d5892706ea3862183c69711c21aea182c3051e1a387caa982a31a8d0c161838e5f1a7e1a5c7c583051c4a0a8c72f8f330f3656746a986092b2e3a32182cf8b060a391c1518d60860b3e2c2ea869704e20f241d683af076256a4aa98d3100ae00dc144828b003a16641628e0f0c120c144158e2b111a353422155a98d2e0eb41d783b105460a2414595532b3a00742cc8609058a34ea69fcd3f2b523aea69fcd3f2b530eb41d783b12b5a0a22183c3ad075e0ec418395a91a7e56acad6c01f0626166c14555ab875e0ec41444d3f875e0ec4709828900ca0a8c69f55a99f220c7475d4307860e3c347c5ce411f16554c6b3959b1b66116448795a7910620ec99855a5813a) (ReplayFast.packedGroup 6 0x4746ff81eb0926353475e817b0f221e7caf593cd062e1cb2452c35f25d507aeae38f4f2be2181c0f58f1108962d347c195e91ec613c445295c91f2a1a5424c800d000a10d499683e2ab9357a47b18b4d1f06571c7a784f103d63c44af888a51a9a3af4ae4831f1bfd22962258607114a4b9c44a887f086a000c1f155c983d63c44af48f632b8e3d3caf8844b00820474ae455e9abe2571c7a781eb1e22112c2b0855f07ae4dc475e958f1bfe010408d95c99b2a0f8a033c06727052d362af855d0a92151c28f95f103d63c44ae38f4f08960e6c652942b18dd07aeae38f4f2be215742af8b4d0a3e33bc6db84530a8e1524652820f073607ac63784c927bd33be2ae855f042215225a6d5e91ec62d347ca95f10c4e571c7a787990f22157c7c1877309e21d4c67741ebabd23d8cae481eb047a08bc7ba81b70956101479855e9ab1e572411e822f2bd12d365a695f52bf310447ba55f7853e3912afac1eb095610047985335a66a21faaf8c5610abe57c47b1958f09424f24ac98dff002e04542c98f9525c63c442df8c3eabe715742af83e50a8e1524788874f03be16fc35e940b115957c67c795f12be6571c7a781eb09e257dcaf555f39f1e571c7a781eb0abe57cc7c184f12bf23dd42558f31080257d2afcd5c71e9e13c4afbd5c71e9e157c20895f59946112478855f38ed6576aaf8d4b71f0557be2e69428abdb11349a955eb8aba157c67587910f3e3dd439584cb19d957a620a8411036d579e3cc8ea4abcb0ef41cf55e3ab1e37fa1edc2cb07b557862b0855f0ac6110421f80252bbf168425355c78ac2157cae38f630ac6577c2238025094136566ca8882abbf571c7b185a12791571e2af85632b8e4d9c6db48f791ee220449955c7ab8e3912aeec55f0ac602a43118446ab8f53547c781eb2bba3c4420884012b8e3dd2aeec3cf2b4e24caaedc55d0abe151aae4d5c92bb315742af8549073a151aaebc55f0ac6110421f80150b224b8a06fd35908963d3a06ec0dd01be1f4aaeac6fb169153063c8855d0f3e3dd439594c0aba715842af9588aba3115c9a955cf828e5736a0586bcab970c8c3b955c99f0657245a1c55d0abe2d0c5a2852515d157267c1855f073a2d0c2ae8b450a462d2aae3c4ab1e614d062af856326ce10fc97e844129aa36dc30285991d3e00747c7938305963cc41e585bb26b24d0449942d981c20b62ae2c76f0a955706107854883d707ac11e8561045e2d04ae08f11082a10440de55c38a423282ae0d5c11e9e15849ac8ca0ab83157c2b08ce10ac631e466355bf849256e42b7553b8a46338267fc0431c8932d626a8b3b916a21ea0f5c1eb090a15742b0855f0ac62cec66a8cfd195e109c7a7843f08824d642c8801525c63c4259dcb3b0ac2158c6634b3b967607ac65a8561194132d667f8cb5082a3c449ac8f4f08961a247c74cff8ac2157c2088f1126b23d3c2138ce0996b08f411781b719fe3e0c2908cb499ff33fc78893591e9e11346db952d841a03329acc55f0ac64d9ca6a8db708b23e3a67fc55f0ac632d4a1484270b22335e21f8f4e83d715742b1848903d632d62b0855f19c107ae59d823d0aba1584117855f0ac607ac66a8caf084e54b47a741eb81e22cec11e822f010a35ac0f58dff036e00cc20884071e223cc402b807b0fce1fc4442888327aa0fd25a6d5931ec507ae59d8cd70f6e15842af8563169a4d9c7a781eb18f3109c65041eb815a04ec2b08563193214847c1820d171607140f54b4d9676158c0428d6b19ae1edc078834b0ac236dc5a68c990a422c641b68c78969b1edc2b086530cf2241c48488d510ea33fc2b7953b0a42149465a8b4d07362df267fc7b70ca619e4483889d0062085c124935908ce015c213808d00f602f43fa87ea99af08f42ae8561045e157c2b18cd7196233fc2138f4f091254b69b3843f29aa02146db85911f1e116478884112a5956f63dc865304a2516ea2d83b8ab771edca0195b9a88219e2ad8c05507bd56a61de82fcaab31ee41db4b4d8ac24aec63f4b3b8ac22c0c2b185611676157c5a68b2d2b5255642138db71f1e3d3c16592fd1d3d516ea2d8870aab3158c2b08b3b0abe2d34a6a9558ab53158c2b08b3b0abe2d349b39559965a109c7a74dbf9b7e36dcaac8d931b060a5c1518d871a5256960328047034e56860888086aa3704b42534dbfaa3636ac6db85b51afa01041f0887f11c256846df95591b2639e418a8d8aab4336dcaac83231b25546ea8d8db6ab1f15842af958eab2f046c61f817b2799564e35193c8ab1f04b4250558987ae4dc2a8dc5b52a3655646c98d83054634a41de81b306420c8c18a8d7d1b7e362c08d869707c2505443c86ed10a20dd41958308aab30a846c14d9d9b3a4ff46c3551b8086360aa6ac55f0ac6531e30b843ea96f15742af87710a8d52be3e085452a71528604282fca84b2e6c2918b92a7ab15fc1f053b38f5e1ce4a574d598b76356234dc69b0e760c2a9c3c7c50e654cfe08d8697028e4e1c1854e7f82624f02568ce7f15a14c662d9958ca62b0ddc1615313901e22a40a384cf092d3e5e04684512b2d3e461638ff89f17161c24c4ee786fa4ee276dd31526613a96245851f1d493b3e1be82c29d771d0428a4ea58a2a13c42288ca29d3718643254e898c32191a726c2dd296d391e30b84429c832cac2688ca49c77)) (q (ReplayFast.packedGroup 6 0x63e047818f165e39166ab82a31c5935dea758466965f107c5284317891e0fac3e9418f8d362944047818f1ca20a8c20f8d76831f161c2168a5119da115c01e808f0b6a4d4c43c88a109e2124c43f88e1062e107c35d86f9031e06ac1518d44831f1be4264855d0abe32dc0c78b2e9bff036c1298db7a93e03ea18bc42d14a233b42c38457007a023c2da935310f22284a0a808f0df213ec70a83171c3933b620f8ced1c4535ae2b085630bae175473193fd1de933b604782a31a952946216869b011e1e443cf872b14a23bec78e8f070dee2d34278958f1e012d362af8cec94a31e7c34d87910e5610b40478b4d14a21be437b8ed91ad60a5c71c4d6b8ac2158c73993fd1bfd2d4e2b085631ce64ff47944b4d811e2d342eb85d519fd2d360478f7f007a16d4ae8887925de3d5c5a6888507921e7c3c8872b0ac2157c52886ff1de235ac6db83d726e20f9c7618271105a2d4c7428dffab4a108a5a9c3e70aba157c3f4891d0996133c2158b53034e108a6dbc08f19fe3cec205829d1aed35ae7bf855d0ac2157c691cf6909e233ac2658ce099ff15842b18e8527fa3cea528ca511eae563c2af8f6909e233b266bc5610abe546a5a6c5610abe161c3488f972a363da2528c03d0b6a15742af95d110fe23846768cf30a461afa216c69b08592936078866b091128de6b284051e5910b6216803d00623c2c48bc4151ac910b67c4958f1ebe1a5404785b31e92023448b8a372bde3c2c22685610abe158c6508ca3192e4d4c247842b085a21e248bc08d079a3e240478f8708a62934ac78f5f0b6615842af8411083e3c2c6b2890f1942328c511891710f129367c4808f0f221e7c3958f6f0dee32a251bc26b1c7d1a6e193869a922f123c3e989171e5a12ac02b8f6f083e359248bc5610ac64ff473b840b00aa3592216d2ef079a10cc3e9882d00a60fac21648c3a5de21e49a948bf807a03043fc888326a5209e30c864485230b74148469b9bd237e4ac995e71bd915ae2db803b26a913ee2788d4c89e71f642fc442d8ba64e0c796440d8d1219121f6d56f29c20f8a0f5c55f0ac64d9a0e4c8851142125c24a8585084e0fba0bfc0df0aba15844618ce681bf15742b08806811f037c0478f1102fe509c6ff417f811e3c4448b81ea812b15742af80918ede151a047c09119fe023a048c5c31c89023e06f95931ec6023c08e81231bfe0c7c75e408f8d360f8443c840d080e3cc406f85612b263d8c1e7855f0ac6023c6648a4d19c203741f587d30122024c04a88be8123157c2b08ce103d605842b18cc9049e348c2a98825113e4fa43bb84670852328a047c69b07c221e42038f3101be564c7b1855d0abe023c04884f309f63e0c7a793410e9e151a048c1eb081a093c06f855d0ac205ec27687211dca1324ac98f631a46154c04884f108c615ac20f88cd1ad605fc3f2409183d6093c450888501be564c7b183cf1a46154c7a795dd1d3e09bc06e8091092e16141fa81c90d32017441341c981be158429186c719d102461e7848d0859023e34d81eb01be15742b0817b09da1c84772808f1bfe060c20f8d6a811f037cac98f630ac61584663848d03d6058451b869b07c221e420684071e62093c26483cf1a46154c2af813b011e016c02b83ed031a20b440986050fca13ec66b408f827607ac2b18561198e058451b869b07c221e4206824f01be15740bd84ed0e421324ac98f63079e348c2a987d3039229440c688130fca024404788bf917e3d3a528d5f71dc9247602f85db07e5103606f855d0ac207ac0bd84ed0e423b94ac98f63079e157c2b18ceb19c6332c528848f091a10b479893fd081a39f414c8d6a885b157c2b183eb07d21f4c4168089085a18142238f4e8d37037cac98f6303d615742b08f750d36338c2558f31123a37fc0c2840b1ad524763cf87910d3615742b081eb1eea54746798733064a037a34dcf7503d615742b0855f099a338434d8ce90a46151c7c1469b83d613342b084d119ce1b1c06fc55d0ac2157c7ca869b123a3c449ac85bf01be3d3c7c78449089a3e0c6db85490a8e077c106874f1bfe01045a68f6307ae4dc49e48ebd0d2257ca5a6c6952b9a4c7a48ec69b0abe158c48e8db726ce3d3c5a68f8f089e33bc7c14b4d8d3624741f28db6923b07acaeb8f4f08a63e3caf78dff122f10546b581852bf1230e2668cf28d371a6c78881eb02f61584650841129811a6e67f869a917f577474f48af849e1ecc2b693ef0e0d11863688707123a245c45888dd08c212d2433c2cb2add1a6e0f5817b0aba158434d86ed279a3dd4403c4d12a391a6e7ca869b0d2a16fca0b93528d37201c7ca85bf26a621fc470887910a2220c0f58d230ac2154c2af8f6307ae4dc475e95e300b31a5c40885bf079222b408d86bd0d76090c0e2869b06160c2429584ff02be22fc461885d10ce2094a9280592965201e7ca85bf26a621fc4708883102221e442883c903d6348c2b0855f169a3d8c1eb93711d7a09c434b92eb1f06563c6ff88ad02361aec12181e30612201c29886bc900f15742b085530abe158c67e8cd902ca54bc06e88af100d4bae7ca887f11c2220c40885bf25d61d3c2b0855f07ae4dc475e855d2b1e152c6ff81df11594bae7ca85610abe0f5c9b88ebd0d2e07ac0bd855d0d6a1bb467084ed2bd52d367ca85bf26a621e445086950932) (q (ReplayFast.packedGroup 6 0x352a34dc76d0c891016105949280cf019c2ce8cff080a102c34d44058ac2157c34a86971b3a4dc4202469b9c5209ac7338cff0b66019c2cd859902fe17c434d8913031e10ac69e8cd717ce367479083cf105a18444608e90922738a46e48e6700ca33fc714869b10a2354414485b300ce16642c7817f05ba3a446e58ef508322d4cac68913107635ac16382c91a7a3cdc082864b1b9b0e740664dcb84d6157c2b183c9105a184421f8f208d3716cc43c890b0d3600fcac68b5308320f8477a4d6b84d6235c34dc5f1031e34f42158e67054220ac6a5406780ce38a46b584050d3637261508d4a9b8b04747294d6b80ce399c032823d0f3e0bfc6b58345051d36fe4288271105a0c2c30293149ad7019c73393cb28fe38a46b5803f0b6e0b4c7338dbf1a7a0b7474882c701164d5441892ed10a20acc2c38d509b7f16dc08d8e6700ca011420a81071dea3ccc0434d6b9cce17c40c7842b105634f234dc0671b9910162b085631b7d05fe2ea84051ad6175c0bf841116a5101634d85d50bae05fc5a98dc90afe15842b1840519fe1c846e593fd1b8a0c6472c4dcb8d3615fc6e485d50bae05fc5a9840519fe1c846e283191d613716acb8b529aa30cac1998eb102360c22202c69b008215fc2c284048d3717542eb817f16a637242bf85850be210ac34d8d2f008633fc202c5f3282905fe2ea85d71b9633fc0bf8d6b1b8a1a6a0bfc17f0baa175c6e58cff0dee13243cf85f10f221cac6e4840508561a6c5a481a71a9b0a8c6a6440582fe17542eb8dcb19fe1bdc264879f0be21e443958dc90ba604ec5a4823d045e06dc1b184051aa105fe3cf84c90be21e446e5872b02fd373673380651b99371637b857f0b0a37126e8c03f028d372e1918dc98bae17546a582a10d35371602194149b7f3ac49fe8e589b3b15842b18e6f27fa3c926bec31f085535469e58e669a9b15842b18d5127fa34e26a5c5610ac63b349fe8e5c9a7b15842b18d9c8d3715842b1869a94a3123c5284d2f8e4239f268cc105010d2e163f8888e969b10ac0c78b4d091e509c6cc4b4d831e123c6df4a519b7e3662415c1a7020a4faa215c18f1afa10ac702848f8aba158c3448a4c8857063c6be8a511b8a09ac5a6842b1c12123c0478b850b6e0f344158881105e1f640c78d7d021a34646ef804308964d4a68cc08f1b8a16dc5c2855d0ac610446f984890dee19ac2fc442b9b8a023c150842a97cf157c2b1809f088d2d3630386091bd257746e54a5183d637a2526c10d0911123e2b0855f0d2a1a5c6f695891ba10fae12993ac87b709bc2d89582831f063ca6a83db07d637121edc48f07d6063caee808f1c22293471f83db2bae388a1edc45b0c120b2c04585b1079200f41ed8e512b1e38cc4998879110621f445087f911ea0c7c06086411c2a14ac6a64a4dabba384430482cb0b62575c711803d1163116445848f78c5217e2458d3430e9e576a258c0f109110f6e1e488f707b5123e72583eb831e023c52883eb1c0a12c4247958f1ecd12c62b085630bae1754258448f916216dc135855f0ac6123c302843e916357745a688310ad5123e1e7882d0d3a1a5475f831f1f350fae68c818f2bba29445a6808f1162123c2b18561170a37b414b8dc927fa378c304808b007616dc13582a31a5e0fac22c84151bbd123eaf0818e891b569c9a943eb879e15842af856317ce2f845f2848f07d612349dd48b19a32063caee8a51169a00ec04785b70abe158c21f859111624cc4304855d0ac620e441a87f711ea30cc526863e91631164a1482a305420a5c4584d23877a0bea68cc18f2bba372caee808f05423a1c15182971a7a569472a4ced80ca56825a6c2cd058e3a82528d4d5031d13ce279887a903f091440f48b19a963b24ad28e6289633cdc9fe8e80831f12c40c7855d0abe5702379c61905851a6e2eb85d50c1738349fe8e2889eb09543dd83b924be4fea258c18f096237a2259c39705f912c62588ddf007a023c2da844d26a621f447a88830ff202342ae855f0ac615242a394b703be1d3c70280bd0c0e293431d44b1812a12c422994b71c0912c611e822f082a10440db8df3011e1e442ae85610f3e382439586f7258910ae1918dd8831f02b4047822f046e1a6c0c78df91bd2084c5a68a511c1237e46ef80ad045e08dc10984c9085637e4228855f194510ae5c285b3007a574443f88e110f222141e68d190ac2154c2af84f109ea37b41eb93711ba209c434b955f0dde1bcc416860b0856237c4588ced096212cc02e83f299db15742b0856319aa14945c54b858ac2158c2eb85d51b924ff46f14a519c1237e404787910aba1e7c5284b4d9c12023c3c8855d0f3e1044528cdf30e561bdc5a68cf30a4a2e62216cb850a4a32fa0c7c69b085a063c5288ced082211443c8879f0e5632a2676c42d0d36063c528958f082215742b0855f19da348c7bf4ced811e1e6437b8ea51eb929460478f5719da294437c86f71da23d1473ec1ab279933b63c8879f08221caa528ca5108223d12528d58f1e7e158420095991e41063e216869b011e2944ac78ced079216d401e8457031e39f479f8f570d2a4d4c43c8ebd105a09ac7164ebd8ac2158c2eb85d51cd64ff47904e7d811e16d4ac78e7d08ae00f44618f96831f2944047958f031e39f673e841f1ab93a7e40981909cfb563c597c2a31c65) (ReplayFast.packedGroup 6 0x158c2f8840d2b26078c06f8dab1eba063c01c813b012a084c7b781e707ca07ac7a295dd0882535474b80891ef609bc165845b01822dfc5bc83170fe507ae278845116fd037eac981eb01be02547af40df83d6019c0f180df081a05fc2f884ab0b191bc61918ede8b1b08f42b0822f046e0254a13842b04261bc42c68415036e35940c28aea8de310ac11e8561045e10540db8d65030a2cb22c6cdaf007202d448b8057030a0fd45c2807a83d7019c0f180df0aba158411782370abe147c0f584ab284e084c1f2858d195e14a467e458d8ac2157c55743e58aba15842af8b7d173a14845cf41eb8a3e078c06f9593081a08bc11b85f11b4a063c09d8213082a04ec11e822f036e35740c28b4283c755ec06fc40d00ce0f2c0bf855f0ac617c469785b501be063c2158b4d2b1e078c0f58dab1c723dec7ae8eb704d6010c34e83e5105a21e49a9844b26ce3d121f2c6050c0e2f9c7a241eb83c617c406f842b2b1e063c69785b500ce07ac6c58da51b061a7409184ab008635020f5c1e30be2037c215958f081a019c5a68d2f0b6a0f941e583e702fe108c0f5858d04d6010c1f0887910560a847698ed11d4e3bac3038e748b1b0f2c70a8e331c9638b413884ab0d3a048c303858c89ff12acab341e38be235f406fc1e301be34bc2da840d09fe503c75b44ff81be34bc20685b52ba633bc7ae41e381be0f9439a806500ea34bc20680670b6a01041f0887f116e220c4088879110a04ec08886f10956078c26c86ff09fe0c64ac9940f1d6513fe11e822f03723b4c043801718f1078e697804100ce16d41f088831022037c255814b095a132c697840d00ce16d402083e110f61f640bf85f90f6e037c39a8879110a04ec2af824903c6087402d88e908c6036c27f8525158913fe2b786fd119a22ec27e41e3849201d409d855303c615bc46688d31176200407d86fd038a13fc3bf87e48dfb08f4117855f14fe2b5c0dc837306962c6455841e38a4a154c2af9593158a34740f146f18276019c0bf85610abe0fd426b84d50016017402d86fd0de21bfc0a18249154e2abe297852519592a9e11e8561045e2c642b788d111a62174400833101f629f45538aaf19c70d9c0dc4c798ac2157c35184a681bf0f9439a85610abe05ec06f86a3094e005c67640df9a5e10342da804107c221ec3ec80df18f205fc2fc835f06463b6263cc66b18f21cd206fc7351a5e16d402083e110f61f640bf80df099e17e43358c798aba158c088848881bf34e469780670b6a01041f0887b0fb2060443c888502fe0fbc1fa805b0b6a05fc2ae85610abe037c6708ce30bf21edc329856f119a226463c84669a731cd469785b500820f8443f88b70ac2157c06f8d3909a6570c6704d398a3e05ec09d83e500ce15741178237099a12ac57395911b491cd6206806707ce1cd2697ce23054234ba69ac17b010d2cbea128b94881b10342088b2f1a5f0c8c7644b2f85420a9471184191a6922c69d08148881b10341508b2f116216d42f88d83031e00e408e83e1110620440a4855d0abe077cae28d2e881b0c8c2064d2f9b06079c71f440d9c3a17c44588d93031e00e42da83e1110620ec43c92ed07ca0a8c6a28065081a4cc4775440d8b961db4206826b0b32185c30c934d1da23a1c16982c71205335e30c869a965f564c66b83231da522c6ac988b1165e335e1508e32965f22c41f29593165e3b4c66b8d5c95cf01145734d198f665182458c5f1116234bc21587210aba158470985b519df047461f4cd7808a06cc573c0651a3122c657382a1054a22c2573ce1d0546107c6a2491385ba0af2458c41f1a690f962f883e50856383419082a11cb90f965738cef1cc616d461f88b11d0a0f94739817b279a1c8472e82a11c1922c66778e63116216d41f0887f11c2335c7378ae707ca39cc34a8c3f0d7605ec4894cff89e23e2c7cb4cef87ca10447394cd787ca39cc66b84111cc5335e2b08ae707ca39cc2ae85b51162564c9e48e850d22505461f86ed1c252b9e2b0855f023a046c73795891cb122c60218e0c8c1700041f043e587ca398c2da88b11cd6019c2b0855f15ce361c3058e7708924c9443f88e119ae39bc25584f119c1335e2b0855f19ad2b9e1f28e630b6a019c2f888b11cd615842af818f007257b4226887f11c22b9c7378cd787ae4dc4ac98e591cf23a12573c4ab1941182e1f28e630b6a019c1f385f10992108c0bf855d0abe158c08384890a9219ac0ef820d085601041f0888310f620443ec85f90c16037cac98143023a39ba1f2ccd71b0e0f946778e7687cb335c6c3804d116239ac1f28e81089e13243c8879f0be24b8c2e78ae699af132411e822f046e17c4056818f0276335c73b8213082a079c69c81b7030a2ba266bccd7296e3a0266bc8b11cd6114c04a84c90f221e7c2f88ae78e56182c65448b18be22b9ca6a8e810b62575c458458d8b1a125a458d5dd1caa5354740860903d6361c165818f007222c47314ae78be207ac6c3818f1cee577472a8ae71cc616d402083e103d6220c6c387f908ae079cab782c71c192b9e09d8e77099208f42ae822f046e157c0f58d870426079c20a8d39036e06145768ae70a422bba5a9c26b11ae4e2c481460b9d0a1bdc739406780ce15842b1860a92271bb49e6406780ce35320f1c24503ce078c414406780ce102c71482a10646))))) (q (q (q (ReplayFast.packedGroup 6 0x3e467d98f911fb542261649088a8ab1e3c3ce8b40a1cf439c0c1916ca84b4b440de507980ae015483c51cf80ae01548e754158d5e1292975c6af25d54fe63b78328a7eb1824165808b299602fa9f7c5bb037d49de7f682c91f99317e8f382c922c9037e4e78f4f18be50ac4398871104223ec06f4ae5a4ee2b92598c35d16610d3e1a78afaa7d31e5c3c795ca9e2311ec78853e38f6e56e29e6c52519454f260e18d369bb30d3c6ec8b08a75b499416691709c271edc9d640df9c262e6465f80b901bd384e7098ca50c9e4eee31b93a896ef2fb42688afc95cb2b945bb47058f6a1c141dc53ad8c6e529a649cc75192618dc5ee4c5fa4ee317c3da83baa7531ee433b4e7d9cfa510433a538b8f6e529a7a7cc871e9e2c8a92fc2550f7615c492f9464a7071ee4339537b8f1e1e749b8c6c70e59339e67384cd16912d06363872e900f201c5a08b44a6b307741205343858e465262fd27728ca51ac6874c2198be0ab4610534187a60f44211527795ca09341238aee98d753ec9bd94b281bf2e9406f8c6aa4e708c411c80ab25a142a630d846d087d247e129891e926b42a4939893508b6115c93b491f816a14bca2a4705923e1c12737c1611cde545298ac54128e546363da918ca61f09542b8530d89da108a07ac0f50add4bee1028268a5d704dc25252cf8a7e1dca962c15327890fde02f83f6a5671eaca7a4ad182f62b42761c55b1d8546363d48c90a22f499485084592489409e3dc83b89a0b04b40ab4b4f9a0a409c5a78b54a04f13442678d00969f132c5a74fbd889a445a7cdc6331a5d3e563d987b519192b9612a8249049e2b9261dc6d118753e3e132857c9f07163c7c14b77964a090c5bb4f8ba75217942114f838b2219a27bfc5330a5632da788c59d1e213dee30d84429eeb026c04c82409ed318741604f67814a09027b1c4e110c13ca69688f2900592d062658b409ebb004c00e80ce9eaf00940ab4f4f89a2320a79fc1c504493cee30e82be9e6f018c0bc4f319e6254ca799c27d2a653cc6a7b95169e53053c0da431186c60c42792c0d917613c861a2834302e64d3278ec407098d273e4e78bfe9e23168c3344f078c261912780c27304ee0d0a77ad3ef0e093bc62ee86029dd721cc41093f89dcb184c3234edb803600a40674ed3a4ba490422c909c9da3012c0ab4e5f87ae0f4c25f434f9cbe0d3a739c27707ae1abc2d649cf9ce62c024b3c96712d216b23bac9cd139e16b2384c16b06d64efa188c31129291c1638487750e093b263d68ec89d9b07441094ec98a5a15a2761c4271aed3afe22d90ac9d2f131474b84be9b930d746e44ebd8a8651ca75bc7b30ae13ace0bb83489d634fd42b74ea786d21cb2752c38b06260ca23c4c3a70db21e24a9940e984b203a22c4c58903213a8629884f492031ec44804e9782e21292748c15f29493a1e12494589d0b146c28a81d52781217e3d9885e896b1b4425a485f849e217a740c7b70ae139f63db856890bf5494268885e9cf3133467243578da60d5c3834e75980a14b45f14e7389a2300a737d30d032139ae96090a3212e112c84c4e678ea22372731d03f205e114c7d84b53a03e3fbc8138b531f790fde2ed83f69cbb112c1f148199032064272cc177068d03d696a80f4980f301c6044823a546435c2269288842b071441194f883e70df419441f183e208540f94e5582364a1a729c00126a534166878b5b099a3412728c06d051d383604d8e0c9c7345fc837844d231938ce6538635195532c666184cb196138b67098cf69c53076c1c44d8b9b1646348bf8449233d388e038934c9c0b01b47024e1d9b4a54e40664e15990a36746784e13968e13446784d1989a23462708c4d11819383e3d9824f09a215c23c9c0130f252c0e58284cb1605301e26884cf180d30265848c0f099a30226f4c0131bd138360fd80c69c13112c4874e05866a0a3a6f9c45308cd37b626794769b3b09546ce4de9813607ec0674de390ba54ca6efc31b265d37661a88af69b970e0c1614dc9849a13446ce4da5842203326cec7bb29864aea6c9c6f92565362e6c5917b089e45da6c5c44b08aa4622480c6710e0e24644804d879b0e45dc22990609b0f116422590649b0702740654d7dab6605226b5d28d254e113486d4d5d8d2e4e4a6a8c11b0129353600e82c0839b073409c4d4b80763b6a6a3c03b1a8d3516ac98e7e8327093c0c94d41848a4f8a472c2cb11c934f62d995ac9a7300f4ac54d2f8a465462692c2492a6134761b1950c995b554c9874c7987624bea3bfc2490efd1a6e2e5869a97cf00f4af64b9d8b6a50725c2c03d2ba12dfe12894ba969b170c56b4ab185962ac25a1c0431a492cb612394749633098ca544933879224ca498c3c91261240e137890291af09ac46b4aeb8abe4b3a56bc04326a52b162e195a29563022c557c60905652a9e2df83e094ff140c222497f8dd253c24bec5dd0bbe1e9a103c5e31c1d042e01280170216081c0644917846208a410948e980d60902072c25901ca0902074c56301d209023bfc5250ad91cd64be897f0b591bf61238251049a29d2352c7bb1631163631a87ab0ced11a606d865308d1099e13387cf0af9103635286cc87cb029c2848444862f027416141eb8f7a1caa0f1c0791531037e12394588183036ca439458812b1a5c184406780ce0f2c11782370abe) (ReplayFast.packedGroup 6 0x2dd42928c80a2930644a2483b48bcf01942f350f58a6a231e463887ca1df14a42978cea81bf044406f508983ce052400680bca0fb16fc02094130d7d284651784f51421037e34080dea0f342249024e559caa2d4a823c35b16ad40a63f7938292031b4c2fb8900a01755dcad94ff9a6b2409a73cce79168d19de3db94430ced3fa61ba8d3b09d93996303860923d539568a082cb20bd1fbea28913e8d972f4c1a68bc081c73ec414d8fa081bf39543f7839901c604343a780f109063fa4a5482f51cca0b4c06f9019083a104c77885af0d963fe48058fdd1f3e3f3c7ea84590df632a27fcc299053e4dcc8949059006e504206fc2d31fd2406420e841308123bc42d786cb021e037c0bd8ff926e646e41ef845920ea0a5482f40df8f1e1e5c3b9851f07260e7406f500b85263f7c48a8fa09ff33f347d289151fd93fa69bd841d28a9399617082f49cab1fbc07194a91a7339548b98d391fb5395672a8d3905263fa272ad01b052a471269cc29f053244ea5a9d17321460b1c8fa47efa7523994071940b069604343a780f10fde177499d841308124fbc1cc831506424af45a994a905ea0b4c69c8e551f923e7ca088fce9cab3fe4814900b27ea2ac422c884321ca39548a95029a5b653848304ff9a0fa45e4a0891489a734af49aa883110724bb44408ff920522ac469c8feea0530f847d34ff9852a3fe48779079208e06143f14ff9a0fa2ac48d54b53821a4af407193ef0bba17c43a780f1211244fca548b530dda180c3fb8ff90596402e8a194e121bd3fe696e94e125b51fde16694048fdf04340718e652816120c9f4851f06961e74a5b8ff90fde52a41cc87f6992740dc7f182971fa91fdea6082f505a651847ec85f719261a9460747ef873239947fc879d281652dc086848301e252a4a4382f505a61fdca2984012b0644c40188ab110861fbc03d817b06ea25fc6039197053a44d27fcc10d227e52a4a284e65a752038ca05810d01e2469c2ee933b0826102418a8321257a52a48eb90f51ff23f0c82190291fb6402c7f48fb31f2209bc04588d702360f2c02f8e64a1eb51d414a91df239a43d42e094e0a7530b849d45475a2fe43ac8d285bf29c1502e208841d2816529c17082d3021a1d3c07894a90fee51847ec8f9f1f923f3c2d8803d28215186ac4891529951fdea43945128a6560c018808b1562210c3fb80bf08b245f414e912ea8a70a54151891520fd5146a4395670596560aa08c45927e9502e20e91a6a7530e4c79d51a781c652a49c150ef852a245487791a7030a046c6a3513fa75251d25a9d40b05960b3489f90df16a6453aa05d40525b641c45a9905ca80b0a54a304ff3922a3fca83ed07d052a41a2844d08922920b2c8344b5382361a5c5a951d7a072475c14a9198a7530b2c1668fc8a40b481486882c723314e0e9c191db23420a5481f5383a7063f6c14b8fe8a7070a8ca9c5359a8a64e0a7c1d3a928d539fe9d483b486932f5c27a8bfe81c711ec7728f832952044c2e683490b8a1e7436581eb05d6039c2ca859307261dc41ce901908461e74a5d8f8b1cfe007403780e326b14ea6a2993a8a273025cac04b53a50e502c35c47a58f6e510c339434988f610742088ee51f060d24376937b09be0b9477285931f06039c0898e7f06423b947c182e105a61b2c086874f257a1dc43d28b5321523d8ea028e4696a756cc5a98fcf1fa61124a0847a59dca3e0c17094870d9616bc3cb8771062a1e94abb82312b321464ad19139215251421a4c41d29524064190847b1dca3e0c241841d080e104417094a90226039c16986cb0b2604343ce95a706923d8c0cf8e7f0ee20c5407190a92b6656b45a9d58d16a556ce7f28fd7052e40eaad6cfdd1f9e3e7c7db89051f95569e772810d08224af423d8483083a101c0898f8301ce164c3ce83491ec6067c73f87a59dca3e0c17094a902261b2c2d78771062a038c85494872aee5664ad194512271038e3d287970a2a038c7234e7f8f4a1e8c73f43499dca3e0ca5482eb0f3a0dd4ad383150691569e1ba817709d9568eacb82952ace472c22b8ac4ab330a74151913d21ba41648978905225555deabb829505464762acbd06d052a41faac9c29f052a471aa08cf9f1fba3f3c01e85bf28224d4aac8c2992279563e2e68ee4ab1b562416394caab133e8414b8fb0ab0741b414e9058aaef467414e9136aacf521c14a82a3058e41fa8dcc05500ae46e25a9cd7916a5554e2df91a2a267462c14e9132aa7344ec14e91a0a263015402b9130aa630d6cabb552f806e35723f1c03500f61f8c9aa54f78b6e4ae2a5dc3212a9652ea80cd51d1fce3f647e3829b1f993f9e80c82a105263f9a80cd4f720315476a8e82a505320a7c89c551da38644b414e9170a3870a8c14a91c2aa3316ec2da91a0aa2b16dc2de85c32511179e2f3934caa1b179c172934c9cab203c72a54f7852e3f82a7ac03727254d663d287a3003e01bc9ac54f1a38a0b248d454eb8d2e1af2a70c3e111061fc40c2807b001630fa68dc0171a35532e7fb82971fbd5146137829d00aa462c8be90e923220f3404b83e1023a5142382c5f70e09530e80a916d052a46faa60cbdb0d4a3032a5dc375062a3acaa5bc6c703d552a617294a787320bd2a43d487053a0a8c8945487a29a0a548d654759f460b247cf5461859241ca904c2c72411)) (q (ReplayFast.packedGroup 6 0xec04a841908c21164a6a8f8688c3538c48744198ac600ec04a96090aba03c43468488882f05fc7c485c11b5e00ec04a960908263c2c226890f110620ec6c74403895655a20bfcdaf00760254b048295053e105a04ac4031aca05fc04a44179cee3b7c2f1868d2675100e04a84210806019a185c09d268905fe14f86f0812b025474c82c9058e583204acf892c0a1704aee8f491bf2580c04a8daf059a02347c3861906163c2c5f3887910fe2144470817f0d7a24bc3a78e772c16100e14b808e8617186401f96032bba3d241e6960504d615842b1830b1216100c73b93fd125e3934796817f003a215c10387e1011e015c98c8d6508323dba201c2970826023a185d5dd1e920f3442887d302fe24bc73b805f00aa28da0bfc37706fa0c2c75c40959f1237e4b0195dd1e920f34b0285c1013a02542018eb9082e21446df830b02fe0ddc4898e76882f105c23088c11ced105e40496030b32118473b82dd28fe359494382a31ede105c0474461852e0a54047841b1ac9100e04e803f2bba3d241e696050b8209acae9837d1ebe0b0c15e860505ba39dc0bf882d10124c7c0ef82952c1d05fe0bf85db011e100c7964095813a02b47c48df9007e580caee8f49079a58142e0826b1a4215742a985631e16025475c95d306fa3d7c37982c3057a3e1c302844b07c60b7443c888310fe39dc450882d102223842eb849709324c7c6e886bd0d76058426784f91a320a4c3d48461199502566fc8f89007e580caee8f492c0a1e643c88d171f0e1dcc22583e310f2220c4288811012a0c2c4568dd106a60ddc0ef95e51dbd345e01f85c10de60ddc68b830a9bf3584c0478df90b8a1864ac24df99bf23e1c1669610ac2737e42f8818f2c2336bc04e820b021a524ab07d1091ac958366d7848f1f0d582e2e286850c89580e08e811b2c05582604782a3052e35940338f892c0a550c37b8d791ede106478556079bf2063c4158daeac0b1a5c34a96039d72574c7af5601864e0c8c0dc55ff863a4cba0eac1d903a9571e02295c6abfb05b4496c257036d1d5e4968756abf71f143df86cc925b24b443a83baabf31b7c26f938cabef171c36655e387aa172caf141d583aa00b2afac371037557ce3a0851ca933076ca4c47438e861d1c2d655f19d060fc2a1ac5bf286957b637693b49eaf00547ab55eb8c663c52af4c55b0aaa332aaf3c2dd0bd9000e2ad85570005578e30b85ac918700f446195acabc31aec45a890cabb7156c2ab80970c2210da66cc55b0aae15642aa8cfd07f23362ae8c5990c8d515eadf94570a6957363e286df0e552cee00f8156838f012c0e3443196760f82001c889110a225443c843100064d4a59dcb3b09a556b62ad85572b5914d62ab85550a6950d61f094352b97155c2ac95c98d2a124aae3c09f005914d63a98534ab8b22141f855c38ab215540c284d52b32228445955c1916e222aadfc55b0aae181c21755958ab61564aca55b3916e1352ad6c08d0861569e02083dd286a5662ad1c1e70a6d56662ab8559023a1252ac7c43128af4bbc46242b580ae0fc20e3c20b28ad024e9768093056a071c3e9407d80fa4efaac6c607086956062719452aaef1f1c9eb484f81c2213aab3c3af0dc21e9a452c24b00f2229270cc0a91c310ac600b82b0aacb006401380caaa9b1b9426254fd870a53f2a73c1c32966539caa655438b825592355c6ab0d4e1e9aa9cc5e3051d54d6350869f0f4d50f612280b303dd3b66070943c9dab3b6476a82409253196413e892883db07b440e886d0769546636e86db0b5951261ac9448a9c315049eb547984a251e2a60c36b290552ee3009386a953094403c9479aa8603eaa24c0792a2e512495d44b582c2133c25a53578bf651e239ec7410e7a1e5426f81eb0d8a3a5c1fd9356a91b1edca9a54798bfe4d5aa3ac7bd0ee551861828e35052e3dc2a2ac27d0661514e36f84c48a774c84463853a87db11641f654518bd21e9aa21d3ab0425073e0a8814d0762500412081cf2955504e13982e8a82309447c1540b84a20eea427c659298a213c16d5405aa8603e29fac16b03694fbe4408b4c81e70944a3c80f2893f1a8c24f53e98ca63e0a9f1c65302954ea62c785990c891c161ad8704a6f709140598214a6b3187c21f53418c2a1912427c89d109d019e033808e82971ee4a4683b6828b052c002814490d317142cc86150e26180a39cc7b72b7d19c621386530f5618cc29387390ce2241c434889d0a020874233531388da4bf296ec5b517cd4b6e33e958ea4ff170ca8c52098c4e4fba8c6c7b323193e563d88f949d7b00dc55343118dc60c4272cc7411d79388e3748e588bdb17b47114d778ab635da902c11d2625212e1d4884a86770ec419d415b82be056a7c5d3411f1531161ac8bd2986f311461b8c74988b0d341ad8c44986f0d5461b4e81a7c63a023efc7df24b5302660482a1053644d2604d19705264752603c35906b62d22581cc09180e2c0a673d20519ce31d2902c35b06be2c7a8fac2cd2281471e3d9856ca37349fc866844d253144de14d82a1226d32e68e3829722e910b62168cb8a3574704930829722dd339e1ac8b34900f201c6738cf2a2872c045ff84cd17f935fe6bf8bc2a10b421416682cb2285421684282c920c10a9e153883d10dd469e30d843ea2f3468490490d69cf339e46784c819906) (q (ReplayFast.packedGroup 6 0x10047ff82a322a912662098401244d0f3e34a85d50b7212ac37b8497114622843ec890b1c75050e20a90088023061408e83cf0072015c25584990b1616141fa888f10221fc40088143015e01ea24cc185023a00e402b84ab092e1264455462b8fc620e405a880f0289100e229845b0c56100c00b8115004a4b8c2c885c90d321ca40c28d4722ba29fc8ab472988221ca234cc403002e4b8c2e4862b08221a62394c7292465100e20884030c56104c34cc4010d3248cc917915f030a04746a346998d3200e40c282a322aa456402b84ab2ad20474447849990221fc40a180b500f5100e24c84030c56114c307879a893318ac22d84989067206430782a322b9206615191568f37455c20982a3245112668ae8413054648d2201c62b08061264394c4110d330a8c8ad44998826104491944038b264b8c00a85a10d2218ac229845b0806104c20092352452489c53f8443088a015c917845f09de047425595f10931100e315859325c600542d0869108a6116c151915d22ae111420084ef22aa100c53f91588807047424c8e83080518ae229845b082a3f2c80390010826100420890091ffe40142ea87290b9e4b7c00a80170dde400c08e84ab0c561a442d084970886228c22f888707dd18ae22d90070ede1b34376933110661f6441c88b91062228444285d5079616f413584532002116c80385f90c5619bc41686910c1e400c08e84ab276e1a646a583ef092a134c12181e111791ca67e585bd201a4cc437b8837106623843ec8e2f0d7d1bbe351860f8a0612921d0c5c70b9248920e3c0db048e0e8c2ad90272b7a21cc79f81c6847f1b84a6041c790e223ec439889d10061ee4128952b0ca6036c2d8846701f2181c05980af0c824b84ac6415da8ce03da08fd461023e104c13f411f87b205740e38327023d071e71a8edf1eee55d474982c70b86010c9aa8839110205745f3876d0b9634c47a0415d9c6a057476f8f770b863df411f8eb5008655d474982c726aa20e44408b851ed61dc441b88e1101e20c4045869707920c141368d1f0742550c5f386bd1e821ea430b960b1ee2396c2eb8d3d12621bbc190882d1bde1834307811b115a051c46f81e502b620620aece350086170c76f8f7707b2369c08f815d038e3dac7a087290892567a11fc31b2afe3d6418e8f7d0d2a0f643cd80431dbe3ddc11d823f045a08d41d783ab1bde55d418a8e931daa0b1c48d8d2b2a85123601e84590b76123276fcedf1d2655e46d38933110620ec9988e349dbf3bf476f8459089611546d38f411ed63c0e025809f041a56aa77ecefd08b23b7a77ec3d9023d3bde2d084a49dbf38d41648ac49d8b1aa41894d258f5656ba36bc0b91a6d1b5643185310e76070ca5994910eb64db469286d50dae239275cc695023a55ca755c5e31c570b8c9a644bd897a0ffa1bfc37f062503f616e8e2b118103de07b821701f93a66116823b036d39de3d781c50a5634da712c0db0d5922f629084270ade22f42804b1d87322c7453d839715d239dc5a28e25168e2d2c1768b0d01b2541c5954e779c4a12045a34e2596022c7453d839715d202cc1cc8b4b0f5618d4a238b451c4a4ce423b89072a562ce2726c40708e938fe9d493b4963b0e645a58e2505d62c3458082f1168e1eac32a863504422c72712c3971c4a2ba258ec38b163938962998b2a9a9b0a2c14485991a99387e34486489bf30af40508f669bb70d6c95d4dd9a93a03ea6d7c3611c45363e1b78d658d8e1cc2690c3691a331b8439949778caa1edcadc948c92eb25dc4ba802c9a2f0f44489828089f316942cb864a869f13e41a74d158b8616dc9224bbd8b6a554a5dac6370c7233e25d5d511182618e468a4aa5965632842678ca8946f16642c88602936716742ca8602935f167c2cb86029227168c2ca8642921f09d4a094857a6364b322f6c97f0bda388a378c6e106890c063709482855f42148fd917f058e42ca140c573126909fe4878e1f060a56d470f83b1075600ec13f933126aa3c4ca318e2484ff0abc755827f02361bc46ed427f9062387c01d8ef7075e0a044d983b117560c14136827f0fa50a061578eab10ae387c18283b106020cb476283210646376c08f8f19007e3bdc46b8831050209f44d74281860a09b414087d2855f567451b83af075a55f477e811d0f36387c182823b0f420ec41d582af052e0bcc17a8f03090e130c7868685178e244c5e24a37875e0eb4abe8efd023a1e6c70f830504761e841d883ab055e0a5c13e82f305ea3c0c24384c31e1a1a145db8bb512273c4c2668d4690af0c141d683b1122628dc08f8857154928de4898305075a0ec4552830510ae1e6c755832d06423b12489c3ad075e2ef4487c8570de2047a42bce1f015a0b3499595751e251bc670f8305064256da2a9c3b10756507a27cc3b31bb111861268251150110665bd8cab0a62329220bc09f268905fe05983de812b38fc0bf8095011e58241518297054200fc6b28e772c0e3b7a0bfc46102fe02542e184171aca106433584f90aa6243c43e829511ea39dc3428f871ae618fc74c86051181154e2af856326ce3d24341844b1f0d13e602180952c1110660bf855d0ac6293220bc043012a105a0bfc0951b5e00ec0bf8d65082f1084b04417f9b5e05fc7c484171e9200ec04a9609083211862098f0a8833577474c808b0b82) (ReplayFast.packedGroup 6 0x175422d922108a6486c28480a707ca3864220859923c6049622f847908f60fbc447884515620b4ca3f91b10536049216bc459028610ec13f8eaf08b64884229921b0a0611bc09882d71dee0f9216bc14308b2114c90d845b24423abc13f843b0a0611bc09882d51ffa09049e882d7088a10fc00a847b010e05b425042d788b2050c13f843b05aa3ff475784532436116c910850308de090409890a91c32102c20f85990b42187c253897f09764f2c3d382e902221a3c1e182fa85ab11640a180bb0d4d034642b93fc817711640a1845b2442114c90d8421083a10247fe921f2432015c05d862301524bf470c8a7f08be13bc90e84ab07e2222c97395c9028611642108ffd08a6486c22d9221017602a497e84790e524c4c1d088df236102ee0a1845908423ff422d922108a6486c8f1868d017603c406891b105aa140c854846f05d20bec1de8299241d0b560a18459081248648f180d12362176c05d80f10d1a10847fe8057083a487c90e84ab07ea223c4228ab105320b4c092cd23241d034622c81430d1a022c137840924320f2c2108ffd00ae00c420e921f087609fc757845b2442114c90d80d11086223445487e1022a049417282d509de140c283921d074212acae442d58bc61a34204921908423ff402b841d243e0b5498e8e51003a1104222845f0b4228dc1f894530956129c90e42d59d5e09fc346812505ca0b8c2108ffd05aa4c04907829f22a50b5612080a707ca1ca451b87130de104962f192f1269a007403680690e52090428483e5215228dcab387250de1034605d80f10d1a20cc17b40bb8c12022c165826f028611642049219079610847fe80570062107490f8ea908b64884229921b01a21f9c3f592ed110a024c3e987f51562375408a80bb05a60ddc0ef8125236220bc2f192f108da0fc44bf8f2109561b8c47b921c824b24743f482d505ae531425684ab1aee226c0f2812488db10ec22c814304fe3abc22d922108a6486c2f19301103212449a640d188b2050c3468409243210847fe80570062107490f843b04fe3abc22d922108a6486c03d818b241e454c14a91b12602034451b83e5048201a475540d1828611642108ffd083a487c204921900ae00c403d818b241e454c14a91b10e4a03449768831266103462f1845902861a34757845b2442114c90d883310324bc4394956708da0342248c069048214240ee443b88b2050c21d88bd236201947fe8491243e1074353d2230546454a248c4910876050c22c88bd2362019403884c90846044c22d92210aee48647fe88ad0912117c00f80530452114c90d92ed110a20cc1f882fb25e212a425583c5068a487435388f78a06129a248c8310286116424843a184fe3abc91283a126224fb245ec459028622f490c840b081223dc7fe48bd84f610ec22c81430226116c9108577045608a41f3807308420204911829b241e0f1410482688b17110428188bd243910ee0a1845908763ff42c591b10842488c472c29722a522f62d8800f244a0a6c191920e8b17050c22c811304fe3abc22d922108a6486c2c588e5269a11e43478599278e141c21f458b8286116441992ed106212469989152887711640a1811308b648842bb8453243622f4244845f08d6486402b843b002a005c2c591b111ca20cc421888d09220fc491184a9083a487c255921d0a06577c53f48e591ca0a222c5c14300ea02b42c580508877050c22c88df087523de14e922291bf0a548a9443b82861164229921b0226116c9108577117a1224235921900ae117c8d8843b05120a3c41985d3108622341f9443b82861164229921b0226116c9108577117a122423592192362015c11488df08762396114934d05f617ac1e28344887709cc0a1845908a6486c235921900ae0f2c236845f00620f5413f8eaf05ba20cc8f1884304de022c44687e11bea0fc408a9223005a107421d921f0956487425385930d561a9c9f687250689237e0a1845908a6486c089845b244215dc244846b2432117c254932f07e20f1444782fb108a20ca45ec07508b2050c13f8eaf08b64884229921b0d1a1a0423c868f244622b490c8407053a46c49fe931d0dd24c6c3d3850326b122b60a184590d1a488c14e84590286116c910868d244616c4229921b08f24bf48f185d50c1201d41f38423059619ac2bb88ad11ce23cc2fc863d054a1bb43a7920f0a8e06c41e285031fd122b69768885105e37d2248c88d0baa0f2c2d8845b08b2050c9108453243600c402b8df52ad2117c42792fd0882478c281826f0116239490e84910fc120be22984590286486c22f884f25fa20ba419c14308b20b4c16e882f9562478a40cc45308b2050c90d801d01524d348f1879b85a62ac2394c61f0a0e111234cc6ab094916e6ad9888a88df028c23784408b17050c22c804722a60a547fe44998a0e4d62201c50903f215220a1c453082610540a19229103240020a1c4150826100c0a191011f720a8c870414388221054209849908a6116ca13804f028648dc8039235246216e4007922d025a4b8c2c988328287509c20994290b5e164c4f1858b22be050c14f83212425162e2088415082612642c586990e52401234cc00f22c60f3e151900c801f12ac2ea83cb0dee1a541e7800f00160fd44458885110e2384473882f11ee1ad22c5d1590546400a24cc499082a)))) (q (q (ReplayFast.packedGroup 6 0x28e45c9847b13ca2554aa7845316fd38be1e983d507ae4a5c25592908a03120c4aa44fda4de12ac93544658a0213f43bd84ab08c938661e983d71a7627d2708d17523ee0b1c8524d2387a60f5c6914e09846e1e9a27dc0430b8613ea60bc2cd213913ee2248c1709f537be34482fc9a8f1b841a14b418ab2155c24d4a6d84d600ec04694be9457244c4dfd29d137e49c422990ac93a746e44e9927108a242b24dfc44b137d276e088830093a7112422b90be937f116485f463f8c0e112c31f49b19cd22ac24ccc5bb1c11262e9a583e092ef1e543c5872e914f1ef45a0430187a60f4421185f10d1a0c04453494182d60daca0348a793a6169c2ca80290b460f442ce801b07aa191c4dd88a7172603044df87b90ca619e448388d51006227498787750906032c4a0929d04a2036c07c845328d1229e4dd85950b46191c4e985a707a216741ea89b10caa229c241810d0eea24d43db851f14d9229e4d889bb0b2a168c32389d30b4e00a41e8859d00360f540658941126a4a744bb89990eea276c23b85451456262a180c3d307a2108c34685950052168c00d83010c8e351c16088a720f1351e06083b31726165434685a30c8e17c41e883d505fa120c0868935144228bc51982550f765172695c2fd05ee0ecc06049ef89e2395a180cd2b07a60f44211868d1a8e41e401485a30582030416e851f1bde120c4d991d7060218dc9ef8a6a86030ecc508834b069a4ef418089ee9bdf00a42d18d2b1a8e41e416080c11b270ecc17e4d478b2a168c3234d2b8052006c4534d25816e03da533c3d507ae57ca524c25301f126b612995030add266e29f8d30818303041758a16933318d431989ba91ff1ec447f49958c6a4e2a47fc0db0ca617dca1c40c1942e0e6450b80c11332147c5c98a45133626b417689ab0ca6262c3d5858d11fe238c1c58d47132929161cb8a16940f0cdc14740c1942e26646c989550182281c05a89ba941b0584505c4cd2949281e5c989bf01b6276c12282ed13a6194c69289ba81830bb44aa80b3048a147c5c983d507ae030452280db01f21ff440e943d28b20714505949914cd03064aa80b3048a147c5c9838b140e29240608a0c940f02cc12287ab0c6a522c6958a069b27285c6c989989b4f560c15195969b270bb46c98b930911364e0ef8955172600a400d82ed019228ae2ca85a30c8e271c52d80b30a7e091428f8d930c6e28ac51081c501b652226c9ca2907aa43145278d4b884e28e26a3c6350eb51ce62fb8738933326644aa4d3d90ba5492538c4e504cd29b6adc85689333285c1cb89989347268c53687b714e1268e3d887b314d5266650b80290036031c4cc4991932234ec4d1499985da0e6448989989a630f541eb8eba946b194c9c5499997260f441ea89351442266406d82ed1466194c4dd94ed073228d2695c0db0ca653b2691c16d0981348605a94589a3f137c638c6df1cbd2f9e2a08b769727199c1e983d501de11d25bbc1d129dd2c8e1e983d50c9e194c23a8a3893c70f441ea8935145123de1e983d501b2036c47b491d89a2133448e8a5d0dbe292a48ec4c9099a397c525491b81de4bd2485c9f51a76292a47bca3925ea27920b9c3690dc20ebc1a28343047a05cca8687a691cb180426f95cc91bf18cc33b48bd9b0e38e2458c2571d9922b62358e4691530d9c9f8489b8a4214bc5c9488d8a620924a3e48578c2618543d348458d921742419cb7717d1130e09b931a82e305c4261482f8d46129240cc79d0f1e1cca3fad51524fe45fc2d8917c8fd7465c37c919a8fcf364c95847e18f9234823aace11160d1c962f486df07fd130e36f84c28d4f31cc2658c708ce701049a9458ba2e21bdc8ba4589963a2c8a0bec17d022e374225ac04108ae129e45893528943133c0b08589096912460b686df09c6130a236c4cd0ae110f69a58b4c8877043c301925a8873094c75b43a18eaa4e5433942d782d6394216ad419028909fe3748eb28287140c975412584c24fd205dc4590286114c90d80bb24460b547fe841f0816487c90c85d505ae4874255812504fe0fd41f7800b08be10fc27783a1115612521d0c14308b20b547fe840b243202ec91185d5083e487c16b921d095609fc1f7843d108a20ba13fc14308b210f48d883a1087609fc7578453243610e40518241002a0b547fe93d1111e21140888833010e05ac144443d874210ec22c814304fe3abc229921b0872028c120801508d910e60a184590176488c21c88e5236110e60a1845905aa3ff420592190176488c2ea841f243e0b5c90e84ab08a6486c092844308be0fbc447884504fe3abc23d847908b64884394883305f651fc1e193c6824b050c22c82d51ffa107c90f80bb2446102c90c82d7243a12ac2ea84532436166431191e3024a13bc21c91b128fe0b4c5588843111a22a41fa800b092910e622984590286486c092843d08720b547fe841f243e02ec911840b2432116c2c59220824b114c22c81432436166413f843b05aa3ff475783a127a211bc120812508820054248846d236112469e5816b2b4111b622c814304fe10ec16a8ffd1d5e0e849e880bb24460a6c90781110336021a092c14308b2114c90d862323c6166416a8ffd0816486420f921f05ae487425580bb2446175409243a18286116416a8ffd083e487c05d92230816486416b921d0956) (ReplayFast.packedGroup 6 0xd340608a1712d60bc41cc8985071625a432c89868703120c1c0856d0e0f072c1d180850cf713ac180456d874e0e8c92f898287030e9c1a581cb0182285c2b693ff0f920bc411f84fd130a0e644b4896b047a261c78895670702196633d89708adb072c370859d01823c821d3c3a70056169c3838313074615b418081cb02f60d2c011859d003619641cb828f02ae0ca438e90188e0f0e8c2b68301083a0d2c1ac81cb0dc216740608a170f921cb418e8f208adb04442b646d79a3e072a321c7bd26e115b61a5856d0c8619661ac8a168c87072c370859d07661f240608f21063a0bdc300872c8adb0d4c4fa456981b636da293d13f1f2114063e487c505f10e9e1ac83a689fb1b841a344878f5a15b21d3c38b142d0dde1d189da8397072c51442c5816e54da10ad2c7213d072e4e38a5d058a1ed410a8a5f07ae0f540e58a092932293c1bb839513410dde0e285290dad0b1610a8a5f039628241c78a16842b0b141bb81cb14121d3c32183d707aa526452785270052006c0ef854f074e13f4064848714b6085428043778396282452e87a90c860f5c1ea9499149e149c1d18a53058a292c3bf42c5839628241c889a083970ddc514864314520ddc1628569121629743d489a117ce293c293873b0cb2072c45d892529f119664d08be7149e155c39d83a5084e28e45c9847d13ca296c32a94cc8ad30b141bb8a5d0f5228a4529852d0ad2190e31c89c68ad3294c4d083a3148a1d6ca1693fa8a2b35ac863927908a642d227ec3d50c86430423e8d4a874f02b405a8643090e25521bbc4fd14bd0b162b484fd058a28a42998a5e858b28a452e81df09fa0ddc16287b50a290b1601485a301820b141d345158386077c27e8515142e34dc05c89c68ad313f40ef85510b2a168c3258edb13c513f652e8a3b1336299c0e08d310a3e24f427e8707136611ec4d183d715d63b6c2ca85a307a20f54323856905d64ffc4e38659017222f41de8da702223f9a32cca2f1442277451986590e7115a61d185a70b2a168c2ce8a1706b634dc9ef856914211c1e1d185a70b2a168c2ce82f1142e1ed469b93df145e15a605c877489fb24f451d8d310a3e0f5c575899b14ba269c3d983a30ad22344469891911f613f424289aa89fb13f41d185f70e0e4ccc1ad898c927b28ec698851f07ae2bac4cd8a5d07462c8c4d3893d0f66094c2b688d910ea0e646ed8a16964728ec53381c1133629745298a2912aa1ecc48f4a3b94522c8c51d8477147128ee5bf8a4f18e214a459184270906077c1d1802900360f540648a3b060215cc86080b512a931c61ce89a0921729741e983d712152dfe2408b23949e294c5918399142d2c8e591852114512dde43a940a92171b44369890a96470e8c9ef4a4ba85a53e251dc41f0746165401485a307a20f543239345137d1dfe3d9877e931b03044c64a2b8caa194c4b58b9312f12646163909c92270e8c3ef48f786b63a82338c97902c228ea321c3a307a20f5468b8a2a8afb036c06c8d768a2b0ecc280c0c10052168c16083a78b2a168c1e883d50c963b6c14083a689fb0f4c1eb86d10da626421d3c3a3138e0c04014910920f10e8e26483a31a46190c26483d307ae0e8c2608229074e397c3c6857d1a4619c44c1446585e225721d1c46507460e9c014801b09fa4f6c24184810192244c4f144fd94a6292c2658a5d08ca268427e85250a2a092452f850114b63e6c514451594960e8c1d384c907a60f5c1b888a707321b8450b89f5069a495c255924a89fb13f41d183a709920f541eb8a4f0a2a0dc44bb44fd87460e9c2648a4f29de089c118960088cb13f4525839d09920e9caa28a5316ee293c52f84650a031eb429183a709920f441e98601090a108c4aa807508f2094c6978a390c4e036c4f180ad01e9119651483a716ee293c264954514a6297c291839708c913f61d183a70992292c27e8a530a024f6c133848114be285c23b8a2914b6094451c863327d10e8e52583a7099238646388b7f04ce1f1c241848108ee285c2be86fd0746089c11594ef12f605844d08a5b149e255451c8b2311ee28a40e28ec29c3331c41d384c92a8a2dfa10ac2470f7208521d3c3a704223b6c1d3491d846206e2321c91d12f513f62658a5c874f0e9c51484fd0b2a168c32183a714521a2427e4d7794822e4c4f347a584921e9227ec3d107a60f5c70c8d7709fa114c71a90aa9c330f4c1eb8e191c5e113486584ab2175190e3b886429c6b12ac85344fd87a20f4c1ea83d709f935de22c844b1aed38661e883d307ae49f4255926c9aef0f4c1ea83d7216e12ac85e4c7194ba133c4bd43a7874e28a23d2c6530f4919c648e8a52874f292c71a8e3914960e9c6bb84c918e2297448983d30992397c3ce83d507ae130411c847504621e5428e8c710b4e16545278a3914b6297c36684270ce218cc37b92a69aef1324a5789a0874f13245258e5f07a60f5c2608e390f3a0f5411c847504621e5428e8e19074e056471d8243149e28e452d81c5084e2c8c6bb848301b6255271dc4c91a4625ea71cca4b090238d62648d2312f638d42688a529c6b13246388a5c96ff294c266897a88cb285c3dd82550992296c9c788cd11a6226445d880111f62dfc71a8a3928e2119271aca1704aa296c9c788d310020f441e98b9308f627944aa865501b253a4add4b7f884e)) (q (ReplayFast.packedGroup 6 0x8944f083d7098e28fc329867104e609d4a358f8310e21fbc47d86ac8ce308944e684c793c219c4073890f0c9e0bac086811105de1c1c4e889b70f6e0954a32942b1f0621c447d86790be2131c22d89b88e0f19c44f0827304ea0bac086811105de0f5c13b8597004e16942cf8707143a110c50786470c6e15f49c18d390c06104c99d86ed055e22f428a8037052a4e4c34b91b28e0f278433880e7121e043408882ef0b2e1c1c772857c8e0f2784338946510e223eca1587bb01ce243c327810d02220bbc1eb87070cf2009c2d2844314621484297852d14ca26a472c8a728e0f165c13982750be20a7415187ef1dca44ea37ecc090fbd1b6614c91348daf17dc33c46cf82da5602338c671142a278417683d7044a1222356c5f10cf119c66c9946510e6200ca15825513c209cc13a86610d121a3417480d32aca1ab433880fa8d5b278428f83d7004e169449f86710afa10542218935129919c603a827304ea369c9c1845b0fde26e22d5c7af281516a632780228b4f036ca3c45a3a38a499414b91728b3b46fc14b925a8b2b095433b457d84ea149a2a2c0db074d145e1289026844b278451284810449119e3bb8466898f09cc248cda72b123e7a213d07520be0a547d24225890616941eb80270886165cab28647044a295c26385170a8a109c4c480b70921109e1eb80b5048a12444de89cb0ca6036c213943e8a8b24fc49d80b90921145e2a294af082224d2248c63707ae09cc13a90c5210241bc248842712a215f428b8a128afb09442d186ac89230f5c51e89591c4a1242263c597003214fc9718934892341bc13a82732102145c50c422587ae09cc112895f13a229cc26380b70c7242048378293077a428a112c3d7092208942be859d016e43142ca8a471c4a287a2cac0b707ae1eac2d38a130ca6036c2ca94ed132d169ea6482510b47034c7c1864f121d165632980db084e38949d28a1904964c542a0859512e516764a8894b12c6194ca4793971f0624ec4ac824d262a150449b85958f164f5a2bec95304e609d405b908120de145e1de84fd85262d4a112c49107ae16a42cb85a50b3e24fc4de89d901b6156c32987ab2a56241c47e89091006227443a846928d20f9c21389cb02b226d4a4886cf281626dc3e794d712ce4f5c27394e110c2147c4c482251391131e4af8a43143a274453984af81b65322248c6370c662762232c35929510f5e0778667121d08960e183a5048a156c39d87ab0eb624ac492889d044a2374257846887a7194c12a8f8283b714bca15415983b605621e8c66305d10e9e3da9478874717dc1c0c2550ca6008a1bbc29d054644d21b4c2dd05e90c0638687190f4d072e04f949283231b742f7415984ee09d43a5838881eb092429780b501e9030628e85170e821542015c6fd0769008e3dc945a8037271c0c880c127fe008c015801b083a5472011c1cb02b20e9c1b78a168037064406093ff142e006c0ac86d7004506461d381598056072c2728a52803700ac0e5801b02b213944c141598b5600aa00dc02b039613ac00d8a2b07460e9c50b8397073225944c38249132900ae00d866b06ee34aa014d16d24ba0b248f7402380360e040e583a30f6e3a44a52815902c227dc1b484fc803700a43ba802300561674147838107460f4436b81910182285c18082f1128e006c4ab89431272059413e8f308603120423241918dae008c2ce828f060211fc177870709060f4c4fe89e704fa06421e9c3810746095495d886f102a21741e989f728ee25b21e9c3810b4e16542d1859d07a61cd4799896a87a70e041d194d08603072c1d1801b27a60c0427283a712b906461c081cb07460f4c1eb8a411db2213440a885d2a66298424886df098e260c0ac824d03210f56088901887a300a44b0802b14021dd41c083a30dae1c1c2418a63130a29ac36c81652a2e204c40a885b10de0f441984029804600ac2ce828f01e215f49e981cb09d6006c210802887a309f44f488cb018100a61c081cb12260dcc17e401b8746072c275838100520f4400d83d50c02120448983730d12285c06583a7137e28ba2bec7750efe15f43bf81cb07460c0427584e50dae1dd41c08a6314d6261436c81652892545c060881313d2216ca2a457d83960e8c18084eb09ca1b5c1c084790ce215f4530898302ca092ca51467187020e8c12983a70182205c4ef867112f20364a119516902f0e9c060825327121fec9b1892913c91dfe0e583a3060213ac27286d70eea00ac1c08a0113ee27f44b6816104a6545c40b847910024e244f9477583960e8c03a830109d61dd42428a5a8eeb25ec03c89548e731f147054569900221c41da402b83960d9452d8569090a4f4c1e881cb0c021a241c0802b004600a400d83d50e72032c80c8e6b05ba253c4dd897500f219ea39cd3ff20311c7620e90188cf749dc80d456d8dc252ea2b4c1cb0dc20dac11f856d0ad252ec2d5c4eb039515b606093fe8ad30ecca5081cb074619ea1d3c3a324bd0e061a581cb07460e043e384e5060210843998c090dc216aa1c0c381074e072c2b4856d09d625ea32cc0b701f115b60e5860106960e8c011859d29761b841478c088ad30e8c0e5856909d60c0417b80c1076652822b4c3a70746260c49c8985291a094c3db88d3296a23ec4b58b9312f215a432994e487030e9c1c0870712da) (q (ReplayFast.packedGroup 6 0x3292215d36f194108f66558523194508de2928531197508be033855f129e063e9e68b7a811f16842c9864680cf023c3cc8067046d023e224844f08a2019c78b848f1b31019e2098799031e11442b18a510ac61e640c7845100ce10542478d2880cf023c117829d00cd08be2b1822f2bde10aa117c5630f32063c228822f0822123c6d5422f827601d411e87910aba1584117879f09921cac0db88068ac7158c3ccd4d512a1063e0c7823792ae3bec7a98457091e36820c7c5630a3e08f42ae822f046e157c20a84111aae3d142478da1031e079c09d8185036e084c577852115d9158e3cc855d0ac629344a947998abe158c3cc843f12aa1a3404786891ea6255c20a8e4492ab1a24346808f0892113c78b84151ae20a8c72547998d121e623d1c0131ad91e663d1879912a218944a9895512ae3d4c2248f1692af11542278efa92ab01342428d8292a7254c6dd84511ea5254e22d844f1b4125462af856326ce575c4a88f1708b636624a8c45508ae36ea4a7c55d172a15742af90ef19492536150829f1cc5252e19195fe9293436c163920c85eb0e5c17a4947808a53724a2c52d0d49250e36486c305dd125e08e84968243170c021812087c716fc22a8753266a0f8a49fc0b32a0924f6296942a92770b2c8d24939848a14cc6904937903a50f2495c2f1036d23a603788e8925317fc2fd82ee924b14ac9bd4923816a4ce2489c52d271d243e27594ba9217218410942c18152188c160490986c6536a47ec0c3018a0bc246fc0010016051a46ece8d07e5232e3ce878f0e5922a629688de90d71794a28401b8036571a3a1c01b0e85075600d81d490c3006ca69481780364d5a39ec01b0e791fbe00d9518839f006c0e74665803650922d6c01b24e5169600d8f28861f006c18744fd803652aa27cc01b24a911fe00d866488cf006c9f943d78036248a1eac01b27090ede00d92d285e3006c9684175803605d2016c01b00590bbe00d85ac85b31504133424782c21eec50541599dd60eda013c45308b2472200cc01913850086886829721c5006600c810d02960b4c01383bd05ea0064010827304ea091c0ac827d0afa09cc13a87f7119505661b183710696052c0ac8a0313da1ed41db886b26c60b6423f89f0848f052c16987ef004f00640a58273004e09f412388610b4a0f52123c10d0031009e010827704e64fc400c8275004e0564894811105dd05660a582ad13d613e41c881590716263c4fc824713d9009e010827704e64fc40a58027055a0b1c4f584f9072205641c582f0804f00641398275004e46a414f82a111ba46b408285a510c1009e00c8275052e0a5414991f31fda169408284fd059a420a00cc02102960b4c013827500320bcc1c583bd072e119c06383d704fa25144f5898f055a02cc82d829321050f5e013801902960b4c1798397018e0ef41c5827304ea21842d288172252416415683d690c309cc13a857d04e609d427e87f785920b34839457da0b215f489d43df8b760f7a3f7c3bd1ac1167e82c857d859644a2010c7ef02960b4c010955a89f327ac1c98a0485e327b44c78e7713f10bbe13a914105324c12010c021003256841cb83bd07320e2c27c87ef0b4a052c13b859704e6167c69c82ef05e2180c6a3857d04fa27fc31a8a048afb052c1398275225a44a415688a885df052c013827304ea006406382ef0afa21841568299225113e63f785a502960b4c010801909f20bcc04383bd11f913e63f785a502960b4c01380190fee041447e83bd05ea13e406748fd84e609d469c82c911ba0a5414f94f091bb09cc13a8fed05263f7a3fbc7ef0b4a1fdc088857c8b4b052c16985a50d0a529cb0544fd84ea13f4465c27304ea230a3fbc27304ea0a543fb88c3a35e0b1c8404875a90e532c7e447ef82960b4c43a83bd05e6043443a814b05a60ef417a827304ea230c3f786892705230e0a582d3077a5572123c2470a5639dc16593b2917709348a448a993d60d4c4b7487584e6008400c95a12031218613a8e5490b709fc1ba484d8c021b7c26f9386902f09cc13a881705420a4c83f82c72359205e13982750fbe0b1c8d4829723e51f7e83a8297214108d611a8e0887470d6c1d141738f9205ca383c44d118517a63838fe6897b17a425e437f82660dfa3c4c5bf17090d9e2e18bbc824b0d9c092407d82d201f2230c25508c11dfe04e94fc8eef006c169814b280101662ab80588eeb00e4844473584923ac20adc27102b51c662ac87888e1b1a8c6a24707853e470a27cc10d13861c1c139827509f21a3408890288e0f0e6c0a582d3090a0bca356c0b70c6e4e92338c249271d131e01e956e88cf09dc13988a887af264c059894885df25244da896f00f215f2112c2d32679052e11284c70296286c1cc84c7044a052c50d89e107ae28fc175895b01b627341768a690ca629bca7683971349052e4f0814b05de55943568225098e09cc4f0814b05de256c12883d7147e036c346867104ea1fbc03a8415271242143fd8a2d0896226423394ac8d5b0894263827313c2052c177895b04a21a34344867107ae28fc01385a504ea4e0c03a8415271220042218a2d2aca21c445e917905420ed20a5c671044a27841eb84c7147e09dc1398a690ca6364c088810d0d5a09344c0870702960d2c1a693f113f51c1e263822514d218dc51646ad8f72) (ReplayFast.packedGroup 6 0xa8c8b748bba6c6351a0afc15f1175352e637925f1949351e13e8ed8913732940c7c89b031d35164c286cc9a7f47cc85082c722e134c60209044932347bc4c8916c9a5f48049a190cc9a5746dc8b28297248934a614d82a1225d348e14991dc8fbf1f7c82f4d21a3ce425c163916491ef32ac6378b7b195223dc65248c3918644ea1c4ce4119510c361cf830d0711347e16482cd211934764b78ed09a2f44cc7e94d118b1e166c3664cff99ae152a457c4d1115d335e1cf83150e950bc6178802d12de06e265dcaed0a4e0a7c14c859f1a7132ce1388697195b176ca104c71a0720a7c8cc4c17a08e2c925f3cbbd1a720a541669074977b3e947e682cd20352e4e166924696ff0b348cb4b5d854a0a7c8bc8b53a0da0b2c8a6471386461caa1d6c3ad06fa25c438983289647465c1528fd495df40e495882a323312bb65a98aed059647d2576d05f0592420a575d25d182e45b2067d2c5019d2b5e2ef86ea95a31d8430a864a94c732943528c6e945f092c54644059eae10121a2c6e3068928965178a2493b34c040db40a5814a372a3a4c62505dd0ede531839e84b3276471f40e584b207ec06280e5076d1d163a4874512512a462e28a5e94fb171432349d993b24ed2539c5e300fe0eda537c7b30f523442535c5bf0b8648248d24475813e11d22d2c1550b49209e30c882719ae1fbc3b3872e94d30c341cf478f8f3a1e3c3974a678e820e7a261c4c3265d281e2f0954c931b281c4c64a658fde1caa531c315071129863b685cb14bf215c3224a578c42295a3a5c74b1c510e3604e838d057929763e4899a819f261c0674a0f803a283a52dc06707fd295e1c282be94a71aac9e041b1836206ac1094a518f92260a4d3c7c9134d293e03f8288949b09641094a4b8ec61d049ac893494531d8c5144a47845626ec9794a4588563292521c4e12bf9280e169814b03f603145014a4183fa24d2321c6e106ca190a51fc7bd130528f64ba828e94770cdc3d340f5843a03d251cc58918fe13346414a3388f24ff2518c24f14f1284e1618599142527f64fe8fc3030e40e23f3d51f0fcd28be8288f9d030e3eb2516c6ab145704c49e04a298ed21e9a512d0511f49288684e86f72141287e7de911a943b413482a844b209d286e31c8b5c943333cca798cfa8dc71b9c37182ee856f0b4c0a583b1056e0e0c178824092bb2b444ae4a1783aa146a50ac61f0f4d188e31193b9128607ca509c5a10dd51c3e387871b0f4d284637587a6941f00940bc4a0ba0d2061c8224a09870602943794a0787060902502c7610ece1e9a393c7150e4e1e9a350c7430d421d32501c3b105e226e2500c199034a09024ffc5eb140d27be4f7864493fb062c0c1911c93f73fc47fa84491fdd27e613d83050d520cf442b82ee93ef1ba40bb8987061d0ede1478861076e09024fac7950f161cb24f9c04d1b0527c612b92e893df1fbc1ea49ed8b9a191a4f5c1ad0336261a4f4c1ad033609020d7c19d035e09024f3c98701952796430824093c7042407f824093c3278483785b120d927862db85bd21ad277e178934e93bb2a4c54883511539276e1d68393070a1f444be49d98ec225f24e8c17509812736ae084d2939722dc26949c3814e028c4c0495b9386256c85d82c723f9256e16482cd210d0a9e15383b8829304740f3803912b620240a44121811a04824e4c7c90e5d271e82f916f03ce438a4e1d063230a0b2c8a24979a29641ac165919e83a7075c0e9802c8193012c0ca81a1130e25e406481f512f526f61d7816b048126ee0a781550eed26e612f80e7048126de1b192c492f300644c3804b09fa032224bc77705d10b0616e82c080ff01b4034824080c71a5424b406180c601fc0308978936b170ca0749b38b7e50724d5c44913dd26a60528240934f1b8475349a584c21b842758d1c9347110c220861f0a310f5e2e283d7268126862e5876d0d0a582c9a08f0712e228da4cdc6df09be1cca4cbc40b083e1312474c8e9132b26540c5818521c526567e681871f6d23a68738fd480cf019c474494780ce251a435c06710d50c06033830090af019c42b469980ce1a624c9c0672605263e0338dfa931b019c6fc498980ce3b120e7c067039d261e0338f748d57019c355498580ce54d2434c06710d1260e03395669303019c99140e580ce03924bec06712f91aa603386a889f3019c27c413180ce04c219dc067067525ee03393d092f3019c9a4473f80ce1cfa4bac067278d25ce0338cac8e27019c38943d580ce0f524b8c067262125be03392f68f4f019c3d3424180ce09024b6c257122e06e24b5d02d203e115c7d54969807600e4871496787261b320f0c11903c205224b2c27d109d003e37b85b30956003c659456baada15aa090d331007655b204ac6950241019e03395d90129258e2c9860292c316fca07495f990e50ac679495d950229f42658a8287db0b2c1f6495ba5de228467f49598d0a38fa43bc1870082365443b4957830e30fa4aac39b05f912d60f384b4888f577c223495385ba0bda4a8c6852769253e2cc947e85ab010416a479f808205249d083dc8f331704a7546738b6a19ca3c8d321008236522b1c10d05ed15861ad8d3e8abf2e545c884cb1731157606d86530c6a4e92247c5bf282e2b5a117c0810059019e033839d045d08f63b6864a80cf019c2ae855f047a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254a3a851f073a0e4c1cc8ae514721ee4813886f107a056409d81852a520aa41668edf279231920accedf02b2319204ac8a70dc21b7c36d86c70bfe025400c89290c2e29140c48771042a0e7468d8e2883134b8c00b8e28812b189c363874f0be24f0caf78189203a404c80780951f99062673c818900f22b1c1cc847b1e62194c66546b98d7e160435c4f9ba702403a648d01b24d23af49234a519922294462949258c6a1eac4924f958bda4bc2510ca2121493e4669c8413021a366422c84269f130a7c81b4f37946e29f21d5c2fd1e6e043480c864906d22bb212cc3ab04b13da604e88cb85c23da2312c8cb0c493dae6068f6b26ea4994151901a9f0f039c1e84f838e5e3df636f91429eef564c8ba4b5d96ba149a7bac6351a711d163a289709ee34b347289452908b4aec43888fb10893dbe34b8cac8a5714ac56a4cad84da104c204916522ce0f242df8cad1d793daea93864922e53cde2098409021a45948b38649154e2bb443c8369110a3b6e3f4912c89834c6c96684bf098217ac7284e878dbe4e1a4bac7c520324ebc3f082ed12e9248e80c93af0f921f841758974908b18d433a483f8caa4e2a28cc7c90a311b6680b87532035189636c8fd48a331f1417e42f38d1a0bf2123c48309020bf20afd02707723e54687402b864600ac1d7837502221e841d882fb083e1ce2015c111083e102c015837512fe31d417e93450d12120423c8415069601d44038247137e4bf483c8efa80570c8c08882fd0d1e1a24340841f082a0064210834b1dee573439c8983108a1b6c08882fd0d12120476480752782091c179883f073a0e4c28f815f1e823b6c05c892301ee21cc3fe802b103a320c7438c5a85e701d408882fd0902091c7648f3718ea4d14344847905e6105428c82df05724bf41cf8f291269146603a811105fa12041238c75268a1a2434082f3083e3cfc31280d3046611bc28c851f1e823b6c83c8a39299233a25bfd0cf16fe4ac27b3d0b122fa0b349444ed98b423b627afc6df01be1ef439e87a69eb343bc5ca4f5383aa38927a4c4df12fd3d1631a8c889e832f5c3528bfe9e7f16649e583d09e6717142fd89ee9e6339e47fc8a389db72b0c5638a7b099a3b6a674ccf526d233a20afcb6b1dbe2dd40af8ae89e5b54ec6744f29841207f41204d19946e171412c87670c89315e10281fb04812996020941a826704bc0994a1f86a6315a34cc6990e861e9a50ec7c71a310856963821514ca112484c4857943a287c229845922251d762e588570eba191278cc61b087d29fe3198cf4942b29fc2d0860e8c9f193c73f461b8c36285278bc75f1ded3c4e4c18a3c94cb4b1c84b479780861e5a422c84514c93c4677e898312fe1f1c8a14f0d90d229f2626c35f06a63132622cc4515f90c3e370830e9e172f6c1ac8b068dcf1b9ca3f414389da4cbc0a18d3a9e03258cafb4efd9bb62efc1a98afa94d329a41944d31807a34c23cbc03b007e41321dbc79701be0eda77dcbff1b3a2f5a77bc7950f161caa5f2cbed15fa133c5f249638b36258a61ccb1318720d4c2c44eeb9236122276fcb95172213345744edb955a13d627a8ac69db3164c3224ed5860a0bba768cca90bee329a766c58f2ba13b2600b93ce9d8b17dc55e4ec381be28123aac75518253aee5f585f717d9091e6378ca51942091c59541c983922022279c5b509e60f82501ca031d7645ec22890609d771124226906a940741948bb84572311018600e8060839f095c0e748178186280a0f0c03903c108de29782368e7b205c39e4eb78a66539a1f6c03d07d929be3d88a6e9d6b09249bf49b9876226e24dbc16b136d12f603784bc9d67140c2c88445004a164c252430584f60c1202cc85900b107b61ac81ec9d631eac1d04a6d879a29b21bbc11106ed024e13780928b2b194c2ca4eaf8f625112755c257288521a63098868861f3c041874e5f9c8a397c5ca4ea986be2ad2753d32f050e39ca63ac01527311d2600c87488ac3158461c8355190d1a9e3538c74992b0dfc1944b118e86153a448c8911621310664a835518813a868c687ad19290d161a2827306813a4e2cc8c8f803a4d3259fc35b06b22cfa60bcc1706b20d7c6474e918f663252746d3c30a392c7e225924e826704cc1204b11963e0d345884b1386b20d345894e8389963292396c7c50e5939de80784592035053e0a781b89cbf14cc67a4e5ba0d2114c8c34e55a556465415190348e93119c3a4412188a60482720c52d1c81392e7258fab08963eca725c459089a40c2722c5652a161062720c7ad285e3b2271dc52d191138e62968cd089c71b3c0b684e3081e06f271acb05181e0d745ec4e2f85ae097c03f89b9269938a619483930625389605384409c3301fc9a64e0b818603140164e099cea2ffa6fdc5050a8d37e65e3827d176d376e1ac834d15ed372e6ce8c0e99273674582437799260ddc8ea8295232d36ee4bf8d71980635c45ff4db782aa053c0164dab97d2497c5e94da1aa622f741a68bca9b334dcc8074d95a2da496c15190148ad700ec2b54d939b262f741ac8b089b270d6c1af8afa9aef163c97148cb853e0a4c7f1465b8cb619744a188ca92eb09ec1458305860a25d26b8c4cb17f935b60fd89e294834d945204d6b8a0e151a6b0d1b7053a403a0ebc1d903ae1d32507ca0f0481355e80b8d47a4c2) (ReplayFast.packedGroup 6 0xb7c4978c5287c70e64afb43df85ca158a0bfc17f00aa17c4072809507be38b45a588450b110f7e1cc8c5282ff006402a80e502fe0f8c2e386c307be193623f856287c71e3c1efcb1d06ff507c17e80ff05d105fe2f880e5012a05fc36383e281870e5c17a8211040a07ec17e82e30c9a030c539417f8bc601540188553065225dc3c7817f0be203941f1809482ff0e644538a3f05fa1b6c728837f13c501561ef803101ca154c57681711a72109c1668fcd21c644b402a84131b3216ec22c817f05a92bc630e862112e10f7e2e285531a32248c31683de924709d4413462d85ce30d21efc5531a321bb42f8803101ca025495e89a11c22104c6908aa710fe23841ef86b88a373d247b843e396960f7e2c48845168d05d68508fa5053a41d2018c0312032154c0b88b570aa62d542a98031203205c4193817501ca0254154cd3f1c221bdc15482e7873a1922154caf30c922cd41cc81db164d05d61548031806204261058553080900c618d832702123cdc072855315da05c469c8427059a3f348ba9151225a00c434b80550826366422c83e307be45bc0598cad041e18b4578410982ea0424105804b260e154c61e41098212154c5ab417582120c9c18d86ed0aa62bb40b88d39084e0b347e6917522a200c434b841327263662084c64907260c9c3c785fb0b8a229c36d921112ee28fc1ce8399283e0bf407382e92a72004c0ac40e58aa6039480c8175132a04244fe82c902e24ec20bac0e5021240642a98b5702e30da416e838b07860f0452b8d851e760b9c3d3833f13190426324809501ca04242688399073a321c5cc81db0711042680c82a9132a06244fe82c927620da4491895281cb03940b88995061e0b249d88109146e346c62785c70716276c301410982e20394187899505924ec41668a25013a232c3bf855312e202540728171061e26541668a2505924ec404e877f003217c42a9878f1a360ca40f985a12ad60b7c084892f073e0bf428d80c502ea35b2497c7c90782260c1d5c133062504261948399147e38a417e8109026505c6072809509a2154c0b88a371c5a24bc1d58cfa925f17c42688553108a18d46438d39071624bc5ab43ab873a0e4c5ab83079eae0b0a0b8c32702e107b69048b1482e303940f685fb060e082c0258170860f154c072809503da104c5ab831b0bf613441d581710026081c69c8d99084e482422c830687570e5c1b483ab1a7105c6682815702b205c469c8ce90c6a39e25abcaed16ab082c202c04b080a055c07f810912dd2c566cc8427060f4c94166887f22ea0c1c8a843ab899a0da46cc8427059a00f41d5917483db04ec0728095099a093c45386c70dbe4f9c28f820f07320e4c76f8c7f18c6070c0f640e581ca3cda2f0c2fd1a3a507a072c0e50c91146e2668ce91cf2211463f40e5914e1b7c04a84cd07320e7463f8edf03b6291204ac09501ca146c58a8c171a1e2d545ab85f70732178481f829f2341343e1af818b1a1e0e646898635207e0a847ed4b158a36039404a901913fa2c545aa8b570bc217dc8b882c923e60e641b44b1581ca146c4fe9019162a23a416682c9144a4ec404e836905ba31461c582bc962b2c54072851b13fa02549bb8e2c962b039480c851b0aa60e641ce836905fa30f4576451b81ca025428d8b15107a2d545ab86fb0bee377c798483d8316061c41e88e8962b31445aa8b5706aa1bec2fb8b151e620c7c6464f31a3460a7c8204c5186be0d4c6288f01863632326efc76d1aa5146e28d8b4491ff01e412588fe9a3b04041744c8da65e201a28dc51b15cb1db432449cb88464cbc966451b81ca40642a9851b0c920ca447487670ec20e64182836905fa4ec406f8ec3058e1aa419e8a251ca232544f1451b8a3619224b3c87f0dee272a28dc0e5203202542a9851b08460a349668a0507321ba417e847b27f9146e027880709820e7468240e5812a039428d8f008bc32d5431a8b588a37025407285c70c0617842ef93ed1de2258c2a988071d2e4f943a08231047225f43b287c30a36507c1748967277103965a28ae5012a26bc51b8c8d100e38b467a863501ca0d7c67940e58aa6346c6ef8d392036178c7ca84c12a72394416e807905c604b4009801d15da2b1c07281569a370c3c4748c4f059207cc9d84c919a26133c6814c8d812a2b9451b839d07260e6460b8c4f1eae0b0c5768c53821a0bf2627c30f11d20b341648a25062e4ec261ec10901fe3472572c0951e6d2946398901912963dc204ac095168927f6932901b054645ca04ac0950e621b1ca9380950e620624193830e907b0a847e046bfa0320bf43f092cc861f27f4a9442a9864e1cc20c4c7310d8e19220accf5702ae007c187828e812b2d1404a85530bfe17ec0ac835906a61afc0c482a9107a27f44a58c530c6a313a41ec31f265e3dc46298f75189d0aa636f89770f1e1cbc52887c9191a30f431a932f063627f20c4c35306b20aa44fe832712ee1e3c0c446bfa6823c1c4b881890dbe1cbc3e48c82831328e43e489831891056604a81590312548ca944189864e056404a81892a4e54a2154d3771cf106260ac8095082606242548cf10dda33d42698635116e21fc64841898dda39e46748635203649a4923831b29ea1a5c90a4095812a2d120acc649012b229c370809506a6312204ac8a70dbe39e43ca86c70be2)) (q (ReplayFast.packedGroup 6 0x18746228f0b1dfa0f8c37088a686ff10242098207046217fc2fd860100620064061811f05fa0bdc1cb82e50912246c3108b010c3a0d4c5e1828506fd187676985c9a2da2b14920451b8f920bac97886e11e420c7439743e398e218cc585835917bd0dfe37088a70f920e2c789861b0d421cba118c0310186081c34685c90be2178c21d8d93146e08c4086847b05d651ec00e8443137e0aa65f6835f15f908c663880311b2608c41af8a9d00f23f546bc902084632c1c57e863307322c2a103c1750187104c06141f38aa60bdc17e89c902df250c57883d0818704bc01885fb018610240f984090bfe17ec01880190aa6450c36f8e2328a605bc4538efd04621b0c38b8943072e3a5c30d8743292d05be36f8e230e5e1f2477e40c3825e030c204816f081217ec01881f38a36450a0b7c0311a7236642dd82a9084e116401e8ac526a63f34896916710f244c42ed888507ea12a48a1412f8062273a061c0310c02273a018c031057e104c1f181f3018606240b740c383e60f8c097827302de00c408f817f0f1e3ccc0bb80c312ee2644324861707321dc451f89d3112104be01883e302de07cc06185c5124618944c840c3823e05fc3c78977025e030c629412f823e05fc3c789770b8a248c173837f0f920e641c589831db2101409741f38062081c0bb81f320f117b61088c348b9317249f6451187d60bf2258ce891dca0ba21f5c3990c9105be01882bf07c600c408f8d19006207cc83c816f02e907ce08683e303e50af633382bc87c71a3401882be875b272c07f42bf9b2a2c8c1508f88857b03bc1744207806205d631294c281c705d407182a5053241fa0acce6b071100c60ac8031100d05de16e941f07160afc74982bc81ff28cc211403181fe00c40bb8207075a1a2419d43ad85ba17b41834343944a0c3c166899486772d7457641778aa62d5401880ff02ee4064260804d0aa6121400c833b0bda0a144fb82ed25f50cee0268031090a4b7c194957d072203320bbc0310d12081c2a98031090a00640bb804b067617b414289f705da07fc1344177840e13042a980ff00620cec2f686e902ee0bb4171894b0ba2315c753873f14d10cee10380ff259a108a103c0ff203105c60b8892682df0b74103941f003a31420acc159006203fc9c386e112ea30e20acc55300621f1424280ff270e4ebc3709019060e28f4009801d0d12032c57640ff8d1a00c204aca3d002605640fb820100fd00c60b7880701fe025401890190982252c49392cd0846173c1cc958682df03fc04a93af067600c480c83430fc20bf41b4941f050a1b1c00c831d0de208c40b7830d1c162d749948a4c86870254018833b107a2c7461c433b864e03fa183c2dd1a9903fe04a80ff203105c66268b1c81ff0254398803101fe05c441e8b1c82e3154c0188095063632341cb839902e20c1c2028b5c860f4ea4147810980262cea07fc2fd021a00c404a8731124e507c172855302e203fc194833d16ba281432440ff9e02249a04ac031012a03fc2e386030bbe4fb44b1831d06860f8c49340ff81fe0c1c04a89630aa60cec1c58397075a0424097c329192a0c4c00b8025025e278c06343ad860e154c19d839708090c1e1d68095146e03fc19d838b072e0c1c1e089630aa632ec194940d026604241894307860e32ea1efc9fb0df656447ee433b81fe025401889270213388c40340ff80620eb404a80ff07be28dc460810906520fac1cb820503f60bd449382e306750fae9f68109065228dc460855307d60e641c583c30782043431182f7067a0b8c19d87a7100e4e6c28884c087d7301c7a740ff8aa605c4293818b053e575449d40c38f920e5c4c18622812b12c401880950aa6006407f85c7064e1c2c36386c301860fac1cb861d003217ec3a1854b08123a5c33f8b1c8c3b154c00c86c30b8e19344b843eb8b8e507c23f89710efe0dfa061c6c70e160c7419380ad0bc6030c4a1861d0c463c844a582eb1cf22c740b984cd03161d1c79683eb158519fe266818b030e3cb47df4623aa724bc417587928c4303347ae82eb28f5187633f8745073d03fe2a989770f1e04241948c530f920e5c1c589830bba262407f8099002e031a2eec92f0f921aa2258c3ad09621e3c2ee85c7063a1b0c31082750c3a0bba310c5dd0f3a32ec1728f2125e112c601883ad0826154c2fd84b104ea188c4b886211285188e13a86ed0aa625dc4fd831b0c4605c469c896b11d2361c5998635166e0e6451f889093f7154c0b88d3912d6276c7cf8fcf1fba3f2c01e8d5c93b70a649b9912b2a5e44f24b5c293053e0b347d044b18bf61bb4293818b053e0064258870b0e2e1b0c4b889430c361d1c20488bd1d2e2912258c527055e24ec75e94f510f2220c2c288850fe210244ad805707e6211422f84b0927741c449d914e875b18b41d64845806e01ea1d6c0310826154c68c817f0f1e25dc2e289232652192497c8399147e2244501829f13f625ac1638fa708923eba18bc5b50b7649920bfc5c70e161c5c3638a5e81cb507c7c382fc806300c4072817f055304340f9c4b3019905fe2a9901902e22b9457640e582fe039458e8c5282ff00c43988553203205c4072809505522bb202acb330c6a2cda018c03100aa05fc1d68a37062e0e2c0f989db0b8e180a1d6c09d1196154c3bf83ad12e20c5cab583290b42) (q (ReplayFast.packedGroup 6 0xdfe01b818b0b5e171c1f0887f116e136414f86fb12750d0e018868d09060bdc16e837f0c4a1a34018848305fa0e64018868d08ee4bf424182f705be0b8451b80a505fa099c3e783c112c60afc2a983ad0f4e53f41c2874d05b23d5c1a143ad84821e541d6851d0a9e083c1a1c34316390eb625d8a2a86ff1a34018848305fa0e5c346803109060bf41cc82bf0d1a104c018847725fa39ac575848305ee0b8417e82670f9e10244b18a370aa60eb430183df0f4e0e141bf939a87bf0afc3468413006211dc97e8e6b15d6120c17b82df0aa60bf41e08a37014a090413387950a9e2a9425d851c875b177c4be83850e9a0dfe28284bf15490bce55b8b7b0166109a15fc031045b05bc08682fd0f9638720b7c5ed04cd055680c82dd067504ae24280cc81ff05b44bf954d051d03b63b7855081cf09d45788942818708b411d81bc80fb1e5436d874880e7199c244404f845650c2018c0310376030c039804f0e62406407382fd0e1201f4a13931c81cf1cc4426942701fd013e0738553006206ec9d3804f00fa4efc717816b0b1e50a498e404f81860bf434480c3283e039c027828700e60afc17e82e505ba154c01880ed06761a3c09584011b7504ae13981bb01fe0eb426186e926361a6418f85d081db4b0c066404f81ce01cc01881bb259a108c02780ed04ae06f4971858f1ca103b606182fd00e6039c966868908f2108c335803103760334076858f285103b603980c301ce507c16e833b1b4205444fe803103764b34211804f057e0b4c13993a705ae0a3c00e801f01da16bc2c88593088635c473289d1098a12943ca94970e9e18f447988f925da20ec095415187c63e92095cab126624502076d4290375039e80c80738186154c01893a700e605d42f18e2f05e503968a390670596464a039c0730062178c9d385531c5e030c17940738062030ca0f80e502d203b4204807281cb104c01880c3003204ac0a8860105fa507c07385ff0be212c469c8155021a11ec0b786cb03da4bf407285e112521b0c3c741ed917a0a4c14f80271f4105be6cc847b084e11645f58be117a60e045f441558c02507c2ff82fd01ce0064258825f025605ec0b781ed037504aea0f81bb02d6520c9f893bf037a1e7409582fd045617f437182bb02aa00b20a8c413018600c40a8816d06fe1a346b881bb05fa3cdc0bd83df02df04340b7437f80620c9c0dd416f9a7203c46cc8f91084e16ec166912d2b623f320a8c0c300624efc17940c38062098492481bd02d2030c15f953902e9030e0188261037a05a42a980c30f92054440c93af1e2640620a8c413018617fc0188261037a18040dd80190aa60dfc0a889a1104e1e3c79986170b9105460188553018617fc13081bd02d24924a9c85fb0c0206ec0a886ed1a720fac0b7832702a60e6418d95270aa2146c7228d7f1fc905be00c87c904c206f40b482390376169400c816e87d700c413081bd02d24924a9c8d39018618040a880190aa636642dd83eb084e116401e935311061fe41fd82f701e211ec7008bc117c225945d743fb8bfe1f2413081bd02d208e40dd83fb0b4b1e3c39784f98fde0aec2d243fb84c206f42fd823902dd0fae018837f84c206f40b492492a72180411c81bb09f2158c11c82e9064e1e3a0a8c37f0826030c2ff803104c206f430081bb0032154c0a883eb05ee0fec4d088270f1e3ccc30b810d0b9305542d6451b853e276a1fdc0c30c0200c42ff815107d60bdc13081bd02d24924a9c81bb064e0f7a1f5c261037a05a49249539003208e42a981bb03da2684413878f05d107b6a9c8553064e06243c784f905d1054606185ff006209840de8169249254e430085f100321f2411c935f0aa606ec9d381ed0c4e268441389770f1e1cbc1748f330db60bdc30b8e8d08f6043499485ad042a05446528b7b192e226c3d28ca683db09840de8169249254e40dd8d390bfe180400c87c90dda08e42d2831b064e1e3c39787ef05760bdc0868f9103d90aee15d82e8818700c49af80c31ae10f8e85082a320bd030e061837f806206ec1309249037a05a41bf80190aa64e9c80c8307263a4b347288a4f009e1664175866513da0cec04f8eea86ff0bb41449018818700c413081bd02d24d7c92480c3090a258c56b95390aa6121468c8a3706fd0f7e086818886ff0bac242847b021a32ec52b83c30f4e25f433441899a7232ec4b5831b07bd030e0188261037a05a4924953903761a3417b80190472169420484890cce246c05482e88063030c01882be825f29dc1af8a9c823f2c1c1af8c12806300c409780c322864ebc40c837f023e3c441fd8a50823f047c01880c306fe04bc39881890d8e3dac73a8f4086ff030c018812f0f923df439942598cae3ad208fc11f01860afa08fc0c3006204bc7be938681c7445c0718d611cee116414e91c481870fac28d80c306fe00c400c83e304b2047c0bf878f1e66185c4bb8413021a192451f8efd24824d6c2e443eb86fe0fac061451b87c60dfc12c811f018605fc3c782f700323ccc30b84091dd50f8e1bf8259023e3464061437f8d0a030a12cc0c30d0a00c400c82590aa6273c3248f5f2285096606186850062154c17e825902fe1f247c142599c7e1f0c12c4231a02a3b4c03c8a94840f2fa45f08e0f28823aba061c413040e08c42fd8601018600c41bf810d0a36) (ReplayFast.packedGroup 6 0x333a3c7c53117fd1dde41f8a3517611d5e46587a68e9b3a643974747816e12423a2c0b515311cfe6498afa8e5f4eac211954b14b50a36127828c83db07b46ab422f810608ba0f6c1ed08ae0542294cba50a52342a38bcb99190e33cc0ed8ca88e1714bc2908ba08e130d6c1aa8aa28d7f3dfc35f46e3a6d64ff417446cb84c6139c0db4657880210444bf4201840207dc4bd45798af21f421b3c65706ce46042d9917c8d8704d401643bf877e1f4235fccc10a523432355ccb119791aa62ba8a5e8d4332a47418ca08d33393424440a38146391a33fcb430b824d54ab18798826704cc4c446698da630ea101cf63298d07e60db820303f20902332c89b14c5195e1b385c10b6e4a2a0c7c18f1eb2226a326d3e31995106672f84188c7b52d4a464625816a03da311c36f06e200aa2cacc8719e633dc2ca8cce8c430af4966891a8c3f3e7c152906c8c3b113422c92a2850b0a140b581cf2789180e30f934681872cfc63d835f018517fe0ff89e68bfb4e7c812845b1f4d17ee14f82a52339177e5ca80b3158d177614d82a51fc917263bb941e8b4b2a6c05a8b628a3b2ae40598b808a37094c49f4351990631241a88cf289f3507c34082e88987090452980a3134512ee13193f4814302844d444878332261ca4944758ebe0c02224cbdf1b3a304221dc7af0ead0fee9c48f2501f501f636e807c87d7094c24340e78c12039a1e8c45920450eb604c8474870b39dc7d2437f9526367454d434795262a741ae8a76823f047c1a3845708b2498a1a3d0a308aa427a1a1c47925f90ab6156925f18410ab660d82ad18b10c3e3d98dfe860f31cc5988cbe825f0c1c0978455163d0c1e92392630892494a15cc24515010a36129824914e908c631c873b1c8108b662f924683fb2d445ac84cb16bd07ce04f80ca83db491480782a322c905d63469018825f490c227923e823f491c921845b212d039e2de87d526a9038e603858906be321a068c0d106b23aa2068ca7906b62a0a061cb3f164102568a091a9052a3fb2018c0e701a20254061873100621f1c2a993af143a4b7c0098a3d2031030e01882470062025424080d10782120c23b80c3274e06ec0279407137a50a42c78e512031030e06181ed0062099c28f822d01c6025406189fd180218cc1cc8c0481a300c404a84770846034458c93fd20310346018809507d6120c21186bf00620fac24182fd04ce147c1168477018607b406880e3872e0e641c5811f025e038c1af807916ca2eac05a8fb281c72b8c5858af9048a02d495940d1818600c404a848307d611dc0f682fd045a099c3e783c105ee154c2118e6b01c60a3417180d102621aac3074095882600c400c8175090618042fd85ff05fa0bdc1e080950376013ca03816905ae0c9caa3878f09f1025601881750906180417e839902ea030c01882b92a8e1b8404a8b0106a62f0a04ac0c30be200c40ba84830c020bf423b82310572551c37086df045a29c41e085531cd602542a081fd08de283c22040958062551c37089770bf6120c3e380c3060e2d8454c809503e50c1e2418b1d16c22a6405a8a248573120c30082fd14e20bdc2fd80190aa60e5c4a18663057108c654a8afd17d62f845f780790496194c06d87ab287105d62a98031090611dc240824705ee0f04133822d02ea4e9c0dd804f280e26f410781692a720e64061823105b234e45d58355179218cc5e642d997da0d545e0423181862f8c5b08a9903e702d42134175806228dc2f880c302ea163c0f681f3163a0d7c60141f3887639ac221843f002a009416c8157163a289418784591f3507b654a8afd17da2fac47f8be082eb00c413387cf146e030c30193ed1de2177c4be8a2902ea0ba463c8239140e0d1c0b880c31cd62bf45f2823082eb099c1558385273a0b645b08a9917c64de475b8bce81cf00c424183fb07d60bf2061c0c3006205d43e380e70e620fec34482fd1f1e05563b5864881cf00c4061868507f651b2061c0310186120c123816f0902055417b40c383da05d42fd8031280e0b5c02785ff0c02120c00c82fd05ee030c1e887ef03e5030e3e385fb1632030c23b8263009e06ec4b79577041e4e9c97e82e101ce294c4bb851d0732153a179c2f3017202dc54542f396f602cc55b41ed806205d42a9860109060bf417b82f302de0ecc0f68527075a41e215cc5fb0bfe1dbc588897083db1024209847702de17ec2ff80190dda4bf416e82e105be34e40f680e7241225acaa389770fde181415c85dd0a363f3c7cf8fdd1f8e3f447e583c9007a32cc9a942f382de17ec2ff801915da0b7417082df01ce551c4bb87ef0c0a0ae42ee8be71f9a45d48968f6f22a10afe24080cd295e19220bac03109620d0c15f81750062013c13181bd02d24e9c4de8b190aca120424182f705e6104c19d42f3a0f22bb4293931d055e0ba47c5837f1de105d6018824702ea0d0c02793a70062098c4de8189860e40620bac343037600c4133820f009e4e9c13189bd060e0afc58c85530d1a258c56b848308ee104c17b92fd05c228a4afb82f302ea0afc1a1818903750bce73582f2868700c41a184b187f61a2499482fd1f1e1f0432443fba66e099a1a1c3eb06860afc018815509060bda1f5c48100610f8e1828e1887bf4eb4850434380621a3424182fd07660afc1a1907915da149c1d6c18b0b11)))) (q (q (ReplayFast.packedGroup 6 0xefc8e7807a82d3149c15791cf04f1003e088800e8153205c35a400f814a054c00784eb2be9003e052815308f6003c0dd8411021a029412f81b502d206ec9fa93d9090a29341cb839d283e15e4169814b203205dc51e84990579003e052800f032e097c08081f70481003e08680a5148611ec241834b090a08ec20884011d56147c11a83bd06460e7499481b706820da41a48d710a4e24fc4ad82a31276039400780a88693121457790792a4e11246d586a50c662f6a1a0c0a5073a3aac28f834b090a0d020dbc0a504be10440db8eab090a4ca4a0f816b02d2059c52184831bf6294c51e82e12052179211dc0a51486120c1a58485136e0db411d84231d564b3428f9329073a0d062f28a63176a4e0a11dc36d09060294080847b090a13244c7839d0c9220fc6a5407b90ae0efc019807b0fda20340a241bd9e8a32120cfcd710691053e0b3814e82430b4c0a581910576250a060c3410dce5252054d1a112ea1652052c11104be02a411d80a5037a0c8474c40a9822202a40528030815302a42098111077a0c841b88101015211ec24180a504be1214078954b275604340cf83691c5e163c2cc859b1d9a4b8c5158015088603040c78549088a25e409082a30a4d067e05480a504be4eac1b883632a96043423d8483069612140cf92fd0bca0ddc2e6870a86ef11ec241848509220ddc9c182cd1a2e114c35586a72ab221c447d897707461c5a0cfc485076e1782054c111090611ec2ee810d02020c841b6848506e228dc4b189af1e1a0d2c052825f2a9606dc9d58a2b26020144495819f01520ffa0cfc16706da507c0cf86cb092e10fc2a894fe8bbb11ec24180a504be1214211836306da4b340868101064217722f2cd7106ed1776a0f82d30296108caa581b727561cbc028816702d2166c2f2802d145619921ffc0c10a92177213fc27f2a7a0ffa332c5e1015203042a4864d831e402a0cfc197033d11166b88e54877f392c4b542358ed20efa053c0a7088a08d2285c50b0a91177649a86648afb0234ac6451389460ca2201c93f05360a842be40a5822202921b3cda11df5029608680a483b713ac4d741bf94d606fa0ccc27300e200b20c4cfc3054643aa052c41d03b602940c482dd203106262a981db0202097c0cc81db014a097c9fa8188833306644c641db89ce076a15ec19f0369076e20e855303b6040412f84e10e1a13ac23d8411014a0c9c12f81b527b2014400c85ad20320b5c2cc8d11087e4c2418e93f885331afc6ab41db890a132423d80a50532154c0808a010822107427584e103b6192419d8c0517fe30045b0937d17c5076e0ed8399070612141cc808f278612140479329040619340c7836711fd076e19d839903b636ac201835b057a2f62201c11f080639aa222c51308890a662a980a50992097c24293f5036a4f64208841d09d60a6416b8a4f1d9a0bac375825f036a059c2cd93f51c510a6624286cb0c92154420c82990bb91bae2a88561023e23da365c4850732037c2f042998532047a2eeced124c20a662ee903b05324762326c7411d090e0e15e8bfe86cf352c05c8b7524be2e5215ed25f17ad06ae2a89548833f01442d640a5814a06ac0cf86ca814b067c1b6941f13720d8c1b88553057a0d9c1708383014a0e7c2cc85a114521384375436786da121415e9329064610741b18553069613240bd80f119fe037c3b187690bc228f402984111df60d9c2938279055d0af60cf836d283e26e415e8a0907064ee4264841110890af61b6941f083a04041b183710aa613243f882bd05ca12143248485140a17ac270808f0dd50af6313834b090a0ba415e80df19ae193480547f183564af4191836d083a0d2c2648efb02f603c4293893f0fe2101c4ad47f18b62015c03d87f1110610441f082ae929f0b9451d4845926a352a326ce150c9a320213cc845006e09e23c5c29323951d762848e248c3b18742299274888f111c85890d708aa434a223c4472512115c95a444788b611649424135826a111a287c7950f161d72223c0a70a1e111a1a2d3f1129e0d123e5c7cb23551ad61de941e8b6716cc35a45b18b6e16cc2d891a48747132c1d18c9892ef32fc7578c9c8243434c8ce92b502424a7a49fd17916a6347c8bc41db97ba2d945f681db181d1c2e49f870a8d6b1bdc35a4975a3321bdc8d247cba33a0a4c8ec470b9e0e4ea43e5466d8aca1c2c21644618cda399a09cc461027125be230896f04962aca15cc243057125c6164908e92df118409c8b24875f0ebc78c8441087e0cdc15d496ba04a407c2298fa6927f3b340478ee50dd62812326cd9d0c9924be6418e3b18dd04e61298a30818f00640168139018d217e42f8afc8bff033402585fe90bf2fb45e0885f17d124a62408648861f2fa45f08a95061e2fb2491caad1b3a2b1a47fd0d31f5e0a8c83548f984fa217a479c1530aa102ae34495a8809f4e9c02780aa91d315542ac855b19a903d607a891e919702044954237846e2cba2f7c7a70bde1d0a430c22b047226ec0dc46bf8bf640ec1508fd68273218409c455d8f56157211bc2370d7d04861668120857703ac15d46d58f5a1b5202cc04100b12306122948891370f2c46e483f83f6290241ec7611495209e13b89f88fcf133c73747d586961f9a3e5ced926821f4450847c785ae06d23e1c0db10511e9659c8ccb1b92) (ReplayFast.packedGroup 6 0x159409c42b984920ae215dc6630575099624282648c33155436a415fa576057a2fdc5fb1a8d16563a092ce8763087448f438f8b2a5422173cbcb09962f12132c26504eb037c74442658c920e3c16e82e10762044413287610f1d0996132838f05ce1fcc16e93b90de6005400e81110c9209d420e87610ee2285c3264265871e1fcc30c81110c920b7417583b1001e09943a28a7d20320dd419c8ec28fe70e4c324478f93261c9c80c438f8c9252c41c7941e8f17154c78642218f560882216c42d22e11c465b0878f180909f612b890a839b094ca4f81cc82631e2c8be410baac2140c2d0846f094a042c09841b3a1da06cc89284211f8a0a5414f90f704fa444220dc71112b106ce0d98fc5054643b213ec6b50d1a0d2c70382d305ba0b9487f827d0836449c17e90ed122a043482b441b8bc609cc20d41b3a1da108489281110366449c05582a1222106ce0d990ed059a415c164830b21fd06ce8768421224a0a84888840b022243b421091250fe602040d9911f052e43dc07f89ff2b52120439c8d708fe70d2c13e802a8fe301140f9462d8d1218b23ebc0570fae55a23f6c0db118114ae298852a8f971f2c50f8b5e8f970d7c1aa8b1a89f313e417e44a78082129a3b4c2570032020c040819b1e52242a259c00f096505ce007817285bf0b7ca0f4723958e50ac55647118e461c4454847579a5234aa2a4c5490bf11d1630c80a1058517864ff85e08e5f061475c471780760b1c619470b8d2e1bdc24746f18d3a45aa374c29723511b9e147859b0755088632a863504411b0e34a86ba880b4ebc40c8f12879f0f3c20245ff847217fc4f380452909121e11582390371031e08d887680db01b48da9163052a0a5c063900c888b011c0d48d0482e701146c140c7884248ea036c0c7247601b4210900c80db01b4760827305ca031c91d85e302e6106c91e8487212a11142dbc10d2b511116063868d2475106e34285c5088a25420b9c173201a1c5c8b141738b6e4254063923b00da0b748f2916302e648f4164841b244a1ba456245b7818e48ec03682dd23ca0b4c8b185b7201a106c9128173247a2ac405d93ef108505ce063923b287604442f1868512a20bf41eb81728b6f031c91d856b80ea1c32243c0c7247602ec38543cf834a121a063d163018e0f3a2b1c09f1159031e03682dd23ca0b8c1698ec10ad616dc06385632129031e0328273008a2b9c082882b033606b437580c70d8609022dbc56b00da0b748f282e305a63b042db8563212a1bc4194456ba47a1b9c2b591628de32b9c0828e0d1301158e8b1803b0ac516de8b18045122a42522b1d1630b6e2ac405d884311024d4c2b1456b8542485a2b1c415244901b62b186b500da1bc48068195018255422b1c6b5065101b62b190950e8a01b491d91630de24034a3f93eb283e163c2cc80f1090a0e2c1cc86450e5e48f405d856a8e5f458c16682c7247a52c48f246f180da48ec15191628ac71ad490b91630ac60a7c8064487801e121a2b1d47f15ce554435a858f068b05ac1a2406d80da4254346856280db51ec0369481201a178c1458ec10e1602ec91e868512a23c34378470ba2c61c2c3ab8717853e485a385d1630e5e48f4385884311022d3438b47578eae0ef4aab4757a2c61cbc91e803501e2458c1668745017e1fcc97686b50e170b4c16e870a8e8b0234045922b05824792397d1631d821a1414f8f0d242d1c5e20992248e1b1074018470b95624792375c9eb18e91ba62259345013e48aa373c11101551b8e03f95388d97383c2688ef4839b03e4524896e829b05340e646bf918e4d4a332c39b048d049e09389e28b2f1d145f1458b808e06e206fce1f0732037c6f741e9848a02cc0f444bda35644dc3e5442d858e47ca089c6530caa3092080c58b0dfe1bec8d140df822200c434486490aa63b0c34486490aa61994007859701be3d7c374837481bf1a2432481130202154c23d81110b9a171421184bd04821994a0f80df0b1e2824371407b80f610b2355c321042519b608880308ccb04440e7c3bd0061021e0238087032a073a2f2c68314f91776abb84e90ede1cc22cac8d3043e517a2bcc3590771152633582fc8a5339fc4398803113a37cc07c44c58f6e513475744bf8f661eb460a44498c2e1a6a222c86913dd10fe24189ce87ff003c24281db1cfa22bc58343fda2ca2e4c84b4207801e12145f68beb040e2bf21dbd4fd0ead0e8e1de802a86ef2bb44e7436995fe2bdc4b28af486931304a5c84be8683412482a82c920890af63cb8d3084f309e4956427d877a444213cc2791d7e4a0a13cc45708aa434212fc1310ddd08ee1fe84c4846b52bc49441f980fe27fa0fbcf1d09d9076e00784850bee2f2458388f9177106de22691cc832f2f0442f827d175d05a61df82a31179033e26489cf010a450a062cfd9030a43a2054cdcb17b902965d58cc50c6a330a02ac00f090a286c007848500a9021636f81ea80f719b4294400f8aa601ec00780a5090a021405480c50416076c0dd40c581520214052807b018a097c47e80ce81530294054807b801e021420e807b064600c203dc00f010a107401884090826120c05281010d6a01ec75581f7032e26e203dc085006212140078f0d077a06fc1a580a503be097c0bd80f10a3e083c0fc8a4326020dc41c8839d033e298c5da81692772)) (q (ReplayFast.packedGroup 6 0x154c03f40678aa6019a2ecc553128d16be2a9886a8603154c18045978aa6264a2c9c553131d16462a989888b1b154c4c345838aa62612294c55325d1145e2a989808a0b154c4be44c58aa625ea1eac55307a912b62a987a68483154c12044a385ca179a24dc553145910a620a83ff882200c21fac531049253ec9b0945887d326949ee831d0dc20dac00782fd0d1a1cb21e6c2510ca6036c2948516878f154ca9c8de90dc50d5e2a9825713c90c462dd844b1cd2240a179c07500610b6e06f814082e3154c0b8428ba83e015417b427183ce20443fc877500f2051210bc2f30b2e2d82106c1010fd645b2039c66100e5081e1668ac48043008487841db883a3c120e4c4cb238d05c608e934482af3b1455d4143802617820a0c6170d12191a08ec1110dd5044e12784c481c30d7ca904055873201542428649021a04441de81cf083a047202ac399090611ec0a08207001e121470480e116122c1458380550bee273c73e40e1890611ec0a08e0905d612140e480e1181e304c127811281c30724086848308f605041038e09090a192408882eb001e03841b08031080e10441af9263028639aa070c48514de003c0b880e1042e12140ab8c0d176e212c5e341c9890a1924241847b0282081c086811105d62eaca938a6f06be383c26888d1119a246444c81c906c2076c0ab86cb06ae1d4c5e641c98062107420891171cd617dc2128bf7298a2ee20abce0f11a623ec468891909a20d7c24281db115e0d5c3c08093179103860ab8113176e2fd46088bc7181e03843d4884a82af003c2428c130eaa055a089c6770eee13440894157890a055c6068bf5178e194c4804157890a0ffc3bb86d3179105062418111072e0e641b78031083a15443888298823b047419d41298b1a18d43d59432823b05dc80c41198caa0b6a049c7b10dad00d62cd8311051d0036006906c802f3acc9718015002e2852006c011080242e40069053284e43640498401217216f420a803500ae3ec201ac401217210448678119084a1054a148fb10b2200d49aa883125da22141f887e907ea117c2c192fd08864234044884f0565046625484ab21924f0c2c9942881270f2c2de826b0022189c317893f01264bf49dc907f08be0df42ed805f21261a5c46e400d801a1044867400d8022105401f85bd0c4e0034447883b09224d54049c2c1127d00362de8011080242e420a8fb100ae061401f86270126174c2c285db20fe00341f884a90956432425190930236046442883090656051c406883705164d5416e893e823320246e8400d880242e42ed803f084a117c1f492fd127e213ca5e92fd211a100485c85db20fe16142e9858325da2284159800d0112110c22085910b4213bc971849b0026005c864828f0cae4f02049c18500ae00fc1e585bd1b6236d43138de507ea117c25484ab095a4bf4864893f211a128c304909302364d543f188311072036c049880f105209140a040118022112c22980c5039242c408c86390b7a10547d88035023a414c0ab8323062a43648498411219e06140944157882a3ec414f90a0823300442258453039242c40ab80c50b7a181c08c9053023b10547d8829f0642428208ccdb30822433c08c90d925be1054009801708023ec485c829f1b4e4284106811d219108362e786a30d6e20bc32b8505147a0f1c2ba87652bf61c6c3e841199b6236d446b864d106220e486492ef101e22e40be84151f62061494388df001a046408d909309464bac25484ef086e13543f182530f8507262f681578022112c227928502ae104495541578022113c2259285082a40ec008844f02ae031414f832124c1055e008844b089e4a1422990d3009a448420a92e32076173c0c292b70022113c06285bd207600fc0ab8129246a0c542fd4157818a0044229844f21a6112c942863911ae20e44078157023648d40e4814503be30d20e4c187062a49820abd287082a40ea062c011089e03148ce412982361a5cae740c58022112c8be80c5082a3f62062c01108a641b402680c52b3608340938157001e54b2062c01121d2460c229906d2af604a48d1841100ea16bc0e49191018a1a5c331915e818b01d48cb80c5234618741a580570066181c1e6862b0dea198c8af827102364c2c9438809101e221441687d31222176c2ec84290d7a0fc43a887188cc7465c06283150c3918ae8cb862b094612a4af084d68c57457c35d811b1dc118760dd873102022d220e4c11d232d04a622992bf20d9047608e8033030a12ac0e481468023462c00881292186189c30e9251082a0a7c8174011864204a486186270c3a0044208929a8023189c09490c30c3a462c2de82cd2232462c0089295082a40bc01c8401052a4a3c8e883cb00ae198c8ff82dd0c564a9496f86a30026005c9e08657051118ae0c2862b11ad004620a902f08221004008466381160c548c5826b223248a408d94be80234a6c008928e82530434066866324ea1154108929e824f04a40938d668dab04346c14663809a4b8c20a918b0b1e40bc086829f052a49448e880cd1e9638140348c568c9b20dc4708839007e1a5490286c280ab015400784852a1d18fe63e863918d916562dd863e8af309342bc41f98f4207e2064d59b01910186acd80608acb1f042ca414d82ce0532034c0691c5508ee372823a857b0f6415e413992de) (q (ReplayFast.packedGroup 6 0x259c553442f885e34cc1528e42885f0a8414f8d6886171e142ab821904461de42aa86651cb234249d28ad485b710bc7cc830b1eaa14846ba841f05b5148629085791f2514861858f55085e371c7cc430b885e3e641858f93084210242e286831aea3ce415a8889112a3a24aed8ea2861714846de85791aea102c1858f391d46565444995da8af30a8c72745219c9e15e478d8415082614846ba45798b861c1a2b6c55b0aaa120423c8bf4899b1e142ab821904461de42aa8cb718162b543568d08891b4b9cacc442f885e393a21ec5bb2b1510be21784cd1e3612346de84590ada3ce421e82b48adb10bc15184091f250ad62ad85590569154e22595be891b12347c9842f021a1a3414f95a91ddd14861518f92899b12342098f92891b0a8c217cd75085e36f420a848d1e3510be21784151e3510be21784171ea910be2ad85570c0e112c21792ef10f22d3223fc55b18da155423b8c7288eb2914426838888db020c04084fd13bd038e1a58ce70ada224202ac05501c511967cf8fcf08b23f6a062c94d0189038e071941e818b0efc15280c5104510fe8b2845922e510ae37284f887a71bfc57643cd8026007446542c584a250120f5c4810965057e50983b68297154c098411388ee1024205874c81c70b4c06740d382be2c340698113073230c4071839716ce1204615815f161a033c55094fb11a620046a08bb282270d6460e40d3983e034c60e81eb16ce044c0a58c2b019e2a840af8b0d0f5a14b403c92d7176507ae0a58c2b01a630740af8b0d019e2a8429780b5073230c43d692d88297034c60e814b073230c20a5c1eb019e2a8406d815f161a120460f8c2d0f5618cca9589071006535a069c0d308ee120461183cd1859034e61580d307a6309a069c15f161a033c5508c2b0496034c0a586df09be0b146118479185a10ac61887bd0e7a52dc25685f10b510b163dd80cf1542057c1628b0c885724f460f43d3819e057c5868aa102c21334a2443cd819e2a841e68c1e858b036c232425582da095c1ab858b26b9057e07180cf15421204615825302be30c43d68479183e308c296856f11a620041628bb282bf120461580d30c0213ac0678aa108f2307c61180db02be30743dd8bb3019e52b4550415f9b1e034e0678aa101c6034c129825481a7034c60e80e3185e033c550848118562ecc3d98479183e308c05b95371002234c2b7852f0a5a057a1c0d2bf0845034e07180d304ab120461540d381a62c346e48c2e81a7033c550825104aa30bc95d88731006307c3528d9d0a5e14842658b671852309c0e885db01a619645d9425581c6120461580cf1542095460e8bb307320e5c1c58c3116ce306405983f484ab0d6c61741eb88ee308a0afcb6702270e6c61840e385ee033e0678113001e10fc241825501c6057c67a863508f64fa4665415f81c6044c067843f02be11eca1583d31c72325a0afc4850c6e38ca071c0e3001e044c0a580cf087e120c12a811102be18dc0f5838108f610aa1c0c34b16260d641c08b44885709543dc90271cfe21cc32988d5198e332c2368b3883d71ef426f86df0e7a00c4256834b0c9d057e07187bd0296044c2418111090a0ecc0078ca5183e2cac1ac8a631b3a147c264842b0062195436f873d03d61e2c3b940e3801e044c067843f0906095424283b301c6057c43888fb001e11ec3d286531d5e4eec654443f89061214089800f168e0d640a58cf11b3a38b473c843f0d7633e221fc485128a329a1c0c6e1114e132492f425584aa09345a240cf8226052c5d9843f0906121460087b9001e2c042bc887311aa09341ac8bff019e11d460240cf801e121423d8bff18022fc46ce83810be2033a21fc48518021ee40078b010af221cc46a824d087e30142418bff08eb244c5f1443f8d62044421f86c10d8a11fc23a86558d821b1423f80310e3e3c5c2f3443f801e2c0412684851802300c21f870485d712b43a08654849f1eac5d4407f80fe17ea089c4830296044c17580550e4e1cb423d8c77001e16242428c851906093c3298e1318dd1cb602a8bd68e4f003c2418a3908f61aec3938c768cef18d433b4727890a32143298c89001e1624641824f115231ba089c05508f6120c2428c8518ee1bb400785891e9e044c64142eb990e0bac617471b86820b2c16690de8e33448c87482cd20a51c468b4916b09e245ba387c2c7120505268de907521e246ec0a491c08deb1bac3ef4131826234aa0d7c1af268904c63ab81308de71bd414982a123b51bae3798293054241fa0d7c099013606bc63a45538dd6154c37984590deb468414d913a8de741b414d90588dd7168c22c87de8aa70a4c150907f08b2476a08ec5530239042e2a9810a8dcf154c4f441278aa6049a1d5c55307551b962a986e681d3154c074441b8aa6106a371c5530ed11b5e2a989c28403154c10043cf8aa60f3a050c553014117fe2a985fe880b154c20243b78aa60eda12fc55304bd1b2e2a9894e8bdf154c2f746a98aa61aa2099c553026511d62a984748987154c26146bd8aa6279a0bfc55302fd0f8e2a983e28d77154c7af450f8aa6143a331c5531455195e2a98c568c37154c30d46558aa63c62326c5531e2518be2a98a608c57154c502461d8aa63512178c55305e106be2a981ae8bf7154c51e45e78aa61c3a2f0c5530e4d176e2a989f080ff) (ReplayFast.packedGroup 6 0x3b1a29cd427000114d6aca82b51ad110de193800085b71a740918b40802f000400b83271af502162da83e0802f005c6cb80851a4e102c6cd84211b6a072e2bc8b9c810b005c6cb85590aaa02146cd84071b52061426a88b710fe24c42048db4810b005c6cb82b5046a22146d48879173a173200bc415080210446938d9b046a36a2000c085002e000469381cb1b01000620a80008397005c042800108260a8c6da408580021044042800108260b6c20a8401086e14e429a81ca8a7337f43418de08a6b08d479785218546389a11ac5590aaa06142dc82b4810b043404241cb9ad21a0c6a7408584160332000c521000214d401b85390aca021414f8234810b000429a8521006e1afc32a8539010a072c7c2423585b6021411a83211dd114e600085350a4200dc16d85390cc61cb42c5808505b61c9c11a84071ef1162e04282db1e5608d479a4565810a0b6c71e82351c9114e604282db1bee08d470145358caa000400b808505b6155c2aa8d971e2a3c243a98535118a14e40ef80cc8a6b0b6c44280851e2a000478485351df21d4c290855b0aae155415a8ef308d6332c664856519a1148632a8001002e021416d85211b2e3c547848d490a6a1fc477c4535889e515a290c71f0caa000404285211f0a358c29a8df71c7a010c0e5c4451e8e082c0e5453580020b6c020840b1e56162c2108f808a43148429a80430e7914d6042853505b51cf671b841f1a6514d611a8d6f083e3de2290c08505b614d46b78e49008614842108f8c8a6b0b6c2df85348e3f0b6c2df8001002e02146dc8dad0a6b115429a88c910fe4c9232ac71f021a005c32a471f8002005c38f873c846b16fc11a471f806e1c7a39ec10d1b2d1cb615a934b13651c9e2038f6c8e3f043435fc2db0b7e005c0428db91b5a08d622a86bf0a69027e04f809d04691c166a48e21053e3b1a35dc4211a9100060008211186a0002327c037008234b22edc55b0ab2155426a88b3116e221443f864e8003005c16d8d97000235ec02085db1b5214846da86630842349a331c5590aaa3af40c28cb48bb7005c02082db080e366c2c585cd883a36d2222c553265a3972000c0171b0200046d185cd088a36a22e6c0170b9a349c14f83211b21173600b82db008614842108db48003005c16d848b0001111600b8321041e3644222829f1a4d0fde2ad855907ed1146046855b0aae1144ac785da886f17347b94017886e005c208867c802f10dc04280171e2a104c20a8f8d1ade0a8c7244017886e0b6c2ad85590cc61ab435d8413082a3cbc6b4805707e2222c44492e7112a37047a684132b963d8400b85a908b63e0235dc6ad0ab615647798f0f0842352402b83f1111e20ec9988e208d5b10042048f0e8cc71ab420082db086e198c37b855b0aae15642aa84d311664bbc4508dc12b963be477f846b1cda16a4745845b05963c242818bf28d5b0b6c21b86630dee156c2ac85550d5a3bcc26988b325de22846e095cb1e3e3c8c00b85a908b63caa356c6630d071bdc2ac85550d05198e78284150b9b357c2b6c2a31c6d10de04282db007a15b42e684370a423de47938579087910de2b6843705b600f404286630b163cd2331c5bf0e0e00f422c843d10f221fc44288c92b2a3c7c33185351e55198e2ab85550a0615cc65b45cd8ada00f404282db154e21e444285a908b23e3479a8421056a35ba2d4c5550af611dc652457b8ab6325a2b6c43705b616fc383803d010a156c2ab8409080e2a9c2bd887f1f1a3d3446484590a6a11ac2b68f808af70b6c2df8707007a02142ad8557154e148443f8f791e86232422c853508d63db42b6c503193510de16d803d286a02147b2843d10f2221421b8f230812101c7b085211eb510deaca82b501473d842108d5a810b0b6c3168437010a16fc0518001007a1c1c2b694351e7a185c97c86471ec2037c718841f0546356a000c55b0ab2368ca1a95cb000200dc4518d27110e102c1f88d9a81470b6c31680a30d1213340558d910af6107420f8db5054a349a2bdc5590aaa037c13a8da90c8e362437d861709a6367c45992ef2bb513362ad85550999028e16d8437010a156c2aa85cd0ada19243a785a901461336241847b1995028e30b864701be107c04785e50156028c23b84cd0a063e046b182a51db9028e24480a309b615ec331456d8ab61554242856d08f2120464e80b71581173634482db086e02142df87070c921d3c2d487711e8d10de20885cd0c5a0b6c2008413086e05043564437882610042e6855b0aae15642aa86bb1e4e366c797808d0dee134c45988b525de2434aed84371d1e161c74d85b38e9e16ca35dc4150ab6156435d959507e2015c6b446bb9116222445b88952bb61c7c35d87051d391c7e74a87058d1209d235dc5590aaa1bdc26946ad8ab215547a68f1f1e861bdc341c9cd2b2902162ad85590cfa037c042842108123524779805707e2222444a86831d124be411ace8b2bb63be2042c67d1e0a18b46cb82db0ab63c3c37b8085090611dc11a80ab0e622fe45c780b9193d02162aa808501561cc46078add016e32fa042c55b0aaa121423d864911d2021466f467d883a107c78786599a920a8c71046558222349a327c60b07e1181e33e8ee48a4315642aa85208bb7155c2aa84512b4516a62ab85550f12115c87a458b954e15e69a595948a43))))) (q (q (q (ReplayFast.packedGroup 6 0x44e07495950217221443c8e70820f03b400180a300023dcc6f88e37064a0a8476b40ed81d2000c05180ed03963dca076c0e90006072c72180e90396000c00b85c31ce2176c43c817b110a0fdc5738e7a81d3002c0018f0f0cb2002c0518f0500063c3caca888b116e03a473082971c4103a600b8107008a15642aa80651a6a1352001c003014610840748f791ade10dc11a8e0281d3000c00b80ad0d0a15e4ab884cd06160332001c421000500de00b8de7021637da001c00b0006352400580a31e0a08d421b8ddc80070014001803701d211542d440378b7600dc4c582b481d3005c6ad8d6302163552001c55b0ab216ec225855300064bbc1f888791ca5028e005867d083e10740518001085e0c8c77140a3883e000407480a31a660c941508d4281d3565444288791261028e0e58d2c801700042e792bf002d0016000848b0016001405194271be210542468d5e81471044002c00501d2028c6ee40e9ab32228c443800b000a3c140ed841f0a69028e00580051e0a028c16d88a3110e0ad420f8d488147000418f8eac8017001400588a3110e028c0748ddd046a3524aca84211e1d03a600588a3110e104c20a85348147228c44380050002509caca85391e1d002e002959905b60004005831f284e3ab2005c017000255ec6ee40058ab6155c2ac80a3092a124c002800a8147156c2ac88a325ce221c43f83ef07e215fc30540918b020f8200bc0910226086400b823b007a156c2ab855901461254249800b801616044c583f0814708ec0898219002e00f42ad855911464b9c443887f27aa0fba048c1130432000407480ed012215dc1118573086e08ec6f58f5b046a072c0514113800203a407680910aee088c2ba8573086e08ec1ec80170ab611ac24c85af0816044c240815504b637ac7ad8d5b1eca061422c8b2884b7000404880ed090205542b984370476005c12d8df11ef21164ad3425b80020244074846b01da12040aa84370476005c2ad825b1c06116464b425b80020244076848102aa102c11d80172b4e570c22c8d6e8447140c237825e843308ec0748091002e000423b848108923cd422c857a81db03a404880010ab611dc240844908a2325a074c0e90b9a10dc00b823b007a155c2aa80ed1e8e379c0f38537119221fc1ee40ed81d2173400b823b007a56b4977887907b903a604880e90a7e147c11d801701da1134ad692ef10f24b7400b823b089a024401e80010d621e143be855b088a325c6558eb108fa329a076c0910476005c2ad80ed1ea211640e8c477192d03b604880e90a7e24a2074c0910ae608ec00b80010ab6155c2ac80e9089a11647a885cb0ed6338466482951aa61b7c35440e98aae328a048c0e9012203b400040e98122005c074848508f2156c2aa8b8d193a02d456040e98ab615540e88c9d0aaa03a40e88017012211ec28e41d180021734224845081d303a423d95e881d3024400b85550b4a2fa2048d5e9086e08ec1ec80010d621e143c185570432088c3bc85590aaa024448b83a108a232dc65781d1116203a41098ab904b611fc1dd887310e2200c47d84792bf20fe465e8cbf060e19e438184c929d10e8604880010aae15542e5876d0c962b4430b94730b9a32da048d5e9000202443b58662852b1dac2e584850d0e197c342861d01563a1a048c001012257a423c851f03be08ec00b80010d621e143be85590aaa150c1d08541195e32f466083f9052a3d4475885b50e0d0a5600b823b007a156c2ac85bb087a18d43838879117e0a5478f43a18a8657a423c851f0aaa11aca9384370476000435887850efa1de42aa8e031e6a072c67883a119e9198e23c86488bcf4b9416d45cd8476005c22684571e8d150611d80170002113422c84571ea205547a3445ba636101c69d44518476005c22c84571f090a5600495c484bb1d7c2f3423b8002173434184790476055478a80170b9a0a542a086630d0611e411d825d0aae15546758cf10a8629fa12ec555194908ee2e6825d0d0600643318017052a15046ee80010aaa3c2448b867d271a08ec34f84511df2578c78a845b19491a0eaf48663802e0a542e685410ab6155c23b84810cca24a478a866319b6326c3198cdc8a8337742ad854108ee120c64b855b0d06195454446838ab602e405a8a968a8300042ad85550a821a0c5c64541800215542a08b810d07079c0768f088a8311ec2aa8541151a195605b8b608a8311ec2aa80b90b49097600b85590aaa09742a08b9f11d211ec65780b5159d15062ad8559090611dc5c58c99016a2afa12ec5cd0ab6155c2ac825d0caa11dc2a08cd28cab155c2ac855519fa23a42a18479195e340c32495eb1a0109762e682951e1219542ad8559090211dc332825d0c92326441f82128cc715040e8825d0425195628f80170f0a155c2ac855519fa32bc47481d108b611e423d82131a022b3c12d94111915173614a85cc8bc710046f0448d856a08d4445848d1eb5173620984150b9a34b46fe82a31b8517362e684110802178c71382351c6d178e208841308020a8c79782351ee517362098001082a35a469982a10b730c8c6a1458b8802102c32c86ac8acb509c7794295852a159229cc2b50d750a5629c86bb0a7200043468e21053e0a547638e610bc64cea2b2c5391e1e159432c4579889200022b2cf0f1c420a5c73082a12b4a) (ReplayFast.packedGroup 6 0x43428f81c5081644120e2c08d08b200f42dd843d117e21e444192ef0ff256346e08e01038a118c40f4219884208620eed0e3059a0774887410d821a0862112c41304690436086904b21c607a420a910f2206047c1034223a6a20894558410d8446440c316910f044e0434871804304320114210802103e6441c17b895305a643e416483108433438c7dd8219046b0a8c8864227890a1e8c1119103221618b488784550d1a4434335822721c6008416480fd21f1089e2dd932510fa23d42f885951ae6441c87c82c10041088e209910d082a087e7dd821b8546438a10cc56b1f7507a60f48421004107a6871817721f218b482582c7094608648868065082a1a240f48ecd0c92185430b828f147e1dc49638eba84330444a1d868529024e441eb82e50a32260a0f4c68903d2191a107c7670ec217ec085833d05ca18aa0f4c41f01bd0776163806b21f1075e0bb90f883ab024474f41a997f22bfc1ae8bd48323061c16a41298f761eb4748402389022e0c0118b7302520e645c34023835212040c88b7d17061ee40078a8704a2194c0e08b69069a409c01185a710de0a746f141c189d20dac4a08421143904a63e7847716f2194c9eb851f07162dbc39d812916c106be130837309c629720d4c47716f106465c1816d001e2a1c36783e7032257e45bc41918f7211a45bb889e82f3089c48e41239972499a090c29b227901ae34482650a2101a6034806504c200dc0dc943b2796059c2cd83991d4a34443e4840480d30194090820f00d201aa090c153034e0654032831b02420304144412180ca011c0d481a704c2006409082e305e10486023802504c206540d481a7063658040328035001e0064075851703aa12942608399046e07042c680a10dae0b4c09d807505ca0f0c090879512e6193419581231ae24b240f4855e82474abc954923125324804697869502460c244298902824303aca4a84ad1e7e075a034c065034e01a4171858f05120c6c1a2406b808e006428b839903aa153a01bc26102d6338a00bd383059221d2002c68d0322121406683970f4601ac3e280190cb6507c01b8121080a12140d780190322196c01b8301099203341cb941f00d6048417182b10f4611e4240884d09d60014143817903b900163648005090a006406683970e86151c00b82988243006432d817502424d1201bc4850f461f143988037035e05d20c8c68d090a0ac41b287a306e2086426f81790d12104439085d10e2a132424084790f8a0dbc015806b00321a042f0821b032217bc1ea8547002e402a10dd41f05c6077210cc48505621e8c1b78371005601ac3e28423009a27cc340941f092e193496f8ef683bb195c6b38269048216341c38a6703b901be3da82c480d701ac3e28409080e11e43928713270d01ae242806f00d6195c3c941db877a0c5442d41cb9cb646620d1c329072216420ccc52b15b2149456f41938b7e4d4a093c09d286d044e12987b300f213441af8e812a12064c3c3821f04365402085c3052699041e20f890881db0cf42f5828f003e1642074d2d52919028e043941e80030004230409f8002524204dc0011051024600087e480cf00044124053a876276201bc9f50c99005e4978e0924be33d46528ccb095e2b1a005c5cb0479001600c86c10d8a119c12e875f0d8a0064360846706021f1400c8467095a1b744c18689000a1d2424287f10061001636e8485013a1e8c9a2829102e9000e2e3858305dd000600084090009000600180011e4e1074002c00300163cbc29080048017001400084070ada3dca002c0050002357c00184071a9d00160008003083e102c7934001800a00047218409006d00160008053006e00142048d68800b001400b81850015000602980050002019c0c281870b71019e0028017008215642aa8cb50109014e20580368097077c0a24037800600dc6a78005002e389c005817b030e0e8c76540378006001400b81850016389a00bc003002e00042c5957b1de500160018005006e178c6ee4037800a005c01b805303fe012c7ab81a103461004382404b802e07fc01b804b002e07fc007949280a7001401b801700a60064048809b03ea019c27e409b800a014c00780172926024600b80010132026c294831f299e55ec04f8eff0bce3ab2029c01700a6082c7ab4053806e014c025c4010002005c0258d051dfe0c7c1928ead1d8e00dc00b804b02461a7416d88ab10b20c24196812703323982029c20b002d00de00185650001001621b8017021a0014264801700a634b405182bf1c0603a428f8091006d03a600b84c901460afc70184771bee11542bd40a380a634b40018de10992005c2ad855519b2028c70180ab0ac606ec6eb80cd031639643318b3c814757a40018de10ab2155423583f91bce112c657409193324cb42a94005800610dc6f0840b0009014e001840b1bc1001621b80031bc200142048dfc800b10dc696864f1bd60014029818b1bad014e000893110f2228416d83191b9d002e2ac8555196a39c2002c5590aaa13542ab8559116622dc450887f0122124a001c0a307ce000c00584230006028c00283e70002156c2ac80ed020e3d846fe86a3278625fc07483f707e20fbc73d80530ba60a3a074c003020e390c08580e8820f565444588b7020e03b408981cb0ab2155470d86ff09a5072e00083251b85)) (q (ReplayFast.packedGroup 6 0x21e00c8086818305ac060418184e60a12084c2010211048e11b84bc8243048c0c082a10241064e004819305420a6c86e4193a1d20a4c8794035806a1b320c1c3bd15d9060669191a282ff077454e80b9151d05f60528bec82ab139c0dd41498a3653ec10e8937119d051e12485310c6a19dc3bd888c828324fc1e99078825b149c57681830389045e1de8cd6804b009404e8496820718cc12740dd820a033205ed0d5058e481a04dc6d71b6d025e0d383a2812b1e5c830803921c9023e330865d0cbe323c7bd408da01e023480b845508ae406c3168fa4811b17b499b8bbc802700740098103020a383426240598d12122420f84b08087025402183271c21010e5768095085234840218059011e0b1c8f884570b8600f43c4887910fe221497788e1017a10b404b86050b42185c8f5808d1f2e10d48f684ef01ba546c01484a90dee026a04bc78910fe238422b82c70d12045c01480df0e16025c32291e1052e1d843b382771daa46a208bc2c7083e0a8c7f640dda78612dc25491e9083e55a47f640bd883a17140a091eb0f1221fc47088791142115c01480bd23da13c434a8493095610248f440bd81ba181405e86970636478206ec5c52c161d3c3b087670f32141473991e0817b170c13583c90d1220b42e995ed091d026e21885230d71025e34885b31db1023e02c916f00862bb434480950852348422b914101161924047876d1c221e2443c888525de025c2e280df085a45bc20f84071f9a459c6fa956908be12a49e1916b040626ac8b440978d12192404781410c0e191c8b4862b0c0a10cc72b845f09de1c44a8d84b90cda12c42444095812a0894576409580122bb434480590086348404a80970b860b1c8f88457170a220c40887f90136384448282710eea47847f680f109460194145841f05fa083c17180df07864ea432288271e7d026e00482c723e2079c18e809b23c1025e02c8043012e0c744e3916f1a4200248a8809b8236115c3cf40979a42010c02c916f08ae450404589c712d22bb4708819311061fe405e80f10d1219244aa8b7a812b34840048aed0d120164021809502824be42e580df0c9210b470884c90e9e03748a0916f138e115c29d8b7b09de0e6c1ca8665215211bc17482ac812b016402192c71a42002404b8e112642220c3fc881110f24bbc2df81e1012a10b406e8e17228245bc4e3912d22d2129c3ba81452272045c12580db053a02443fd9388812b016402192c71a42002404b8e11264221e497785bf01360b1c210809481370ca4004914122de271c8b489ab094e395c8b5811509de505204bcaed0136025a06ec2c70dd1026e344876d0d36184c2878d5306021b7c018862f022214041748239132d025e57680590d120c7434d85a10c0a1db42878043258e34841e480091aa63a140bf849f085a05242da867304da175c14b8879105a1bc48a84059a66e2bb2021caed0d124ca45769083044a425c02190a50b7e09bc04d80df0282426410a861100b2025c43c887f11c20c6c84b90a50b7e0f248488697105a174c84b90a50b7e557c37689511441025e992909680b3184404b909f214a425c6c68009264221e4441887f25de238421a89ab09de426c9759091023601643c8409b95da420c11280430d12026c97c90a120be0a8c20f8fa48137427c85290970d12420c84c82150136002482f8611012e2d3443c887f25de238421a89ab09de426c09692eb094a424476c874f0f31026e20f9097214a05440f484268087417c2e581412132184404b868902aa089410a909f0a1e425c1378d8d0b86010c3b68f07044e00a49a9887925de10d421989ab09de13dc84d95550012026c18e90908137010c2e193531106204443c83c90236051c253817d01ba28940c08111013624a40cc422786021034ac3909109f6426a112c689021b1044086421f97b6121454941d3866602040d6828905c61b9c0e986e484371a240a54219801e03220f4c68527221bb483e874f083600c20e9c0810106074a0eec0b50ca9043e6b886a1016e4b2207ec74b088100a61799015082a043c92e80fd24820bcc80a81e922da010c08882f705a60b748f7802903ba01140f983112499077608782f3202a07a408880fd05ee0b748f782d324ba49048b685c3008642740ee89b0821f07a41799015021e03f4920916d0b86010c088814102ee18b417b924d23de4274169844d1cd21c3a07ec68905e640540f480650d1a1a3c20280fd008a121423c8481043103f60f482f3202a0194346868f080a4974242866b248245b402184790902086407e81f300523994926844b1ab108661798aeb03ba0c3a0f4d16d05e64054210859c83bb0bcc80a84151da5075e2108030829b12740a641c58e360d0487582c721f9050e08285d881cf0b24073410d821a192413a92db01be18ac1cc814325c506ce623953319a9043620a803080431c2401040bf936a06ca02ec7f71185016e05982cf27462122010cab5069a2aa2004d0e30012440c20a82251f750026004910f03d23eec2b5910d0012443c0f4821e8013043400485ed2095002610c910d043607740e2803d043244347dd840b220a10f444187f910f2221497685d508b216ec6e990e3052e008411383f30012016c02e88bf017e091407d87fb0122070c6ea81d6844f441c22f92fd21f2213c55841c59f76) (q (ReplayFast.packedGroup 6 0x1064110838b18b90266655809909062ada04ccca717c6003c59580f1049611dc1cb8c970127085c2ae4023801e0bb40698481090a2adc06c8b2b00f219ac6558a23144e3294011838907160e5c62e807d16f5008e1cb836f16f6106423a8b0f25aa0faa007c00f156e008c6378093194a02646558be30292058e1cb8b7a8133008c1cc8c6e8127008c637800f156e12040f584e7194e2dec23b8245192e036c32980991956058c6548093120e200c10b80f882c70dcc01884210bb902662408ca708ee325c329800f156e036c0f58b7b29da2f8a011c00f156e008c11a80990902329c76895bd03a1026600783b305fa32940118ca9001e2adc1288235175a21cc40183b3013232940118ca9001e2adc1288235175a21cc46a84c90871026623c809880470ecc00784eb04b2008c1b586e1038208fca5d82fb0966298c172818f08321d0451f40238766003c12e8259188609043a78023194a4aec439880309d6003c55b82510766026664b825b2a6e298c03a80ad0a3e099410b402384b2003c55b82511446120423b8023194e325c3dc902701b656f40e385a710e60b140b1816500ee227405780988483310c12c800f156e094465587af077221bc439885d113a09042408477194e325cade84690b4e0a741f3824e8483003c55b825104b232ac3d783b910e6200c27583b3194a097c03a824108f2325ca9b8a63015a147c20c826582a63aaa12fc00f156e094412c8cab0f5e0ee443988030766096c12ec47905f9096e55b9389192d09661a683e91885093ea9986cf19410906a4d84b316f508f62758371006108ee0bb9078818b03147354127820a049a03ec2451d6a4d8403e41498a62052211bc39905f908d61ad8ca8846751bc43888fb10da211c43988030c6e513c31282a30ce908c60a9892c8157015405542278d6e144a0dcc48103d609840dc81bb001e00641458227010610842d682dd0425089e13387cf03d609840bc81bb006e003c23b8421093201fc109c2170de9080610084eb03ad0806275803107d2146404081f31032218417441f3a87610120e9c2f7008a07cc2058eea837b108420f8730836702fc03640c18182554205fc93b059a25c2036d1a500da108495c406d80da0a84934406d88424ae403691df052e4692036c019234a569420a928d074605ec0e980bf00d905f62de94f682e70c8c37a8177063a0c9c0b9804320be35e484b417382da107c0b982a120a6424c85890cf0236170c4ab4173a0da411482e9061141616d4a07416d8c3e0a8414f8fb0801b003486b4167854a0a74198415f975605f20a2c2d1289603da099c245016a040a08ecec918ea0124032802c821f1eb41d8950681330804234407d8a620964059945880a7054c12b82131d5625b411986e2806b14cc490402195da05dc0f0401b8bfa3ebc1e8903c80070e5c1c8848704ae003c484941f05fa1984001868f0265000e00782fd00a200644ef941f0cc2095c115839d00160e4400d82bb042224240f58329006a3444010868b000500d600c890f0d921fba010c51f0042172c2e785610296298a010c2fd283e1984347861c8037121c484943b051e1b942c785eb06524e1c01a400b80a6003c00c82570456014413e83970722242400586b10036003c00c805104ae08ac35e827c8017003c00c805104ae08ac13e86bd0132002c029800f0032095c115805104fa0e5c1c88909003708e40cd817308560ca2005c05300ea003c00c805104ae08ac13e80ad073a0e5c48481eb03be05ecb0083230472059c0b68173003601f401080090052051440588b5021e003c05680750042006400d832302f6047426c82030ace01d4a0f84f91e7e09eca1d800b054e4944932844f0d4d043e0879260823b463403a92c901ee1ffc400891910e21c04a058668804336840108351186e080c96b852d01ee20044389465188101f6259890f0d921a2403e410f878e13e204cc099001e006402882572c0208ac029827d02e608e41ce839712120bf427c80051a220a3a04cc5f100a6003c00c805104ae08ac13e80cb04ae0e444848099023a0ca4372812080a7006412b822b00a209f448481bb021e014c14792cd0b1e0e020a6d18f054640ca087c00f0032014412b822b04fa24ac04e9485072e13e2028c2570456242400780150106290ca4281bb2bea0db402883911d56013498e815e80a3020c52181bb04ae0db41a595f5002a08ac48481eb001e147c1088391029a014412883b510de21cc42e8803037a08c413d828f0b320b0c17e86a508f206cc06d80f9021e089a118d485001e057e17e84f90d1e057a0dec1bb001e02aa028c083148606ec00781eb2bea0db428f814d04220d2c1c8805107b20e740cf8c8304a6080c11886a7021e15bc46788d3112e200422e95370c7e11e40de4231991231bc1188c5a829b020c0dd836d001e2ab428f808303760d2c0f5800f029a13d2115c019079905360a98257003213241e6837106da054c0f5800f00324b24521816d01060e7418a83570a8e05342e440bd92f202f416482cd2115089e83c8366844b547c3ea8028841f198424b42038f763a82011c1eb0045044e2fb811281db1e340764199801e0662053c61b014d009600a8024812b0af404a403380661cba100c3cb0fad07a68d383ae800319bc00041e18de6168a0ccc22b0bfd) (ReplayFast.packedGroup 6 0x19430087c5080905b68af9093059a48e20b4d053059a448a0b3cbd91536169c5fa4143843207fc0fa8142816b02d499341658a0e15320b1c48704a9058610192d6821b003c086862d20b90436344810d22a6115c994915c82bb17040be415185263faa0a3c4d1005104ee83782a321ad047e0c49122822307f46838c9081bf037c4e7410f82d2040e008882280bb230c02e859e8117022ca6f8ab081bf514c8a14059823e085430b85e503da044408f8059023e085430b841f08f2037c32340fb82da054207cd5911eed03de21f905e803b007400a95a0809b013406540f3883a075a078c52703162bb2074c4210199034e7ea90391fe63eb2066c3230e1902c66b88278813f036c0e64093958a3f3203bc2fd004701f40118bff00fa0e5c01185df006a0e6467a8635019a10642a8864921a9008e1b787c900461b7c03b84c903ae1cca03bc36f004601dc03a84df006101de01a8093291a234c4008397042e03da011c09300fa0ecc03b8589072e008c01a80b101a603c404f80e881e31edc76f863c81d31edca5a9143291902c604980350f6e01f41d980770b120e5c01187c905a602c45b08bfd2286033c4e289c102c252345068dff11a22334469835317e2205443188011786199c0c680fb0716260c09f813d043a035406b8bcf0e6e1f743ed837906f6215442083090b0e0aca058c093006a1edc03e83b300ee16241cb80230f92027c4ce899f17223b7c03c8161291a28346ff88d1119a234c1a98b89102a218c4008b6b0cce063407d80f70716260c10e80d501ae02c45b887371afa046c1bc409f812601f41d980770b1200d41cc944719d203a46a0409395320e5c545807d158e0e645668147006901ae035804280fb0e5c1cc83b300ee162401a838b0126090c03e8acd013e2aaa03ec09307160e6403e8c0518d202cc0e1847714e2334428f87ec80fb0ecc03b85890126090c1c5803501e202cc2ae807d08ee318203ec0350716024c1d980770b12090c07886350f5601f4a4540f1979e027e00782170205024e1cc83b300ee162401a8a8b1736092c5b08a8b08ee024c5c4407d8a3e29c203bc07703d601f203bc4b3006a01dc5458399172a2d845cd8e4524b101de1cc809f00ee301456680b306e613ac018806903a6108437a409f83be01f203bc1df00ee01f6abb8da506e613a41f487c90062020421081f3042501de1f4803505ee0b4c03b807d158e2ffc12280b30206003a03ec73b038653ec0a3888d07ea31ac46688cf138227145e186290c622ac4431881d11c61864420953f0ca20c0c46d407785ee1d3c0ef82610f9200d403b8ac718ca2ffc1228925016633ac2ae8ccb035e03bc333849b035501de01a814707162f3a01ac1c1172e015456480f919ee043c67c87a9037a1b4c1aa807d19ca059404f8c8501e22cb4437887302c6217448c8821065e30040598035279207c403b8167267e1c0204fc07d19ca03e467b810f19f2015456481c1172e29540798b47013e0572079c0f309ce05ca079c10f038e33e203ec10f19f2071c03e8b4701f233dc0878cf90f5207045cb80551592098c26e8173190a058c5968873104203cc05a800e81e734dc0f8821d027603cc03a954a82e707045cb805515920e2c1338c671802147c0e180b3031d01f60e08b9700aa2b240b981c900aa03c4642817b021e33e407c81c100fa2e5a0e4c1c1172e300402a80f1190a2b2412284db04ce147c6a087fd103a51640ae41bd821e33e407c8cf703822e5c02a8ac914aa312c0de8b4701e232141b0838b18ce070c39d809f19ca4cbc17f837910ca208449c800e813f070c1d2835f00f21ea412286d102c2133c6f688a509421f9c0ea88130be617d435980d701b6218c04f889b0c1a52ca0decc4b021e33e402a8ac903822e5c0de8c010166071c0e487cf0a3e4f5a0e4c1c1172e0e2c63381c3021e33e41b180f919ee0154564824503de206c40e8863119e54fc17f932f19ca07240c78cf0837b312c1b180f919ee043c67c87a903822e5c02a8ac9190a2cb4439882102c606f469b81f1043a04ec07981c700ea12ea0dec1c1172e01545648173816630020b1c1c1172e14cc007410f80aa08da07cc00f01f233c40e08b970a5e058c07c8cf103822e5c02a8ac90732043c67c40f980aa2b240e08b97048a13940b9957706e211dc28f8ccd001e036c05a80f90ffa200440e8871037a33e46b28421047906f602a8ac903822e5c1229459165a319c1c58c8482e713940e08055168e03c4642836f02de00c42108217082a05cc0de403580aa2b2464285ab10e6200c0e08b97048a2c3c10e8035001d071e0e08b9718020154564814919e107060e084b3168d07061cb8c8500aa03c203ec0551592295452c8cf11c5a01f40ae418f80aa2b2446080db031d058ea158c8482bb0e2c63340f19592003c0ae80f1016e30020aec15d172e2b241ac82510cca33e43d783b910e6200c0b1818f88ee33320aec00f159202d40ae416380f209449c4415d86b22b241288569159201e407b40f180f20d64678815d257500d605a8034819f078c5804099878a09a2011c2b9051a28ba007c023283e0b4c06782fd0902003c59582d3019e2adc03c8c6f06b2093465292bb10e6200c23c825a80470e645f18cab0046329c04c8ca501e22adca23816281e3329c65580cf072e)))) (q (q (ReplayFast.packedGroup 6 0x491c68a9331106220d497688f503fd01ae08c862d00d50466116810782ee04c207cc415007903361698914807b00f41ff900e8127114c2be408d82ee17a201cc1e70072219a01ec03d01de406a01ec3d9011a024c7d280cd202e16ec3138fcd177a00f407c86d90f1219fc43e8ffb11ea4bfc1be93b920210236046820b079e00c2066c0cd1f4a24cc441883b26623f32066c08d1e064044225800e811b0f6431381190cf605dc3138119177a19ec3bf8f69013a00c40468009201e16ec1e481751fc240640668597203a4c8443c8107146e3b3c7fd41199f9a35e480740d78e764c5a049cfa51fda0b2c31383850126403a01ec627070a3e9406b827b201e00f42dd935310f2220c97687f902b60b345588717098e036408c82451bb1035e31383851f4a403c7e680d702b705dc7f640d7807a039a062c01b054a0162057c4190aa20a62048d02b1f5a114c81c408b87c601fc52389bc80cf14c4a0188cf11c62074466886311b21eb41d2875b2a82070ca2c873b18d602bc3ac869702b6019c04880d7011501de1cc84eb073a06bc07786c70f7a104420e864300ee032c23c800f107a51d4208841f08f2180434085e102ea03143ae807e8333102c8b340b5848a02d2076c79d01d90436086916080db01b4821405b848a016a0bfc7c702e901460d386e28017054c0cc800b0422147c118805104ae08ac521837106c605fc1a581eb033e07040f88747001d070698e8d7705ad066608e834b09921ad423c817f03d603bc1018efb0822005c6a5883f016e164c171849082ff1a3408e4171849209140cb416b80462f5a039c073051503be344864907320752075c17f16f62fb4059816a810b398c20a810280cf0ea406c8066809b0704a898111160602dc31c8084804b0ef40014017986a07ec108820b004a005c2c9800a802f00942db868d0d1e07bc35a8661037e05c41de8c3503f608441058205015608e40cc82e305be03bc26484111486130c6a58d8b002e0e0a012c5b70d1a001434781ef0d6a074c0b883bd186a0dd418a8025047203ac17180ef04fe01340ed930c804b16dc35a8661077a195c19a8339004907be24085b6804b07bc01283b6820b0044958405580aa041200cc019045d02e602a80b882c301540b0409f80aa027a026c055009901f602a807c80470154011407780aa01da067c055019d026602a809884070154491420180aa080204dc019013505fe02a817e83ff015411141fd803211b20fac0550a3101ce02a807282af01540ab41f380aa15220f8c0550e4507be02a84f883db00646db41e380aa1a6209cc0550271075602a8dee83a701543d141d180aa0dfa068c05501a1073600c8f528393015476441c780320bc20e0c05512b906fe02a82b0837b01549f041af80aa09a20d5c05514f500b600c802c8353015454c419d80aa2a7a0cbc0551535064602a8a76831f0154549418d80aa2a720c5c055159505f602a8ada82d7015455e416780aa2b820b1c0550911056602a8a9482a3015456f414780aa2b4a09dc637001d03e680c80e901f240740a88fdc81f3564c07c411d80aa0bf2083c8510236354434b82831b7d04161c682f8800300044668670817305fc0ee80b906b62a12017c24b032e01e4082802f17f22eec5e588bb0ff504161258079019200bc5e38df91a7a1ffa05fc93b017e2522071c7bf08f20baa065c4851b9903261c78e0e814705ac00192c4810b04ec7d940619ad60c02024c047020a018406495a0805f34941fd4003805e04741cb8481000601240a98257181e2f643da8485153601d420f847912122fd41a885a6809312046078bd90f6a121403a8e3508f2059a001c02f023a0e5c2428003153a01241a38a77083e051a024c485005e0474001866b072e087c0a982570092041c4ee404982a6367435284c90a3e002a001c41f08f2000c017811d01460e5c24080750092388c5818029073a06a425f8dfe809300bc08e839700ea0d3c0148049010a021e12994d92711021657d8bdd25422efa024cbf909a22bfa017c02f072e028c0718e23023a006449384e102c500be017841f005100be2108397283e121400c80e30992058c0178109010d00be242801901c613240b18c751d92028c7118397023a249c3448479090200bc107841501964bf40ac402f8012077c017804500921fd41fe83df15da02141c88a6511060b0c08d883b0b420c4c90a9091266245420b1c1530102058a071c0e3083e000a071c11d090213b44038029073a04741cb848101c6121409c8075182e080c2b888d301a22004692411d81460e5c24084850f8a0e74300899b083e4e1c39886e10d62000c09c811d0dfa0e446748a39148a18e449e843b0e763192001c153000504768a18efd0051028e1cb801900ca507c171811d01460674041835681470474242801900ca0e5c0518002823b107c2428019023a2b9c1cb817700ca028c0ef868902e605f40df818b02e62b9c0bb84810d120ddc014417d82e6121400c811d15ce05dc03283970146077c240868901d21fd40be8917031606244a592ca8317364c83c81c503220aba0bec173073a121400c811d15ce0e5ca0f82e302ee05f20c4c02915da2c0a0bec51f090a3b24240868900ea102c0b08029008605f458186ef069105866c980d1182e0584673417d8052010c735883282e7) (ReplayFast.packedGroup 6 0xbe229806c8057114c8d24025829a4a9200ec01d08220074007841f0d121a340028003021d0076007868d0d12000c0828005137e009420a82a30039009600286890395005e0078003000a1a240128e6b0822005c0184025804a0a940018429000a1a243468102804b000c3448005002e0efc209894d000a1a240608fda803b00143448090802f003c210841500ea000c00286891cd6021415088bc800f41ec840844b20ed000e23c8003002e0014240800f000e0ef400e80250a3e14bc5b093650362014a00ec3710696065c5fa8c0f17b2036c03783a7003a0772012c37106961a945ea818f17ba036c12987b30ade26b446981dd10024e2400ec0750015001e00b800309020d2c00e800703222bfc5828afb019e021a003c01703520074001802506ca507c169802f09921bb40158017001e1a3497e80050d1201e401d840100b23ec47d989e11f463e7c7d485d503e6239c47892ed1076001c9aa4059880200bc2648003002e1204007800503ba4d9402c86ab0452037a02cc01d283e4bf4340801700061204017840126ca0164174802506ca1f1424c820900fd0166264823901bd00ee00286890846119496695892706245443a402f8006009400e802b002e1204007834b25fa0014344873f03a201e4340941f05a6034c2f084110932006a012c481003a04e4001834b002e009405481d10e7e01e40648bf50a8a2f62012c481002e273a00ec48100060d2c00b842506de0d8417681a9005e0da2001c429001e00740018031002e1a340ba808f090200ec34784990eba022c01281a5012a02ba001c01d09021a3400b80050d120204007840b083e01cc10d80ff0162005c00e80050d1a003c001841f00ea020404d805925fa01cc10d808f0106073424c8095012e1f3401b8972812f0c346d04095a7f20e4c07680e280e7107c002868902e6052a02cc0050d1200546bc80f6803b1a3400b80950902000c5b0817100b2025400b801d0886166434692fd000a1a2403982ed28fe052a039c481083e102c002868900e64f2c0b9897f1b26062204ac00f012a00f434680050d12445c15180f6812b005c04a82a90d1a12046c98399072e154401d4095802e1a34240803100ee025401d80af072e311204ac01702ea023c240803100ee1f1424c80250aa101ce002821b001d00ee0028689018a111a012c175060a0e5c012803b0146260c77e403b8062132401e81d100f21cfa012c15304ae05fa00bc343004a00ec00b868d283e01cc001841f08f208046b28731003a0e7c18e80fc80e70d0c34480050d1a00ec19d40178076005c1a180050d121a3419d40178686009401d800500861a2433580750902000c205841f0842105400b89e1127e0abc4ad90790d021a3c1e485d50dfe17e447388eb0dd60a8447a906f20b60f6c0398a1902c202f4479817902ca0c344b94073800a416c344906f0c122784335874f0726038c31d80ed08aa417405e86970ede06ca02ec51f12bd00ee1a180050d1219ac346893f0076107c2058097074610544ad8095035a066c15785d509e65804039403b80760d0c3448005004a091c23c868d0a4e507c49f868f053a017404c836303d20cd436583370a1a116c40381f720f102661a18689000a0094a0f868d127e149c191829d00ba0b8c19081c5062a00ec23c868f0d020dd400582a30096164c7128509014e4f9c08b404b8d12001405f907900e63bb4075905c80770d0c3448005004a091c23c868d0a4e24fc33586ed06420c8c1b88365038a02fc2d888e5053a0174966895b0baa0a8c2fc88ef11da203c44088e113661b0c15780e5082204d483c873903f206140258098804b0bb435a868d06860014344833b06861a24002868d127e120402182ed07321f34012841f08f241e437f803b00ca101408580eb14321264150906a80771a240028402802f02e40074005800a005c01d4005802e00140958397006205d424084790d1e04ac264941f05c6039c0c0809f019a4d1c30d833f0cad027e06580ad01a2305c094809f0185039e0df81d308f205d4340868f0256032c14785fb0b1e180c066892702a618740d140cd8062003c20886890bda04ba051cd9301463682060cf9f08a63f4a02cc059165501ce05f86f720f101ae4e788e52285016623c800316f6120403a815917d22f849c48801083e234c70794fb17da35945f74049807a00ec01e80dd007a102c0248163083e01540fe80730759012601e804900ab00749a2404983d630d200ac03d084203e401e8015009100ee00180dc802b03e401e8417002a479c02a805901de491c8f39165212e00ec145866b01cd016602a841700b201ac145941f02621204347839900ca0594085406b80060a2a02ac0ef248e105c84b80cd22c9005677380f9007a01540839165082e425c077924700d64cc441a88f510624bb400a8417212e03bc9238ab105a6459468a813103fe0a2ca0f947f00b21a3c1e0859907ca1ca41f1406b882e425c077924700d620c49768131058233b48f3879b0181041e8f382c1026101ae07792472662459202ac0f9007a012603591651a2a48fc083909700aa479c08c9355007e012208cc0f9212e20c408c8c3480930124004411981f200f4035800325da240c16982f480ab049c001805505ba04c2083c0f901de4b0408c810723cd046607c916501de)) (q (ReplayFast.packedGroup 6 0x5dc077831d017d010e19481770082010c00683970076015c0bb80e9008203bc075893f06be1bfc00984e720f100ee02c95e700b2002c239805308e200ec205807101de01040249079069603c400981bb009e07b202cc0530016246c0084053801a017c02c805300c20b0420f8327001a0ef4077801105ca0f0c1e0812d002604940da93d905ae01fc2c7875f0c39014e030800d00b203a407782c1077a00c420b823b009224fc37f80390012014a030c00d00b203a40fa8061077a00c4032840480c3003402b80590d8e004417280ef0582018402f80bd072e106202fc39718690166020800d0582016402ec0ef078602fc024893f0df20d2c1cb839900a6269ca04805c80a703bc0758053054241ba02ec0ef00920d2c9e5833a80b30b040778049069603ca024c1830019010601c8c34807f014460a81131821004e595801300730e5c006402d816a2014757402b805604f439a402ba806233c40e825300ce04fc9fb402980ee3592013c001007900861698010802700d458081ab15d208cc2c4400987320032003c41f000e083439880750316003c601805d016e0512003c001083e03bc0038225082a002437d86ff251635e4164812102ee482a004c2a100124a02003c001083e03bc003841505424a0495880099af20b2460481772405001e20a8007000203bc1509115224635e4164819302ee43ea003c001083e03bc20a81870e620ca40ae800700260a840044013830e39c416a887f03be003445b806f09b1002601f815d1ece4a2c944804500263ae4164927b23f204dc04e802c800f061c01f815d26aa35e441c880f117237146e884d7022a12a4150822724f5000603c8007000203bc2108075002a00846bc4007800e01e403a8015000239c4441883b08424cc48504007800201d40248009059a001c03d4009800201d46bc8014800f01d40bb804900850006013800900ea0054020841f01de45cc2dd83e111061fe401c804907b203dc82f842122e2102c8b380010d62121c040808310f24bb443e83c9000e45040bb802b002244b4130803707860b84136805f038e0adc2c1808907561f4c08d9150800345d401c817b00ea005401380090082107c07791730b760f8443d87d910fe22dc4708e1700520b5402c917102024c6483e84d90b0a1a4c3a980010bf10166013800900ea005401c817b22ea25848a8841f01de45cc2dd8cef22d61abc02c8115010201041f08879110a103c8b393c1095203fc76d403980ea018c024905e800f23d42dd80410c1242bc9a8803907da0b2c61986410cde079400380d680c7107c0778075002a0f6421f80ad004e002402091730b760f8443f88c9005202148ba806322de271c3a9806b20f9018e03a8015039200a400485bb00820f8443c88a110fe23848ba806322d64bbc043860f00fa1292043d16b0d5e0ca2031ccef0d86133c0314085883e03bc03a80150392009c004804122e616ec1f0887911424bbc0148085010e45ac18e915109fe0662043c6ef00fa20ba042c00922e616ec8b784b502360c748a8407d89de024c8b4407b852e41d2013c027008f011c08495a0804f01d400a80ef010206540d0807b004e45ca03dc0ef00ea01ec042832700f9021600a83d9009203da03ec075002a16ec992887f11c201ec8ba841f00521084080955f0636454203dc0ef00ea005404081950342009a03cc0750091009e0f68d790b1a02845764017802e0d4c01340738236255a037c18b173205241cc8cfa80db0ef4006403399d218d4019406b8a7a1344595405d827600d202cc07501de002400a8c3f08420c5a001c00302d5015e001807c8047000c0114035800600d2029c00302bd01460018c00809b000c052404b8006055a01dc00303c500ce0018e78805f000c5a7402b80065282013c00316b500960018ba2803f000c0be401d80062c5a00bc00318a90046001828a801b000c08e400b8006058a003c0d901aa2aba002c54b0245000e007868d00060014344800b00ea105404288bd052e0034003800500061a2400b801f0902002c20a89350d1e0d8caa8897305c6014428586e6801b1a24001868d000a002c03a8085002e007c1b8800d082a22f414b836300225544171805101d5004601381b723a5002e00b801f06e200341de800b01d6005c00f83bd001600341b8848100222864002868d0aa223fa008c01f0902003400b83710d1e0014344868d00660ef400580eb002201743b940118ec61d0403d88fe801b005c3468003000a1a241918315064200ec0878401003a0214008800d252648e49c1811f2546468402b811b02ee057449f8a6c803b00743468003000a1a2437b8025005e0a8c0159070805f0014344802f1f6900ee00e868d000600143448075082a021437b8514803f120400f40338646005a00fc04d00761a3400b8623001e000c0028689003e12440259382803f00ec34687c5003a132400b83230e561b6c77b95cd06420c541b7941f0cc2188c376800f000a1a240bb864d0a4e24fc05f81c5003e0a8c2d88eed00664f048c980bb20b9013600b801d064601aa01dc01707461204007801d0d1a000c0028689007612449c189cf0097114c1668d168077120400e8177139e001400780030d121a3400b810f0802120400e84c90a4e24fc1de8323062a0c841518375038a25fc025839d0099) (q (ReplayFast.packedGroup 5 0x3bc3fa839716c201441c58057000a001c193831d0372005431982a8802301340758020800b01440c68bd102662fb2001c003009200c400b8421001a00ec1308049029e00c400c8011073200040778023000a1bf40f08179006e0e5c294801f003618d401a401b803600745b6401f803e00740124017800601240188421001a01240188001007603bc37e81e10052005c31a83990055005e0178e23002d00ae00687cb1b5e0442014c00d00521f244cd80328007000c0eb841d000700341cc800d007200c4020800304c2053c0088023003200040028179006e14a401e802b031900f602885f706aa0b9c0134005801a004401881530a2e01a40ec800480570034018800100ea00dc02280510f6e03d416c4003800600fc01e8013001a01441c5811313aa275c5e8802b008b0e5c5b04003801a00c400087e1000501060068039006201040118c0f000e00041aa8bc7064e00da020c00d00622c14000835306be2f1c3f08c0e807300341cc8038807b01440c680ef0356038431981588073107c01c80ae8047008c006402581de00945d38ba50c6a1bfc01e4007800e0832008c861002100f600391a0804f001c8cb4021800e41ba00ac007233204348bf807321d5002e00382ab04ce11dc97e851f117a2dec02d804a800f03bc003800b00da1c32005c06d00220b4c0208007011a001c07d8015001600f200ac00705420a7c7fb8915207d002e00380fb0546499448a91f2800f00340038021007635e2003c01105a600840bb800706da03bc20a800b00ea005415084212512013c8584021800e0db407784150016008421081e10dea052c1034021882a10840984007882a011c20f80ef001601d41d180270042001c15080e9063a35e401d8b7f02d205b40a580c6804301d41d18027054203bc005800701d204c494490b102ee47e4010891480170154006841f008a03740a186d503d600dc00884170c42002a00ec00d003a02cc01d800d03be30d421083bd0de9007602481ce8037051c2658166802f005c1af83550039000e6ed8002801f10442b9841d01de010427284e7083e003c00d8447006a17dc0de403f961600fc0ce40078842001a027c91523f100ae0e187ab0a6200aa024c00d083e0ef401d871c808703bc38c401f82a218d400f403b81de00ec021804100a60124140800e80931044021c04300b200c2021c177001a010c358804108420172021c05900760104021817701de02fc02480e9127e013c00683270542107c0dc8a0b0025013e020805902ee03bc01d804f02aa04b4009405980820d2c055801105ba0122021c043009f05dc0778041064e02fa021c0410086) (ReplayFast.packedGroup 2 0x1a0ef400680030012015c1cb800501de0124018816f002201d40008421082a001c0a08327001606e40218027030e004a002c00d0006015c1cb800900a22d84007803102de0004210841508ee00140ce8c1517de00b45fd4005801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34856 : (runProg 6 (evenMask 217) (s34856,get4 s34856 0) p34856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z6810,(R u1 Z3 1)⟩,⟨(R u94 Z709 94),Z4460,Z7479,(R u94 Z709 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u100 Z2690 100),Z6162,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u100 Z176 100),Z3639,Z6930,(R u100 Z176 100)⟩,⟨(R u20 Z925 20),Z4747,Z7760,(R u20 Z925 20)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5733 u42 42) u106 106),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6288,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3828,Z7104,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1247,(R (R (R Z4945 u42 42) u86 86) u106 106),Z1247,Z1247⟩,⟨Z2319,Z5857,Z2319,Z2319⟩,⟨Z3093,Z6548,Z3093,Z3093⟩⟩,⟨⟨Z578,Z4106,(R Z7256 u82 82),Z578⟩,⟨(R u94 Z1480 94),(R Z5161 u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2511 49),(R Z6035 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),Z6691,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3456,Z6843,(R u65 Z26 65)⟩,⟨(R u15 Z738 15),(R Z4592 u102 102),Z7593,(R u15 Z738 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5477 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2744 113),(R Z6195 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,Z6979,(R u65 Z232 65)⟩,⟨(R u20 Z985 20),(R (R Z4806 u42 42) u106 106),Z7813,(R u20 Z985 20)⟩,⟨(R Z2131 u106 106),(R (R (R Z5796 u42 42) u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z6344,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3866,Z7167,(R u1 Z423 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5004,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2350,Z5938,Z2350,Z2350⟩,⟨Z3113,Z6572,Z3113,Z3113⟩⟩,⟨⟨Z602,(R (R Z4164 u42 42) u106 106),(R Z7290 u82 82),Z602⟩,⟨Z1553,Z5185,Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6072,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z6715,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,Z6882,(R u1 Z44 1)⟩,⟨(R u79 Z757 79),Z4636,Z7647,(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),Z5607,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2778,(R Z6222 u82 82),Z2778,Z2778⟩⟩,⟨⟨Z272,Z3739,Z7012,Z272⟩,⟨(R Z1072 u86 86),Z4879,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2237,(R Z5813 u102 102),Z2237,Z2237⟩,⟨Z2992,Z6446,Z2992,Z2992⟩⟩,⟨⟨(R Z480 u26 26),(R Z3988 u86 86),(R Z7190 u82 82),(R Z480 u26 26)⟩,⟨Z1388,(R (R Z5036 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2378,Z5982,Z2378,Z2378⟩,⟨(R u127 Z3153 127),Z6610,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R (R (R Z4285 u42 42) u86 86) u106 106),Z7339,Z618⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5343 u86 86) u102 102),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2550 49),(R Z6102 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3293 127),Z6745,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R Z6907 u82 82),(R u65 Z115 65)⟩,⟨(R u79 Z790 79),Z4680,Z7682,(R u79 Z790 79)⟩,⟨Z1989,(R (R Z5680 u42 42) u106 106),Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z6255,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R Z7040 u82 82),(R u15 Z320 15)⟩,⟨(R u88 Z1159 88),Z4903,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u100 Z2277 100),(R (R Z5838 u42 42) u106 106),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3051 127),Z6482,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4040,(R Z7225 u82 82),(R u15 Z519 15)⟩,⟨(R u90 Z1421 90),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6014,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3212 94),Z6663,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z676,(R (R Z4342 u42 42) u106 106),Z7411,Z676⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5382 u86 86) u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2623 113),Z6135,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,Z6767,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z6815,(R u1 Z8 1)⟩,⟨(R u94 Z713 94),(R (R Z4488 u42 42) u106 106),Z7486,(R u94 Z713 94)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5406 u86 86),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2707 49),Z6168,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3645,Z6941,Z194⟩,⟨(R Z964 u84 84),Z4760,Z7766,(R Z964 u84 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5737 u42 42) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6310,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3832,Z7113,(R u88 Z393 88)⟩,⟨(R Z1259 u26 26),(R Z4950 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2330,Z5863,Z2330,Z2330⟩,⟨Z3097,Z6555,Z3097,Z3097⟩⟩,⟨⟨Z583,(R Z4126 u86 86),(R Z7268 u82 82),Z583⟩,⟨Z1499,(R (R Z5165 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2521 49),Z6043,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3247 63),Z6700,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,Z6854,(R u65 Z30 65)⟩,⟨(R u79 Z743 79),(R (R (R Z4596 u42 42) u102 102) u106 106),Z7609,(R u79 Z743 79)⟩,⟨Z1875,(R (R Z5489 u42 42) u106 106),Z1875,Z1875⟩,⟨Z2755,(R Z6200 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z3704,Z6993,(R u65 Z239 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4836,Z7833,(R (R u20 Z996 20) u24 24)⟩,⟨Z2189,(R (R (R Z5800 u42 42) u102 102) u106 106),Z2189,Z2189⟩,⟨(R u113 Z2953 113),Z6409,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R Z7173 u82 82),(R u65 Z437 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5021 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2357,Z5956,Z2357,Z2357⟩,⟨Z3117,Z6584,Z3117,Z3117⟩⟩,⟨⟨Z606,Z4178,Z7295,Z606⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5192,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z6083,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z6722,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,Z6886,(R u65 Z65 65)⟩,⟨(R u15 Z762 15),Z4648,Z7655,(R u15 Z762 15)⟩,⟨Z1929,(R (R Z5634 u42 42) u106 106),Z1929,Z1929⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6227 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3746,Z7024,(R Z295 u102 102)⟩,⟨Z1083,(R (R Z4886 u42 42) u106 106),Z1083,Z1083⟩,⟨Z2242,(R (R Z5818 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u90 Z3006 90),Z6456,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4002,(R Z7197 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1393,(R (R Z5040 u42 42) u106 106),Z1393,Z1393⟩,⟨(R (R Z2396 u102 102) u106 106),Z5991,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3165 127),Z6616,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4290 u86 86),Z7354,(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5349 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6108,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3297 127),(R Z6749 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R Z6912 u82 82),(R u65 Z126 65)⟩,⟨Z810,Z4710,Z7687,Z810⟩,⟨(R Z2002 u40 40),(R (R Z5692 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,Z6262,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R Z7050 u82 82),(R u79 Z335 79)⟩,⟨Z1181,(R (R Z4914 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2287,(R (R Z5842 u42 42) u106 106),Z2287,Z2287⟩,⟨(R u127 Z3063 127),Z6487,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4060 u86 86),(R Z7230 u82 82),(R u79 Z543 79)⟩,⟨Z1427,(R Z5118 u102 102),Z1427,Z1427⟩,⟨(R Z2475 u40 40),Z6019,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u94 Z3219 94),Z6672,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z692 u30 30),Z4360,Z7425,(R Z692 u30 30)⟩,⟨Z1782,(R (R Z5386 u86 86) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2634 113),Z6140,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,Z6777,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,Z6821,(R u1 Z18 1)⟩,⟨(R u94 Z717 94),(R Z4520 u102 102),Z7573,(R u94 Z717 94)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5414 u86 86),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2719 49),(R Z6176 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3661,Z6959,(R u1 Z207 1)⟩,⟨Z969,(R Z4786 u86 86),Z7774,Z969⟩,⟨Z2099,Z5749,Z2099,Z2099⟩,⟨Z2912,Z6316,Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3848,Z7117,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1265 90),(R Z4982 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2340,Z5870,Z2340,Z2340⟩,⟨Z3105,Z6560,Z3105,Z3105⟩⟩,⟨⟨Z590,Z4140,(R Z7280 u82 82),Z590⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5172 u42 42) u106 106),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2526 113),Z6055,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6706,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z6861,(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R Z4610 u102 102),Z7623,(R u79 Z747 79)⟩,⟨Z1893,(R (R Z5493 u42 42) u106 106),Z1893,Z1893⟩,⟨Z2764,(R Z6211 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z259,Z3722,Z6998,Z259⟩,⟨Z1032,Z4854,Z7846,Z1032⟩,⟨Z2210,(R Z5804 u102 102),Z2210,Z2210⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R Z7179 u82 82),(R u65 Z447 65)⟩,⟨Z1366,(R Z5025 u102 102),Z1366,Z1366⟩,⟨Z2364,(R Z5962 u82 82),Z2364,Z2364⟩,⟨Z3121,Z6592,Z3121,Z3121⟩⟩,⟨⟨Z610,(R Z4256 u86 86),Z7322,Z610⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5319 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z6089,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),Z6728,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3553,Z6896,(R Z87 u82 82)⟩,⟨(R u15 Z766 15),(R (R Z4657 u42 42) u106 106),Z7664,(R u15 Z766 15)⟩,⟨Z1933,Z5648,Z1933,Z1933⟩,⟨(R u63 Z2811 63),(R Z6232 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3760,Z7029,(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4892,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2261,(R (R Z5822 u42 42) u106 106),Z2261,Z2261⟩,⟨(R u63 Z3024 63),Z6464,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z496,Z4018,(R Z7215 u82 82),Z496⟩,⟨Z1401,Z5046,Z1401,Z1401⟩,⟨(R (R Z2400 u102 102) u106 106),Z5996,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3182,Z6623,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),(R Z4302 u86 86),Z7374,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u82 82),Z6120,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3316,(R Z6755 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R Z6916 u82 82),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4724,Z7743,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2009 104),(R Z5719 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2880 u40 40),Z6274,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z353,Z3800,Z7056,Z353⟩,⟨(R u88 Z1228 88),Z4918,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2300,(R (R Z5847 u42 42) u106 106),Z2300,Z2300⟩,⟨Z3079,Z6492,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z551 79),Z4076,(R Z7235 u82 82),(R u79 Z551 79)⟩,⟨(R u90 Z1436 90),(R (R Z5131 u42 42) u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2479 u40 40),Z6024,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u94 Z3223 94),Z6678,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z696 u30 30),Z4438,Z7430,(R Z696 u30 30)⟩,⟨(R Z1787 u36 36),(R (R (R Z5390 u42 42) u86 86) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z6151,Z2647,Z2647⟩,⟨Z3359,Z6785,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,Z6826,(R u65 Z22 65)⟩,⟨(R u15 Z730 15),Z4534,Z7588,(R u15 Z730 15)⟩,⟨(R u100 Z1859 100),(R (R Z5447 u42 42) u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2733 113),(R Z6186 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,Z6974,(R u65 Z221 65)⟩,⟨(R u20 Z978 20),(R (R (R Z4792 u42 42) u86 86) u106 106),Z7808,(R u20 Z978 20)⟩,⟨(R Z2108 u42 42),(R Z5790 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2929 49),Z6336,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3860,Z7149,(R u1 Z411 1)⟩,⟨(R u90 Z1318 90),Z4989,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2344,Z5882,Z2344,Z2344⟩,⟨Z3109,Z6566,Z3109,Z3109⟩⟩,⟨⟨Z595,(R Z4156 u102 102),(R Z7285 u82 82),Z595⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5176 u42 42) u106 106),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2530 113),Z6064,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z6711,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z6876,(R u1 Z40 1)⟩,⟨(R u79 Z751 79),(R (R Z4624 u42 42) u106 106),Z7630,(R u79 Z751 79)⟩,⟨Z1911,(R (R Z5601 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2773,(R Z6216 u82 82),Z2773,Z2773⟩⟩,⟨⟨Z267,Z3730,Z7006,Z267⟩,⟨Z1064,(R Z4872 u102 102),Z7852,Z1064⟩,⟨Z2218,(R Z5809 u102 102),Z2218,Z2218⟩,⟨(R (R Z2988 u26 26) u42 42),Z6436,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z455,Z3976,(R Z7185 u82 82),Z455⟩,⟨Z1377,(R (R Z5029 u42 42) u106 106),Z1377,Z1377⟩,⟨(R Z2371 u42 42),Z5968,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3127 63),Z6599,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z614,(R (R Z4278 u86 86) u102 102),Z7334,Z614⟩,⟨(R Z1629 u30 30),(R Z5324 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2546 49),Z6095,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),Z6735,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3561,(R Z6901 u82 82),(R u1 Z100 1)⟩,⟨(R u79 Z786 79),(R (R Z4663 u42 42) u106 106),Z7678,(R u79 Z786 79)⟩,⟨Z1943,(R Z5654 u102 102),Z1943,Z1943⟩,⟨(R u63 Z2826 63),Z6244,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,Z7035,(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),Z4897,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2268 u36 36) u42 42),Z5828,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3037 63),Z6476,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,Z4030,(R Z7221 u82 82),Z512⟩,⟨(R u20 Z1411 20),Z5053,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6006,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3200 u30 30),Z6654,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4310 u86 86),Z7392,(R u79 Z659 79)⟩,⟨Z1712,(R Z5369 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2606 49),Z6124,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3320,(R Z6761 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3632,Z6923,(R u20 Z158 20)⟩,⟨(R Z889 u26 26),Z4740,Z7747,(R Z889 u26 26)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5726,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6282,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3817,Z7070,(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4940 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2312,(R (R Z5851 u42 42) u106 106),Z2312,Z2312⟩,⟨Z3086,Z6539,Z3086,Z3086⟩⟩,⟨⟨Z562,Z4092,(R Z7252 u82 82),Z562⟩,⟨(R Z1470 u30 30),(R Z5157 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2497 104),Z6030,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3235 63),Z6683,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,Z4450,Z7450,Z704⟩,⟨(R u100 Z1796 100),(R Z5395 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2668 u36 36),Z6156,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3380,Z6791,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,Z6812,(R u1 Z4 1)⟩,⟨Z710,Z4462,Z7480,Z710⟩,⟨(R u100 Z1847 100),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2695 u84 84),Z6163,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u100 Z182 100),Z3641,Z6934,(R u100 Z182 100)⟩,⟨(R u20 Z926 20),Z4749,Z7761,(R u20 Z926 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5734 u42 42) u106 106),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2897 104),Z6290,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z390,Z3829,Z7108,Z390⟩,⟨Z1248,(R Z4946 u86 86),Z1248,Z1248⟩,⟨Z2326,Z5859,Z2326,Z2326⟩,⟨Z3094,Z6550,Z3094,Z3094⟩⟩,⟨⟨Z579,Z4108,(R Z7262 u82 82),Z579⟩,⟨(R u94 Z1481 94),(R Z5162 u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2514 49),(R Z6036 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3242 63),Z6692,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,Z6844,(R u65 Z27 65)⟩,⟨(R u15 Z739 15),(R (R (R Z4593 u42 42) u102 102) u106 106),Z7594,(R u15 Z739 15)⟩,⟨(R u100 Z1868 100),(R (R Z5481 u42 42) u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2745 113),(R Z6196 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,Z6980,(R u65 Z233 65)⟩,⟨(R u20 Z986 20),Z4827,Z7815,(R u20 Z986 20)⟩,⟨(R Z2133 u106 106),(R (R (R Z5797 u42 42) u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),Z6347,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,Z7170,(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5005 u42 42) u106 106),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2351,Z5942,Z2351,Z2351⟩,⟨Z3114,Z6579,Z3114,Z3114⟩⟩,⟨⟨Z603,Z4168,(R Z7291 u82 82),Z603⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5187,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6079,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z6716,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,Z6883,(R u1 Z45 1)⟩,⟨(R u15 Z759 15),Z4638,Z7648,(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R (R (R Z5618 u42 42) u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6223 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z275,Z3741,Z7013,Z275⟩,⟨(R Z1074 u86 86),(R (R Z4883 u42 42) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2238,(R Z5814 u102 102),Z2238,Z2238⟩,⟨(R u90 Z2995 90),Z6448,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z481 u42 42),Z3992,(R Z7192 u82 82),(R Z481 u42 42)⟩,⟨Z1389,(R (R Z5037 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2384,Z5983,Z2384,Z2384⟩,⟨(R u127 Z3162 127),Z6611,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4286 u42 42) u86 86) u106 106),Z7340,(R u15 Z621 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5345 u42 42) u86 86) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2551 49),(R Z6103 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3294 127),Z6746,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R Z6908 u82 82),(R u65 Z116 65)⟩,⟨(R u79 Z791 79),Z4684,Z7683,(R u79 Z791 79)⟩,⟨Z1990,(R (R Z5687 u42 42) u106 106),Z1990,Z1990⟩,⟨(R u127 Z2847 127),Z6256,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R Z7041 u82 82),(R u79 Z328 79)⟩,⟨(R u88 Z1161 88),(R Z4905 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2278,(R (R Z5839 u42 42) u106 106),Z2278,Z2278⟩,⟨(R u127 Z3057 127),Z6483,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4046,(R Z7226 u82 82),(R u15 Z524 15)⟩,⟨(R u90 Z1423 90),(R Z5084 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6015,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3213 94),Z6664,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z678,(R (R Z4343 u42 42) u106 106),Z7413,Z678⟩,⟨(R Z1737 u42 42),(R (R (R (R Z5383 u42 42) u86 86) u102 102) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2624 113),Z6136,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,Z6774,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z6816,(R u1 Z9 1)⟩,⟨(R u94 Z714 94),Z4504,Z7487,(R u94 Z714 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5408 u86 86),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2712 49),(R Z6170 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3647,Z6942,(R u1 Z200 1)⟩,⟨(R Z965 u84 84),(R (R Z4761 u42 42) u106 106),Z7767,(R Z965 u84 84)⟩,⟨Z2083,Z5739,Z2083,Z2083⟩,⟨(R u88 Z2903 88),Z6311,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z394 104),Z3842,Z7114,(R u104 Z394 104)⟩,⟨(R Z1260 u26 26),(R Z4951 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2331,Z5864,Z2331,Z2331⟩,⟨Z3099,Z6556,Z3099,Z3099⟩⟩,⟨⟨Z585,(R Z4128 u86 86),(R Z7269 u82 82),Z585⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5166,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2522 49),Z6052,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3248 127),Z6702,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z6858,(R u65 Z32 65)⟩,⟨(R u79 Z744 79),(R Z4604 u102 102),Z7611,(R u79 Z744 79)⟩,⟨Z1885,(R (R Z5490 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2756,(R Z6202 u82 82),Z2756,Z2756⟩⟩,⟨⟨Z244,Z3706,Z6995,Z244⟩,⟨Z1023,(R (R Z4842 u42 42) u106 106),Z7843,Z1023⟩,⟨Z2191,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2191,Z2191⟩,⟨(R u113 Z2955 113),Z6410,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R Z7175 u82 82),(R u65 Z440 65)⟩,⟨Z1341,(R (R (R Z5022 u42 42) u102 102) u106 106),Z1341,Z1341⟩,⟨Z2358,Z5958,Z2358,Z2358⟩,⟨Z3118,Z6587,Z3118,Z3118⟩⟩,⟨⟨Z607,Z4180,Z7302,Z607⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5314 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2539 113),Z6084,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3266 63),Z6723,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z6889,(R u65 Z66 65)⟩,⟨(R u15 Z763 15),(R (R Z4652 u42 42) u106 106),Z7656,(R u15 Z763 15)⟩,⟨Z1930,(R (R Z5635 u42 42) u106 106),Z1930,Z1930⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6228 u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3756,Z7025,(R (R Z296 u86 86) u102 102)⟩,⟨Z1086,(R (R Z4887 u42 42) u106 106),Z1086,Z1086⟩,⟨Z2248,(R (R Z5819 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u90 Z3009 90),Z6459,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4006,(R Z7198 u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1394,(R (R Z5041 u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2397 u106 106),Z5992,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3166 127),Z6618,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4294 u86 86),Z7359,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z6112,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3298 127),(R Z6751 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R Z6913 u82 82),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4712,Z7733,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2004 104),Z5703,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,Z6264,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3795,(R Z7051 u82 82),(R u79 Z340 79)⟩,⟨(R u88 Z1216 88),Z4915,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u100 Z2288 100),(R (R Z5843 u42 42) u106 106),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3068,Z6488,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z544 79),Z4064,(R Z7232 u82 82),(R u79 Z544 79)⟩,⟨Z1430,(R (R Z5120 u42 42) u106 106),Z1430,Z1430⟩,⟨(R Z2476 u40 40),Z6020,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3220,Z6674,Z3220,Z3220⟩⟩,⟨⟨Z693,Z4422,Z7426,Z693⟩,⟨Z1783,(R (R Z5387 u86 86) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6147,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3353,Z6778,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z6823,(R u65 Z19 65)⟩,⟨Z719,Z4522,Z7575,Z719⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5415 u86 86),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2727 113),(R Z6182 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3663,Z6968,(R u1 Z211 1)⟩,⟨(R u20 Z972 20),(R Z4788 u86 86),Z7794,(R u20 Z972 20)⟩,⟨(R Z2104 u42 42),Z5750,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2914 49),Z6330,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3849,Z7129,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1287,(R (R Z4984 u42 42) u106 106),Z1287,Z1287⟩,⟨Z2341,Z5871,Z2341,Z2341⟩,⟨Z3106,Z6562,Z3106,Z3106⟩⟩,⟨⟨Z591,Z4142,(R Z7281 u82 82),Z591⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5173 u42 42) u106 106),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2527 113),Z6056,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),Z6707,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z6862,(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R Z4612 u102 102),Z7624,(R u79 Z748 79)⟩,⟨Z1894,(R Z5589 u102 102),Z1894,Z1894⟩,⟨Z2767,(R Z6212 u82 82),Z2767,Z2767⟩⟩,⟨⟨Z261,Z3725,Z6999,Z261⟩,⟨Z1046,Z4855,Z7848,Z1046⟩,⟨Z2212,(R Z5805 u102 102),Z2212,Z2212⟩,⟨Z2966,Z6428,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R Z7180 u82 82),(R u65 Z449 65)⟩,⟨Z1369,(R Z5026 u102 102),Z1369,Z1369⟩,⟨Z2368,(R Z5963 u82 82),Z2368,Z2368⟩,⟨Z3122,Z6594,Z3122,Z3122⟩⟩,⟨⟨Z611,(R Z4263 u86 86),Z7330,Z611⟩,⟨Z1606,(R (R (R Z5320 u42 42) u86 86) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z6090,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),Z6729,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3557,Z6898,Z88⟩,⟨(R u15 Z767 15),(R (R Z4660 u42 42) u106 106),Z7665,(R u15 Z767 15)⟩,⟨Z1934,Z5649,Z1934,Z1934⟩,⟨(R u63 Z2814 63),Z6234,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3761,Z7031,Z300⟩,⟨Z1129,Z4893,Z1129,Z1129⟩,⟨(R (R Z2263 u36 36) u42 42),Z5823,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3025 63),Z6472,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4022 u42 42) u106 106),(R Z7217 u82 82),(R u90 Z497 90)⟩,⟨(R u20 Z1402 20),Z5047,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨Z3194,Z6624,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),(R Z4304 u86 86),Z7375,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5364 u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6121,Z2594,Z2594⟩,⟨Z3317,(R Z6756 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z6917,Z139⟩,⟨(R u113 (R u65 Z853 65) 113),Z4726,Z7744,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2010 104),(R Z5721 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2881 u24 24),Z6276,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z3810,Z7065,(R Z374 u24 24)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4919,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2302,(R (R Z5848 u42 42) u106 106),Z2302,Z2302⟩,⟨Z3082,Z6535,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z555 79),Z4078,(R Z7236 u82 82),(R u79 Z555 79)⟩,⟨Z1439,(R Z5139 u102 102),Z1439,Z1439⟩,⟨(R u104 Z2491 104),Z6026,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3224,Z6679,Z3224,Z3224⟩⟩,⟨⟨(R Z697 u30 30),Z4440,Z7431,(R Z697 u30 30)⟩,⟨(R Z1788 u36 36),(R Z5392 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u20 Z2656 20),Z6152,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3372,Z6788,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z6827,(R u65 Z23 65)⟩,⟨(R u15 Z731 15),Z4538,Z7589,(R u15 Z731 15)⟩,⟨(R u100 Z1860 100),(R Z5455 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2738 113),(R Z6187 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3683,Z6976,(R u65 Z225 65)⟩,⟨(R u20 Z979 20),(R Z4795 u86 86),Z7809,(R u20 Z979 20)⟩,⟨Z2109,(R Z5791 u102 102),Z2109,Z2109⟩,⟨(R u49 Z2930 49),Z6338,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,Z7150,(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4990,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2345,(R Z5887 u82 82),Z2345,Z2345⟩,⟨Z3110,Z6567,Z3110,Z3110⟩⟩,⟨⟨Z599,Z4160,(R Z7286 u82 82),Z599⟩,⟨(R u94 Z1542 94),(R (R Z5177 u42 42) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2531 113),Z6067,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z6712,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,Z6878,(R u1 Z41 1)⟩,⟨(R u79 Z752 79),Z4628,Z7631,(R u79 Z752 79)⟩,⟨Z1912,Z5602,Z1912,Z1912⟩,⟨Z2774,(R Z6218 u82 82),Z2774,Z2774⟩⟩,⟨⟨Z268,Z3733,Z7007,Z268⟩,⟨Z1065,(R Z4873 u102 102),Z1065,Z1065⟩,⟨Z2231,(R Z5810 u102 102),Z2231,Z2231⟩,⟨(R (R Z2989 u26 26) u42 42),Z6438,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z459,Z3978,(R Z7186 u82 82),Z459⟩,⟨Z1381,Z5030,Z1381,Z1381⟩,⟨(R Z2373 u42 42),Z5970,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3128 63),Z6600,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z615,(R (R Z4280 u86 86) u102 102),Z7335,Z615⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5325 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),Z6096,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),Z6736,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R Z6902 u82 82),(R u1 Z101 1)⟩,⟨(R u79 Z787 79),(R (R Z4664 u42 42) u106 106),Z7679,(R u79 Z787 79)⟩,⟨Z1944,(R (R Z5656 u42 42) u106 106),Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z6246,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,Z7036,(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),Z4898,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u100 Z2273 100),Z5829,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3045 127),Z6478,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4034,(R Z7222 u82 82),(R u15 Z513 15)⟩,⟨(R u20 Z1412 20),Z5054,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6007,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3201 u30 30),Z6655,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4312 u86 86),Z7395,(R u79 Z660 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5370 u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2610 49),Z6130,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R Z6762 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3633,Z6924,(R Z163 u36 36)⟩,⟨Z917,(R (R Z4744 u42 42) u106 106),Z7756,Z917⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5730,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6283,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3823,Z7079,(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4941 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2313,(R (R Z5852 u42 42) u106 106),Z2313,Z2313⟩,⟨Z3087,Z6540,Z3087,Z3087⟩⟩,⟨⟨Z565,(R (R Z4096 u42 42) u106 106),(R Z7253 u82 82),Z565⟩,⟨(R Z1471 u30 30),(R (R (R Z5158 u42 42) u102 102) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u104 Z2498 104),Z6031,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3238 63),Z6684,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4454,Z7451,(R u94 Z705 94)⟩,⟨(R u100 Z1799 100),(R Z5396 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2681 100),Z6158,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3392,Z6806,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,Z6813,(R u1 Z5 1)⟩,⟨(R u94 Z711 94),Z4466,Z7481,(R u94 Z711 94)⟩,⟨(R u100 Z1848 100),(R (R (R Z5402 u42 42) u86 86) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2700,Z6164,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z185 100),Z3642,Z6936,(R u100 Z185 100)⟩,⟨Z960,Z4757,Z7763,Z960⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5735 u42 42) u106 106),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u88 Z2898 88),Z6292,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3830,Z7109,(R u88 Z391 88)⟩,⟨Z1251,(R Z4948 u86 86),Z1251,Z1251⟩,⟨Z2327,Z5860,Z2327,Z2327⟩,⟨Z3095,Z6551,Z3095,Z3095⟩⟩,⟨⟨Z580,Z4112,(R Z7263 u82 82),Z580⟩,⟨(R u94 Z1482 94),(R Z5163 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2515 49),Z6038,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),Z6695,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,Z6846,(R u65 Z28 65)⟩,⟨(R u15 Z741 15),(R (R (R Z4594 u42 42) u102 102) u106 106),Z7596,(R u15 Z741 15)⟩,⟨Z1871,Z5486,Z1871,Z1871⟩,⟨Z2750,(R Z6198 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3701,Z6981,(R u65 Z237 65)⟩,⟨(R u20 Z990 20),(R (R Z4831 u42 42) u106 106),Z7816,(R u20 Z990 20)⟩,⟨(R Z2134 u106 106),(R (R (R Z5798 u42 42) u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z6402,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z429,Z3873,Z7171,Z429⟩,⟨(R u90 Z1330 90),Z5008,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2352,Z5954,Z2352,Z2352⟩,⟨Z3115,Z6580,Z3115,Z3115⟩⟩,⟨⟨Z604,Z4174,(R Z7292 u82 82),Z604⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5188,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6080,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),Z6719,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R Z6884 u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z760 15),Z4640,Z7649,(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R Z5623 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2801 u86 86),(R Z6224 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z284,Z3742,Z7014,Z284⟩,⟨Z1075,(R (R Z4884 u42 42) u106 106),Z1075,Z1075⟩,⟨Z2240,(R Z5816 u102 102),Z2240,Z2240⟩,⟨Z3002,Z6454,Z3002,Z3002⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3998,(R Z7193 u82 82),(R (R Z482 u26 26) u42 42)⟩,⟨Z1390,(R (R Z5038 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2390,Z5984,Z2390,Z2390⟩,⟨(R u127 Z3163 127),Z6612,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4287 u42 42) u86 86) u106 106),Z7341,(R u15 Z622 15)⟩,⟨(R u88 Z1649 88),(R Z5346 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2568 113),(R Z6104 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),Z6747,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R Z6909 u82 82),(R u65 Z117 65)⟩,⟨(R u79 Z793 79),Z4698,Z7685,(R u79 Z793 79)⟩,⟨(R Z1998 u40 40),(R (R Z5689 u42 42) u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2850 127),Z6258,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R Z7043 u82 82),(R u79 Z331 79)⟩,⟨(R u88 Z1162 88),Z4910,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u100 Z2285 100),(R (R Z5840 u42 42) u106 106),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3061 127),Z6484,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4052,(R Z7228 u82 82),(R u15 Z531 15)⟩,⟨(R u90 Z1424 90),(R Z5086 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,Z6016,Z2454,Z2454⟩,⟨Z3215,Z6667,Z3215,Z3215⟩⟩,⟨⟨Z682,(R (R Z4344 u42 42) u106 106),Z7422,Z682⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5384 u86 86) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2632 113),Z6138,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,Z6775,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z6817,(R u1 Z12 1)⟩,⟨Z715,Z4512,Z7488,Z715⟩,⟨(R u100 Z1853 100),(R Z5412 u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2713 49),(R Z6172 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3649,Z6943,(R u1 Z201 1)⟩,⟨(R Z966 u84 84),Z4764,Z7768,(R Z966 u84 84)⟩,⟨Z2095,Z5747,Z2095,Z2095⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6314,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3843,Z7115,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1262 90),(R (R Z4959 u42 42) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2338,Z5865,Z2338,Z2338⟩,⟨Z3100,Z6558,Z3100,Z3100⟩⟩,⟨⟨Z587,Z4132,(R Z7270 u82 82),Z587⟩,⟨(R u94 Z1529 94),Z5168,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2524 49),Z6053,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z6703,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z6859,(R u65 Z34 65)⟩,⟨(R u79 Z745 79),(R Z4606 u102 102),Z7619,(R u79 Z745 79)⟩,⟨Z1886,(R (R Z5491 u42 42) u106 106),Z1886,Z1886⟩,⟨Z2757,(R Z6204 u82 82),Z2757,Z2757⟩⟩,⟨⟨Z247,Z3716,Z6996,Z247⟩,⟨Z1025,(R (R Z4852 u42 42) u106 106),Z7844,Z1025⟩,⟨Z2198,(R Z5802 u102 102),Z2198,Z2198⟩,⟨(R u113 Z2956 113),Z6411,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R Z7176 u82 82),(R u65 Z441 65)⟩,⟨Z1343,(R Z5023 u102 102),Z1343,Z1343⟩,⟨Z2362,Z5959,Z2362,Z2362⟩,⟨Z3119,Z6588,Z3119,Z3119⟩⟩,⟨⟨Z608,Z4188,Z7304,Z608⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5315 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z6087,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),Z6726,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3539,Z6891,(R u65 Z68 65)⟩,⟨(R u15 Z764 15),(R (R Z4653 u42 42) u106 106),Z7662,(R u15 Z764 15)⟩,⟨Z1931,(R (R Z5636 u42 42) u106 106),Z1931,Z1931⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6230 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3758,Z7027,(R (R Z297 u86 86) u102 102)⟩,⟨Z1095,(R (R Z4888 u42 42) u106 106),Z1095,Z1095⟩,⟨Z2249,(R (R Z5820 u42 42) u106 106),Z2249,Z2249⟩,⟨(R Z3012 u106 106),Z6460,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z486,(R Z4014 u102 102),(R Z7199 u82 82),Z486⟩,⟨(R u20 Z1399 20),Z5042,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2398 u102 102),Z5994,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3175,Z6619,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4298 u86 86),Z7360,(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5351 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),Z6118,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3299 127),(R Z6752 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R Z6914 u82 82),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4716,Z7739,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2006 104),(R Z5717 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2860,Z6270,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z3797,(R Z7052 u82 82),(R u79 Z343 79)⟩,⟨(R u88 Z1217 88),Z4916,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2291 u106 106),(R (R Z5845 u42 42) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3071,Z6490,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z545 79),Z4072,(R Z7233 u82 82),(R u79 Z545 79)⟩,⟨(R u90 Z1432 90),Z5126,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2477,Z6022,Z2477,Z2477⟩,⟨(R u94 Z3221 94),Z6675,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4426,Z7428,(R Z694 u30 30)⟩,⟨Z1785,(R (R Z5388 u86 86) u102 102),Z1785,Z1785⟩,⟨(R u113 Z2636 113),Z6148,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3355,Z6781,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z6824,(R u65 Z20 65)⟩,⟨(R u15 Z726 15),(R (R Z4526 u42 42) u106 106),Z7576,(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5417 u86 86),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2731 113),(R Z6184 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3665,Z6970,(R u1 Z212 1)⟩,⟨(R u20 Z973 20),(R (R Z4790 u86 86) u102 102),Z7805,(R u20 Z973 20)⟩,⟨(R Z2105 u42 42),Z5752,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2920 49),Z6331,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z3854,Z7134,Z406⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4987,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2342,Z5872,Z2342,Z2342⟩,⟨Z3107,Z6563,Z3107,Z3107⟩⟩,⟨⟨Z593,Z4144,(R Z7283 u82 82),Z593⟩,⟨(R u94 Z1536 94),(R (R Z5174 u42 42) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2528 113),Z6062,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z6708,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,Z6874,(R u1 Z38 1)⟩,⟨(R u79 Z749 79),(R Z4620 u102 102),Z7627,(R u79 Z749 79)⟩,⟨Z1896,(R (R Z5591 u42 42) u106 106),Z1896,Z1896⟩,⟨Z2768,(R Z6214 u82 82),Z2768,Z2768⟩⟩,⟨⟨Z262,Z3726,Z7000,Z262⟩,⟨Z1048,Z4857,Z7849,Z1048⟩,⟨Z2214,(R Z5806 u102 102),Z2214,Z2214⟩,⟨(R Z2986 u42 42),Z6430,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R Z7183 u82 82),(R u65 Z450 65)⟩,⟨Z1375,(R Z5027 u102 102),Z1375,Z1375⟩,⟨(R Z2369 u42 42),(R Z5964 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3123,Z6595,Z3123,Z3123⟩⟩,⟨⟨Z612,(R Z4266 u86 86),Z7331,Z612⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5321 u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),Z6091,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),Z6730,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,Z6899,(R u1 Z91 1)⟩,⟨(R u15 Z768 15),(R (R Z4661 u42 42) u106 106),Z7673,(R u15 Z768 15)⟩,⟨Z1941,Z5650,Z1941,Z1941⟩,⟨(R u63 Z2815 63),Z6236,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3762,Z7032,(R u15 Z302 15)⟩,⟨Z1141,Z4894,Z1141,Z1141⟩,⟨(R (R Z2264 u36 36) u42 42),Z5824,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3031 63),Z6474,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4024 u42 42) u106 106),(R Z7218 u82 82),(R u90 Z499 90)⟩,⟨(R u20 Z1403 20),Z5051,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5999,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3198,Z6627,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R Z4305 u86 86),Z7389,(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5365 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6122,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,(R Z6759 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z6920,Z141⟩,⟨(R u113 (R u65 Z856 65) 113),Z4733,Z7745,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,(R Z5723 u102 102),Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),Z6278,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3813,Z7066,(R Z375 u40 40)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4937 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2303,(R (R Z5849 u42 42) u106 106),Z2303,Z2303⟩,⟨Z3083,Z6536,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z556 79),(R Z4086 u102 102),(R Z7237 u82 82),(R u79 Z556 79)⟩,⟨(R Z1445 u84 84),(R (R Z5141 u42 42) u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u104 Z2494 104),Z6027,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3233 63),Z6680,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,(R (R Z4444 u42 42) u106 106),Z7432,Z702⟩,⟨(R Z1789 u36 36),(R Z5393 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u20 Z2662 20),Z6154,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3375,Z6789,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z6828,(R u65 Z24 65)⟩,⟨(R u15 Z732 15),Z4542,Z7591,(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5457 u42 42) u106 106),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2739 113),(R Z6188 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,Z6977,(R u65 Z226 65)⟩,⟨(R u20 Z980 20),(R Z4797 u86 86),Z7810,(R u20 Z980 20)⟩,⟨Z2122,(R Z5792 u102 102),Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z6339,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,Z7165,(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z4995 u42 42) u106 106),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2347,Z5930,Z2347,Z2347⟩,⟨Z3111,Z6568,Z3111,Z3111⟩⟩,⟨⟨Z600,(R (R Z4161 u42 42) u106 106),(R Z7287 u82 82),Z600⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5178,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2532 113),Z6068,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z6713,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,Z6879,(R u1 Z42 1)⟩,⟨(R u79 Z753 79),Z4630,Z7632,(R u79 Z753 79)⟩,⟨Z1917,Z5604,Z1917,Z1917⟩,⟨Z2775,(R Z6219 u82 82),Z2775,Z2775⟩⟩,⟨⟨Z269,Z3735,Z7010,Z269⟩,⟨(R Z1070 u86 86),(R Z4874 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2235,(R Z5811 u102 102),Z2235,Z2235⟩,⟨(R (R Z2990 u26 26) u42 42),Z6440,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z460,Z3980,(R Z7187 u82 82),Z460⟩,⟨Z1382,Z5032,Z1382,Z1382⟩,⟨(R Z2374 u42 42),Z5972,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3151 127),Z6607,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z616,(R Z4282 u86 86),Z7337,Z616⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5340 u86 86),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2548 49),Z6099,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),Z6738,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R Z6904 u82 82),(R u1 Z103 1)⟩,⟨(R u79 Z788 79),(R (R Z4668 u42 42) u106 106),Z7680,(R u79 Z788 79)⟩,⟨(R Z1950 u40 40),(R (R (R Z5673 u42 42) u102 102) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2837 127),Z6248,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,(R Z7037 u82 82),(R u15 Z315 15)⟩,⟨(R u88 Z1156 88),Z4899,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2275,Z5831,Z2275,Z2275⟩,⟨(R u127 Z3049 127),Z6479,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4036,(R Z7223 u82 82),(R u15 Z517 15)⟩,⟨Z1413,Z5055,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6008,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3208,Z6656,Z3208,Z3208⟩⟩,⟨⟨Z669,(R Z4336 u102 102),Z7396,Z669⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5371 u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2621 113),Z6131,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,(R Z6763 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z172,Z3635,Z6927,Z172⟩,⟨(R u20 Z922 20),Z4745,Z7757,(R u20 Z922 20)⟩,⟨(R u104 Z2064 104),Z5731,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2888 104),Z6284,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3826,Z7080,(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4943 u86 86) u102 102),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2317,Z5853,Z2317,Z2317⟩,⟨Z3088,Z6546,Z3088,Z3088⟩⟩,⟨⟨Z569,Z4098,(R Z7254 u82 82),Z569⟩,⟨(R u94 Z1478 94),(R Z5159 u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2503,Z6032,Z2503,Z2503⟩,⟨(R u63 Z3239 63),Z6686,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4456,Z7459,(R u94 Z707 94)⟩,⟨Z1808,(R (R (R Z5397 u42 42) u86 86) u106 106),Z1808,Z1808⟩,⟨(R u100 Z2685 100),Z6159,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3393,Z6808,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3405,Z6814,(R u1 Z6 1)⟩,⟨Z712,Z4484,Z7484,Z712⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5404 u86 86),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2706 49),Z6166,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3644,Z6937,(R Z188 u84 84)⟩,⟨Z961,(R Z4759 u102 102),Z7764,Z961⟩,⟨(R u104 Z2076 104),(R (R Z5736 u42 42) u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2899 104),Z6304,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3831,Z7110,(R u104 Z392 104)⟩,⟨Z1254,(R Z4949 u86 86),Z1254,Z1254⟩,⟨Z2329,Z5862,Z2329,Z2329⟩,⟨Z3096,Z6552,Z3096,Z3096⟩⟩,⟨⟨Z581,Z4120,(R Z7267 u82 82),Z581⟩,⟨(R u94 Z1483 94),(R Z5164 u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2518 49),Z6040,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3245 63),Z6696,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,Z6847,(R u65 Z29 65)⟩,⟨(R u79 Z742 79),(R (R (R Z4595 u42 42) u102 102) u106 106),Z7602,(R u79 Z742 79)⟩,⟨Z1873,(R (R Z5488 u42 42) u106 106),Z1873,Z1873⟩,⟨Z2753,(R Z6199 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3703,Z6992,(R u65 Z238 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4832,Z7817,(R (R u20 Z995 20) u24 24)⟩,⟨Z2135,(R (R (R Z5799 u42 42) u102 102) u106 106),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6404,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,Z7172,(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5010,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2356,Z5955,Z2356,Z2356⟩,⟨Z3116,Z6583,Z3116,Z3116⟩⟩,⟨⟨Z605,Z4176,Z7294,Z605⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5189,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6082,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),Z6721,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z6885,(R u65 Z63 65)⟩,⟨(R u15 Z761 15),Z4646,Z7650,(R u15 Z761 15)⟩,⟨Z1923,Z5628,Z1923,Z1923⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6226 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3745,Z7015,(R Z294 u86 86)⟩,⟨Z1082,(R (R Z4885 u42 42) u106 106),Z1082,Z1082⟩,⟨Z2241,(R (R Z5817 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u90 Z3004 90),Z6455,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4000,(R Z7196 u82 82),(R (R Z483 u26 26) u42 42)⟩,⟨Z1392,(R (R Z5039 u42 42) u106 106),Z1392,Z1392⟩,⟨(R (R Z2395 u102 102) u106 106),Z5990,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3164 127),Z6615,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4288 u42 42) u86 86) u106 106),Z7342,(R u15 Z630 15)⟩,⟨(R u88 Z1650 88),(R Z5348 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2569 113),Z6106,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),(R Z6748 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R Z6911 u82 82),(R u65 Z118 65)⟩,⟨(R u79 Z794 79),Z4700,Z7686,(R u79 Z794 79)⟩,⟨(R Z2001 u40 40),(R (R Z5690 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),Z6260,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3793,(R Z7048 u82 82),(R u79 Z334 79)⟩,⟨Z1167,(R Z4912 u102 102),Z1167,Z1167⟩,⟨(R u100 Z2286 100),(R (R Z5841 u42 42) u106 106),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3062 127),Z6486,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4058 u86 86),(R Z7229 u82 82),(R u79 Z539 79)⟩,⟨Z1426,(R (R Z5095 u42 42) u106 106),Z1426,Z1426⟩,⟨Z2467,Z6018,Z2467,Z2467⟩,⟨(R u94 Z3218 94),Z6668,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z689,Z4356,Z7424,Z689⟩,⟨Z1765,(R (R Z5385 u86 86) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6139,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3351,Z6776,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,Z6819,(R u1 Z15 1)⟩,⟨(R u94 Z716 94),(R Z4518 u102 102),Z7568,(R u94 Z716 94)⟩,⟨(R u100 Z1854 100),(R Z5413 u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2718 49),(R Z6174 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3651,Z6945,(R u1 Z206 1)⟩,⟨(R Z967 u84 84),Z4766,Z7773,(R Z967 u84 84)⟩,⟨Z2096,Z5748,Z2096,Z2096⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6315,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z396 88),Z3847,Z7116,(R u88 Z396 88)⟩,⟨(R u90 Z1264 90),Z4980,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2339,Z5869,Z2339,Z2339⟩,⟨Z3101,Z6559,Z3101,Z3101⟩⟩,⟨⟨Z588,Z4138,(R Z7271 u82 82),Z588⟩,⟨(R u94 Z1530 94),Z5170,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2525 113),Z6054,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6704,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z6860,Z35⟩,⟨(R u79 Z746 79),(R Z4608 u102 102),Z7620,(R u79 Z746 79)⟩,⟨Z1892,(R (R Z5492 u42 42) u106 106),Z1892,Z1892⟩,⟨Z2763,(R Z6210 u82 82),Z2763,Z2763⟩⟩,⟨⟨Z249,Z3719,Z6997,Z249⟩,⟨Z1031,Z4853,Z7845,Z1031⟩,⟨Z2209,(R Z5803 u102 102),Z2209,Z2209⟩,⟨(R u113 Z2958 113),Z6412,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R Z7178 u82 82),(R u65 Z446 65)⟩,⟨Z1364,(R Z5024 u102 102),Z1364,Z1364⟩,⟨Z2363,Z5960,Z2363,Z2363⟩,⟨Z3120,Z6591,Z3120,Z3120⟩⟩,⟨⟨Z609,(R Z4255 u86 86),Z7305,Z609⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5318 u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z6088,Z2541,Z2541⟩,⟨(R u63 Z3268 63),Z6727,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,Z6893,(R u65 Z70 65)⟩,⟨(R u15 Z765 15),(R (R Z4656 u42 42) u106 106),Z7663,(R u15 Z765 15)⟩,⟨Z1932,Z5647,Z1932,Z1932⟩,⟨Z2806,(R Z6231 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3759,Z7028,(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4890,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2252,(R (R Z5821 u42 42) u106 106),Z2252,Z2252⟩,⟨Z3018,Z6462,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z488 90),(R Z4016 u102 102),(R Z7201 u82 82),(R u90 Z488 90)⟩,⟨Z1400,Z5044,Z1400,Z1400⟩,⟨(R (R Z2399 u102 102) u106 106),Z5995,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3177,Z6620,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4300 u86 86),Z7368,(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5356 u42 42) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z6119,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3300 127),(R Z6754 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R Z6915 u82 82),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4718,Z7742,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2007 104),(R (R (R Z5718 u42 42) u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2870,Z6272,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3799,Z7053,(R u79 Z346 79)⟩,⟨(R u88 Z1218 88),Z4917,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2295,(R (R Z5846 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3073,Z6491,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z550 79),Z4074,(R Z7234 u82 82),(R u79 Z550 79)⟩,⟨(R u90 Z1433 90),(R Z5129 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2478 u40 40),Z6023,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u94 Z3222 94),Z6676,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4436 u102 102),Z7429,(R Z695 u30 30)⟩,⟨(R Z1786 u36 36),(R (R Z5389 u86 86) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6150,Z2645,Z2645⟩,⟨Z3357,Z6783,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,Z6825,(R u65 Z21 65)⟩,⟨(R u15 Z728 15),(R (R Z4528 u42 42) u106 106),Z7577,(R u15 Z728 15)⟩,⟨(R u100 Z1858 100),(R (R Z5436 u42 42) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2732 113),(R Z6185 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3672,Z6972,(R u1 Z213 1)⟩,⟨(R u20 Z974 20),(R Z4791 u86 86),Z7806,(R u20 Z974 20)⟩,⟨(R Z2107 u42 42),(R (R (R Z5789 u42 42) u102 102) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2921 49),Z6332,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3858,Z7135,(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),Z4988,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2343,Z5875,Z2343,Z2343⟩,⟨Z3108,Z6564,Z3108,Z3108⟩⟩,⟨⟨Z594,Z4146,(R Z7284 u82 82),Z594⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5175 u42 42) u106 106),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2529 113),Z6063,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z6710,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,Z6875,(R u1 Z39 1)⟩,⟨(R u79 Z750 79),(R (R Z4621 u42 42) u106 106),Z7629,(R u79 Z750 79)⟩,⟨Z1897,(R Z5599 u102 102),Z1897,Z1897⟩,⟨Z2769,(R Z6215 u82 82),Z2769,Z2769⟩⟩,⟨⟨Z263,Z3729,Z7001,Z263⟩,⟨Z1063,(R (R (R Z4869 u42 42) u102 102) u106 106),Z7850,Z1063⟩,⟨Z2217,(R Z5807 u102 102),Z2217,Z2217⟩,⟨(R Z2987 u26 26),Z6432,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3974,(R Z7184 u82 82),(R u65 Z452 65)⟩,⟨Z1376,(R Z5028 u102 102),Z1376,Z1376⟩,⟨(R Z2370 u42 42),Z5966,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3124,Z6596,Z3124,Z3124⟩⟩,⟨⟨Z613,(R Z4270 u86 86),Z7333,Z613⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5323 u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2545 49),Z6092,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),(R Z6731 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,Z6900,(R u1 Z92 1)⟩,⟨(R u79 Z785 79),(R (R Z4662 u42 42) u106 106),Z7674,(R u79 Z785 79)⟩,⟨Z1942,Z5652,Z1942,Z1942⟩,⟨(R u63 Z2824 63),Z6242,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3763,Z7034,(R u15 Z305 15)⟩,⟨Z1142,Z4896,Z1142,Z1142⟩,⟨(R (R Z2266 u36 36) u42 42),Z5825,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3036 63),Z6475,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4028,(R Z7219 u82 82),(R Z507 u106 106)⟩,⟨Z1404,Z5052,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6000,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3199 u30 30),Z6628,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4307 u86 86),Z7390,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5366 u42 42) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6123,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,(R Z6760 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3620,Z6922,(R u20 Z153 20)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4735 u86 86),Z7746,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5725 u42 42) u106 106),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6280,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3816,Z7067,(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4939 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2304,(R (R Z5850 u42 42) u106 106),Z2304,Z2304⟩,⟨Z3085,Z6538,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z557 79),(R Z4088 u102 102),(R Z7249 u82 82),(R u79 Z557 79)⟩,⟨Z1447,Z5144,Z1447,Z1447⟩,⟨(R u104 Z2495 104),Z6028,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3234 63),Z6682,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4448,Z7433,(R u94 Z703 94)⟩,⟨Z1791,(R Z5394 u86 86),Z1791,Z1791⟩,⟨(R u20 Z2665 20),Z6155,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3378,Z6790,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z6840,(R u65 Z25 65)⟩,⟨(R u15 Z735 15),Z4550,Z7592,(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R (R Z5474 u42 42) u102 102) u106 106),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2743 113),(R Z6194 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,Z6978,(R u65 Z227 65)⟩,⟨(R u20 Z984 20),(R Z4798 u86 86),Z7812,(R u20 Z984 20)⟩,⟨(R Z2130 u106 106),(R Z5794 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z6340,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3864,Z7166,(R u1 Z420 1)⟩,⟨(R u90 Z1324 90),(R Z5003 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2348,Z5935,Z2348,Z2348⟩,⟨Z3112,Z6571,Z3112,Z3112⟩⟩,⟨⟨Z601,(R (R Z4163 u42 42) u106 106),(R Z7288 u82 82),Z601⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5179,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2533 113),Z6071,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R Z6714 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z6881,(R u1 Z43 1)⟩,⟨(R u79 Z754 79),Z4634,Z7644,(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),Z5606,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2776,(R Z6220 u82 82),Z2776,Z2776⟩⟩,⟨⟨Z270,Z3737,Z7011,Z270⟩,⟨(R Z1071 u86 86),Z4877,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2236,(R Z5812 u102 102),Z2236,Z2236⟩,⟨(R (R Z2991 u26 26) u42 42),Z6444,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z470,(R Z3986 u86 86),(R Z7189 u82 82),Z470⟩,⟨Z1387,Z5034,Z1387,Z1387⟩,⟨Z2377,Z5978,Z2377,Z2377⟩,⟨(R u127 Z3152 127),Z6608,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z617,(R Z4284 u86 86),Z7338,Z617⟩,⟨(R u94 Z1645 94),(R Z5341 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2549 49),Z6100,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),Z6744,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R Z6905 u82 82),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),(R (R Z4672 u42 42) u106 106),Z7681,(R u79 Z789 79)⟩,⟨Z1977,(R Z5676 u102 102),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6254,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3769,(R Z7038 u82 82),(R u15 Z318 15)⟩,⟨(R u88 Z1158 88),Z4900,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u100 Z2276 100),Z5833,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3050 127),Z6480,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4038,(R Z7224 u82 82),(R u15 Z518 15)⟩,⟨(R u20 Z1414 20),Z5056,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6011,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3210 94),Z6660,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z671,Z4340,Z7397,Z671⟩,⟨(R Z1735 u36 36),(R Z5372 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2622 113),Z6132,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,Z6764,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3637,Z6929,(R u100 Z174 100)⟩,⟨(R u20 Z923 20),Z4746,Z7759,(R u20 Z923 20)⟩,⟨(R u104 Z2066 104),(R (R Z5732 u42 42) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2892 88),Z6286,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3827,Z7081,(R u88 Z382 88)⟩,⟨Z1235,(R Z4944 u86 86),Z1235,Z1235⟩,⟨Z2318,Z5854,Z2318,Z2318⟩,⟨Z3091,Z6547,Z3091,Z3091⟩⟩,⟨⟨Z573,Z4100,(R Z7255 u82 82),Z573⟩,⟨(R u94 Z1479 94),(R Z5160 u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),(R Z6034 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3240 63),Z6688,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z708,Z4458,Z7465,Z708⟩,⟨Z1817,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1817,Z1817⟩,⟨(R u100 Z2687 100),Z6160,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3394,Z6809,Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34856 ok34856)
