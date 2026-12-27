import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s34358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 990885382684344362) (lf 57349)) (node (lf 1564815) (lf 8855139800492854706200) (lf 1564815) (lf 1564815)) (node (lf 13893165199) (lf 1135039055815114828) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867093) (lf 990873288056143880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140957189) (lf 963877532305375248) (lf 891820483057057848) (lf 1140957189)) (node (lf 16174669969) (lf 6862972507520915324956) (lf 16174669969) (lf 16174669969)) (node (lf 119311441666201) (lf 990896930777956364) (lf 119311441666201) (lf 119311441666201)) (node (lf 9298289549712696230074) (lf 1099008059235991560) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 1080971125167358006) (lf 7748542345840383574084) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 837765193303277614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1004418177033715754) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 909804097522712588) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 684626313834856464) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 7600923351756606799930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 1004413780866187334) (lf 8389533805) (lf 8389533805)) (node (lf 3506477) (lf 7748542319452104507412) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 8707746001783609655338) (lf 1409359877)) (node (lf 12953329821) (lf 819738700702728216) (lf 12953329821) (lf 12953329821)) (node (lf 63228026200147) (lf 122605479125012) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147479) (lf 1062942977795899400) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 107212584878104) (lf 1062964968028782648) (lf 1140973575)) (node (lf 12550824083) (lf 7379535384781250838556) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374874) (lf 105013293023252) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245789) (lf 990868890009780236) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537312403) (lf 927848738507571264) (lf 8707854102468317904964) (lf 10537312403)) (node (lf 16980091067) (lf 9150485876150976970798) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 118760075051058) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 765693303332323348) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 6862972500923845558288) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259987013) (lf 9298140900131284402234) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 1099000918181838922) (lf 7584210991) (lf 7584210991)) (node (lf 3211577) (lf 8707854076080038838292) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13745036271623) (lf 3277173) (lf 97863514652722) (lf 13745036271623)) (node (lf 90068884532267569981440010) (lf 8855301930079440338968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327135158341) (lf 14965735432) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122665) (lf 129749620293640) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892968591) (lf 927848736091652124) (lf 8117450201319434911804) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 900805692481929244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 1062972117538930708) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 846753699786588172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642899) (lf 13086916684) (lf 945866979402203210) (lf 14429642899)) (node (lf 1581121) (lf 9298276001523035996206) (lf 1581121) (lf 1581121)) (node (lf 62129454243913) (lf 14496030776) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440913) (lf 7748434233061047418900) (lf 3440913) (lf 3440913))) (node (node (lf 121506840682637) (lf 9150422809263519252496) (lf 121506840682637) (lf 121506840682637)) (node (lf 50033081278475) (lf 927847081992372288) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926084186217) (lf 129757339123820) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227973) (lf 120952453529638) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033517067) (lf 3383707) (lf 909824988243640370) (lf 5033517067)) (node (lf 164933992267788) (lf 9150512885654113337368) (lf 164933992267788) (lf 164933992267788)) (node (lf 12618104419007622332438) (lf 860268902083624972) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615723) (lf 1098986069003108360) (lf 8389615723) (lf 8389615723))) (node (node (lf 1204243) (lf 963877534318641198) (lf 990910677894529084) (lf 1204243)) (node (lf 33539064487979) (lf 1134992876326518812) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718491165) (lf 14967046182) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 8707709956493916209164) (lf 2056415) (lf 2056415))) (node (node (lf 87971199107220) (lf 138551552344148) (lf 990907373722501202) (lf 87971199107220)) (node (lf 1728707) (lf 963870381587398710) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 122608163815484) (lf 16040960235) (lf 16040960235)) (node (lf 3473693) (lf 972880883537641492) (lf 3473693) (lf 3473693))) (node (node (lf 221199) (lf 1080943082922999824) (lf 221199) (lf 221199)) (node (lf 59929625469003) (lf 1117002666804346952) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255332403) (lf 76969572139016) (lf 8255332403) (lf 8255332403)) (node (lf 3342667) (lf 1062958370958917670) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 7231970447087142141994) (lf 548869)) (node (lf 2214830105) (lf 6862972505321892069400) (lf 2214830105) (lf 2214830105)) (node (lf 16174932113) (lf 9298276019115222040654) (lf 16174932113) (lf 16174932113)) (node (lf 13724936103172250681428) (lf 3758407688) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1946263557) (lf 1134986279256350736) (lf 990899676335603768) (lf 1946263557)) (node (lf 16174817425) (lf 783712102706954268) (lf 16174817425) (lf 16174817425)) (node (lf 119311374549144) (lf 122604942589964) (lf 119311374549144) (lf 119311374549144)) (node (lf 68727732019261) (lf 7453151215494289850380) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15944596496403) (lf 107214866579514) (lf 8707773037675025088580) (lf 15944596496403)) (node (lf 68723839311931) (lf 8855274920576303972398) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 122606955855914) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 945832894541742092) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111123) (lf 6420169578360718196752) (lf 14698111123) (lf 14698111123)) (node (lf 113812943986823) (lf 9298023806540972556346) (lf 113812943986823) (lf 113812943986823)) (node (lf 8389501005) (lf 1004423676470984774) (lf 8389501005) (lf 8389501005)) (node (lf 3506479) (lf 8707773011286746021908) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 909820590197129258) (lf 4630683653)) (node (lf 864779649611399312) (lf 837753098675372056) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 63227757748243) (lf 105012755791880) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986667575) (lf 882803388063301640) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 981891931351760920) (lf 129756868476984) (lf 5301723147)) (node (lf 1466517) (lf 8855274910680699322396) (lf 1466517) (lf 1466517)) (node (lf 121510733439131) (lf 882810540257738772) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067049149) (lf 6567806579146423091212) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1677910035) (lf 1080971125838446656) (lf 9003074065242245660740) (lf 1677910035)) (node (lf 139101174472861) (lf 7896134300734210031662) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 1062954527366152242) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 945837291111497748) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 9150368766067990708240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1477220814650114056) (lf 900825483691229248) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194347) (lf 115461539561554) (lf 16175194347) (lf 16175194347)) (node (lf 3440955) (lf 9003074038853966594068) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 972880885550907442) (lf 40133852274697)) (node (lf 129205167022219) (lf 7896107267041817853976) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995510293) (lf 122608700391432) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 909830483788398600) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143082815497) (lf 1080971123422527516) (lf 891816087292264508) (lf 18143082815497)) (node (lf 104465887019158) (lf 85767544733724) (lf 104465887019158) (lf 104465887019158)) (node (lf 51133398294557) (lf 105015306240038) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 945832893065134092) (lf 1056891) (lf 1056891))) (node (node (lf 7896026202252887867526) (lf 136352529055820) (lf 118760812642378) (lf 7896026202252887867526)) (node (lf 11806492703664705601568) (lf 9150422830154240180278) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044900) (lf 122610311200824) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522835) (lf 9002812830075578630164) (lf 3522835) (lf 3522835))) (node (node (lf 121508719730837) (lf 7600923328666862616592) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314800843) (lf 1080969471202066496) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 122610311299164) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162439) (lf 909830483788398630) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624254603) (lf 107214597963811) (lf 9003001997752602951730) (lf 13624254603)) (node (lf 61026049810471) (lf 1080947480969510936) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415303) (lf 1004400582834143244) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255332411) (lf 111057654333448) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570207763) (lf 1135002771930857507) (lf 990895279094595644) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 9150666010240467468316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 129755190755366) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 7748515293456293724172) (lf 2023615) (lf 2023615))) (node (node (lf 118757994471574) (lf 1135024766928781398) (lf 1098993765584797778) (lf 118757994471574)) (node (lf 46734412128261) (lf 9298086854736732602422) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040943819) (lf 1099000917242314812) (lf 16040943819) (lf 16040943819)) (node (lf 3408159) (lf 9002857866071852417044) (lf 3408159) (lf 3408159))) (node (node (lf 1319067) (lf 9150666003643397701648) (lf 1319067) (lf 1319067)) (node (lf 51132458639373) (lf 1117002666804412488) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846332147) (lf 909804095508938760) (lf 16846332147) (lf 16846332147)) (node (lf 3457359) (lf 1062970465587003430) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 8707709972986590625834) (lf 1138823)) (node (lf 2214797329) (lf 783709903683698712) (lf 2214797329) (lf 2214797329)) (node (lf 131955221397648) (lf 1135026961187029076) (lf 131955221397648) (lf 131955221397648)) (node (lf 139104933028083) (lf 93462246801416) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720907) (lf 878287699444989976) (lf 990900775847247928) (lf 86321394720907)) (node (lf 63225878437907) (lf 6863008536317934354460) (lf 63225878437907) (lf 63225878437907)) (node (lf 136354006106264) (lf 1098983321835044876) (lf 136354006106264) (lf 136354006106264)) (node (lf 68727329235005) (lf 666609717644263436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46731190509573) (lf 981891933633462330) (lf 945863680867319876) (lf 46731190509573)) (node (lf 4362575901) (lf 864786791067549742) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 97860763189298) (lf 1990887) (lf 1990887)) (node (lf 1157563659344281792) (lf 1062968268711362572) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8043618171440365453450) (lf 7379400270195359711248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 102260219150394) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 118760813355082) (lf 138554573168874) (lf 138554573168874)) (node (lf 3277107) (lf 945837292588253204) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 1062968270724628522) (lf 2617319431)) (node (lf 56628540137479) (lf 9150422813661565763608) (lf 56628540137479) (lf 56628540137479)) (node (lf 1089990970954113218) (lf 12818104328) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 103358120001544) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 1116999920173121560) (lf 1098999263142838328) (lf 9731956875)) (node (lf 2007229) (lf 864776895462899740) (lf 2007229) (lf 2007229)) (node (lf 9224371956933029675210) (lf 945860935041040404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 765688909446594572) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3691175955) (lf 109964249628744) (lf 990910678565617734) (lf 3691175955)) (node (lf 532543) (lf 981880382318870574) (lf 532543) (lf 532543)) (node (lf 7449927751) (lf 107756703440952) (lf 7449927751) (lf 7449927751)) (node (lf 3227913) (lf 765693304271880212) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 819734302119346192) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 9298059838636526469184) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943823) (lf 1098993765584617535) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 118758664650790) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 7305793456577180106802) (lf 9740205143286557491204)) (node (lf 128655344099466) (lf 83568521478168) (lf 128655344099466) (lf 128655344099466)) (node (lf 12544200348022960848916) (lf 14967046152) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153058410315284696) (lf 103361072824328) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1224996691971784716) (lf 878304193596047406) (lf 8117477222917199183932) (lf 1224996691971784716)) (node (lf 35737953558553) (lf 1116978477548535836) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369941) (lf 105015977410598) (lf 8389369941) (lf 8389369941)) (node (lf 14093889000144529899582) (lf 1062926485121597452) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 18143619751945) (lf 981897981551394894) (lf 8707854105766852788298) (lf 18143619751945)) (node (lf 1597507) (lf 7600923349557583544374) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028488) (lf 134153237332024) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326229) (lf 945837291111645204) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939732) (lf 9150449830861283524624) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053962173398212802) (lf 8855419045659984740416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974511) (lf 129755190755432) (lf 1974511) (lf 1974511)) (node (lf 3342663) (lf 1062952873400696870) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624369291) (lf 878297594512916496) (lf 882808885621522488) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 9150548914451132366872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 860290892316508172) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 1098993765584617480) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 878304194132918326) (lf 1098981670956892220) (lf 5570453523)) (node (lf 138001394393259) (lf 7084369475098456277038) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 93462716678186) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 8707745985290935238668) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 1117024662070427760) (lf 1098999269853921372) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 1135007169977679926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772246187) (lf 1004418178778546244) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 972885281584218132) (lf 3522847) (lf 3522847))) (node (node (lf 1826977) (lf 6715317487938654404632) (lf 1826977) (lf 1826977)) (node (lf 12249124504285601153036) (lf 117653516222540) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880243) (lf 1062926485121237000) (lf 16577880243) (lf 16577880243)) (node (lf 3227987) (lf 7231925411090868355114) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 7748515309948968140842) (lf 1597579)) (node (lf 270353) (lf 6863008534118911098904) (lf 270353) (lf 270353)) (node (lf 1728595) (lf 9298239994716249522262) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 909820588183601160) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10470137994) (lf 878301993096364056) (lf 111057654333496) (lf 10470137994)) (node (lf 11289920815357025861650) (lf 8855256896282189807644) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978123) (lf 860280997248581652) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 846753699786440716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981044251920580612) (lf 900827140743299136) (lf 118760409989188) (lf 10182981044251920580612)) (node (lf 12953559227) (lf 9150449847353957941294) (lf 12953559227) (lf 12953559227)) (node (lf 1990851) (lf 882803388063408178) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 9003001976861882023948) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 8855139796094808195088) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 9298086856935755857978) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 111063493050442) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 118757188763668) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 846774590507515954) (lf 4765048839)) (node (lf 1400875) (lf 7600923333064909127704) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 105015306240008) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 115454224302088) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 878304192388087836) (lf 7305793462074738245692) (lf 11745222795)) (node (lf 1499191) (lf 8043645193033766928412) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1004423673115541524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 8117369110137863028748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893319) (lf 1080973874818842696) (lf 9003002008747719229510) (lf 10268893319)) (node (lf 1581247) (lf 9298122879135705120814) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 111063492804664) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 972870987932844052) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730843) (lf 9297978747454954586128) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663051) (lf 981890277923455040) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 122610312216668) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 1098976173398310950) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885787659) (lf 3391869) (lf 8117450195821876772914) (lf 2885787659)) (node (lf 7315218445) (lf 1116976278525280280) (lf 7315218445) (lf 7315218445)) (node (lf 47834326425623) (lf 129755190755336) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477912) (lf 945863679390810120) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1187983) (lf 927848737299611694) (lf 8117513251714218213436) (lf 1187983)) (node (lf 1405158271937331224) (lf 8855364982673246896156) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8389369885) (lf 122608834625574) (lf 8389369885) (lf 8389369885)) (node (lf 2105567) (lf 7748479264659274694668) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598996) (lf 117660831105108) (lf 9003074068540780544074) (lf 10330428900450345598996)) (node (lf 680003) (lf 900819986133090358) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 118760075132988) (lf 7315742763) (lf 7315742763)) (node (lf 3522841) (lf 1062930883168108564) (lf 3522841) (lf 3522841))) (node (node (lf 270363) (lf 963849490866470928) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 9298239982621621616704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105585) (lf 1099008064269221996) (lf 2105585) (lf 2105585)) (node (lf 3195211) (lf 118760409694246) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1140957195) (lf 900827137522073616) (lf 990895278289027128) (lf 1140957195)) (node (lf 1071961176664260750) (lf 9150666008041444212760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 945860934504169484) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315707) (lf 1062970465587003400) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 927848737836482614) (lf 972886384317087812) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 8855256906177794457646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 23623073824) (lf 882810541734133802) (lf 23623073824) (lf 23623073824)) (node (lf 8658034801) (lf 8707754992490189996044) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644171) (lf 6420151563962208682000) (lf 1098999263142936668) (lf 3959644171)) (node (lf 1614018) (lf 9298239977124063477814) (lf 1614018) (lf 1614018)) (node (lf 7584194667) (lf 122608700686404) (lf 7584194667) (lf 7584194667)) (node (lf 3309863) (lf 9002893894868871446548) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 702645109854011416) (lf 1826971) (lf 1826971)) (node (lf 1504262753983447054) (lf 138546787287116) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9224480056519836713138) (lf 846758097832804360) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408215) (lf 882798990016839722) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 93465468141610) (lf 90117)) (node (lf 1826959) (lf 9150287705672744402968) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 1135043453861691468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300565) (lf 81370839941128) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1946296333) (lf 981891930814890000) (lf 909834881834975288) (lf 1946296333)) (node (lf 1581201) (lf 7084333436405832597532) (lf 1581201) (lf 1581201)) (node (lf 136903762043033) (lf 1004423672578670604) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072701) (lf 666609714423037964) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 1135014320695902262) (lf 972888583340376132) (lf 14161436819)) (node (lf 1548349) (lf 7600896323561772761134) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 118760074985514) (lf 942181) (lf 942181)) (node (lf 1056833) (lf 8707773006888699510796) (lf 1056833) (lf 1056833))) (node (node (lf 12550643867) (lf 8855121781696298680336) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 864793388674187322) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 1004418178912763974) (lf 7584194637) (lf 7584194637)) (node (lf 3359023) (lf 972888580119150612) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 9002893906963499352106) (lf 4630585349)) (node (lf 10805780625) (lf 8855256894083166552088) (lf 10805780625) (lf 10805780625)) (node (lf 50033483997203) (lf 122609103093823) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147447) (lf 1098971775351734280) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 927848735823216664) (lf 1098993765584617528) (lf 3154255887)) (node (lf 16308986035) (lf 837755297698627612) (lf 16308986035) (lf 16308986035)) (node (lf 12765696388745191309338) (lf 122605479067668) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067245757) (lf 76972793577484) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537345173) (lf 107215269298240) (lf 9003002007648207601732) (lf 10537345173)) (node (lf 139100906021021) (lf 95663149383726) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 1004423675128807474) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 81367618863124) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 7084333429808762830864) (lf 51131384569869) (lf 51131384569869)) (node (lf 40136939708425) (lf 9150666026733141884986) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960527) (lf 118761350226002) (lf 7449960527) (lf 7449960527)) (node (lf 3277113) (lf 9003001981259928535060) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40133315338247) (lf 3309941) (lf 1062947375842525234) (lf 40133315338247)) (node (lf 102816082649227) (lf 9150449835259330035736) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 105015977410568) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 134148203675656) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842263877932630150) (lf 107212853379100) (lf 882808888037507132) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 8043681221830785957916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 1098983322371915796) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513899808129212) (lf 882782497342423052) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282159239) (lf 117660831105100) (lf 8707809069770579001418) (lf 12282159239)) (node (lf 35738222010401) (lf 7084387493895012302902) (lf 35738222010401) (lf 35738222010401)) (node (lf 66528037642341) (lf 14497079352) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457297) (lf 8117369114535909539860) (lf 3457297) (lf 3457297))) (node (node (lf 121508719763613) (lf 9297996761853464100880) (lf 121508719763613) (lf 121508719763613)) (node (lf 99740291179273090748661770) (lf 8855365002464456196160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242088) (lf 134154915668084) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 129749620293670) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597722763) (lf 3408255) (lf 9002920932959310135346) (lf 9597722763)) (node (lf 164933992415244) (lf 9298086838244058185752) (lf 164933992415244) (lf 164933992415244)) (node (lf 119311441748167) (lf 1004384090159480844) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 118760543928328) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675923) (lf 981891932828155950) (lf 118759873118268) (lf 1543675923)) (node (lf 67623924949035) (lf 8855401011470265925660) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 122610311200806) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 9002857861673805905932) (lf 2056383) (lf 2056383))) (node (node (lf 972865490711134356) (lf 981902379597906006) (lf 8707854110164899299410) (lf 972865490711134356)) (node (lf 1613893) (lf 1116992771199696950) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1062954528037240892) (lf 16846266603) (lf 16846266603)) (node (lf 3490077) (lf 8117414150532183326740) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 1116971880478834704) (lf 188431) (lf 188431)) (node (lf 51132458688525) (lf 1135017065582264392) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 846753699786227720) (lf 7718199347) (lf 7718199347)) (node (lf 3391821) (lf 1062964968028782630) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 7748479281151949111338) (lf 155655)) (node (lf 2214830097) (lf 7084333434206809341976) (lf 2214830097) (lf 2214830097)) (node (lf 16174882961) (lf 981902372551442516) (lf 16174882961) (lf 16174882961)) (node (lf 13724918087124272316500) (lf 103358119854088) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5167489029) (lf 1134986279256612880) (lf 107759119401016) (lf 5167489029)) (node (lf 131954281660560) (lf 8855220867485170778140) (lf 131954281660560) (lf 131954281660560)) (node (lf 136354006220952) (lf 1062926485121654796) (lf 136354006220952) (lf 136354006220952)) (node (lf 70926889558125) (lf 7748299120674179547148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 46730922074131) (lf 927848738104918074) (lf 9002920942854914785348) (lf 46730922074131)) (node (lf 4094124061) (lf 9150422825756193669166) (lf 4094124061) (lf 4094124061)) (node (lf 942115) (lf 1062954526829281322) (lf 942115) (lf 942115)) (node (lf 17249018097) (lf 9002956940865608237068) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627467) (lf 6715317483540607893520) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 900822185693216826) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630630988) (lf 122608834904134) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3522863) (lf 9002920916466635718676) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3244397) (lf 945849387216158762) (lf 1105927)) (node (lf 319523) (lf 837753099212242968) (lf 319523) (lf 319523)) (node (lf 63228026183699) (lf 122604941836296) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 118759201587208) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239495) (lf 1080947480969109528) (lf 134154915053624) (lf 3154239495)) (node (lf 2007219) (lf 9150422815860589019164) (lf 2007219) (lf 2007219)) (node (lf 138003542139083) (lf 1004410478975811604) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719085) (lf 765688906225369100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1677910023) (lf 1116998268757737507) (lf 909835983359918150) (lf 1677910023)) (node (lf 16980091037) (lf 8043708253324154880046) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 1062972119552196658) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 990873288056291348) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 9297942718657935556624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1477237857281687560) (lf 900825484228100160) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194343) (lf 122609640210514) (lf 16175194343) (lf 16175194343)) (node (lf 3506491) (lf 93462246801446) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 8117414167024857743410) (lf 9739988966106397196292)) (node (lf 102266259726474) (lf 8855337958876459368472) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327672045589) (lf 122609103093768) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259417144) (lf 945859281344233480) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10035172900632860393480) (lf 1116999920441557020) (lf 8707755018878469062716) (lf 10035172900632860393480)) (node (lf 135252682399922) (lf 963856087936237596) (lf 135252682399922) (lf 135252682399922)) (node (lf 51133398229021) (lf 122607492284454) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 118756651499532) (lf 1056879) (lf 1056879))) (node (node (lf 1253401) (lf 138551552344140) (lf 1062968272872112202) (lf 1253401)) (node (lf 11806492703664705568800) (lf 9297996782744185028662) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040712) (lf 12818645048) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178773) (lf 846758097833099284) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730829) (lf 864770298930003984) (lf 121508719730829) (lf 121508719730829)) (node (lf 120410416439435) (lf 1116998268757901376) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200706664) (lf 1062970471157170268) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3211591) (lf 118759872757798) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11476787339) (lf 107214866432035) (lf 1062947375842918450) (lf 11476787339)) (node (lf 61026049777679) (lf 1116976278525345816) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 76970042261516) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255266907) (lf 1062960569982205960) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570224147) (lf 1135002771931029550) (lf 8707854098070271393852) (lf 5570224147)) (node (lf 94905178124558541550600218) (lf 9298239962830412316700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944732) (lf 129757338239014) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 972885281047347212) (lf 1958111) (lf 1958111))) (node (node (lf 118757994471572) (lf 1080983770423492698) (lf 9003074072938827055186) (lf 118757994471572)) (node (lf 97926681115943860034904130) (lf 981884780365381686) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040943787) (lf 909834889686761540) (lf 16040943787) (lf 16040943787)) (node (lf 3440927) (lf 7305793440084505690132) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 9298239956233342550032) (lf 1319063) (lf 1319063)) (node (lf 59928551661581) (lf 9150666034429723279432) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 118756651139080) (lf 16443662547) (lf 16443662547)) (node (lf 3490127) (lf 1098999263142838310) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 9002857878166480322602) (lf 1204359)) (node (lf 4362346521) (lf 8855220865286147522584) (lf 4362346521) (lf 4362346521)) (node (lf 16107815056) (lf 1117024657037197396) (lf 16107815056) (lf 16107815056)) (node (lf 16712114419) (lf 846770192460890120) (lf 16712114419) (lf 16712114419))) (node (node (lf 85771571798154) (lf 783709901133471768) (lf 108858631045176) (lf 85771571798154)) (node (lf 11289668611578869858322) (lf 7084369465202851627036) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 1099000914021089292) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 9002677717688710758412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182728842672787832836) (lf 1080971125435793466) (lf 8707809066472044118084) (lf 10182728842672787832836)) (node (lf 8389140541) (lf 7600923345159537033262) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 105015306289202) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 1098997065730392076) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 702640711807500304) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 1080966172667117626) (lf 118211393151111) (lf 118211393151111)) (node (lf 16108069098) (lf 122610043666506) (lf 16108069098) (lf 16108069098)) (node (lf 3309875) (lf 8707809040083765051412) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 8707854088174666743850) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 9297996766251510611992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981902380672499858) (lf 14965587976) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 107756703383560) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 1135014318682636312) (lf 129749620686904) (lf 9731956871)) (node (lf 16443220117) (lf 7600923335263932383260) (lf 16443220117) (lf 16443220117)) (node (lf 8191345281055680184474) (lf 1004418175557320724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 9002776796880513089548) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838659603) (lf 109964249694280) (lf 118760544206918) (lf 5838659603)) (node (lf 516155) (lf 1080959575597416494) (lf 516155) (lf 516155)) (node (lf 7449927719) (lf 107764957872184) (lf 7449927719) (lf 7449927719)) (node (lf 3260681) (lf 6936741465019331723284) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230805) (lf 819734302656217104) (lf 121506572230805) (lf 121506572230805)) (node (lf 14564270279) (lf 927847081589702720) (lf 14564270279) (lf 14564270279)) (node (lf 16040943791) (lf 1098993770618060882) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 1098971775351734310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143287027277830) (lf 3187075) (lf 7453367409167124955186) (lf 9740205143287027277830)) (node (lf 1053944579064422538) (lf 963853888912982040) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12544308438262509879316) (lf 122610311200776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140754200477940) (lf 1062952873400696840) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1224996691971784712) (lf 878307492130979886) (lf 909830485801779260) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 1134992876326453276) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820701) (lf 107764957872166) (lf 6241820701) (lf 6241820701)) (node (lf 2105595) (lf 1098955282677432332) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 1080977173353726030) (lf 9003002010946742485066) (lf 31337759285257)) (node (lf 565315) (lf 864791189650931766) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 134155384815672) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 118757188370452) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615939724) (lf 9298023783451228373008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 981897982089117834) (lf 9150566950839874437184) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952557) (lf 129757338239080) (lf 17248952557) (lf 17248952557)) (node (lf 3424585) (lf 1098981670956531750) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13624500363) (lf 878301992559493136) (lf 909830483788398648) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 9298122867041077215256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 882810539720867852) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 14496366600) (lf 16980599003) (lf 16980599003))) (node (node (lf 82814444134824463330082835) (lf 878307492667850806) (lf 9003074060844199149628) (lf 82814444134824463330082835)) (node (lf 102816351084699) (lf 7379517380278345973806) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 105014769418282) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 9002893890470824935436) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 1135039060579942512) (lf 129756868477032) (lf 6107144219)) (node (lf 97926681115943859833552900) (lf 8855401025763917086774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224444023324234301610) (lf 122610043617348) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 8117450179329202356244) (lf 3162407) (lf 3162407))) (node (node (lf 1269911) (lf 6862891440528599253016) (lf 1269911) (lf 1269911)) (node (lf 12249124504285601103884) (lf 119852807913548) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846315731) (lf 1098955282677071880) (lf 16846315731) (lf 16846315731)) (node (lf 3277139) (lf 8707664936990316838954) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597587) (lf 3195235) (lf 972885283060613162) (lf 1597587)) (node (lf 532513) (lf 7379517368183718068248) (lf 532513) (lf 532513)) (node (lf 50033618231379) (lf 9150666044325327929434) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 118758664650760) (lf 2023543) (lf 2023543))) (node (node (lf 10470162573) (lf 878304192119652376) (lf 1062960569982206008) (lf 10470162573)) (node (lf 12550856883) (lf 9150404801462079504412) (lf 12550856883) (lf 12550856883)) (node (lf 51133398212635) (lf 1004396185324437524) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 882782497342275596) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182981046450943836164) (lf 105558217064483) (lf 1062968272469459012) (lf 10182981046450943836164)) (node (lf 106115557187741) (lf 9298023799943902789678) (lf 106115557187741) (lf 106115557187741)) (node (lf 133056612319426) (lf 882810542271004722) (lf 133056612319426) (lf 133056612319426)) (node (lf 3227907) (lf 1062926485121990668) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521677) (lf 9150287701274697891856) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466154191170060422) (lf 1080966172667183162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211051) (lf 122609103339594) (lf 7584211051) (lf 7584211051)) (node (lf 3506487) (lf 1062968269248233492) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3424627) (lf 882803388063350834) (lf 13355835527)) (node (lf 3959808043) (lf 864774696976515096) (lf 3959808043) (lf 3959808043)) (node (lf 51132995625029) (lf 122607492284424) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 14495973384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 878307490923020316) (lf 7453367414664683094076) (lf 13892706443)) (node (lf 31339772796967) (lf 8855301932278463594524) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 105013293416468) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 801717706465624076) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12282175639) (lf 1117002671837872200) (lf 1062958370959196230) (lf 12282175639)) (node (lf 1564859) (lf 9298140893534214635566) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 122609103093816) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 8117333085738890510356) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 7084387473004291375120) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081294923) (lf 1080969471202000960) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855513644349823500462) (lf 14497079400) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 103358120001574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3416479) (lf 882803390479368242) (lf 5033271307)) (node (lf 7315365901) (lf 1134990677303197720) (lf 7315365901) (lf 7315365901)) (node (lf 1540295949585891398) (lf 129757338238984) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 140754200461528) (lf 118760409694216) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10805715085) (lf 95663149137955) (lf 945859282820808764) (lf 10805715085)) (node (lf 1405189058732695606) (lf 981870486714220572) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718556749) (lf 122609103093798) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105535) (lf 972880883000770572) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598984) (lf 119859854393428) (lf 990910679370924114) (lf 10330428900450345598984)) (node (lf 1614019) (lf 900819986669961270) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 1004423675799896124) (lf 7449960523) (lf 7449960523)) (node (lf 3277083) (lf 1098959680723943444) (lf 3277083) (lf 3277083))) (node (node (lf 270359) (lf 1080943082922934288) (lf 270359) (lf 270359)) (node (lf 51132458688581) (lf 9298276011418640646208) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 1099008066416705644) (lf 1990771) (lf 1990771)) (node (lf 3244363) (lf 107759119400998) (lf 3244363) (lf 3244363)))) (node (node (node (lf 42332338626571) (lf 107212048007184) (lf 103361072824376) (lf 42332338626571)) (node (lf 1581231) (lf 9298239960631389061144) (lf 1581231) (lf 1581231)) (node (lf 9076798002144061472918) (lf 1004418175020449804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250203) (lf 1098999263142838280) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 107214598209590) (lf 8117459212916736180292) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 9150404811357684154414) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193522637176864) (lf 1004410480452206634) (lf 193522637176864) (lf 193522637176864)) (node (lf 1056889) (lf 7748542315054057996300) (lf 1056889) (lf 1056889))) (node (node (lf 6107389979) (lf 6715299469142098378768) (lf 9003074078436385194076) (lf 6107389979)) (node (lf 1630279) (lf 9298276005921082507318) (lf 1630279) (lf 1630279)) (node (lf 8389501035) (lf 1062972120760156228) (lf 8389501035) (lf 8389501035)) (node (lf 3326247) (lf 7748524305053594992660) (lf 3326247) (lf 3326247))) (node (node (lf 1237135) (lf 702645110390882328) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 981902372551442508) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 882786895388639240) (lf 2007157) (lf 2007157)) (node (lf 3424599) (lf 909820588183715882) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 1062942977796014122) (lf 155653)) (node (lf 8191210140627507527822) (lf 9297861658262689251352) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16174932169) (lf 963883575726997582) (lf 16174932169) (lf 16174932169)) (node (lf 112434676557187077582389332) (lf 1062930883167813640) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 42333143965709) (lf 1080971122617221136) (lf 945863679390810168) (lf 42333143965709)) (node (lf 1974465) (lf 783712102170083356) (lf 1974465) (lf 1974465)) (node (lf 136903761928345) (lf 76972793782284) (lf 136903761928345) (lf 136903761928345)) (node (lf 68727732084845) (lf 6936642381429482881036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7748434236364146507923) (lf 878307492936286266) (lf 8117477227315245695044) (lf 7748434236364146507923)) (node (lf 4362575931) (lf 837765193840148526) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 1004423674591936554) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 9002920912068589207564) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 9150269686876188377104) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 8855301948771138011194) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501029) (lf 118760544919622) (lf 8389501029) (lf 8389501029)) (node (lf 3440943) (lf 8117477200926966628372) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1409392645) (lf 3260777) (lf 891806191687614506) (lf 1409392645)) (node (lf 12953329817) (lf 9297978751853001097240) (lf 12953329817) (lf 12953329817)) (node (lf 63227623530515) (lf 122609640030271) (lf 63227623530515) (lf 63227623530515)) (node (lf 7986896983) (lf 97860293378056) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301739535) (lf 107212584943640) (lf 120960775323704) (lf 5301739535)) (node (lf 1089973376620322962) (lf 7600896313666168111132) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733439179) (lf 860290892853379092) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 1062926485121449996) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85772108734610) (lf 963877535526600768) (lf 1062957271447568452) (lf 85772108734610)) (node (lf 12953559197) (lf 1116988373153185838) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 105015306682418) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 846758097832951828) (lf 3326211) (lf 3326211))) (node (node (lf 85835946946058649289785356) (lf 783705505637187600) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259986953) (lf 9298239979323086733370) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 122610043732050) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 1062930883168501780) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3342709) (lf 1098976173398360114) (lf 13745036271621)) (node (lf 129205167055019) (lf 9298023787849274884120) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158293) (lf 122608163454984) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621024313) (lf 882808885621522440) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1187857) (lf 963877533110681628) (lf 8707746011679214305340) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 8855337961075482624028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398294605) (lf 1099000914557960212) (lf 51133398294605) (lf 51133398294605)) (node (lf 9335178535360133824700) (lf 891789696731381772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642887) (lf 119859854393420) (lf 9002956974950468698186) (lf 14429642887)) (node (lf 11806208975238779568160) (lf 837769591886659638) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129454227529) (lf 14967046200) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490065) (lf 801722104512135188) (lf 3490065) (lf 3490065))) (node (node (lf 103914386137229) (lf 7379562399781945344016) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291233316286277107722) (lf 9150512907644345892928) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657386792662171752) (lf 134155385634932) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293509) (lf 882808885621522470) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10403029131) (lf 3473791) (lf 8707809056576439468082) (lf 10403029131)) (node (lf 1433647) (lf 963853888913047576) (lf 1433647) (lf 1433647)) (node (lf 135804250415315) (lf 105012756004876) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 1062958370958917640) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 1080971124630487086) (lf 1062968271932588092) (lf 1812111379)) (node (lf 94902964506261946789871642) (lf 8855419025868775440412) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16913244378) (lf 12818645030) (lf 16913244378) (lf 16913244378)) (node (lf 2023663) (lf 7305793435686459179020) (lf 2023663) (lf 2023663))) (node (node (lf 972865490711134356) (lf 1080981571400237142) (lf 9003002015344788996178) (lf 972865490711134356)) (node (lf 46734412161093) (lf 1135007169977614390) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 1062972120223285308) (lf 15906726091) (lf 15906726091)) (node (lf 3522845) (lf 846758100785922068) (lf 3522845) (lf 3522845))) (node (node (lf 516119) (lf 1134986279256752144) (lf 516119) (lf 516119)) (node (lf 59928551710733) (lf 8043708267617806041160) (lf 59928551710733) (lf 59928551710733)) (node (lf 111830139851395719213236274) (lf 882782497342062600) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3359055) (lf 1098993765584617510) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 972880885014036522) (lf 155659)) (node (lf 4362346525) (lf 7379481339386699038744) (lf 4362346525) (lf 4362346525)) (node (lf 16107815112) (lf 1080983764853276756) (lf 16107815112) (lf 16107815112)) (node (lf 13724936101522781798484) (lf 14495825928) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5167620109) (lf 1135014318145765392) (lf 1062957271447273528) (lf 5167620109)) (node (lf 1466419) (lf 9150368772665060474908) (lf 1466419) (lf 1466419)) (node (lf 1117012018962432152) (lf 1062954524816015372) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727329366109) (lf 972858892767887372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190509587) (lf 107214866645050) (lf 972892981386952772) (lf 46731190509587)) (node (lf 8389107771) (lf 9297996778346138517550) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 1062972119015325738) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 990910674673303564) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111115) (lf 6862891436130552741904) (lf 14698111115) (lf 14698111115)) (node (lf 118210990497927) (lf 9150485882748046737466) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091627) (lf 1062972120894373958) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162419) (lf 972892978165727252) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1006706695) (lf 3211631) (lf 990910676686569514) (lf 1006706695)) (node (lf 352291) (lf 8043618169236979400728) (lf 352291) (lf 352291)) (node (lf 102158438002440724053245970) (lf 105013292728328) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 1062947375842476040) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 1080947480969371672) (lf 120953259130936) (lf 5301723143)) (node (lf 16443138197) (lf 9297996768450533867548) (lf 16443138197) (lf 16443138197)) (node (lf 121510733373595) (lf 1004411578487455764) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 7231889365801174908940) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691192343) (lf 1116999922857476160) (lf 8117513257211776352326) (lf 3691192343)) (node (lf 1135012671898730652) (lf 9150512897748741242926) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274567) (lf 1099000916571226162) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 1062930883167961108) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 6863008529720864587792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1477237857281671176) (lf 8855337980866691924032) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175194319) (lf 1062964973599031378) (lf 16175194319) (lf 16175194319)) (node (lf 3522875) (lf 846770192460890150) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 846774593460338738) (lf 79791760533807327459983364)) (node (lf 128655344124075) (lf 9150485864056349065240) (lf 128655344124075) (lf 128655344124075)) (node (lf 64327135043605) (lf 122609640030216) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 118759872757768) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035172900632860393480) (lf 1135014318951071772) (lf 7748542341442337062972) (lf 10035172900632860393480)) (node (lf 1107989974220161174) (lf 981870486714155036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605853) (lf 12818251814) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 990868890009927692) (lf 1007727) (lf 1007727))) (node (node (lf 13745439023113) (lf 113262784577614) (lf 1098997069891141706) (lf 13745439023113)) (node (lf 17248559293) (lf 7379562420672666271798) (lf 17248559293) (lf 17248559293)) (node (lf 13282196222757368004680) (lf 14966128696) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277077) (lf 882786895388934164) (lf 3277077) (lf 3277077))) (node (node (lf 6936696433977169445004) (lf 8043645186436697161744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129206509461643) (lf 1135012667535818816) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194349) (lf 1062972122370768988) (lf 16175194349) (lf 16175194349)) (node (lf 3260743) (lf 990895278289027110) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624270987) (lf 878285499884830736) (lf 1098976173398753330) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 1134990677303263256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804250415255) (lf 105012756152332) (lf 135804250415255) (lf 135804250415255)) (node (lf 8255135803) (lf 990907372917112840) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422773267) (lf 1135014320159031342) (lf 9003002003250161090620) (lf 3422773267)) (node (lf 103916399648939) (lf 9298275991627431346204) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553297944732) (lf 134153237332006) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958079) (lf 8117450174931155845132) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 1117012567442522202) (lf 120960775422044) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1080963973643927606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187)) (node (lf 3473695) (lf 7453367392674450538516) (lf 3473695) (lf 3473695))) (node (node (lf 1319055) (lf 9298275985030361579536) (lf 1319055) (lf 1319055)) (node (lf 59929625468941) (lf 9298239987019668127816) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662515) (lf 990868890009567240) (lf 16443662515) (lf 16443662515)) (node (lf 3539279) (lf 1099008059235991590) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 7305793452179133595690) (lf 1597575)) (node (lf 270361) (lf 9150368770466037219352) (lf 270361) (lf 270361)) (node (lf 131955221397648) (lf 1135039055815114836) (lf 131955221397648) (lf 131955221397648)) (node (lf 16980549875) (lf 882798990016725000) (lf 16980549875) (lf 16980549875))) (node (node (lf 85771571798154) (lf 783709902542848024) (lf 118760812396600) (lf 85771571798154)) (node (lf 11289920815357227327522) (lf 819740899189112860) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278219) (lf 105013292875796) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 765688905285812236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980732527781374738436) (lf 1116999922454822970) (lf 9002956971651933814852) (lf 83418980732527781374738436)) (node (lf 68723839311901) (lf 864786791604420654) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 122607492333618) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 990868890815528972) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 7600761199080276983824) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044231) (lf 1116994970222952506) (lf 127008023044231) (lf 127008023044231)) (node (lf 16913375466) (lf 1004423676739420234) (lf 16913375466) (lf 16913375466)) (node (lf 3326259) (lf 9002956945263654748180) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 9003001993354556440618) (lf 2617368583)) (node (lf 10847144907794593103878) (lf 7379562404179991855128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089988771729391762) (lf 105014769303560) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 108856349229064) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 878297595318222876) (lf 134148204068920) (lf 11745239183)) (node (lf 2007189) (lf 864776895999770652) (lf 2007189) (lf 2007189)) (node (lf 9224371956933029675162) (lf 118760074805268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 801717703244398604) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838921751) (lf 963880284506996808) (lf 1062968272603676742) (lf 5838921751)) (node (lf 516151) (lf 1116988373153251374) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 122608700391480) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 7231889370199221420052) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 8855256889685120040976) (lf 103914386186381) (lf 103914386186381)) (node (lf 14564270277) (lf 105558754033728) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 1099000918718709842) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 97860293378086) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143287027277828) (lf 3219847) (lf 7748515314347014651954) (lf 9740205143287027277828)) (node (lf 4093992973) (lf 981868287690899480) (lf 4093992973) (lf 4093992973)) (node (lf 12544308438262509764628) (lf 12818645000) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153058410315284696) (lf 1098981670956531720) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1224996691971768328) (lf 900827139535339566) (lf 8707773033276978577468) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 927827290783072284) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369933) (lf 122608700391462) (lf 8389369933) (lf 8389369933)) (node (lf 2105591) (lf 7231970430594467725324) (lf 2105591) (lf 2105591))) (node (node (lf 31338296188937) (lf 1117005970372755534) (lf 1062960569982451786) (lf 31338296188937)) (node (lf 581699) (lf 8855301946572114755638) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 882810542942093372) (lf 7449976939) (lf 7449976939)) (node (lf 3473689) (lf 990873288056438804) (lf 3473689) (lf 3473689))) (node (node (lf 8117414155484147122316) (lf 900799095412162576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053955576127045770) (lf 9298140903429819285568) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 134153237332072) (lf 17248952557) (lf 17248952557)) (node (lf 3457353) (lf 891820483057057830) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7453250302387237781643) (lf 878304191582781456) (lf 945859281344233528) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 8855419023669752184856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571270) (lf 1004410478438940684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598971) (lf 129756868476936) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 900827140072210486) (lf 7453376426261984362564) (lf 10134659219)) (node (lf 138001260109995) (lf 7600878309163263246382) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 122606955462698) (lf 1827023) (lf 1827023)) (node (lf 1056893) (lf 8117459182130410602508) (lf 1056893) (lf 1056893))) (node (node (lf 3959644179) (lf 1135043458626453624) (lf 1099008065946943596) (lf 3959644179)) (node (lf 13423386818) (lf 9298140897932261146678) (lf 13423386818) (lf 13423386818)) (node (lf 1941613) (lf 1004423676336767044) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 882786897804951572) (lf 3211559) (lf 3211559))) (node (node (lf 1269903) (lf 7084252369413516525592) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 131948912214092) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 765693303332175880) (lf 16846315699) (lf 16846315699)) (node (lf 3424597) (lf 9002812842170206535722) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 106662426919046) (lf 3309923) (lf 8117450191423830261802) (lf 106662426919046)) (node (lf 10805813401) (lf 819738700165857304) (lf 10805813401) (lf 10805813401)) (node (lf 63227757764691) (lf 9298276025712291807322) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147507) (lf 990885382684229640) (lf 8121147507) (lf 8121147507))) (node (node (lf 1171471) (lf 878307490654584856) (lf 118761349333048) (lf 1171471)) (node (lf 12282388627) (lf 9297978754052024352796) (lf 12282388627) (lf 12282388627)) (node (lf 67626072694859) (lf 1004400583371014164) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 891789696731234316) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10182981046451145187332) (lf 105558217089088) (lf 1098997069488488516) (lf 10182981046451145187332)) (node (lf 139101174472891) (lf 900815588086579246) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 1004410480989077554) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 1098955282677825548) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 9297861653864642740240) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 1116994970223018042) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 1062960575552520266) (lf 7584211047) (lf 7584211047)) (node (lf 3522871) (lf 1098997066267262996) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3178869) (lf 909824986230226994) (lf 13355901063)) (node (lf 3154468875) (lf 7896071238244798824472) (lf 3154468875) (lf 3154468875)) (node (lf 64327672045651) (lf 4228317192) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 120952453529608) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 900827138327379996) (lf 7748515319844572790844) (lf 11745222791)) (node (lf 31339772698647) (lf 9150449837458353291292) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869909) (lf 122605479460884) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 8707664920497642422284) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429659287) (lf 1135017070347386952) (lf 1098987168515031110) (lf 14429659287)) (node (lf 1564855) (lf 9150666020136072118318) (lf 1564855) (lf 1564855)) (node (lf 135255904018630) (lf 115461539381304) (lf 135255904018630) (lf 135255904018630)) (node (lf 3326221) (lf 765693307493105684) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682645) (lf 837748701165731856) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829174317131) (lf 1116998268757835840) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 14967046248) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 107756703383590) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885804043) (lf 3506557) (lf 8707746006181656166450) (lf 2885804043)) (node (lf 164930771042316) (lf 927825091759816728) (lf 164930771042316) (lf 164930771042316)) (node (lf 1540295949585891350) (lf 134153237331976) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2056315) (lf 990899676335603720) (lf 2056315) (lf 2056315))) (node (node (lf 1187981) (lf 95663149309998) (lf 8707809062073997606972) (lf 1187981)) (node (lf 1405189058262908952) (lf 1080949679992766492) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 51132995575837) (lf 122609640030246) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056439) (lf 8117414146134136815628) (lf 2056439) (lf 2056439))) (node (node (lf 119307280507029) (lf 131954482479188) (lf 1062968273408983122) (lf 119307280507029)) (node (lf 1630403) (lf 9150485880549023481910) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 103361072848956) (lf 8255266891) (lf 8255266891)) (node (lf 3375389) (lf 7231970434992514236436) (lf 3375389) (lf 3375389))) (node (node (lf 270351) (lf 1116971880478769168) (lf 270351) (lf 270351)) (node (lf 59928551710789) (lf 109956800544840) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679251) (lf 666609712007053320) (lf 7852679251) (lf 7852679251)) (node (lf 3260747) (lf 1062957271447273510) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1946263563) (lf 927848735286345744) (lf 1062952873400696888) (lf 1946263563)) (node (lf 1433745) (lf 9298275989428408090648) (lf 1433745) (lf 1433745)) (node (lf 9076798001593970114710) (lf 118760074739724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 129749620686856) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 8707755023276515573828) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 9297978763947629002798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193522637176864) (lf 1004411579963850794) (lf 193522637176864) (lf 193522637176864)) (node (lf 8658034753) (lf 972888579582279692) (lf 8658034753) (lf 8658034753))) (node (node (lf 85232590957988797898440714) (lf 7084234350616960499728) (lf 1099008059235991656) (lf 85232590957988797898440714)) (node (lf 47834058006599) (lf 7379562422871689527354) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742797) (lf 1098986074036666436) (lf 7315742797) (lf 7315742797)) (node (lf 3326251) (lf 8117459186528457113620) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 7895909108658213191704) (lf 1564823) (lf 1564823)) (node (lf 16040714443) (lf 1135026961187029068) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867123) (lf 891794094777597960) (lf 68727597867123) (lf 68727597867123)) (node (lf 3490135) (lf 945849385739550762) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 1098971775351849002) (lf 286725)) (node (lf 1318945) (lf 6715398552731947221016) (lf 1318945) (lf 1318945)) (node (lf 13893181585) (lf 1135020364117213262) (lf 13893181585) (lf 13893181585)) (node (lf 13724936103172250681444) (lf 1098959680723648520) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5167521805) (lf 1116999919636250640) (lf 118760409694264) (lf 5167521805)) (node (lf 1974417) (lf 7600842270470639566876) (lf 1974417) (lf 1974417)) (node (lf 136354006221000) (lf 105012756545548) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727732084797) (lf 7231790286609372577804) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1220629) (lf 900827140340645946) (lf 909834883848290372) (lf 1220629)) (node (lf 35738222026781) (lf 8043618181331607306286) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 105014769811498) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 8117513225325939146764) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 9297843639466133225488) (lf 12550627475) (lf 12550627475)) (node (lf 127007486189767) (lf 9150449853951027707962) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 122610043633734) (lf 7315693645) (lf 7315693645)) (node (lf 3457327) (lf 909808495569223700) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 7748542331546732412970) (lf 4630618117)) (node (lf 12953329809) (lf 7084387477402337886232) (lf 12953329809) (lf 12953329809)) (node (lf 50033618214931) (lf 122610311200831) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798679) (lf 846774590507466760) (lf 7986798679) (lf 7986798679))) (node (node (lf 3154239499) (lf 963853888912646168) (lf 14496366648) (lf 3154239499)) (node (lf 1548467) (lf 837755298235498524) (lf 1548467) (lf 1548467)) (node (lf 138003542139091) (lf 1004406080929234964) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 1098955282677284876) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237015) (lf 981891934036115520) (lf 1098986069003403332) (lf 1237015)) (node (lf 16980123837) (lf 927837186387722286) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 122607492726834) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 882786895388786708) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 8855220860888101011472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259970569) (lf 9298276008120105762874) (lf 57729259970569) (lf 57729259970569)) (node (lf 110620845065368920025317422) (lf 1004423677276291154) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391803) (lf 1098959680724336660) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133315338245) (lf 3252619) (lf 7231970451485188653106) (lf 40133315338245)) (node (lf 129204361715851) (lf 900803493458673688) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045637) (lf 107764957872136) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515496) (lf 891816085010481160) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9346855575561) (lf 981891931620196380) (lf 9002893916859104002108) (lf 9346855575561)) (node (lf 135801968418967) (lf 9298059818845317169180) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605909) (lf 105014769303590) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872510601273245884) (lf 909804095509299212) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429905047) (lf 131954482479180) (lf 990910678834053194) (lf 14429905047)) (node (lf 96718788228421268288241696) (lf 8855274924974350483510) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642313) (lf 120959097602104) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522833) (lf 8707664924895688933396) (lf 3522833) (lf 3522833))) (node (node (lf 121506572181645) (lf 864770298393133072) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 981890277923520576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723052) (lf 120959097700444) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342661) (lf 891816085010481190) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11476770955) (lf 3506559) (lf 9002956961756329164850) (lf 11476770955)) (node (lf 25841409253391) (lf 981868287690965016) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748119) (lf 122604942049292) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255332443) (lf 1098987168514752520) (lf 8255332443) (lf 8255332443))) (node (node (lf 3422724115) (lf 1116999921649516590) (lf 1098997068951617596) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 9298140883638609985564) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832844956) (lf 14966128678) (lf 14832844956) (lf 14832844956)) (node (lf 2023647) (lf 7453367388276404027404) (lf 2023647) (lf 2023647))) (node (node (lf 118757524684948) (lf 1117010368419266646) (lf 1062964968028962898) (lf 118757524684948)) (node (lf 55531042086981) (lf 9150512902146787754038) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726059) (lf 1098983325056270396) (lf 15906726059) (lf 15906726059)) (node (lf 3359007) (lf 8707709960891962720276) (lf 3359007) (lf 3359007))) (node (node (lf 10551816850932691550222) (lf 9298122862643030704144) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 59929625468997) (lf 981894675970031688) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577896691) (lf 891789696731021320) (lf 16577896691) (lf 16577896691)) (node (lf 3408207) (lf 129756868476966) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 846770195413827626) (lf 77978150488493595035746308)) (node (lf 270365) (lf 783709903146827800) (lf 270365) (lf 270365)) (node (lf 13826064528) (lf 1117012562409111636) (lf 13826064528) (lf 13826064528)) (node (lf 13724936103172250566740) (lf 129749620146184) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 81000833945388945089052676) (lf 702645107102547992) (lf 1098986069003108408) (lf 81000833945388945089052676)) (node (lf 32439284424723) (lf 9297942725255005323292) (lf 32439284424723) (lf 32439284424723)) (node (lf 1117012018962432152) (lf 1062972117002059788) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727329366077) (lf 8117234002149041668108) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46731190542357) (lf 963877535123947578) (lf 8117513256112264724548) (lf 46731190542357)) (node (lf 68723570860061) (lf 7379562416274619760686) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 1099000916034355242) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 118756651892748) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698373275) (lf 7084252365015470014480) (lf 14698373275) (lf 14698373275)) (node (lf 127007083520135) (lf 9298059835337991585850) (lf 127007083520135) (lf 127007083520135)) (node (lf 138554573168874) (lf 1004418179181199434) (lf 138554573168874) (lf 138554573168874)) (node (lf 3195187) (lf 8117513229723985657876) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 118758665158698) (lf 1543577607)) (node (lf 417827) (lf 8855274908481676066840) (lf 417827) (lf 417827)) (node (lf 102158438020455122562727954) (lf 122605478772744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 1098976173398310920) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 1080971123154092056) (lf 1062970465587003448) (lf 5301985295)) (node (lf 1548437) (lf 7379562406379015110684) (lf 1548437) (lf 1548437)) (node (lf 138003407855819) (lf 1004413777510744084) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 972870987395973132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838675991) (lf 1135014321366990912) (lf 8707809067571555745862) (lf 5838675991)) (node (lf 1564735) (lf 963865983540953134) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 105015977410616) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 1098959680723795988) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736230924) (lf 7084369458605781860368) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13490512069) (lf 9150485886046581620800) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 1062972121699680338) (lf 16175194287) (lf 16175194287)) (node (lf 3350935) (lf 882798990016725030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 9002857882564526833714) (lf 9740205138888510980100)) (node (lf 128654538793098) (lf 927825091357147160) (lf 128654538793098) (lf 128654538793098)) (node (lf 12544308438262509879364) (lf 14497079304) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956283609) (lf 990895278289027080) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1224988445433233416) (lf 878301994572759086) (lf 972888582803505212) (lf 1224988445433233416)) (node (lf 135252682399894) (lf 1080949679992700956) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241820749) (lf 14965735462) (lf 6241820749) (lf 6241820749)) (node (lf 974959) (lf 76972793724940) (lf 974959) (lf 974959))) (node (node (lf 31337759301641) (lf 963883583041880142) (lf 990902975675990090) (lf 31337759301641)) (node (lf 1153027620231151776) (lf 864791189114060854) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044872) (lf 129755190755384) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293461) (lf 909808493555810324) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 8855301925681393827856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314768011) (lf 8855401031261475225664) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194349) (lf 1099000919389798492) (lf 16175194349) (lf 16175194349)) (node (lf 3293511) (lf 103361072824358) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11476885643) (lf 878287698908119056) (lf 9003074055346641010738) (lf 11476885643)) (node (lf 11142328850567594852390) (lf 8043744270026546003992) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116164807) (lf 122604942196748) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 1062964968028782600) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570256915) (lf 837769590745808950) (lf 1062952873401057340) (lf 5570256915)) (node (lf 103916399583387) (lf 6863008546213539004462) (lf 103916399583387) (lf 103916399583387)) (node (lf 16913244316) (lf 134155384815654) (lf 16913244316) (lf 16913244316)) (node (lf 9445859000902036996286) (lf 882782499758440460) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378251) (lf 1135026965952036954) (lf 1062970472834891868) (lf 1946378251)) (node (lf 97926681079912863791333380) (lf 1116992771199762486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846250155) (lf 945863686705791044) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 7748515297854340235284) (lf 3490079) (lf 3490079))) (node (node (lf 1564833) (lf 6420169582758764707864) (lf 1564833) (lf 1564833)) (node (lf 12249052438445024641036) (lf 113255335444556) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880275) (lf 76972793364488) (lf 16577880275) (lf 16577880275)) (node (lf 3162451) (lf 801734195918815274) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 7453367404769078444074) (lf 1204363)) (node (lf 4362346513) (lf 9297942723055982067736) (lf 4362346513) (lf 4362346513)) (node (lf 16107765904) (lf 1135043453861691476) (lf 16107765904) (lf 16107765904)) (node (lf 16980582645) (lf 891806189405683720) (lf 16980582645) (lf 16980582645))) (node (node (lf 9664831626) (lf 878297595049787416) (lf 990902974870536248) (lf 9664831626)) (node (lf 11289920813158002606098) (lf 819740899725983772) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278171) (lf 122605478920212) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 76969572352012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182981046451145187346) (lf 1135014320964337722) (lf 990910678431400004) (lf 10182981046451145187346)) (node (lf 8389107741) (lf 8855301942174068244526) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 860290894866645042) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 8707854071681992327180) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 702640712344371216) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489772093634) (lf 1135009369000869946) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16913400045) (lf 111057654333503) (lf 16913400045) (lf 16913400045)) (node (lf 3359031) (lf 990910675210174484) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3506545) (lf 9003074050948594499626) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 864774696439644184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970752647314) (lf 122606955347976) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 111055640920072) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 878301993364799516) (lf 1099008059235991608) (lf 13892722831)) (node (lf 134153036513428) (lf 7896071240443822080028) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029609626) (lf 122610043224084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 7231925394598193938444) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893331) (lf 981894683016511560) (lf 8707854103567829532742) (lf 10268893331)) (node (lf 516143) (lf 1135002771931168814) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 108864469516344) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 7453250299084138692628) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 9150404794865009737744) (lf 121506572230797) (lf 121506572230797)) (node (lf 118760746303684) (lf 963875879145537600) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911023) (lf 120960776134748) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 882803388063301670) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3375485) (lf 972885283597484082) (lf 1138699)) (node (lf 7315365931) (lf 1080947480969445400) (lf 7315365931) (lf 7315365931)) (node (lf 1761367) (lf 14966128648) (lf 1761367) (lf 1761367)) (node (lf 136905708437720) (lf 909834881834975240) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9731956877) (lf 107214061273134) (lf 9002920938456868274236) (lf 9731956877)) (node (lf 66524816023577) (lf 7896134290838605381660) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241755165) (lf 108864469516326) (lf 6241755165) (lf 6241755165)) (node (lf 2105583) (lf 7453331359479384997900) (lf 2105583) (lf 2105583))) (node (node (lf 10330320810210796666888) (lf 1135020368882270286) (lf 1098989367538286666) (lf 10330320810210796666888)) (node (lf 614467) (lf 9298023804341949300790) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 945860937725395004) (lf 7315742795) (lf 7315742795)) (node (lf 3490073) (lf 81370840236052) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615890572) (lf 79170474967056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173196812426) (lf 9150666030031676768320) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974509) (lf 134155384815720) (lf 1974509) (lf 1974509)) (node (lf 3162443) (lf 945863679390810150) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155085) (lf 878307490117713936) (lf 118759872757816) (lf 1155085)) (node (lf 11745452175) (lf 9298140881439586730008) (lf 11745452175) (lf 11745452175)) (node (lf 8191327264458147414166) (lf 1004413776973873164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315739) (lf 134154915053576) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 107214598144054) (lf 7748524331441874059332) (lf 10403094675)) (node (lf 138001260044443) (lf 819750795330633774) (lf 138001260044443) (lf 138001260044443)) (node (lf 23623368796) (lf 1004406082405629994) (lf 23623368796) (lf 23623368796)) (node (lf 8658067521) (lf 891789699013197836) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107127827) (lf 5756068777307456864272) (lf 1062970465587101788) (lf 6107127827)) (node (lf 13423386818) (lf 9150666024534118629430) (lf 13423386818) (lf 13423386818)) (node (lf 62129722712141) (lf 107764958167108) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260711) (lf 8707745989688981749780) (lf 3260711) (lf 3260711))) (node (node (lf 1564827) (lf 7379400274593406222360) (lf 1564827) (lf 1564827)) (node (lf 1504262753983479822) (lf 136347495596108) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16309182643) (lf 81367618715656) (lf 16309182643) (lf 16309182643)) (node (lf 3359063) (lf 846770192461004842) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 872488965) (lf 3342691) (lf 882798992432857130) (lf 872488965)) (node (lf 10805813393) (lf 7600878297068635340824) (lf 10805813393) (lf 10805813393)) (node (lf 47834460741651) (lf 9298276037806919712880) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147495) (lf 93465468026888) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973579) (lf 900827138058944536) (lf 990907372917112888) (lf 1140973579)) (node (lf 16308953267) (lf 7084387479601361141788) (lf 16308953267) (lf 16308953267)) (node (lf 50033349713947) (lf 81368088772628) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 118756651352076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268876947) (lf 107215269232704) (lf 990899677141106756) (lf 10268876947)) (node (lf 12685107357) (lf 900815588623450158) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 1004413779524010034) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 9003074034455920082956) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 6715398548333900709904) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 1135009369000935482) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 1062972121162809418) (lf 7584211023) (lf 7584211023)) (node (lf 3178809) (lf 990873288862040084) (lf 3178809) (lf 3178809)))) (node (node (node (lf 108861718642823) (lf 3195253) (lf 990889780730855474) (lf 108861718642823)) (node (lf 7181033515) (lf 8043645190834743672856) (lf 7181033515) (lf 7181033515)) (node (lf 51132995624981) (lf 12818251784) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 6979780616) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 107212853313564) (lf 972885284268572732) (lf 13892706439)) (node (lf 30239992635415) (lf 9298023790048298139676) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869901) (lf 1062954525352886292) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345131196) (lf 9002812825677532119052) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159251) (lf 113262784528460) (lf 8117513259410799607882) (lf 12282159251)) (node (lf 1564847) (lf 9298239972726016966702) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 122609640030264) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 8707628896098669903892) (lf 3375377) (lf 3375377))) (node (node (lf 103914654638221) (lf 8855274904083629555728) (lf 103914654638221) (lf 103914654638221)) (node (lf 58829979639883) (lf 1135012667535753280) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 129756869156972) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 14495973414) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033385995) (lf 3359103) (lf 9002893911361545863218) (lf 5033385995)) (node (lf 164933992415274) (lf 7896134288639582126104) (lf 164933992415274) (lf 164933992415274)) (node (lf 1540295949585793046) (lf 134155384815624) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8389615731) (lf 1062957271447273480) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319057) (lf 107214061338670) (lf 9002956967253887303740) (lf 1319057)) (node (lf 1531963) (lf 1116978477548601372) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 14497079334) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 846753702739410956) (lf 2056431) (lf 2056431))) (node (node (lf 119307817394325) (lf 136352529055828) (lf 1098997070428012626) (lf 119307817394325)) (node (lf 1663171) (lf 100061195894838) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 105015977771068) (lf 7181262891) (lf 7181262891)) (node (lf 3391773) (lf 7453331363877431509012) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 1134986279256686608) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 1080973869248512072) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 765688905285599240) (lf 7852679219) (lf 7852679219)) (node (lf 3293515) (lf 1098986069003108390) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5167489035) (lf 107212048072720) (lf 1098981670956531768) (lf 5167489035)) (node (lf 1974447) (lf 6715398554930970476572) (lf 1974447) (lf 1974447)) (node (lf 136903762043081) (lf 122610043158540) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846119099) (lf 134148204068872) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 981891933365026870) (lf 9002902928456405270596) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 7084387489496965791790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 23623368736) (lf 945860936517435434) (lf 23623368736) (lf 23623368736)) (node (lf 1056881) (lf 8117477196528920117260) (lf 1056881) (lf 1056881))) (node (node (lf 10537361555) (lf 684626313297985552) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 864793388137316410) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930637) (lf 1099000917779185732) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391789) (lf 891794097059708948) (lf 3391789) (lf 3391789))) (node (node (lf 1826967) (lf 8043483061248158040088) (lf 1826967) (lf 1826967)) (node (lf 16040714439) (lf 1117024657037197388) (lf 16040714439) (lf 16040714439)) (node (lf 68727329415253) (lf 945837291111350280) (lf 68727329415253) (lf 68727329415253)) (node (lf 3359067) (lf 118758664765482) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p34358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c250528384460582940c67505f547c604191f1034d49fe12282faa4fb13cc243527b8b5616a428d5279867a04ec1645277901e212e426884aa4eb083c26984faa4e749cc93a81a10346377293ace01033a37b2939cdf91bc6067c7274f0587ba0fac78252719f46448c2219164a4df1b5436e86bca4db0d4c014811924360dc221ac5f70869437e9288abd060a2aaa7efcf2f1fca110c7ef4f699ed2437c22190c6886b040c21a526b89a6133c568526994860c145185267876e0fec1ce52659db23a142218ed4a4c71c0c27d91e70e5524b64968307122949861af85710a350bf619d82fca4bf07a40f981608efb1ebc3be525d83e207fc0b0525ba4a608740f981d0a4b303e421b525789e6122a92ac4f109e610c214bc22f052d494e10e8160a4a30c2c1888b86a49f2b7c5ce8307179549361b080f90869492e33a82fca4932ef456883071729491e384834ea48b0d8421a52438a5a00cc920c54d247f014491ec8270e6b202439a523b844605a28dfc339044a0c9c1a74783a37e1e0a17fc33b05fd48e619d867505fd48de0c181d2a46b15c40398250a46714842a652318b6e16cc28d436d86a60db2917c9d501062b02899d13322320e9487c5133874e0e8c899522b9d96054c7464f039e0648ac77683dd1e2d48ae781922b07b63bc2916c3a70a420dc2915c3e11e073c0c77f83e71dcd48a636e86d30cb1489e3798698a44b0f8c1ef9120a447009c90f5221867617a42f682faa43f14941b947c590121f1290ec1e903e605a23a7c8090e9d486e3e387518f5e1d4290cce6d1cf6110472e521787ce0fa46f852158e121b0a909c5a1066e028c13843498dea0cc410d8313069148462d085810b8d483e37b834689fb1bfc27e520d8ce21c14377478d86ba13d4279839c82d7214c3c6416782ce07ac0b5520b820610e2160c33505810136011836f009a482639787bea3cb0cc48f2520780460dba902c35d007603041ce520380d20f4a900c18503020f4a8ffc4f3028200740bf8204a3fb21843c151fb89fa069c8fcc80d0ebf216c3af51f7827a05a28fad1bf0fc919c6338866f0a3547ce2b683d10cee146a8f8c1e101a147be33984e30d8547b60b984a2a3d701a41eb51e98aca164a8f3c7b71027205440951e584360d2a8f1c2330039478609d822502d1477e336817b05d1477619d867d0b521bba0ebc4f1067619fc37741d583aa07a40eb51db889a039c08d51d98a6e00e41c1472f90aa1cba8ebc0dd012d196e33a86ee8caf196c36a8656a3ab1c1c35e51d38d76165a8e8c1930235473e3e0882b908e20aa8e6c68f0c191c7e38f88410c19472e31c814705991f5e3eb88530f7947262938029089a0dca8e3c44501d2046a8e2c20f03ce13ec3b3886110151d36417874ca377192c427c757102a213a8d9c5670a36006412851b18ce612d28d3c06701253f6e1af857100e60f523efcf4b05623d6a3bdc2b1054e3d2238cc67d05f5001e00380050e3108ce07b80f50409002604e80c5008a028c00487df235a08cc011809700ce026c010877b19523ddc2eb85970b260cac2b0827905161c24110834e8ef7025c033809b038e07143bd47d98f1a214c41e477b856a0aa43bd9129211a41747ee8643234d1dee2eb85970b26158c2b086c10db61c2413c828a8eeb15343b9d1b30ee508ce01180211eea08cc7ed40098146011c05280c5001246ea363c4f50b72100a362c6c50da61b1a004c77b235a471400447198bbe0a5a004c0230042025c03380691eda46dc0048f268e2b04ec0b040098a3a0024001852f23621dcc3ba87150e3220843ec854b0b060f0a8e2c023055e0ad404b91c700ce47147d782571f89471e04d8097038a019c86382572045471628e852f23621dcc38a88210a9a190c8e1d07104ae3fe23bdc77b235a008c0108f7500463f6e15a91268ef746b47ed47278e4e1dea8e0c7790f9f20243e74fdb804600847ba82338552422c00380050002416c1198fda86eb0d6c1ba51bb814646ea8dfc861106146f642987d6a37701143ef47c98e2a1f228d8c007000214bc11a47df8fbe46b48d851b390a620828d8c023003e46c474d47df8fbe46ca1bac3b506e946e609e8204a36f15642ab90168fe71c7c3f951b58a5a0e02411c719104546ce00f8ea28f231c7c3c847cb8e321f2a8d8c023003e00847438ec323620ad48d386431de50dde1ad83768fbf007c0108007000a00043ef8e91056a3b3c78e82338576177c11982970eea21543c751b19d0e0aa475b51af90aa1dd28d6c35b06f11f7e75d82a91d211c8e39187dea3570d6c1d98376a34f001c00082bb05ba469c11951a990a61dca8d3c77310a61e7a8d2c52f0a99468e06a91a190221d0e41a8742828305040a2801ca33f050c09f801ca33b04e409b801ca33719cc0c284b4a333028c06951978b12021c1f848578f4a218442b472b86620d22394c5a10dfe028c10c84fd1016204439587290ffe1d0c41984a301a20f942e3519583d607cc0e95193a32642241ef9096a3270f8c1f49082a323464484d83eb210546461f283df2119463e1f590baa31b147c3218604a31707b40fa81d2a313111c21d90a2a30f461c77083e921d5461e1f583e71db9398e1d083a71cc5461620d8942a3071b6c369818305f946068c08f1107d245ba8c0c3eb07ce3c328bfc21b068d) (ReplayFast.packedGroup 6 0x4c8611c9212a63f05c498ec66505d54c6e2b3824ca37313cc8dc53198dee1cac34d881f0f651f563ea8810a62f08ec17553158092034a962d2c50b8d4c4e10c8049256f13fc95b815aa617020c98551b183ea46c2988c7530e814c3e02480d5261b468427f530b814608ec0689213261347f439f530783f60582982c66d0776128a981d19f059d4c0605783f8a5ff13649695263841a136493152fd8cfe12e2969c20f01064aec969881103c21d0c06852fb89de12da97cc37d25ef18a497ac13508bd4bce09d82cca5e3028c39592df01a14bbe0bd866d05d51d860d5876101a14bb60bd84a2a3f704ec16747458dea13542c4928881971d143b191fb01954bae0c284b6a5d3167c1fb52d3841e4b4a970c6f325c24aea961c66510b2168411d883123fa1e949618270a5cf47f413845cb831e19fc25b45c58b961b2c2e252e5841a4b8a970c80d1022207c41692e0a5c71c0439552e18d361b342e352df8e8a1eda96ec21b25b71c0c39592d98f6e4b5e40984fea5ab1c0c39552d3a57647e40d552d190261e22967c74301a54b360b881aaa59701a404c52c983564b1e8fc84fa90731ee441c52c5a57e13fa961c1e105d54b0627d92bf902620da95ec7e50e7d09ce2d282728ec31d0c3b052a98cc61282946c1fb02d14a2627d927f8d36499e40f880c84d309a440c52438f8a1daa916c77110154896392880aa347086404391a309f5488e390876aa43f468c95d521183ce2062907c0d10b8e1d1c41c5207901a1dfc13151fb83c206aa8f9c527255147c633191eca3b71bd426c84faa36b204c27d51998f5a205a8bfc77f04bd219e10591f090cb0d7c9334729897e1ca20edc62103b5218e269928890c30e94921485f841e47ea026c3530099216e37d84fa90b31bcc908485589e24a32429c33f24fd21361f29224908f0fac9114841804648b21bcc35f06f120ee198920e906b0d4c90f483386a6481a417c355236920561af91f2901300a48ed477b855e1dea149c22f05250d2e198834a84e30cdc1384241845a09021e3c357078d1fae10b919887070d541c142c3866a0b0a11bc22b046d08d6115823484e70cdc139426d866e09b21e1c35707850b1619a82c485cf0ccc1734275866e09d2137c33704dd0a661178298852b08bc14a47bb866245fa1a3c331068d0d16198834486df0d4c1b7436b86a60daa1b9c35306e510b61ac842c87030d541c0475b8f761d6a079c7bb01e51ee63dd87b88f5b1eec3d6479d8f761e723c5c7bb0f151d663dd87588e8f1eec3a341e7902a079a3b1c8150ec51ebe40a87ea8e8b20543a24757902a1d5a007c7af001d1cf63d7873c8e6f1ebc39b47958f5e1e52390c8090e4120b641a88328fd320d43f447d5906a1f523c3c8350f0d179642685e48feb21343fa47fb909a1fea3e9c84d0fa5207e42d88589003216c40047e390b61f8a3d3c85b0f4d1dfe42d877e8ee321843b8472590c21c923ffc8610ffd1fde43087f68fcb21843f247a590c21e923cbc8610f2d05f6417817c903b20bc42047a3905e1e8a3edc8470fb51ce642387388b4f21542d347a190aa1e823b7c8530edd1c4e42987128fdf214c3f746d190ca1b4240dc8630da1206643386d08ee3217c36845e5907617922d3c82d0b4d143640d850c8edf2064286476d903e14323b5c81d0a19079e3b781e68ecf1db40f3475b8ee2079a3a4c76b03cd1c963b381e682fb1d6c0be40f38e9203ca007c725001d1c86390800e8e3b1c74007471b8e36003a38bc717001d1c4e389800e85cb0ccc17242e986660ba2175c33305d50f161ab83c4885f0d64217529f89e24a7a94cc21b25314a0619d9280a36313c48d852478672491a925c33b249549661b09258a577086427e51e58e064792900c35f2401480e1af9202a41717dc90551eb86be47aa8e4c3532391477e19991dea3b30d548ec471986761c628cdc4e3233509e619f8278880713d420144b189e212c21ecc35f07b10f4e1af83d287a30d7c1e842cb867a0b2a167c33d059d10c61b0843086030cec18042fb86760bea17cc33b05f110e61b0843888670d84219439b86ba0e6a23ec4f308f911ee279847a88f313cc23c42c9867a0b22166c33d05990e761ae839c872f0d741cb439986ba0e621eac35f07a90f5e1af83d6886f0d8421b447589e611d223bc4f308ed0d3e19c834e897313c425c44b589e212d2259c4f1096512de27884b6a4ab0d8492a51cb867a472a95cc159256f203c3a9c84d0ea54ad674b8fc304b23eaa959c4a904091da63b481e6a563134494352af80520dc2956c11b2557486c1b847fd902a1ff23ccc84d0f314aa630592a786e24a963e288429fbf039c9364f279e4e3f7a7d6cfd11f5a096474c52a384ee01ac12752a18e9e210a2c6c58d0a354a7e0c691b0a53b19d433782a4817b02f405c801ca53747e493a437186a60dc294cc70309f54a5618392949faf3f5c22284411ee13f5e7c6844d22193ca633984e30d8110d61b084349e4f3c9c794844d1fad3c9e22284411e4d4a5e188929589a64a1a949c17103514a46222910ea51f11342229110a51b0634058820483b71bec942841b0ffe2004430885b10161fe427d81db08b94a2e37d84d324ea1d9610788170eca06a2944c6fb24ea083c40b92890ecb1eec3b252898352096c0d352878436498a942c17b0cda)) (q (ReplayFast.packedGroup 6 0x32fe0a9944c99230aac65f8dd9192132fe154944b192a0cec36d86e9067217ec9348ce5197e36b4014844d01d217746a782a71ac6194c9288dd099cb0aa46728c6d054e07bc0fb8c71039a17ec19d86db0dd20ce4643944f8ca6190c86f544d874e49b2928c64324a2182c950811aa4d317ec0fe833b0db607bc374833905520a9c6548d551a6635dc3298c4702c2190c0a99268a897512c28f85271aed512ea24852105563752a24c2ab1af9511e0088096a88b005c04a5443802e025a2f6c0e10bd9510616a82d716a5012e01881530095473622285dd239950fe16982d7140d50f6220860aa877190c3055439802e50de06e80949bb333946ec543581ba4f82a19c495078950c6027923d0a9550bea178023003e31caa17cc47004e30a2a16c52d0a952d365a682d5175d50ae28a82528bdb03a419d833d192a0a942f68db2a853071c04a542780b2016c67c93ff1ad5509601183712412013aa11c7cf0ed5508601187c70f7e1cdc411805105aa48caa0fc73700a150762878594a8371e643a454198a1e163aa0bc3a72465505630c94138a2a163aa08c50f0b25503e6728c28909f213c0ac540d8b7a152aa05c5150b29502635a8618a80f20743055405894a10c27efc44d1fbd500e0198050a80300cc0a98050a7ff0cec19f93fd8ae201cc12953fb8ffa20629fcd3690a994fde2af83c2a7eb29649f8d3f116c54fce96b879aa7e30b4416a8bbca7db1f2c38b497b92f60b4c4be51eb810e013a676cd431b86190c6dd4ce98aca47aa672c33f0672175c06e828a99bf048c2484cd780c2157c1e24b9f860e0c545cf4cd1894a1392666c75702b1332657882d51415331e2f58618992b0cec19e8c65820617dc1524c3197ae0b545aa4a3198ca334c6638ccd06761b6c19e86e9067233945188c95056a0aa41578ced0ca63324668864321be0b845a48123170e0b449344a3198ca334c6638ccd03fa0cec0f7833d0672041c66b8a3105560ac46648cd105c230c40b0815314320b4c18992690c2e28ca518c10719ca31946698cc7199a07f419d86db03de1ba419f8ced0ca6190c618816102a6285411d8a3099af041c6328cd3198e33340fe833b03de0cfc19c8c3102c2054c513823b1415334e19d833f27d1319666681fd0db607bc374833919d20abc1588c9519da319467286530c8630c40b08153148531966728c6519d20abc64a8025056233b41538cc9199a147c32193ed089a337c6698377076230c466b815310c133a66328cd104b609546748cc727df0cec19f931aa7db177c07393ed052e1e4c0b5874f107a046416b860aa7db0b4c16893eb82324a8430553e980ce092a9f3c3a50a5a4f960198382a7c70e842969232a7c30cfc19c828aa7bf178c078842ca7bb177c30553db8b42171a2fac3330cca1dc22f8c5f50be14f66332869aa7af188432353d58e261d2c08c5331815e4cc29c2c219014a4e1427f53d38062008c028920906d94f4610a93cf82b21d4c40784fe896b063c33f84b4a6fb1bd49be53cd816202cc00e53cb8e064ce29e4c21926994f1e314813505854f1618b823b263d4f0e26c81aaa78304bc310845ca3c7019c8f153bf841e05cc26192c8a6df083c9b753bd85aa04b431182c29d1b06840d18e8ca77748d425c806f0312094428b801ca773051c23e53b7898228129dac21502b54ece3108648a2a33c0c426910507d6454207ec10101fa08129d8d14b1e220f7c88d4ae789aa135c25f8ae6a75f160c53d53ad880610328c0d181222d4eae26a84d7099e2b825b0c12d025e2d8295bc6fb042a4ada9d4c183063e07329d3c33b030608129d2c18305fd4d060249340a7471bfc2c0866309821a6a9d0c221248d4dd609a9374a5df0c1411d92eea73f086c96ac23b060a19b40bd92d505d64e763d387b2a733019c9cc539ba6ca0dba9ccc567049d4cee191933aa72f086c96a53958f4a0baa9c9c18324954e460fa92a305fd4dbe0b8866d09860bac9b781aaa693082c379808526914cf63b8933ca3b7476c9c7d1a101a14d2e37f821926951d9e3b380d0a44b04bc91284fea71b00c411b538b841e476a9c4c6630d354e1e26c84d515a14e161fb93838fd220429c0c4d1042a4df223dc14708f54dfe26892e0a6fb13ec9338698a6f702940518b2ca5131bd4944537986c20d7c259537783c6034a9bac62905814dce379820b0b024dc6041920e8fdb1d6c3f6536f8ec61eaa9b6c7530e914b862c092e0a6d700c42979222a6d3208c2865329a6520f12174c17505d14d9e39e87c6a6cb15349b1c8230f7d4d8693384faa6bf14ec1cd535d8ebe06aa9adc18f05f94d661438596a6af1fec4075355821e069a9a9d1a126494d46400880ca69f1cac0d587630f6d4d3605280d0a697167c052920ea69315fc99353478fee202c27f531d82e24c723c1c7830b8d4d160bf818100394d0e2c185c6a63b0c3c98e5341825a056a3b3c7430ecd4cfe40087e6a67b20c42e3533b830648e299cc21909fd4cae99b84fe8e8f168405187ed0fca1d1c3c5883126554cde2d080a3101620448fe8743105a4cae909932b01a11ca60bd866d0e514cd636a86dd0d854cce1dd93318b4a0fda2f8c5f10ddd4cbe2d28270a65b088491b532b84b2171a994c7230ed54c9e05185a1241d4af695e80d0a64b028c06853238dea13ea931c31524c5) (q (ReplayFast.packedGroup 6 0x13c427284e70326358464481c7039632f435f802928ee521441a8bf31b561f1c21387510229358627884e709ca12ec4ff8b6b1af22fec6cd83dd04b635840e48329197a51dc9438bb494cf194c5334b6b86ea36f2533c3b524f91c7e38f87c293ff13cc27889ff1b560d849058c6708664954a428d27197a038400985110bb6375c3c68d8b14ce37242258bfb1b36294c27a91ad1af2149c1ed926d06fa2fba533c4f1235a525c27284e71af21a0c0c985270c1a4a8440449ff93fe32242788a671bae17745b58dc9235a13942738d790d06064c0e38527088232f40148a3f02392dae5338dd717f6366c24a843d16d636f2533cdd3290e37246de8bfb1b3612545b5843b14cd2dae5fd8d9b09e20dd45f983db1af127fe6e98bfb1b3607fc37384f113fe521c6e491ad1af252146d58495292a10ec65e8d4d19ce0b3c1568b6b0576349aa4ac07703e207e42788107033e073c24a843f15b5521e35a948693ff374c6eb94951b9227fca4d549387be0dca4ffcc671b5617745fd8d9b13fe13c48d68d7907be009c293844106e61f0c40e860d0d06524aa4dc077293307c40fc84f109ce51e40e65497889a299aa4ad49517f6375c6338dab087a366c3709466a92b49744ff51cda39a1f1aa49c12309d152460e484e687b313c427a80730ae20f6252ec4f109cd27fe52e868313fe521e27884e494c70ebc1bb4a5d94ba27fc52986e10db213c427384e514c62954528841b1b5649542f58a7786561afa531cdd314c6299e8d68d7894c7521c1ee8d9a815302a4056871294bb298c4ff84f114ba29dc35a8dd71b7a0dd46bc8c6714ce11046d54a5da8fa366c5318a5309ea319c52e841b1b55298e27884f528fa366ca488a7714c60eec52d5491997a51f46cd89ff09e213d435a8dd7235a35e42268a6714bb29441dd8a5ca91f13cc278947ea65f13cc27884f5072e0e64287801107b1342615a86bc980b0fa41b94a3fa54218324ffc6d90dce27fc516c6531a1127fe6e484f1145a28fc4ff84c309b229da51fc4f3147d28b66e486e10db213cc0f881f9291e35841a781d1055a0bf45168a3f8c2e3012516c4f1265e28fc516830914ed523e278832b291b4cbc53b84d114cd4cbe26084bd14d934262798c05891636f25fdc4f109ea480c7ed947d1912342412c8dd294cb02bc9974a5394ca294c6e484f309e2133c25e8bfa94a729945298c051af252342788c0b8246139a602c1ff03e2302a532c1ff09e607c45328c051af2302e1ba8168980b30146cd84f3290e2fc2602c4f109e6302c27a8c0507762fc2a46d4771979522e07485dd244552260e3809aa90f13c427a920328fa32241f58dd2a8ef11342218dd7290a36aa63dc6ff2576297e95f85c894a713d42798a5f09e229bc529947718f60eec6448dd31b3609647ed8d0898f713d42798a5f09e229bca3e8c7aa8ef13d42798a5f09e229bc9018c7b94a60eec6cd4c2b985631fa634c81d1049319e27984f1290130ae63380231855319e64494770a4231bc63d83710f7e208c633863d0c86324c15a82ab18c631a4073926d0296495a63dc6d90dce521c6318c7b24ae0ad43294c7ba90e318c27984f1056a047c6498433088231eaa43c44d0886324c63d94858bd64952a41c1cd09cd520607c84329b5b177c07383710f7a1f1c3e1816b0ea236b2a3fc361241551f627884f528f715941e8547989e21aec2724c678a42319c297854d28ef0e9c615469d8dea1a72a3ac67f031e0bfa003c527107a210c0b587c5000e0dc22f0c5e10cca0a62a39c4d10c02216c93b8648a76f0c8492549ffa76e27faa38c70b0cb1196e383865aa8df4d8c2a5546d81fa4912a35c039046950ce02d83e32865519e20c84bb28cd51a633984b0a8cf12c424a83e317e5519624a8bf2a8c7159c2c954618bae164aa2fc56507a951762b883d6a8b71ddc3c88298a8b313940c284eea8af13942779455830a12e2a29c4910c5e1222a28c52f006208d2928c05b0aae4942a26c52d074a00cc1c0544b8cea1afaa24c52f27194ee629683a50a994d3e06f8204a4d346bc38b525187ca0f0a8e6c751023137661f5836e9b6718e49dc4dad903a0a64404830f0c1934e615d8d389b53072c69e4d57841a4d3a69ec0dd013534e619d833d067e2d1411d8af69a6f0aec6a74cff81e2178c2174ce58f7221425d0cba109862ab2661c2990f2a1db2658c22b00ba00d40074b4b86760cf419c8b4316960c545484ca58e4e1f1a64cc30f170532460c9809898f31c4c3a54c61838e02622f6cc910552512c64a8a3104560a9c2f68c611a66328469e8c6d1a5e0d4c014844d0bba03a466991cd19e620f442185590fde1dbc3e2842d0a5214dc8e4837108ae34dc1ee839f072e0fec69c4c618bda0a9c64882ab0552512c64a8a31045631846398d6f1952355466983590bba473467c883d0ab21dbc2978d7698c328c4115835318f232c46308ca50bba1104669868f193218342ac883d0ede14bc65d4c798db615d437186bf18f236a46618cd31a0e095c6af4cc381d21774226802903de07dc63881cd239a20f442187ef0e9e10bc8e38493034213ac6404c79946208ac29786431986177463c8d5719a6095c67f4cc3889a0d4c305883d108620fc3b787c5104647242bb85488bdb0aac154944b192a51246618db31aa217b42218dd518ba) (ReplayFast.packedGroup 6 0xc8d6863f18ce159c2848643032e110469d8ccf1882495c1ef83a702964f4a2b3c0030ace19ac1d392330a0e14bc305844119b919ae6228255186d159e00186eb09e61b9c27a856723660944294853d002215341cf83988c8314bc2a54499a35a319c6b6835700b635c41548d1d09323354624822f01e21e4c01887208c7f148428f82b51afd156e013801f189114266da86431a7d12666b88d1d01e2178c69a82970576335224bc55f0edd10ae00184970856363c2208da088571b6437386530855125ea49849688570f7c1b7842b073e49f224bcd8f1ada312c6d0835908822102217c21b0e060d2c8f39298885735cc6c98dc51b4a1104a494037805e32bc01b842b1956009c001852107be0e841b787c110561f1c39e805b00ee13c427a84e709ca52640c986831982023c2ab8bfb0b1510ae25d8077000610ac21783e529323302217c42f076a32da217c4f5081a103c2eb8cc105122ea412d928688570e946174037995a00dc5318caa815b1c4c215876e806f00bc6578037192e08ac1ab800301de148401383df07060dbc3e2949b1982155c3b585db24aa32cc210802f195e00dc64b822b000603bc1ef80270a420dcc3e283570ed6199c0568383874e30ba056cc97045603bc1ef80270a420dcc3e283570ed61ef48de805b07861efc411854b192e03bc61085bf0b821efc41187bd2352153430e88190f5e0fe405680af046900de65681f103f201dc52e81cd192e08ac02d8357000603bc27889ff19661394a3c86b91982331428e855707ca1774994402f800632240178caf1a4e331465c8cab00ee07c40fc81cf006e331465c8cab088e0f8c2788bf2806f03bc223851f004e30143e1881d0f7a1f241ab8c2109e613c424a849919660d849058c9d045e177c9ee863f0c821dbc2ad83bf10321ff41c1845b08ba0e8401b8380870713cc27a84c315ad03be2978c96805f2fbc644802f01de319c5338dc50dc2369421e9466832f366c6e240ef94ce364a017cbef1912000c6338c0f06a6148401383e9005e03bc6c78da1087617741b987bd032e1dbc11782a91a3d065e2978cda81df0fa4001852106a6319c02d8383184a36d40cb8447074e210407787bd0f8e1efc8d491bd0e7a208c1e2819b19ba14bc0189449046a4f4c2a6854b0c461684096864109350e0e1f48027087650cc3eb8372832f319c62640eb8c7a4f8a017cbef1912362c607800318ce14140758d8f1b6a016c2ab855b0aba36bc62683e9004e148422383730f7e208c3e387370f7a1f246338c2509ea0e9c01780c50bae10541d98d8300660e0c2a680510c7e19049fd93c0805f0fa422380ef004e14841b987c70e7a066c1d387bf104630940478197282e509431f8641005e4842077c3a70a4200b45f240eb8a122fbc6448d8b181e0fa401380030a4210ec1b987bd0f8e1f243f7873d1876308c6d08c4b074e125c217800d001603ac077866b0b46066c3f68be5818e50923f6c7ed07ed066e1f4802703360324047466b89e213d4a268c5717c9125e1d38c2307d2009c290843b06e61efc41187bd23521414335849719b600c4a24823527a61534a12854b0c4616840968641018e03249084c57876636021bfc42706fe1c4a61dcbef1912303c1f480270006148421d83730f7a1fbc62b8c3b055234b261dcc8917de303c21d83e9004e000c29083730f7a1fbc62b849509e2345461d83a717cd30ee1548c3a9a2b32245f78c0f08760fa401380030a420dcc3de87ef0f7e208c282839f0a9a000c3218c5705523452607c0031ada35fc60786431a6936ae2978cd4981f35fc6338d71087a125436c86e70ca6303a3f9c35718ae03c43f94d8b9b1635ca607c4f1181d126e24d84992421362e3738c890db219445f780031b8a362c6cdc6431a89362e6e280270a4213c42238c050f86207460784c10c1d2fbe6448bee97f703142de841297df2fbc00f8c5297df373c6338da70bba000c28f8d9500b6362c8d68d7508820f7c27984f109ea2fc45f98bef06e6109c1df8bfb0f79299e36c86e714cd362e1178d898552348a644c2b5191135e63898ce30062314a5fdd1bd06ae0f0c389876f00560dfc5fd4d618dfe4b126a6d2bf0b8d3226a42807703e207e42788cb9195e073c659849519122b6c21d8cab1a4f32dc65ed25d100532266578cb9290a32cc37084d328cd315e24a8cfe97f714a43c68d8896d713c427a92028fb700e429b838080071f6c0018d4d18ae054c15a8cbc94a7177451f91c6945b13d41da80dd081d1fce3f9871c900713cc40149ff89e613c42199255002614443c64807881e0a1c2064803876a12223f8d2770c9517862ef87510a4e0d4c40480e70c1a182c10481730bc20a6414b84cd09420c3c0968803100e1e643d6875b277a32c498f47db8006052c36c86e71459000e5fd8d9b13fe155c5b58d7907ba294c6e48d611b56125421d80030fb6375c2ee842f001a00141e287d710691f6e6b08dab14a637245fd8d9b092a2dac6bc843b13fe000c67f8d2719120ab465e400387ba155c3f887f30fb61f0c1e28003106932265b58d7914a637246b08dab08762fec6cd89ff07ba00a40748c889ac3294c6e489ff17f6366c5b58d7907ba13cc27883612416349c6338cbd005211240738c89a39a20d2529c9ff17f6366c5b58d7907ba15d452986e10db2)))) (q (q (ReplayFast.packedGroup 6 0x1bd49c04ccf84224d02665c30d2585331610b92f098af083c62b4c37843230da608c4c31821330e013949290571484415465b8676196a602c027180933061128160997f02bc9994cb382f64c12657c217264932b618b92fe9957050c1674ca786224b92651c3252741214e33e8852908f0d4c423484186a621023ddc7030f75327638491be993713c48cd4c9781d6339a215c5210855324e25e929888f718e423d4c898c460b02637c03d073131a60f981eb039d00ee01d820498c7087c059820498bf111c2268f9e98b714bc11a4c57898613ea625cc4b07ce0f748684c4ba1820f8485d4c4589a63e5a620c57100e6138c1eb4c3b8b62146a61bc0a3271e4aea619c5810de6171a617c0a50b3e0fe2615c071095a0f5a612c6d70dbe1af2328c7050ca1308e33a829b06420bf40f982c8984312fc95d4c1d84420d3a608c1731811303e942935109f106a610781a89813083c0d54bfb8df64eca5f7c5df052d2f9637d8215268e4f02415c3a1255d1e3637d93be81d700bc3c68a6317de33541d08be50a420dc43df882310563384936814b01d6495a5f7c107197a33825f2c029005d1e368d6878d19aa1134677478d8f1a46b42218cd497430084a004a6399b200bc5d089ff19ba0d64619810714c6335442087bf104633845f2925d24ad2f9661983a701de18f49194ba193fe33742218ce123563352415c0e901ce20ac66e85f7199520ae27984f101c203a421c8cdc9007110ca4947c180520dc43de816b01ce0a5c9de926c8f1b521466e43b18f8220ac2c540ef8a5e33842978ccf0a0203bca478c33005e041c92e8cdd0762200c6d543b181d2110c65f40ef8a5e14b4667860501de336429785010a5213cc27884f5072e1e346658c33073e0ec400980e702a636ac936844308663372302c1070c092dd68d4872c95af00c42a687730469299e033824e8c7f125c31f4a5d8e6e1f4241fc43b07b6519231fcc2b18e9125e27a85d70d250e0e1408096805f18140018497005e18fc41f8cc1235a32ac1c18521290a32cc07784f109ea480c657855707ba0d641558c9d045e178c3b587c5106630ba41fd1ad19560e0c290948519660d6407786b50556165c2ca8c9d0b7a154c11785e326d2152a349c0dd082518fe0018605005e125c36c86e70ca63314651864309e213d49018caf0c7e1a4c0e584e68d27330466286e10db213c427a8ca70d7e1a3c6048c1d0776300a31fccc51946190c278863f03960adca478cb30bba1a4c27247fd8c1631a42a446938a3e03bc3418607235a20fc6558823070648ca31fc6e10db207c40fc84f109d6026435d8067194e0d3c17f90de8c0b125c01781c714b91426335836a805f00bc28445678432487a284cc2b235a31d224bc6e10db2125c2b38d090ace125c28482b5055e18146ed8dcf0d2635a2302c6050d1a1a441578d648c0b373434782af1ab514262b3802f00061b6437382b50ca614246e78d490c8635240ff86e7059e338c5bd82bb1b11142615786d90dce0ad432980030c0a18fc63387fd14ce142425e8c1694cf12540018a6716d63682533c643087a305a3fecd3f16d6125469d463f83e21b641a782b509e230745ea8c670a1218fc6a9843d182118fe0ff86e709e20b4c1678b748c0b07c40fc84f1192631bc0e98643183a130c57645679972125c6608567198a1a3437086d90d7a000c3738605097a328c3298643182d181666280030db21b9c2788ca30ca6190c60e4567892e33040178c6319721b8436c81f103f213c415582b1193a0bf40e88ca70d861a4c5d082e11936019c125827d234d125e01781f103f21ff463184970562074469e4497805e1ff42788c6319d232bc1ab8cb9000603bc36c86e7198a147c2b382a7193a328c329822f0bbe190c24b832b0b2e18fc2ca44978c86147c1ab80ef013249ac9c38067231a326c24b883c8acf00bc3fe8cc518c632e437081f103f20744653809900ce326c17f86050ace32723fec2b50db20abc37086c10faf175c2cb463f8b7a154c9b485488c0b331400186e10db207c40fc86e7054e074465382ff19460d3ca2745678dc21b640f881f909e20c0c34882e103a21b045d0449981e2178c661402f805e51f424c8567005e0f6412c8c9a8acf000c24c802f235a159c63383d90c0a18fc12c8d008c7f0f642ee82b504b2343a302c3d90c7e0f6412c860519ea190c3eb46058a3a18143ebc2b51a1d19ae9b192328c0b319c680835309e2110442387c3103a1814341868f09d2072467b4567a35a000c28e83d90ace09646828cfb06a6319c680843b108e1f0c3df881d104619ac2ee87d68cd70f64001866b24664f8c1cf932f19f91f5e34686048cd7000c29782b519dd159e00182b50acd18fe12c8cfa8acf0f6412c8d0f0c8633d224cc0031982126428f863e8933000c0178cc118ce36bc1ec8d0d0932159c27884f507a2154c8d68d7b004e19ac3de8371088218fa335c359045a1dbc2f182a91a5518fe15a8dda8acf14bc6754499873e4cbc6c683a518b510ae1d38832806f0e9ca10402f885600dc24c802e8ab7188c3b844998dc21b6427882b509321afc272449989e25242215c037235a156c00191ad0c7e319c37081f90dce126415782b5055210ac2fc82fd0f7a1f0c3df91a9103a208c2b38d531a5a33bc62f82bb2891159e36c86e70ca6) (ReplayFast.packedGroup 6 0x3dca7a1c2bb1e8554365a382d1145d542e380834aaa130b4c16b8a1caa07540c2455507889a5092a82d27d257f4afc2e25503a802139aa80c23b04dd53fe1d18ef6a9f753ec61d54fd85760b92a7dc321054646aaa7bca4317ae08546b052c797762aeca7b92c717094da65dd8abb29ee2e140469368988b043c62254f998762acaa6fc9f5146e289c107808d29bd53de5dd84d715754d561049354a5af1edc38192d6a9eb1c0ca79d2d923c953c636b86e5295f185c32951aba50246ac9254345a98e0d14a7894af21be4e5aa78ca0306224e5a98ec7010b8d0d161a2834b0e024c72a77c28728f14c761888ae895370d741ad83b694072a6c1688a02a5f70fc43f1880ca3334e2c8cc931c96f7062497d4a7d94fa0b445bd54eda8aa1392a75c4bb246d34b637d8d2d17f553a60f981fb00ea4672a73c21929cd3c0e30084d126f921367819151109a0fb41f49108a9cf021426b92c8a9cb00e411b54e3a0e241f41ee9072a9c3086c27f54df89ae3022a6ec81f0d29536e0df8228a9b3040c21b54ad8246494a4dbc29b295a0bf24bdc9b712f60b5c16a89ae936f27444c282d1136d535e1c9803ea9ab07ac16754018dbe1b94a0054d3874250b24f8c9f505a627c2604c17118114d8626c93608fab42cc76783eb21150eae3ea83aa868f1bf41a354d189862ee207cc0f90249533e76d90cf07be42faa66c57f2511532e059803e9447288c1698a4098632ddc61854c98afe2ef2a63c21b041e08544fa54c5a1c642fc1d38e4c97cf130c2698be6a987085452054c18a720e5aa5fc011233e00faa4cc5251a91144e28994988ad315a41ea54bda24645e41d09138a977019403182048ad715ac12754b980de0812a5bc443108133968ce8ce5003952d615886c2a9670a9c18054b18246496a9c1d38309f552be14d93b7295b07cc1665369a6d24b32a55c011013152a61d38deaa94f0264a52c0170249528e3219170a943135427d4cd58cca0c3466a549f89a64d8a6adcd5b18ad4f0e261817323894b1e9e184fa99b313649638cd8a93b15ac126484985aa0b5c5aa4797821e4a2a3abcc890f361e5c40987571092216c0ac844b0c91526e1be84ff27064c02672c11f02c120eea3a84e6841b083418a883b19ca51ca2ddc5110a2a16eaa43ccb30cda521a427c12d0c46213a9adc2a326b552460c1949099d70bec67582fca357062c1274749a3561d22a4cc5170b75525e1178498a9231b7c18f93a52922073266dc21519b552562b08590a927060c18f829b05f952462b58a6694ef1b7c36b8a76a90f200440d54798ac2164a61dc5b5187551de15182fca8e71bc430086489a2b435468a90c4a8df006404c546da152421c1f58eca9aa7151c6a9429f853e0b2aa35c6d70dca184c329447586c20d7423a53cf836e02626a9c2d31aa54ae610a810f257249d29d9c12f17ca4ecc22293cea8cf061421b543b8dea50eaa32c6010d31030e0618204a89f083c4c7543b89aa13da608c20f1821302660484f8982313e4406808d0ebe3042a19c3ed1dd5508692284b8a82f0854267844d26c54cfe659933f197d500625c81f308f94fce10a812d26c54f0e406808d0ebe4b329e0c1710ebe06a29dfc66505cd4d869b093d8a743136c9c3c36507e54e0608781aca5d7138c975484f909e19229b6c6fb09fd4da68fc84f8a6c74ae427c469da6c21a729a3c13508b91d963b284fa981347e46044a5d80664f9c52e804ea68336248e353338dea134427d532f862242fa994c4c50776441298fc41b08b92dde16b82d116ed4c3e14d93b6a60b023426b92cca5ff04b4644472f809e1c5e3978716a59b083c18592cca5e312dc2588189248944ce37d9132a5cb188422f5133842a44ca961c6ff09fd4a860968158a4fb1bfc27b5133a7e64ef26e4d1331b9149761d38e12a4ab00cc6b4942ca45b08cc0a452258c460b54325521f8a8e2c62908d36d02b1482e8c88ed11d860f747635209831e061c21b513b828e0b3a73ece7d224a0e8c89d40cda34203328e3c53728d546fe8aa8f1b07be44928ddcb7528a146ce18a883a835f45cc78783eb223106b60d681d9035d46ae3cc8c88948f291c5d482d717c1466e6098bc905a62db28c6d0b31c820e9c8464d8d80ca3632868cbf50b022fe23f8c6fb0fe139fe2c08bbe9ccf16042c18be29cc7106c5f24e5b831e0c026edd20900a9333e31191bb199d375e0188d489ba714bca2887738ee6152a5b9c12f025a2dca6e4ce731cc6396a6dece671cfe0e847304db5807a11ac1cd4daf9eea317c7d34dab8de23686311812d2421366e37d8d8f842a13fa6c6c1b50125362e1ee88329b131de43e791d88fab1f5427f4d7f843635fa6c1c1cb013536061d283a721f935fe38192d90f7535a691e804e9acb190c8ba4d5b8cda48b23f8c7f109fd354e311864a9a93008c0278d3ba41220ca696d27709fd170e408882d0b85349e3e2842a9a3f3b5c1ee8ed49a2b0f7c7704d0f80ce025a63ccc7902353436894915907be3c7a684c2ff274a062c04c4d0180460e9c018945119fb2dd40274cfb843e073267bc5df01ce0a6267ad46f06dd33be0738bee99d701bc127449986b212623f9c22f0fe5294e2228a5299d35214a364ce7842a4892670c211261d337628f943a981f12f460748038052200a66dc6f128e5336610793c299ab)) (q (ReplayFast.packedGroup 6 0x18b4315851aaa9f1c34a8b458d8e16163431586110ca5553625d842eaa9718c48fd52e5825e4b9276ec0831db9552638494aeaa8f1bfc99c55458e0a1af202ac6f92672203c408884b105a191c36785c880a70b5c8f2400180aa00040294a3f8a4e20242ef8a3eaa870c7c9d25541872e5304a9fc53b0ddd45a621d844722d154f691a8278aa77085c395553983060c7c0e85537a17a436c1d38e4a9ef73dec896844921ed540ea819126aa6b15b41e855338ac61642a8bc325183953ce37c95168f5f1bf408ec21b29e5045e53293310f5e1e22002c11d000a045aa98c44908863c1aa97c0e901ce4152a96d45919f613baa94c6ff0dea2f62572c4d3097a2b92025c0210095076e25e81da8b9b1734a3c4a038cea280a14fc633053d44ee318913aa5ff0b5497f535b8cfe4d6a980c5a526014bae33992eaa72718e489d51cf86464e4a056c35901590dfe1aa837e95432a84961458b8b16473c1b55527a22e3c341ef9146aa4b25944b5841b12b9548e1c2847aaa43496427180f8aa3b3b642208ee2aa3711147745515960a2c541838a88aa272ed41888ac8aa0745a42218fa6a9f7067c08d800d011d4a9e2938029089a4a9c3074d4d8dfe353493e52c18dfe4b042e354f9815e471241cc8392a1553de14d92808b871bfc2e184faa93f083c087949ea6c708549b154f190724b8aa6fcde1074e3b0a6f3cde7074237ba89ec3a7074644f241cc83926394fde03093f6a9b34a7ca2f4e71888e10ec73854c3844e0c9c923526d8072488a7a8cf4d1eb611047a84fed81d2110c9364fe39fda11147f150a3a986113422190a2a987423c2229084a92300e4115806124454da69b48dfb1bfe11047035369a6d211342218e70a6d339842228e58a5ab2074959c5dd0c1947ce2488487027a11f28f7c6ff257145d636f86d70d7e185493d4a1f85a6287a88cc51d0a4a44626edc8330046376a74ed11b22ea11048ae4a77806600c474e4935806600c47f045b5805211348f945138bee536224cc22d05c212621fec3fd155e0c2c5be43458dae53bc36f834506561b0c25d8a770c2e09f410f92b323de0a1c37293690b6a4b542898475080e545449b8933127624d40ed8906a6d30cac10f812324be03740e652d5a9de0d1453b8617050e09f42da8491080e144a1a2d4f106892a8637f8a5e8ad7083c6044345a9de1b7c36b951d04fa0a1c1a285130b760a0ca7785990976139c55093692922083c2b584f90dfe4b52a48cabd29f22a7c54186fb09ee08ec4059383a3fa299296ad2c5101647f496a536989764a1c14384bb0b324b5c188952325df086c5ca52c7890247da550c6df0dae0c84a9286be94eb130c5f943fd86220c145504345a9de1b7c36b834504460ff436186bd0566101c4fb43fd880e0ff22b5d2c717ad0ff613e94ef0ad652741a28223016e03741fe83ff26d24bbc1b086df09ce29d425c848724394da603a818d09cd4bbe2738a75090e46740b44a758dda46e4254940093ef05840b3813d090d15ae2d892ef0ad60064a7d4345850e09f414194ef0dbe16642da836106be0d741ad8019003651bc2b5840725de0d1442684b114ea06444fb4345880e0d149b48918868b12ec372835d06b60d7c1b083452a063722977c6df0dae0c84a3a84e70d8516d606c85b494eb2ef45588b7f061629d25a8c2d516a1280e19082fe93ef1b7c372849106ee37241a284bb096e21345f38ac0909f0b5442749f193e2280a2dac287050616642da8303065627dc195832106064bba4fbc6e5298e27da977d4c714ea544a5cac6ff2a4129d6a6f94c72a361beca908bb515622dfc0b8879690c7160c98e45b58b6a0a1c13e828329de1b7c36b85990d7e1b0c25d8863043e47bc959840714ea53dc5ca86f909ee202c40891fd105a171c96ac58316222ecca8c8b7e972b2c5c5dd8bc317a2530c37d9383197d29d653a821b25aa1c0494392c5060a160c5ca52d598362e8c96a8b3c94eb1bf453a821b250e10bc96282d70b060c145144a75a53210bc40582d70f4a28bc50992ef14e94acea4882ad2725218e36f86d729de1afc36182870506139ca9292b3298e1664431951397ae544c6b04863a98e1664a8d86f92a4e2ed45588a3716fe4b14087817110c5549ea6385992a41546ea6192c78df64b1a959c6df0dae53bc35f86c309ce549425d82832a4e4acc06e8283298e09f414386df0dae53bc35f86c309ce5494a4e84bb0b32546ca9485832a460c4476d952b84b24032959c283298e0a1c36f86d729de1afc36184e72a4a12ec2da85990916549c06f83b3256654aca84842eaa5754aca8d52b38dda1bac0a392b31b6554ae2c195298dfa4b12a93d0df250d54960c782ab276d548ea8f8aa2aa374b5c943551186162dfa219c0fd08654b5e1888305155127c616b89f08b6b0a1c14194ef0dbe1b5c2cc86e52a36548c10d85b509761b0c181832b13ef4b5ca8845b58b32548c2da840c868b086c38192872532205c3dc834506960b5c18889f6aa4753dc5d48a35175a1bec10a95218b064b122dac5b506064a1a2dac5b50b621b7c36b86bf0c2a146aa8fc305250d547636182b10d79546e14395150819546611d8a64a6d31664a7b94c70df64da4a8bd2c30a8e297aa8ac37709220ffc6e454f7a9ee544e5de858317ad5446a6383450dfa1caaa87cf8f0882) (q (ReplayFast.packedGroup 6 0x32d42238db70bf615d451881fd0dc6080436d81ef03ee0abc35f8d5905c631f466981c71a060b846a182bb16950b8e08c844d196a0abc12d8d58823314941a9833b067e0b8c68193fd1b22155c1ee8cd318fa009c423805b0f7a1f1c3e191bd0ea220741e292510a6a32d43f78557146208ac19782311a4232546d185dd01d210b4959849d06fe1dbc30581190c424b94345853327f508c60b5822b0bbe039c3b7871304622fba29aca3104560aa469085df1b750b8e171930b07d60f741f38c7d1b2236dc0348c6085c715642928a31065e32d4171884719624b9c69042e3996a1564292836306a628c41978c7d0bda34842ef80e7196247241ee83e7192236446d182e30e9620240c992ca85c708ac0b587ef0ede55ac14c8cff27be14dc29a82e325da1fe497a4cb181ce177c014835304561ef43e387c302d61dbc3a88cb1103a2fbc14c853310120464305860d02e20b8c1048daa9923177c2ac852506a628c411583dd07ce36446db8069094a0f4c1fd8d850a6e1dbc3a58c9110114c2e9738d210bbe149498583730046313a985c5590a4a0d4c518822b0f7a36ee3b7852f1b754b9e1b182590bd94afe9ca875ca4db17c41524805811a355a3f4c3bb0cda05ec65984a3100a07743f483f685cb05c417252698bba03a49f5522d88e60e7206acc3114f1033e06781dd01a9485619a812d0eb536560f982fc899b1bdc0b984cd1aad128e27d9351094528ae6ca8283130228ac4fd808304f6284461b84d714a147d61d98402a36b19e4a3b515d8cea4852851c08d0b12098a7a8c5750d7d35f629083a7284928ae6ca8ca314da35f4535870d04420d3c18d8a2b04f6332c5084d7d864a328c53686f10442545c3878a6904f635f45084dcfa57e4aea6e6c259200d369e8798259202536561428a689afb35f42d0858101460864665920f266e13ec515807729d535f614189809063077497388309af347d465f4d778dfe46d26bac24b00d652e26b7c6170cad35ae2d08a5f8dfe297caa34d558dfe4caa699c20b2615348e25384309a373d64221908c9a0b428c7a84cf98a2636ca671c91f00392286450801c997b03c4ab54cb99e36190c78f4ca98aca0f5a641d22d040931ce9b3808e972f0c4c1828b96988f1494290852722f92bc62c1858918292bbe2c18589183d281e28b858e91df18c41664607853a0b222a4d345039908d69348234852728c45778d1b1aee311c699852f00620aec11b87770f221524149829501ce177c65482b51af915263038cd319f228c46bb852f15de346c69982bb188e00c411b87770f2215241708d5505622fbc6be4607946235dc2978aef1a3634cc15d8c47006208dc3bc8a07045631cca17942711de152439083571ad608ec9ff8cf88a9328c46bb852f15de346c69982bb188e00c411b91a910421ddc40e8a070522039c65482b51afa190c28f860719961522477cc73284e50bc5188d770a5e2bbc68d8d330576311c01882370ef208ac19d86db067a1ba4477872101ce32a415a8d7d0ca6190c5a44aef990634ca503ca31067a0cfc19c8d3315de320c68d82bb15e20c146aa82af188e34cc0fe81ef067a0cfc654816102a6281a641ca3106760cf463285ed05560aa46b794271afa32a41ac80e9088a00946238c53845600c40a993d495df34cc51881fd067607bc19e833f06722bbc57f82bb05a2346c50482a902c1309e7cd911b088645725b5c6fb2aa5194630b865087b32b2426c8bf8852f14bc15d854d104246a40b5823700160a5a0a8ccbd1aea0544ac68c5282a32dac65e8d75005e00a4001852106e205443de8ce3197a35d427884f507b2015c1e98d9507be0f746e64b6b805e32f46ba8cb90886369c6e7415182a2314a1ecccbd1aea00bc0148d2306a608ac6bc4151997a35d40018521005e00a41b787bd1a460d4cac781511b2a0f645b58d0519061d9e11680590e250546ac78cbd1aea000c290802f00520dbc3de91a91a4603bc1a98c27192e08ac9e982350e2635240a681510146016c02f87669b4f52146d34db9845649b265ec605197a36e265cc44d0882523c65c558f8062338aac6c3a70005523e6338da69987110466192a52565373664184971b99348e07480e71a46523c6d3469d8dea1a72ac5d0ab213a1104833d1ad210d3d068338f4908823d02833c44d0886419a8f3d54723ce542aabec0a30ecd1fe640087f88b6f0cfc2db86eea593083c964418d831a55f20b1c13d043a058aac4c2ab05f90836169820cab0b063c97e84352b09561e0c795858cfe0bf2ac1c225069d56060d98124aaff17a42f585e703fa11e2abec1890039333e16a8cceaaf707ec23e557983ea12e2abbc67309714bf60c792fcaaeb0c9c1a746778cee19ec28d5573850e026aab8c5cf0ddd55be0098124aadb01a404b556b8bc60a5aab4c5570789559e00f804eaacb14bc01887bd006e46a49c64749a5864d5c22f40e381ca038c0738748aac70cf431886eea8bb01cca2e556186561b12aafc62f0ca5557680a901f074a3852aadcfa11eee0f6c7c445ef8be617bc377555987d210aa42bc85705d517a62f485e70ddd555e1058317010606aa263c663098e1a52aaac3130e554dc61059370a73b048405e42e7a73a0b9a6a2c217060a1caa139c0af04e5350e6a28d4304090476381811caaa71edc4099338aaa3) (ReplayFast.packedGroup 6 0x11da9a7c7431022551a994c30f27b14c2e2bf85c69cbb16e472e502d920a198c7bdd2fd124d39761ae835f0182100a700c1f303d60742340d0b71c0239743408f7b20594c261ad836125913dee8f581231f6e07d49768f7aa5cf0d741b09131074244b42218f7ca26345842218f9ea05b0e7c1ad835d091244c488b83a122d91a068168e5d06ba0d84920870b0c5e11f40f981eb03fa074497382ad23d61a0297ad0ad074e38f2340c1510a32006428b85d10dde1a046e182f8a5db0d741af85ad08054b9e3858652a48339741cf851906b60d8430c924109224b268ad9117088245c2920c5190c320d741b08db30036087409181d103060a9415b502d8bae40b287dc9451212247c714939f10f60a0446b502d8e0e39741cf80190a2e1b0c33a8251205a1b1499a835d06c243ea816d0e122de095c816515186b60d848ad911708863e5a87dc61723e539768f584cf097a2512714c7031c51380685b835f06c2380426884bd119a51a44634e01a16e380400c835b06be22fc04a85d722a13806700839f06b60d741af83610812230472e88bf06ca445c87d910506fa0eec46288c7090612c436e91f29c03380472ec4cf117d38061ae801b024a37fc20488c1073e0d6c1af83611c02445c8829453091211f445f81f307764de44634e0186ca22fa6ffc89106b621bc0248dff248239742218e00a48310fc21d8dfa9bff0d6c1b08dff1cda112472c4f7b86b60d847bd836524824aac4a8894f098a106c88752ab86ca0d6c1af837d2652258a920c35b06ba0d8487d90f7087e3daa7bdc35b06ba0d844a2893f1286106c1be8f7aa3d706149bc50b7a0ae42d42eb8d84a16b0d6c1af884d1281361628b835b06be36144a0505ba7924c24532505781ba414e00c80969b9b0d741af80a3014a3732828c4bf128125661ae8361025a04bc4ac46c781821b1a7dbc21d02460742477c29b11dd330e2938cc29c53554c6a2495991f636cc4ac4dcd929a1b1c46f4dc384fe093a0bfc17f024207426dfc5f3086136ee2bf92c09b6f0c2478142e78cca0b9a257c6ef095e19526d5c6af0d4a1bba6d1c215043629026cec3fb28bd3646275884c9b0b164c4264d6582e2135c185808d25910eae37f85470755356626992c89a7337441f58c869a430c249ec4d1d897e135c2678ada9a330fac1ef8d9c9a071364107928887530d941d44cff8ac2158c3774ced825a0b549da40c3a976030a666c311133932d636985f899631b9436b86588c23184428d4c959aca45ca648c709289531f615a865687ab00a41b740b1816e02c41ea4c618a4e148485a4c4f8bbe0a6251dc027145714842978cf49073051c1ce47ef945628ea23cc13d0c5e120c23c47cb8b06135c960479b84324db214bc5df052d19ae95580048aef0e9c335842a8adb089438a4569a16e373476943998ada46b41f58e29003e15a41cc839f052634741f6905907ca414c3e88829189e0ecc82d90510a3a0d542968033289a50b41fa85bd0aee1fbc7ed841304563fc406280d90eda016402785350e5a10a482a456d87d646b41cc856d07d646b439b8e29003e0e641cf803323d514d607e84a5086614d42338515107110a601983590f921c4c21493e68e4f00cc2968359003e147411680590ab214343b587cb0e42107c9f3456987d646b471491ad07d60f9482980df0ad2104c1fd905100660d541fa801f040e0e641cf8d190fde08ac29b87db0fa21f2439387371042416c28e944900a2559c2a6812d00f6031c16a92ff085a003c3cd80e519991fbe8d683eb1f6d15b682883b320ad15a68d683eb07ca414c1cc84050ad90e661f591ad0732415a255c3fb18dd0e661f591ad0fde12ac1cc8e28895714bc7db4399803e0fac8d683e520a612ac00887ef0a3a15a42448487029618f4430905107f60e622b4c3eb235a1fbc28e801f08ae31f41f591ad07ca414c255806d00e20a4c68e83fb08d64d3c20744ab8fde14741f591ad052634741f6905907ca414c2558fb70a5e38a400f8031189e318422b856918fb41441d293e714ba1f240628821281a105a2b4c4ab07f611a42b4840d0bb21bba630c2931a3a31841d2905107f655042ec840c98c31224243814b0c7a4902627d1ad07d6415a602c64d090d2d2e070845708712d26a2691c128a120e661582048adb3f6c12c8ff0895715b425583d68fdf46b41f5905a8e9701cc2b8824e8cab17bc21b4535894a10da299c48502cd10b6096941b25fd0dfe1688838865f05c418781aa84031c34ac1416580d2475a08cc119235a0a4a08cca3103fa08040f781f706a604646df93ef1a060594013805906fe32d42168d2101ce0cbc1588dc31a8611346298c4e865f059408c8dbf27de0cbc681442d82ca04646df93ef1a060a9c197437f82ca04646df93ef1a060abc197c2551ab1059608c8dbf27de340c1b18a3103fa0cec10086db03de07dc19e86e90bda34841978d5905c2059415a8d430caa0aec6768b4882cb04646df93ef1a060d8c2f68d21065e35641708a3103fa0cec10081ef03ee0cf465a8d4302ca0aec50c8153189d0cbe1b185ed1a4204646df93ef1a0628c40fe820103de07dc15882af1b8632d46a1844d1a710b8e2238c0482330b8c68181191b86095c1588d5885c70b8c6ac8cd304b631f2171c1190562370a08cc1190882368c64a8d21089a))))) (q (q (q (ReplayFast.packedGroup 6 0x188445d4d558432355296cc21b0dea4b641a455a186be0d843b885f50cc6234497e88e2a6531bd42c08859116a234426c9328ab231684a79549b8b4a526aac1c35f06c25642949c30f2525253e1ae836111f236cc4a751b386ba0d84ac14c4f8c464bfc62786489177188c45d5151a2a22244ad082d70c91454618a91b322a20b5c45455a386ba0d844678db311c156861ae83610c42188ca13559f85f20bec0f486d3069d56764b18db311fd5376a6e880c9aef35dc41b44cd862a1332acbc35d06be56562068417016f02dc20155278cca198c4884f7b814a028c7bd50d787be435aa1ecefb07d6175c8a153b18b42254a8f8c3bb23e1454633186f70d313e360418d569f070d6c1b08f8322a210fc224910c9f070d6c1af83611ee23e0c7c68f97092a10ec9d84cbd8a4e177c65e8795108a50f2a72c6310595523e0c182f8a72b4e54aa35483866a0cc416c5429801e1f841e353b192b650348f593df12c1033610c80cd09f140b61ad835f205a4472829d3b120a6440c1f28eea9dfb549c77e910307c63baa997c6f5278547b600c9428a0a70f748294efd87b60fa477e505387d63bf2492c35b06ba37244924d9585360b2c16486dd1b292a6e74f825b1f95249654d85d712492a6e00c8a9b06b60d7c829893923da160c8eb93b0a3db2a6c498514da2e63f9c89bd5650855414e54d9137050e21e4498801906be021c04b90531e2144de1ad908706c20d6c886835f22062a6c00c8517226e4db419788d5050a0a0c127893910f2406c11d8937120e125418c90bf04aa30da89bca9b06b644dc44f816702460abc8a6513785a20b5c47a91371275453699788bca26f145c1ad86310ca251c449e85911272160488d4d8b8a4a362a829c3dd1df940b678983df22993f5e2d0859f1ef7235c72e893e88eb186c3108475128534ee2d0859f12aa39744734ce39a760142497c4ef109924a624a8cd6924f14dca7249258a2e164a491c35b06c224867eb911d1f3a110c8af491f8246059a48cc2b1120b0ad40ea48f38dba1afa469d1f308e922ee4818db312d121de25d84d90982523a340c335066e233a1fbc285065f0cbc45d83f726da234c00c851706b60d7c1b0824f0d02249c97e89051246247c04c823b06ca02347564681a6da234c43b8921065e22ec107801b002a006426184f910161f943404877865e22ec107887726da234c2048929123e20062d08b94865f21dc197892f26da234c1af92eb124e200449084091252247c2d084bf113b160c6a64801865e24bc9b688010fce2412400d36d11a60d7c197892f25d6249c00d80150032338c25f933e8fcf006428b8459849e4cea1fbc8770036005400c8919080e338c197892f26da234c19b83611242169405787e7124e326ca069577117612ec491816d03d2083c27c880f101620343fa87e50e4a1d7c1fc83f7100224940978459026a22744798715020e069c1ef845090030d741b08db326a240b23f3c921065e24bc9b688d3097e0eec65f933f0fce1f94482880110163dec45d933b0472045a7bdd1ed0d92315a43bd36d0516006c00a801919c60cbc497887720a644dc7bd892125da10140fa81ed03f62464abb9483124555de1af83612aed520e197892f0976086427c880f0fea0d94a41880d0fc60d741b0892709ce565c0e69595020e1b74228847d08362492acbc4e7065e0cac4975595865e24bc38386bf0aea021c9c3548389760d7c1b085fb0d421ae422a84b9020e520a7bdc87704324db4469835f06c2021c992905b0e7e08ec3f28905197e3dea89bd0530bae565242ec21901a11a0665f8ce2865f0cbc2c4891e8b87217440984f6865f247c26a913712521bd419788bb0b864db4469959723d6249ca1d880b101a1f9440f8cbf0d36248418184050d01565e341959709261392acdc219271f4e3c27d5597923e13542e1835f06c2249c97e89051246565caccc30d2511565e26a913712521bd42e182070432085443b889d0816246427b880d0fc6207c9d0869b00ee0cbc45d81850606506e09181cca26f44dc25d936d11a64f562d08d4ca26f16f419788bb0d0647ac49384c1226e281c06e9594a69316849605137a6da234c2d0959310ed40b6479812d1139170e1af83610cca40b2197c683065e13ae2eb8a06865f13ac19785c3081224a2197c20f0dea247c270936d11a60d7c1b0892109f6202c40687e50ebe207c65f9331124e4bf4482832f07ca4ca2275c20f0dea247c27081930d0600641ad835f06c221dc04a884d09f613ac40692fd0ebe4f5448245c3841e1bd448f84e103261a0c9b688d306b60d741af83610b424d242bf84fd10ee170c4068407103e2464994890525fa13ac89b83a122414fae9f5941b11994db613e936cab2b0d6c1af884d123d564e10c92c0ab2322a497e889a926f0d7c1b0890725fa24daac7c943242a36cc47b558d8b024f62ac1c8731b662202ab5c1e9069d53ae37d84f6a97321fc26984bd291f21bc8f58882a8ef1bec37f8970a89708646b05427916e36cc462541b898625baa06c35f06c251a29ffc6651a054fee2cf8d60a7d7136426088c6a7bf136426888c29bff230c6ff88bca7ab021419753b588fe18bc23a539f8886458a9cac8110e864f22340c68112314de612d93c8a6db09fc72e8412a6cf04cc20f845ca6a30d741b0813d0902) (ReplayFast.packedGroup 6 0x1464140861909de248c2458949827652b2491d02d038e248a45dc6d32a2d215e34c817b09b6077430085190502186428b835b06be215c8a9912307ba16548bd48578502139234cc8bb03b313740ee817b118618049ef86f10cca25241868f030d32076442b494989ba4db411d88b491b33d0482f48bb917647ac0bd85190502186416f81dd0032145c4a0894510e218049b6825311ae08ec81a48bb86be0d8414084e528aa1b4c0ee817b1282156ca8b832e91630b5466d4727922a4ec446c455b8cca086c6db44e184361bec16b93b283b70ccc37c894882f705ec181828109ba233427081dd1176258419986fb0ab625bc25e81db12d253ac40587710b3222c44ab80b7129613943939241080a24f22adc1dd0df60a0426e88cd09c222ec19991eb0ab612ec4b8417b8502137446684e103ba22ec199817b23d612ec37d855b12e3255c27b880b0ee222c62d2936d11d9156e14084dd119a252c0ee835f06c2515436f8e5d016e23b449d888c82f70a044b7817b09ba233427081dd12c212f4a75880b0f4a0bac9b6855a8cdb0b4c3dd455b847623b2270c35f06c21974336945512dd137626e830f03ba1bc43328171041e4d8466c857500ee156a26ec281032622c426e833303ba006445d894b12de19b437d8c571ab6202c2cc87ff1966255c05b8727012a175c2ad44dd92e2138426e896092e3252c26f894091630a04a85865d1161256662590d5218a0f6c87548b18502064c00c8517116202542ca855b8502064c27781dd06b60d7c2ad90b491630a040c984ef0a2e22c4144859528de0cbc94a90b491630a040c984ef03ba0d6c1af8a0728de36142adc84d041e252c1878f0285030a04458855b281a12ec141832f060e4a1a140c8b10ab6503425d836119360a1c45f88c90502230444ec59f113922c62ad940d097655dc0b6836119360ccc0ee88b110de1bec10c84fb102e1ee4ad4897112b222424b8c35d06c2339c90a942692db1c5c02849598df632746a2832e916300642ad957702da0ccc0ee801b002a25644b6887b0df6083c93a8f7b102e25c44508c9d116125c61ae836119ce563a4b6c1dd1aca1bf41fb947692b3156ca0684bb2aee07d40f9816d066607744a0887f1b9a1beca738085238a0c1c42f8959065e041c66088a4891b123449249678df2151c667495f8032145c1ad835f0b26569a4aac35b06be0d84882913f08863e124a4c59f290d221e76a84411db1156e0ee855b110e256c4a284cf1292220c49d936d11c52526144951f065d221e2ad888707ed24ee10c879b010e4d4a443d51f10e312f482847e988364d1a394c59f0b4221f472e88708ab751dc19981dd06ba0d843f487271282251c7eb894510f6076c25e866d2576156c4a1472783ba0d741b0892d110e3974393895d12d6239444281db02f6028c10c89650f3636cc40b8901082e48549a888ae8e4f24b44438e5d28ee1c9c0bd866d1cba51dc19981dd06ba0d7c25f84f7102e204c39488190b32168420188df10e2105c04e81db04322494ad188e1242a120444b47298c42188cad1872923651c9e19981dd06b60d741af836112b6238c4658883099e13dc0518d6b0b42086461b880b10224b048fe87710e860f941f582710cd2034c87a8727220124b61fa841291634a5419747e98502221c458936d0fd224562cf85a511c91fa6a3b87e912b625ac267927d102220b49a148cb86ba0d8431086232b3922c6a3b833303ba0d741b08941128e3f5c4a281db097a19b44a1927d0ab736cc405855b11ed1fa625f87e8910f51dc19981dd129a254c4a881db097a19b44a784f70c46204c40c85a126da2362140c35d06c2101c05b86e5119507760ee888712290776140835f06c24bf40ee84e52b6507761b0835f25fa25b44a4828112e2257c267927d10161f9469d88b111a625541dd92e903ba2e52469ce5d0fcd221e4a4828112e2257c267927d10161ffc69d94771162221cada835d06be0d84496897525d625b4659866d250a25543b88967080e186c469492d92920a044b8895f099e49f4408882d1a7651dc9854281910e102c1ae88b106c20a044b6835f28aa1b74465d1f312490a064a48887081225544af84cf05120cbc94c880b0fca32fc14048b1910e25244af892d09ce25b4458840912aa56c4205893a9163232c496896d02e656dc8f8820f12be2524267897128ee13f442f8817021e1ee44588c9d194e0cba496c8cb12920d7c1b092fd122a24b4a3b8d64925b2454adb88cb041e221c4af8949099e3024144892cab6f232c0468948a3e3232c107888712be2524267835f06c225d427786f5266656cc40584090ffe25548f8896d25fa359448a48e79dda3c1c2208f18910f221c4a4895f099e086427c88110e86021c99288e71cba4f244aa550b86be0d8425c9459096131ee10d84bd2a164c749e480a5185e4e1463d80d30a5a0efc1e0851d003e0e94019854d10c215dc4108153015a1142adac33726da239a9c4c6f506264a649339388ab67146430c894912e2257c1ad836112ea281c26d857f22c7458c890844122f556c61ad835f098a0eec1b2910485030a0447355af91ea012443955ad9192355445a4c118622304205bc35d06be02da62bc6fb18ad56ae199833711a156a605280a31182397445a55a7a3ae2132ad2c209042221ba45dc35d06c2)) (q (ReplayFast.packedGroup 6 0x94e10681dd04a61276300847684a7094c23bc1ab1295094e1298281835605ec1af836112124bf44a24253841a13441298e5d0356124c1408405080e235c4a38d5510f50a0628c861903560d6c1ae893109ca52f2129c20d02f607741af836112ae242c37892fd09a253ac4a8880f1016203440986630ff6212c3ff881f098e094c4a78621083611740ef92a884a71bc419a86230c8e2064a3985bf05a60fdc4a9420d835625020ecc623116106ae0ec84cf035607640bd81dd0a320d6c1af8361041a186412984e509de4bf448b860109b645148858f050886071c7c5420d835612740ec817b041a094c1ad835f06c20a04880910b088a3db442b8ee7011a11dc85d8321065622e223bc35b06be096c2eb910885030d7c1b08281228a11347c0885728790a061ad835f0882110c7c588570bae25a2129c35b06be0d84882913f0882454a106c1ab03b2083415a8954841b06ac1ad835f0d6a1ae4106910921760d6c1af825b20ae3b9a106c6b503560d7c1b0820d22860fac82b8efa841b076435a81ab06be110c15a8f8907d6415c74441ab83b2133c24e81d902f607741af8361041a124c97e86fb09ee20443a184770502242c0d5836507be24dc205825283570d841af92fd02f6326c45c820f2aee05b433981dd0df613dc40687e30ebe0d841af92fd117200541ad93bb28de023475683f304ae06aa23bc1dd02f60d841af820d25fa1bec27b88110e86203440f849d03b214641ae86192a16245c36e865d0c02248c34a91f307ca1014205890b04a74f2443a420d893a0834204825309ca006428b835b06be165404b884c84a7127497681f51cba006428b8253050312742048e5d02f6077443a893b11a1094e1278a02841b11dc0bd820d1216254414081dd0df6076428c835b098a18644ab86010cc6094c89144c582f6242c64e8321065e304446081831f6d08360ee86fb09ee203c4258477093a05ec1dd88cb1222131447f86990996231c10686750e0e0c8436085fb0c923274169832e841b0774465849d03b225bc106832f05121382265c17b1222076428c85170ee218644b785950b12132a3b8c18306463eda34cc17b12220a06273828109c913161dd84c509c3077437d84f710221d0c2468882898b0d741b08db302f6244424e84e10ab6139426244e1893a139c262c40b03b205ec1ad835d126e121c1b292ab21f1123604393c888ef12740bd8477091a228c1dd9582891b077424e84770df613dc407884b03b2131424683bb1cc6253a246c1dd093a07641ae836111fe36cc4b184e126da0cbc47182891276220a23bd2ed03f610141ae8361092211dc24644c583ba0b54311849d0b7a07640bd835b06ba0d8437d84f727e6203c08587991096249462792250c9212443c7851f088a11341cf8823285a43da24ec1d902f607741ae835f06c2201448992fd12d61314a3b88bb2a4a36cc48083350c4613dc40588170d32127424f83bb0ee2254c2cc9597016e100c9a88885013a22bc10c92148d3307740ec880528ee0d841af817b12264bf445d952512d6131427b880f109624341ae8db312021a641ad910509ca328c19782d3210522ee402836111762594a3b869903b20d7c0bd891325fa25ac26281dd06b613dc407884b121a443c88084e50776234c4a9490d86ba0d846d989010c460d9449c9351115e04b416a94170c9122ee40294770d3207641b0835f02f6244c97e896b098a077431088bb09ee2f9440788af0ff61fd422e8453024e041c92948bb8c420d841af92fd12d618044b986750646524c48087e90fee202c94c885b065e081c9234699900a0d841af817b12264bf44b588c902e6076426281dd00320d6c37d927509ce202c3f2936d11ca32fc4a988bb012a221434c80851dda110c42f48bb83b220141b0835f02f6244c97e896b098a0d6c1ae8407016e24e4372836523e6445a402c17b12be12ec402890d09ce160c45d490d8b0620144af84bb121a104c6a6827d0e4d24366a68e5d06be05ec28b835d0b32168420188d125464cea45dc35d06be0d8497e957703ea35342cc859f0806242a402c95f03b2077428c835b06be0d8430c8a07100a18042bf8969225245ac2218fa910af03748f6480592be05ec1af8361122e4bf427247e7a3263b3234cc35b06be0d8489f910f07be3c1a2adc675292513ae860844121b1137636e86c089970d6c1b0916283b30774265895d0df207644b0817b121a1374275936d11bd13ae85b84bb09ee202c3f2836106be4bf44ad8cbf11a6253226ec4cb06c20d7c0bd890d25fa139ca378d848997077426e86fd03b225841b0835f02f6243497e895b0032145c26588c31b864cea265c17309960c4440244dd83ba4db419788df051224ec43f4281a6da1f9a0ecc17b121a1a0c1b0835f25fa139485b417b83b21374461869903ba05ec378828109aa1624275832f064a42dc272950b0da63072275cd2124ce4a6226dc35f09d64562129c4d507ba5374a1d41d98d3205ec28c82810c320b7c0ee801b0032145c1a8835b06ba0d7c1b0860109b60764152936d04a6215c0ee817b0ab60cbc14084e509de22eca8549699a1a3c1488583e51de5248e984892309dd215e8a99165224644e483490351fd6178c078836706d214dc2af949083b3215c4b491eb03b125a61ae83611b661a640bd81dd0c02) (q (ReplayFast.packedGroup 6 0x102665388b48783557c244865687774ed405a437d89a64b4a0bbc0af029602d428c801b05020a940bb87050c2e0df4a8b8327024a0ada1bec281015e0df4197417785024db405783bb065e0a1405a81772a2e0f0448b88cd11da25cc699888c8783569437a84ff1016203440887a5103e20b499488e512264f1446443bb815e0b4410988f112060c2496d437d85a2084c16cc27511e10a0605a863105020cbc386865305565392140c0af04260a0405a820d25b60c4c48b4281842609d618292da841b1c14a5742078dbe1b020d5c3a7204905de386870b051502be1af836125fa05dc16880af040e23fc0d58873041a233c38182752b5e4ce48d087ea84eb0d841af92fd11fe084c19880b511f6324c25e880f10164a1c3fd91fd124a11fc47e812f08361c9422e816d0d9e09c411c8a030626240a106ce5d11f2083413f8900841b21cc43480b50c7a1c042cf9339270a203c4058811102e0eec3fa87e50e8620b43dc8c7b11f506ae0bb82d1040e0d841af92fd11fe09f446781ab050e24020d5c1ab11f2084c38085a5258a4b0c405881723fa1ee4532825725c506ae20480b7120216641a288f7120612fc2bf8d4c815f05dc10982d1016a02bc72e820d014a06ac47c420d82ee0b4410980af040e09f443940af815e081e05a81ab85365392057c8cf014602bc43988f9081202dc4808599068a23dc38192c50afe240a0bbc36106be4bf416f80b526da0cbc386828902f605dc0d5834f27d6081c11388c3050209d416c888d041a4c8c142880d110a207c18b93a285b3028c4768285195a2392140c0b50e1a0d3c0f588ee84eb4db41978289016a1c340bd81770356230c34088fb025a02d4386834f044e0d841af92fd05be09d4140896f27860a1437f897285034cbc1428cad12d509d6446932f0419077631882ce83570c64197417b863630720bbc289016a0d841af92fd029618f400d835b06ba049414084e902ee043c7c78f731efa1104938913125ce14842968f2b0072153441091a905563d0c11b41778036052c092828906c20d7c97e832f063213a47c180b50e1a0d3c1138207119a231c13a933308fe203c46287fb083604bc22e86291b2a22da05ac1dd016a05ec0bb82d705b105de1be81ab117e06ac4a0817b02ee473c14680b503ba0f040bd81770cea06aca4988f68783085437d8623025a1d5a0bdc1ab02f624221bec1ab02f6242400d80b50296064c092821503ba1bec0d5835b06ba0d7c1b092fd1282139c08784d3188a3e3c7b9848b088236cc42788f685b305dc144c32f063a1c249b686750032145c1a781e9049e0bfa140c4bd09a6231a129c2250e120c741a741738046338a05ac0b5035605ec0ee801b002a00641af836112120a0445092fd10e24d444a1825302e621ec10c885b101e0a2445f84e7012a020c7834173816a00540d5801b003222849a88943050221c40ee81730512203ca754289835605ec484818302ee0774310828112821fec3f4930f11ed05ce05a80150356006c00c88a1018a07749a889430c42094c14088710df60d841af817b12124bf41cf835b06ba22fc2738c57225a443c736880f0066013442585270a42191a05ac1ab02f6077400d80150032145c1ae835f06c205cc05a89090502228445f92fd10e2315c273881707821ee46d9813d11ee11f436a82d90b260a2419783110cd90b660bb867506421b0a05ac173043e05dc0d5817b03ba006c00a80190a2e242414088a112620cec99d818311a621c449f94eb101e1fec12780b52372121c4a1825308ea0df422d417382e60b6410e8177035605ec00c8909012e0c8c0c1941a82e706ac45f81ab02f6077400c835b06be0d844848941050221ec04a92fd09921bec0b984e701063bb4a98885e87830d84243825322b50efe72e841485b312444924275803604946ff4253835625048c28280841b0d7c1b0888325fa21d20bbd36d03ba083423b84d129d6203c425849d101a207c0bb83bf05b209d416b88170f72204c12981dd0df6086c198817b06be0d841e088d1113616948fd927910321b74a9384b90552497a1e0c35f06c24bf414d8d9524f20c7c8a843bf84ea083423b84d1085d09d60bb81dd041a11dc26894eb101e212c13a82d928e509d60bb82d9065e0a1413a42d986ba0d846d9817b03ba186c310890f124a0a6c979848a84eb0d741b081771b660ae413a82d90296122c492427583ba1bec106847709a253ac407884b093a191c12983f50e4e05dc15c880b0fca47f440985190c3206ac1af83610f3e1e848d491bd077e4bf41e095a1103202bc99893010cc6335c493827487830d8419b8db111c6106cad143bf82f607741a8886b2b56244c40c85430a7e198432f850c82ef0774106847709a253ac408882d101e212c0bd817711e2188ca3982d326da0cbc468828510b2244a0bbc1dd041a11dc26894eb102220b4407884b10261bec129835f06c24bf40bb83350c4651cc169936d065e0efc40c8663050a30cc4b543bf850a24520bbc36106be4bf447f936d0a32186424e81dd0df611dc10684d129d6203440f84c70cc6249440587e5101e1fd4409881704a60d441ae83610d02233c2d280af26624c0440c83c1077e186c310861d0c3e47cc47e935108fa226409382150eb6127c0bb844f08a63f9429280291b7112760ee849d0419) (ReplayFast.packedGroup 6 0x549e6478f802a478a3c1c01524611dc600a927a8ecb00549064757802a47fa338c0150ce11ca600a919e8e4f00548ce4141802a050200ec0150039146e00a851a8d37151c9eb404d8a4a013234cc02706d91a5e5188c9704091a06317847f28e10d2e10b834a852b0c3414a466d89e655fa330c21b23cd138610a84e08cbf1c0ca70461f8a7648b230ec5f31a450b8e29382e28c0f04e491d413f827e181a305c7032a51169619094f6817b005405e45a3866a368228cc02529f5145e10787648a1b0d044f845058dfa354a270c4cf09f1136e1d28a5c899717ac67444c98dba0b32263c0870b06483a140c6ff0501131616b811c89671684a78449f8b421bfc3c19212893b0b2c16486d508f307ac1a74475844a491a22dc80b2a8d11661958fb688a707ec13c441b8ff24a120edc62103b50fde0738c78877f0a1c2c943bd89ae4a1a1ddc6f30b021a5a14ac6f32b1905d636e86d5063255ac17e4155863651d20a7c5df074614dc293802306a600c411582bb124e1de43bb91af0f9e1cd43e287910a1a1f6ca01804f06de2fbc14a85a3077a02940aa814f02ea1fb2003c5df000e182a1d8c2fd05f20d862b78a6686bf193432786ee86bb14141d8435186460742197c62d0a7902de29b8db8816b136434d401b897212cc33984ee8033006472283a5218500661d183a11ca1005649280b5003612141a880b500360eec229832f016e006400a835d110221fc37f954f025e4ae4437435d816a006c1dd8453065e4db400c80150dfe355447088df2a9e04bc95c88b480374db405b801906ba006c43c8d5511a90d76229832f016e00641a8835d08b63274446435d816a0cbc100830326da00646aa88df193a4dfc476435188a60d4200dc0b508a60cbc38680b70032005437f8215258620443a1801b0e52116c6b0888d0aea0c9c30b88f32a9102de14180b686b7149c1b84351865e00649b688971aaa0a0c436428184324c9a133c6ff27a1006e10c804926ee4c4a00cc01b00320fdc49c40b788a60cba00cc019077e0a0200cd36d0032145c127801506b60d74840908b1ff211d41a8810708b200541ad80b71f7a0d74840852d06c242141af90831a62006c05a863d11ea153c46a882104ce1f248ec8285050e04d419788790476106c10b8937113e127c9084351816a00541ad8ff906be420c030835d21023ef401c822b211614b41b090850c7a0d447a680e908f2153c4108713004238ca23cc01506b6422c1ae847788b2420223ac01506b60d74840908b003624e422cc3a51c65006e49280b5090a0eec00d83f788a60fda00dc0b7002a0d7c480896512ba22bc09a801b065e1c0c21792b909a212f4464897325d625aa00dc8af12ba02d400a801b00320a0caa7888501262324092810f01063a0a229c01502390a0600a835b06ba102471940b7850202dc1438453002a10bc25d94b888a7005410b94f4816f0a0405b88af04260054a7a44099c6a0e8471f43bf802a0d74144c3a3074e424a140c0b529ca0cbc05a8631016a1c3413ac2ab0ca502deaa580b4815f18a43f4401585020054057831325ba0a02057c281015e0d7c1b088b3043609d496d891706060c4497e88cd030613947db4015851202dc1408015015e02d41b083bf115e221423c827d04361c0c4b288e525b6526c188830512a623244698912877f0a241438281015e0064436809704364b6c1818311060a21bc43a8183043a506a144c281042e031405b8015073e145c144894725b638a4181840f12124bb433a939085130a2425d80c5050200541cf80af0032145c20b827f081e093c97681f503da07ecabb83bf115238a4608889b267622421dfcc0b02c10a26a0680c50032025c1408217068200541cf851706b60d7c20b840f0bae09fc976884d049e07d496d90fb060648e205bc0b7018a16f41408341002a0e7c1df828a82ef16846bc931c816f16f4140821b25b609d4188817704fa0a0438094e1102e1ee410d92db060602d438280190a2e093c05b933b0cea10242d086171ea2358205bc2810436005405780b506c2226c4688479068a243c05b949b121505de00c851702ee21d422c886e850302d4197870d05060a0411284530512116caba888c88b71ca443b85811a99114e140832f26da0a0c1fb888512ba086447280b504021c342298973266620443a193250106545c464445384320c0c18e8ca3122656b404184d318110a2614080b5065e0804112936d06061c346aa88df26fe55d4476428187ee02bc457832f050621b49b688970502226c6998ccb1122328c459428187ee02bc457832f016a0a0c436936d112e028c2d0870d051205ec4599373112105de72e8015015e02d41b0886d10fa221423c954b25862204439935725f1005600a817708a60a0400d80af0032228420388a3081622bc2cf828325de0cba229c177016a0a0c197821b12664a5c45e828704ea4b6c48383030626060c49e87050c2e280c33a94630d7d05de0578177113e21e420d936d065e23541428d551271106e499887904324b6c1818019252e0c1445e8907024608740c18097039905de05a8177015e21b420d88af1aaa4db444b441b815e229410c801b002a006420288a11146133c05284f910221d0c04380d085b31ad42ca4281816a05de2428924815f05dc0578281042a0a0c19782d105b1)))) (q (q (ReplayFast.packedGroup 6 0x20ae41590ee9263384c0a98f329253006c2734495a17643047ae84952179249e8008ff907b63fea492c61712471c1435f4245848a22e248bc1f503da074248ac6dd0da6194a47cc91511f22aba48ac31306222b1a489c1c1036e07e2488c4f303ae1392486c90d06260c44570490f86263332486cbcd062e2ad2485c98f062e274a484c2d11751241e56283111759240e86483a71c8d24061d38de28467206411948ff8d5617a247ec403082523ee018804c91f30c5c5d848f78a4233d247ac0310a5e50c2478cb0f141a0b5c59048ef8c0a025a06dc0db01ae07e221cc013087123b603a801c81ab30c451180d491cb16842cf8b1291c72f141688b6691c3155ca4b48df8316007246bd03f01ce3d5246ac4d909822b0a469c18b030e0072239c47326bd0f5e03883d691a30b4416b8b6289eb13d4a5548cf860a4b72466c1ed260d232e2d09500919351d428948c7823e02f2462c3c90cf655e420142cd85360c6416641f189be07c2451c783113f02f413c482b9ece394c8658033074a230439687370f921f1c414882f27ce115c44f83f50a5a394c1d281070a4220ac919942d089a110c31e85bd21e643742f588a30826491409b9282918300cc1d288c09187147c8d248c182a6008402848bf892610e245ed27911774e4c21a48b78a4e4aba45ac44d1012486c1ad48b387b624a2413c82711663e542238f6e916710ec21e8f78904f543c7d147d980de07e23c7c6310ca51d96110818306360732377ce6717be16245f6403b8c5e11fc32c4003800600ea29cc0030a71175600185d486bf000c1af40c38006030a373c00319fd12be00184ae8cab000c32a46d9800636aa349c0031905196e0018d748c8b000c9364535800614d22dbc0030b6d10ce00184328c0b000ca5d45ef800617ba2f4c0030bd117c600195408a6f000cab144f58006318a279c0030cb513c600185f087c7000c9d342bd80061e3a07ec00301f908ce0018764840b000c8ee4203800608ca0ffc0030ddd07e6001820483e31bc4a32419795ce1a4a0b7d3b70c31054607281950235044e290854a81df14dc3b740eb8a4e3f7a017c5df057633bc3ec8cdc800700bc0ff84f303e203ac3028161091632dc27a8dc518a20084001851f032e21845358d87088a27fc6d240eb805e1b9c36c8652805f000c017860503f222cc0f881ff0c0a058401781f902de080ca4280eb235a35c2075c0eb005e054c45a802100a21cb48d4944905761ccc3a683e302a213c4074811301de064c28e84e90d6a0aac695416f89e60e7c1bb84891ae503be074835902a603ac45a8021045603bc1f180510e5a1ccc39b91a90e261d343d188292892514405381132906153415e816f0c8a4712101c02f0c0a07e48d68c4883f307c40ff816101d603bca4284f3005214840fc8c4d18a2110c244848b073e22da0fcc02903e207fc0b080ef09e622d41d381f9091618f491988270e6a1f14028884102a6110c69f41f9840607fc0f881f91a863694ab294b6917346d428d48b78c7a4d941b848038a42200a459d1ad1a6922c6ab288408b8f47243de816b01ce177c67785272392171c3e182d5280d001e29382bb000d13d610181ff03e207e427a483f8a4219ae014866a8c7f0ecc29e45c7a39200a48e644f59a8631440a98cb688b3167c37f85c687c712ec0fc83e30c7e116427a46eba9a22ac227ac4bb03e207e427a86ea8dc32ee42608bbe87c70f8c27888a889eb12ec37086d909e213d419586c30d82319ca3d91ad0c2e495c6b98da5107e364a454c8a909a212f45fe48af825e4f42349c69315a6130456648a997f213045f94693898613645fe4495892a10fc5f9463f87c613c424bc49709a629d224bcacd097a2b22205c5150b250f8e454840b07c61a4c31f86931152102c1f18375092e31fa349c693115351f4454440b881622c46b68d9f07d2125c63b440b881613d420683b51b251a4e20584f50d2622ba205c4f109ea102c1e888b30bae22bc6cf88b1145a364a45ac0310066298a459c5d707c213d4278840b07a20f6c6bd88af145a3702375c32b03a1102e2eb86eb0dc222a42b988af081622c46cf83db1af522c61f383e11ad9102e1bb840b1a1d22be4578c8f07c6367a457c3ed07c231da454c4f109ea480c8d688a91af60fb463a48a987ce0fa464748a58c524dd423c845f0bc6516c8e346f389aa10ba05ac6f3062e160405a44798c524d1a166c175136e0b3436984788b871bd42e192268bab1754ab848a389164392450c443113f46b4862489b8562562244cc6130a35225e01483db06d9224613886cd262d223604191da910b135494348838de615fc9ed48818b02358243fc75f2aad00ee01e803a90fb063c33f84b5086a0bf243dc4d509f921e619386c08993524c14d872909910d460c1835090ef087492f81cc90eb02fc00e4873865606142718fb690e30c44943486f84323c0a1c1c06727320e0ca31486da8460e02435c03f003921a633986be8f97083c3e548598dca1b5c329455189aa36ea2a7cd89124d14062a885010a9d14e629c953e8c2347048e3441b883602ba00ac0150c2119de00a8676831b00540c64549802a152242bc0152689163600a858c90330054aa84805802a4e723fcc01522e91fb600a94e88fd70054a5f47e9802a4c0a3d0c01519c91e7e00a8c3a8f23) (ReplayFast.packedGroup 6 0x3dc27c7cbbf09b22ac27c2c6fb0dea2f6a7c1c7130f7a0dc2641c43f19064452512c2d705a628927c0c3dd212d03fe07f81f89b970a8c17d4c8d9452296c8cc89f8990332041f383e9191932066e583eb19013dfe71983eb1c813df69248d7f17793dee86790e507ba42fa7b7c6c51aa721a427347718ee2354a7b6c4d1177d3d4610a8a369cd713547a84de99cd637a41ee8df09cd70fac1ef8e6a98ff49c463f9291104d0f669d583d881fb03f432a43d987b213442698ad29ed7135426b8abe9ea31bd493f943a9e871bd4a6e84fa9e8313542678bcc8ca318bc3284f39a5ea4222795cf0523293c4e18793fe9e0f01c41e94f05812200723abc1450ead3c0e11c93829df719cc0ff4ee58dbe1b0a76cc58d12b516ae090801c8b1b1634316820c8b5316a42d5889910b13a2625a843515f5081628785150c76081273ec539199932ce9008cb29cdb147c47a4e6797060c2c55a4e659c8a41c40a98f5c9cc707cc03a87288d27215c34949f3860a0c4416b89f295470c141888aa29cbb10d44904e5b8cfe5082714d0771d9609547ff4e1f86262b4a70ec01728bd38661cb85f10c5e1b9c44c4e1784060492701d2dd1769347614d92f2892f347424b4be78bd2186234ec4d90d3918d631a853c871718d41c548d591aa2f9c5634dff807a04f41ce47738a5e1dcca244dfd8a1e0e726fdc8f903062932026c0330099379e75582571d81377e72f8e81088239ba346c4ad07a5162e29284470d1a162a5c4c56f04992ab65c48aad153e0c3455f4ddd9e7e3fcc81080eb206d373601980311f8d371670982591bc536468468ec304b23fe205bc355016d347ea9a8d9097632ec468f4b8b9716233c5d54dc384962b0c32d45f1922a557c2f84bb187ca463a5c7cb8f119e2ec26e0c3a71de1299e12d82571b6e299c6ef4dbba18a36e672983a721dd36de12d82571d6136c67099009074e403a6d5cdab04b609548024daba0fa09647fb4da5992606ac12c89729b430a9c57d4d9fa0fa3b041f590709b270f646ba4d8997c62b0426c8d87a50e2ea26c2c13d0c752ab61828313155936065cb8b7f061a2efa5c4c311062e0c2c5c44d7b807e215a526ca4d17620c345be4b4d8e0e1afa526c313060a2e3a50dcb4d149a286c1698a3496bb18bc0a44b4d969a0b4416b8b5c9af328dc5de92e5176d35d62178bb49ae704745d44d71a7ea2344a848a3691a323449f84d6da9660cb26b5c2af02cd356e9cf91209aa715cc28d4d4383de07f40b04d3f80de094269dce6b1cf20f6c72f464b8df2192a69ac46b080519f618086790cf934c603484029a57204ca754d23a3f206b2690c56b16f934361ed914a98ef0cec0ff820518ed33fe1658ce38dba338a53aca750cb533d62b287ec99d3159403a46bd997e1af2672c6e70b211d5e048875685e315bc1784ce38ae618ca57dc67f1cb506fe0df8afa99bb0a9c469830099b71c3401d40c38292030a561c01115850bc6178824c99b317bc9224ccf9e1e190c789478f8e1a1e3a666c0030735331e10f81ce997f1aa43399535109930263548c08996f4bc421841638902058a649cc931bce0e9ca7f4cb383722132653ce7522360e9c8b94c978c620832649cee51dde0e946f24ae795ce45ea647cbc7097e2ed2641c449104d31fe413844d24e131ee4e5898105a226ca63cc56318ef19e428d44c189824e224e6c4912abe12223a2c9d3139a198c3a2494b92962f6a1c5c38b0a7931d663a89ca96eb2dd40284c7593c60b4c4d94bd5897a13445ea47458e8a31ce10a897c98cf13449444745938e1d144e94015802a2162631d4050ae519f633e851a98af016c6394941928239d2628d22b1bd5313e7d28f77074e3812626ce911bba0e9c7434c4988d2121a622cef30c863bba61dc443089a3c2a618c5ef182303f49224c0b9d0e3a4c2208e8a98131acc0ff48d191a20b545a74bfd838608a25f6c589275d2db65e48a6905a22db23efc7df17bf2f7c224844b211d2f7e844844d21611f7e3ef8f4d16cf111c7aa4b63889a112c88b4b5796ae3dd470183a31efd2d5e5ab83a7074237f25abcdfb074a3daa319c6370c66146a590c677031a12da57dd443012e05243024ae7889a112c8904ac58c7607fa561c017029129d617781f88d631a9c35881fe94cf0e9c7564a639de237c41d38f1a92033b7c4808ed494bb0c5c52248c783da07ec4638160927f24fc7264a2d9bc23b0c1d18ec488e700f423947fd8bbe1ff2511cabb06162e12506d07721c6190c8734a0795f60b4450a49ff804e23da4f8c643218d26461498c43074e357a4bac29303f125ce73e8d811cbe0e84732466f8046148492a41abaaba19bc0d58e168cdf0e841d18e1e8b2b1654337851a905720ac83e49719032194a4b7c08d010e26424b5c083155d240e0ae815f03f1006600c8903217125a678794a91dd52596a6f8ece92c726ec18689d2852f190c28f829692c314f4338495f8dce1b642ca48b985fe19f445c495d936a0b444e7495b924a255e36e820c92ab019c1d8824a92a74a0438c859492a30194049494f88d605224a6c1531ca5252e5ab82d51489251e299848518f9243e0418ab09217243c485494598ca331c15b4943846616424a0c1531f3524fe0a98f60927b386c0a98f389273386470e83db1c2924de79a8f3b07b63cda499c065279d)) (q (ReplayFast.packedGroup 6 0x4e0c588525589e6122c273846525f949066c084ef0b96065c91fd0791d9a096c857523b92f6021c9204d8d856e03ec00e4ce39ae215269c9848a8a7735c465582cb059e0aa42a441c5850e01dc13f82850a7610142e8809b1a1e025c03481c506560a9c67f902f1ae10716143809700d2026c0e28d0f1b060ac4a6d8303073e16f49068f8124223f0c2ac8ce30c0a122c233844b1c05351e3ef90ce99c70a4c6a3858b1aa1249e6c691a71ad914ee142827f124e174429d48b18916457a29dc077050e026c687809700d248fc202923b0022338c4ac848b076e457c29d88b105960b3c1548e009163490426788b0a05f25ec920922709aa1d0c4a588110cbd338e03b84bb038e490467182cb0556122c7d8ce5d1ef622c670d917322363f9c4588e749c37095c817901b1c3622c47d8524993a60c144e14fc99056314c1ee90d31f9222c4724524192f6086491391a109f148fe202923b1ae2365467182cb05560aa4245923e926328dc5888b7f047624c291fce5d219d48ee1439393071635c44bd920f244e1d0c408865f28761e6c5ed522784324c949e48b13287e2cb2629d0bd1eba39147e2835901d2314a8f1d325164d249e1cf82870b7a249c04b8069091648327c0d22723c60f9c7c052318dba14f2916c2571ff20f747fd5211a0063fe49088faa9f8742cc8468fc3242345445154927850a0e7c14393930ba2026c68780970716019403488b9242247b4907806900ca22e44a2892704ae489e84690af07b6426a4a2c1c709ca251433b9454a4230a1c04b80691a1e16f49028d81241f19c43b88615169948368538e3b1f7e421c8549095004614bc1ee88f6a40b41ec71890711f7648060118a2aa143343c44f435d86de0d7447b4dc58432083c4bb494da33e37144a64aab862e0c345554dc5a33e054c6e24e6b8b1219947354d1b9a3642828ffced51dbe3a644588de2a3e7021c6574a338faa46bc7614a27946629141868a26a3e346bc6c851eda9c655b46cf51eb83ea00fa8f3d0a71c760e9c843454ba47e152a8f1d08907c2420a04ac60501294776846908907da3b0a8d7d15322a20dc43df88230a9614bc8d78e96a3b717bc2184cbd857632f28e6c01309ce336400d51c580ea1fb4435454983d615228e0cc6d19e609646a751b38d6a165a8d7c3eb1f8546968d2808d010e265a8d2cac90106275a8cfcf331d0a09647b34dff9bfe0eda387c2250e1e0d3a8cec47308053a762c18e9ca3331b743158770a2330d3417881fe9e1f0e3401f4b8d971a233c5d74247848e09e2637c5b90d8e0304a9e4397a7260e5c637853b059d3baea31947904f137ae29091989a4f51446808779010e349a54dd1191d5e467454d8f0f1bd63bac13283a723321d2c829519da33a3c3c6f583a71dd5467688c8f0f153637ac6e994510ef21f14775858310653bae775825b217d37ae6f5825b1c994666ab288329e1f3c3c12d90e2a05f40bc12b90e2a31f16e48ba516b873600448b5518588e60b228a3ce3b214e421c1d3946d1f7e429c7658a3b210d40c61ee91469d5f3abc8c2903104aa43928c2c25b2a553abe7578f1104ae3b6a8bdce751bd6096470d4e9f9f623f9c12c8e9ea2eb030413c516b850e025a8b2d39303f6481431b82cea2c714947f6515f876e10141ce4a3386260c14519515b83fe14e431d51598c660b2a8a9c5210a4a42ca8a8c023005237da8a5ce9723b23b128a2cec320e2096c846514394ae160452d513f9eb244e6798913184b23a0a6f3d0431fde096475a48bb917631926d5cdab1bce3b42896c125294a03dc07a80db012939fe73f8bbaa22b07d413c510b80ce0262884c25b18a1183e06e8d0e8c130a9c16545038c1e140c304436d86da1f1c005941ea20b14bc2bb5101985e029495e4d779aee171287dc67103fd43e63dc8348a1eb16042e24fd98b42358264cc70d18391d563c3875497c743e43ed8fd8973f2f8c5d4831515810c265cf830919322f32875c42f175542de85b8618973f2e7c18450e78f0609e286ac18d1e0d2f4e5e28b1917a64cfc5c34f738b42167c5434e879ee63bb40d08e869ee7068c0ce8f72a19f2ed44678b908cdf07cc33750a3831a12e2641c6e519c503fe01492ac81f703ec07f4c7fa5ae288a413cfdf0b2d196637486db0cb1112e63f88270896320a7f2c6e90db6194a3f3d1930fce428c1ed8ec69b5f1c143294c5f9b5e317c7f24efb8e123bea85bc5bb0bd142d655993311505428e8c98ec298bf36bc62f844922f1424e3669318a0fb1c144b850578e0a1b021bfca97156a27ec56e837f15113c36786819d1f2d41461a286d88b8f11342e3502d85e650ac1524ac789a613445634ae1881a100ca2e958727f910ee21d915e8fe701643f94309954e2b841848ab4a04b10bc4e54fe5a24e112c88f4fdf8d561b9c2c94fd798062ef418a8ad09f8f2b3c600831517753e8e1a286b08cdf07ac0e643a1874219ba6e5c1ed25190dfe109837e916b00a445a4151804a054244bc449112d1a6e37c869a947f0c5c85148c5889a28fa33cc6791b9516c62d888c48f2b1bec93a461f807a187a2f0c7950bc13e6e1ab942898a700846294235845608d2285c44524d110b619a842c8853142c214437f8b420dfa071c33501c53e361888f8c9f2b2ef45df860117690db601491cd06d93dc688b911d0896) (q (ReplayFast.packedGroup 6 0x182630887da8a1b2f7c7a68b671eb5070e7bf8de08227175c0e1849102250fe604183978a1a2a4c4fa82d51579044e0898ca71b920a141fc88a903862a6c32a839707f6414c30482a7230919564b4828712f6021c6b841af9202299c531411387f222a40e182870b7a0a1450d827f05724e4c2478a4720a606bc207874b07ea0fec8bd8e9f0a5e51243bc91a90f9e20840898be287f3070c24883f8899313547a143f9850a09fc26480771152070c1438dc9194e17441fc83fb1a1e19549c98caf19fe0aa41538e5d1c36531232ac287099222a414280970022026c6878ca7023235c432a81bf298a386c12b83652035195645482870992070c03b827f050a37241fc8d0f07f6026c6b88ca70b12025c00894430ba2176408c83910cda1b2cab08b211296195496e83031c36133c96446cb850e025c032809b1a1e360c90788b9128919b6158866d241e18621fcc37b072e25ec913873f0e861f9440893cb26721e6c365937b07f22f12264c8a903860a1c13f828514364e4c24785d10992291c04b8069195e33fc15382a91f6132be1558cfe8993019c8d384c927d122a62eb81c30b7a22a4248914697a7211c3de91bd24a242641d38e36871f0e3c76748a983862f4c24891e688ef11dc8454741a3861d0412b88a91c612f4e0e1849115f70a1c2de956d241922a61d3907a8e8b25946c8874104b242cc1d38e408e83400c1d38e1086970d2c96f8cae8387175c0e1468d85960b2431981fb0aca398a30fc1fb1cc517a68ff951d1da913ce18b8311129513c66f58c42871f37847618023071e3a5a036c06d03f10e3e297838e89db13c42f482b6871f3b3c47b8ec286bb0e3c00e41c5a11242b471e92011f81070e0e284f306ba0a1445487410386101413f84ed050e0a9c15882af2ac231a4164897b010e40ba276c303050e22c44268287056213b465f91d489db0a9c196902f15f60b24a9a814319b9070e13f85d10bb21d04454828506ba13cc0e284ed080a12ec143923b27260cf40e181c9080a12ec181839f050e0a9c158832b063e0b2c67f82c90c6e18cc0fd861f0e521a3429a83cf17a6368404392dd0e8913b627686a9050e08a420284bb24760cf49c981ff0c6e122c3464da19972161c6228c850c86338a5e9d2dd17a5338e7498f0b1be6054c7f64c859e3a37bc75d8c851d46053c77b468d876e414c8af80110d1a000a3a0c8a9050a0d7427981c50ba21d04668d1dd19a20fa41f590ae99a33b441f38ecc8e8316f41cf87411b2207243ea920b235e0724158832b19a234123a0c5bd228e0ecc1cf91c10606531c27686b9181215a430d81338faa147c14385bd1b2222c41a98ed11d5637847628e9719c615f4116802314ee0e842968dd310421dbc992823d0f9217743a0871322961fec099845c91530a141ae81c5050e21942028fdb04fe213425d88a89163021c04692dd131d219690584051fb50d7627982850ba222c41ae86091ae20a9c9c982c90c6e33fc0a1848b10c928ee96e858b962208ec5bf435d916213cc1428405038a16f413f835d073e064c6f3435d873e16f41ae82b1055e48447e182590ab2162a1aed4c7060636442de839f097645142768683055e454c7e1915104b20d72276c32d1b4213b2458c28509e628ec3048d71054e4e4c1648637028622c26a3d2dd1ea2451251dc5d10bb2101414284f3038a16f48a3827f14760cac17882390606531c8a284bb05624752375c11d0dd528ee17885bd073e28ec0ff8d932482351a370c11d0dc1351e181831f05620abc6a352419fb6490292ac219228928ee51882931a9628ec6364d93860613bc15882af0fbe364a898ccdd0659379e6c882a705620abc6f3856924223f0c45a9130a47f09fc3a546098c1235c22c5cec31d9a162c7694f7d9f8609649084ce39d9e50b4762453b94ca4b446cd44f389e609fc938828519c614ec20281c5050e3abc92a923f1efa49a425d9266a4d3075415a86c49efb3abc13f82871efa258c0438549205d48fe8ff80870a9225ea7bed26d1ef927ce80690e504b23b6a279c27f24e20a14671853b0ba2176420281c5050e3abc93d8d5309e6495491f90df13e6399a91fc94d247e47fa92ac48b2726133c91d44f389e649a492a9334a4f749ec55684ef230e4a1676a927fa0120964862527ba8ea3df47838d1ea4e314ec0e28daaa4db4e94a3a9534a4d348e4a3a8f069a3f51d468f82fe9aa70ad46a986c4a4af461c76a9249a18a0fb4860523f810e02344bb4ce38a7607141428eaf19c636aa6a9c2b51aa514ee20281c51fb60a147be853a92c7258c18992489efb0a1c13f884d0976482c454d26720a514ee7be81c5050a22a46b8827f0a764e4c6ca863704960044458514589f24a1c92b48a9838a10142ec85d1050a3df47ed839f0b7a451c8a283b3240a09fc4548683247e0ad45a6856f0cea093291fd1531f86454412d835d86ba3b3a454c5bd073e48146c09269247e172c45452698b7a0cec8a392690dba14f463b526983fe4906245846529d93df62028fdb038a4904829884d1efa0a1413f84bb050e499e2a4923aa4833df41428287045235c413f833d2726365432d824d0286143c4584f7d838a10142ec85d1050a3f6c11c839f0b7a451c90583b3240a09fc9208f7d0d864cd44b04f7da98e12ec92a8f7d10b610bc92bc80b1766) (ReplayFast.packedGroup 6 0x27d232cc31114b913c693291fe89c3021c4b144af894a3b5a23bced51d323b7c6f58de288130e6c666801103210d2e0418ad08513093c32982b50562074213ac477051210220f7c28717522c744ea8be10dfa0d2a0dfcb6f05a22f2a099c465095d044e351835e818724545a6407b82261c2c03d94e50c6209d203dc0c302263f94374820d0c7a0a4c03d81330c2619642d482b1056a175c14381bf013613bc64041bf8dc607bc0fb828703a207342728cd3012e510c03494210ee25154231832e82670cec19c8d81056206fa03dc353146208ac14385bd187e352c0998031004614bc29083a7246623d441082ab056a344c65080e70e26015c03d809718d906fe1498a311abe26442784133946230fc8828d4a8187175c0618133050a0ac408982870e160a9c157827f122a194caaf8303037e1384341954506560c845fe8dc3049e044c385865712120ee4a6384bb02260a1c38586530c56557c32b863d0b7a103c1cf83b3280a243c4588825101a13e2412c77f0fc6098c1f78587190a338c28092a7104a3a2c60592d4921f28ec6a344e1850e030c089870b02660a14158955f04fe06fc153865709c2242620289cc91c34b747358b7c89c30c0c207839f11c21a1c96e84e091c30c0c370831f11334b743fe858b010e39ac4dd458ba5ba2ed44e3858b09a249523fed2dd0faa50ec2c492068fab2c444e3858b20b62eca370c4ef25ba0f6430888b10cbf243c4e346119d723a8478a82971e3104ce2eb81130e16030c14282b10ca6186c48a955f050e0c0c13f82af037e1844aa2832b06422ff4a638dc3049e197c20783fb0d021d1409985688d031d146b9465f8976044c38586530c56557c14385bd073e501468290251aea021c519461182260ac432b870b0c222732317cd730d0246344b287450b0a1d2c5e9908b1f7a423c81d852f0ff91846089870b0562194c315955f0b7a0e7c308920b0faa334443294051a0a47c2308c113050e1c2c1cf82b1122a557c2de838f1efa364c3a5831f1b8607a45fe84b70dc207120dfc09b012e00440df43c192d62712061c5d7018509a618992b0818718bc08980c3050a184413481130e160f02134c113050e3b64202826904fe1a1c270865f10221d0c44c82d116d212344dc4899942e47cc4c344e1948a2c6c4e98bcd042a021c99291a109c11a1e5df8b6505a2296a134c1130e1610141cf86530c362454aaf8ed9113209fc47083130b120a1c2de943b0dea202c406881323fa1dfc134808704aa272453289a284d33c7c78d8df11d4a322c13086870a3e09a46e948e18b7a162472990ef218a3f448798ee10046021c7364899850e09fc44c8d8106260c5c58889c7176a2ecc558821926664e94781880a91331bd496e8b11138e2ed45db8a37066e028c2688ce71a8e05b411c82ff14751d0696e83d9138e3b74558462f8226030c1428ed90c5e1844340920b247e36aa340c11d177d184614385a90e162454aaf86108c5f044c38580c30cae273408982870b521c2c06189152abe0a142de861114c618bc4328daa8c5f04745a78bb5146e1d04268810727e5184604d94431a1e4e9432282b7012e06ec30840c38bae030a1b0c31314090bdeac384e4849f18b48cc40c382260a1c2d48ed9050a09fc15582b501861c2c1b082f711322054326848911c2093c0d78da50c5e299c12a8680849f19341af870b050e2e241278911123208a2470c8f9149a24440ea48159536329c40a48998e160e7c40a835f0c9a0ecc197867718ee139448c8aac902b2a6c757911b1fce39d48b9874b20a637aa340c9511c410ec61d88dc11e350ec63408eef1dd23b9c1d88eb68d0315dc2928ebb1e022384784456f989e096c62642f786c2044c14385a91db20a1413f82ab056a030c17b839f00325314480840f07f60d7c2448391113219dc2b784e5129a2464426868113f10bde15a81130b520bdc51a894d126e24245ac42f7856a044c2d48ed9080a0bdc49b89f306be0ecc197882b0cee20542728c4a926f1c2c3a5905312b20d7c326891117110bde15a870b05ee0d7c32683b3065e226433b8c770ade139451d894d12323232340c08313024a5c4be462f98ee0be41ca88d287631474470436182260a1c2d48ed9050a09fc15582b501860d841d880971a1e01940318069291e36045138937038207e45618681081e34d43174937926e054c49c82571a7524deaad8257126d25464b18049144d0ec64a883b1155924c66fd83b1149918bea38862d0c5e45ac8cc8dc91bf625521b0c113050e16a476c828504fe0aac15a80c32ae60d8404b806500c601a44ac8f7b03821394549835e86c30ad41558113050e16a417b835f06c2025c03283b125ba24c251ad2dd14690bde87194c5217e39346f58fca8187030c17b4a9383f219dc561846b065d298e14385bd23da1f3a061c5bd018636ac3a5920b129f1f3c3a0c741128b463412d89648e830e3c12d8fc28187044c14385bd0e820d7c1b0866d115247b4a2180970022019403483b11f0229340e08681080a030a454c66d0f9e3f0c12b92108f9f41ec8388e31074e48123a0d1e715f5093e385824e85ef0a1c11481130e1616f4ab991471b560d7c326824f971215bc63b82f7049e4a8c1978011002e253c0fc466d8e82463232ac489017f051405f46119586181205fc0bf29ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x494c10e81b924be073c92d83032a720c9415887df0e4e01a47c08bf904fe162a0dcc5d7035e01ec091807b035e059c6a1821d24be23348dc82ed10ee494c09c85d10bb206e413f828503264ea415382b10f42015c4fb8303026e12ec0a58287080a0ecc66c84e505e20714257808725ba22644e944af86963684257434b8696302a257d2dd1795071651d81c51c064da4793801f006201443988739011e03248a242f185e21f521a5cc3b2a363bca0dcc2ed050a12ec03d81af043a052c14385bd09c217642e8834b039206e44668d4324a646e409b8cd9095e0ac468244af9aea021c812434b80f60bb43ec81ae85db01ec0d781c724a61c9c03481371a8608740db88cd23721c540b385d90ba213944fb8cd90766515436e853d0d9506be2eb834b073e06bc25782ed090e0d2c1cf8287081e16b40d784af05da12dc383807b0a9618d415889088a9711a41c886bd21f512be25b81af050e0d2c1cf957300f612bc20785ad04fe152c6d282af0e962334201454b8d7a0e7c2a542ed80f60bb40b344af895e12de1a5839f035e1c1c03d82870ba212dc99a86c305da059c338853d081e0e4424344b786960e7c0d7807b096e4e4c8fd86dd169a0ad46028166896f174413f834b073e06bc383957300f60a1c2078d53119a12dc201897300321d2c53344b780f606bc38382872ae60d2c14284b70d02354c6a1839f0ba224e433984e68d03059c4b494c5056a1afc33a86a9010e191a25bc287035e0a141a5839f2ae601ec4b282750d72197c79c827f05da497c668840f0d020fec17884b70dd51af61578d428d730d2c14381af04ea55cc4b28285073e16f432f8cd105da253a32fc4bb081e0fec8c8865e8a973124604434b8bae01ec1a59279054e152a1a5c287035e152c181834b0cb20a143a287072ae6209419082b10d72213435e926f184a47541fd89608d7312ec9438d21155d152e2eb81af00f6152c93c91fb0dba0aac5a64477975211dc1888ac08a9755cc143834b0cb20a143a281af00f6052c2de8825102a0ff477091ff1dbe378c74c8ed50b0e00c429783690a951aa635490de8697175c1a546a9929a0b4c188898a8c8f2a8ca888ab08c7f51d49ad8fdb10c90d2e14281af2ae6101413f834b0c7e0c0c383832105621af48ea8673092e191a31fc07b0c7e139c24081af06961ae435484bb060609fc20282850e8a55cc1438321055e0a9c92f864711621f540e29287125e08ec2b58a82925f2bfc5c3893b13751f56126874b0496145400b94208c8f28ec9439145041e2ac231fc34b095f35ac03d434b835e1c1c03d834b266a1b0c17686df0ce218fc0b3434b897609fc0d78707080a01ec14287452ae60a1c3fc881509ce19cc43485fb0c2a0aac15a927902ce350c24081ff0c3618ec2878529049a0d2c25788b1011a021c4c688cf129912be2578951041e0d0c10c898e895f3b8476a84f107ba12ba1a5c2870b7a1f541a594eb101e212c32389ff111a095412d9020911b28ec80447d588ee2a8c3ea4865831e561c1508e5a902b19d45a682b50f1b497c44d4745aae601ec0a582870b7a0a1427086590bae1d144328dab060622c23a2c2872ae606bc14285bd00f6052c27085d70e0e197c25d84970ce652d48ea465f885e197a270cecf1d86378474b8521004600c4297854a85db0ad44b541af8bae06ba0e2cea91d663a5414b8eb0835f0714ab9807b050e0a1413f84e1035e0abc92f84ef0e8235b44268da505da0feca9a41af8e8206bc043890b11611d063a5892e89c355cc143874106060cb427784e1073e0a1c649840f07f6172c96e8bbd15621e345dc47418c223604485867f0106387c558467f835e1d2c27785cb032e3c5477683a71bd9184648084e1a5ba197a102c67f230e49220e2c285038a55cc03d828704fe081432c88f909c219fc15382b109de2134308874b05da235233fced509de461a270c82508ee0a9c93c4205850a19fc202827f2ae601ec14384e1065a0a9c157927902ce13bc240884d0bb21d2c10282ed07a113863a284ef109a0ecc3a588150e82347c27088b0902b07cc0fa925f01ee01c4435474582ce487415a8741010e02344858a0d13351d06277884d0e96347c55691871da919fe202867e8dc313bc23b8d8110fa125c78a8ea11dda37ac6f6467f850a0714ab982870cfe0c0c15382b10dc119fe143807b2ae60714142827f09de17642e88815090219fc3a083d904b6448473c8fe91bd645da33fd57308ee3f5c6c095130676365443e820517ce0f4424b91db1972486477f8f151d423bb433ed5651b150d2e1a589dc85db0cb433f82ec8783086427c880d10221dfc3a1826126f24c9457a8b2d05a62c4a1c7c21911190bbe94383c085db0abc92f8d6c838b16f4ab984ef19a20e3c13f8285050e17642e881c5073e09d48c6840f228e10043a2825b0f9e0cb417882ed06760bbc29c867c838b55cc66885bd07b207121c7c965071d25ae15786c492a3437c37d84ff10221d0c4a88959919e0c441698a9092a3253499293c9162525364dd830b131d24e63838b4d03fe11a460246478df6191a33ec32d18ee19f43a58c49080524de01480231bf1243e33886be921319c48ea482596b22ea41698be0807f1c9c01f47d9824621da3b8c72724a51ba603587d88d47231c13c465992de48ba1b0c65906c2) (ReplayFast.packedGroup 6 0x3db2176c67905f21e0c88a42dd8542228a144c7e307e5093e19b957c84933a141ef8f5e840b159461541ef8aca0f5a0ebc43d221906be4648c64820b2e7c6c440c387be0fac8aa4095a42e397c1f68de480f71cd40284047aa064a3c7c884411ee9010e2eb807b035e0bb424182870e160a140218fe50ca618ac02382af02be0574091924d012a030c0eb810482273f941fd85f0820b06bc03d82ed090a044c1438aad0bd222c43088aad0209075e0d78043008e0abc061828700f60bb40af815d02463f9404a82a9122a0a1424281132b0e0bec13f8741092e075c308890b0cfe020c12d8ad31562130456641d791f20bbc23b4047835e1c2c02186531fca0a142d4807b05da121424181130296497c466804703ae07bc196926f04920a1c196926f1b0608146d292350806103a124c70b0ca618b47f285f107360fec8e64205850e1c2c6c182a70c5618f42de824904fe476ca0282f1049d07be0eb82a7008e01ec466925f035e1c2c02186530c5624547f28285050e16a417684850906044c31e814b0b7a064c10e8c111cfa08141248c9312e62d5c0f780250a46142c14480050e9a1d3c3e18843108e4f7482a4289a6d24a3c226886121ed09265c5834b1e4e4da4018801f00a21ccc39b87a310520b7428082bb2a064a3c7a24205812e34c420741d7808e01ec0d7870b0086194c3168fe5050a0a1c2d482ed090a120c089954b01860adc21a8645002604dc1cd9253288a2ab42788019020b0a245c5404784fe01ec92f81af0086245414281d706420c7c6b68287124e0a9c38586530c563f942d482ed09061d2c4b882490e4e011c66c8b7b23b5011e082804683df36f489e90ff074a449a0ebc07b24be06bc38580430ca618b43158915050a0a1c176848301860adc17f84350542343c43b9261008f396c274844b109a0d62021c285035e0a1c2d4807b05da121424181130bf6185c15a82b1055623346a1835f0cba075c13f8b89040a52c4a5688770c3a1c9c207805700d20fd4201837b09ca124c03b84bb03de3604498896306ce0d941b4821909f2203c40688110fa61fd43f1874307521154227938707de4c94021804701d215f44748f9a86d3162410c84c886cf086427c88110e864c9458a8313166d07be272849306ce0da40f783651f8a39148628f5d236e42eca97822b006200847cd43699476223492e900e86cf12ec5c78b8b1b0e16247b388a121b90816ab98287155a13bc10286111b11075e0d782870b5201ec17682b51a860d7c92f82ab0562185c32682850e16121424181130c7a0b7c0eb8c7705f236fc2948d0f10ee13a413f874b0e82125c1b38659092e13a41ac861104b6356c2b743678dc20ec46f6435995922fcc8d28bb5099a2fe2144cac705dd044e2eb8112837319dc25c411385120abc03d81af05da0a242418947050a06e4385925f1a86044c10e9253039e04dc25d85d119b20ac43298d0508e609d4875411380f6350c0d782ed0512251c14281b90e160a1c2e8835904ea25941b381130ca6197c9374367850e0a1403d81af05120c0c0dc835912ca22c413a8d43128e09fc385863d0b7a0a9c15885f107ea13bc3ef862e86b301ec0d789470372052c14385bd0cb21382176cc7d02cd0a262de81b9051201ec0d78947050a0d6415a80c302460bb21acc5bd03720a2403d81af128e0a1443b895b05db251447c42899b3e1f3a0dcc1b9035e01ec14382b51fca195c0af815d295a02520dcc1af0e1601ec143925f2ae6087492987271a1e01a40dc81cb051106e6ab9807b24b6298c14392530e4e01a46878285035e059c242870b0b52256c12789110cda29320d7c1b90e0e06bc03d8287065652b44a4812324b621dc0fe813705da1ad435282b71a1e550c2e7864485db01ec0d7812302ce06e419594ad027a121c1cf81fd03f60874439843310ee0a1c09c81371292328c38384050ff2480c1d982ed2142205468787a10c8a483c02b852900f606bc43b807724b612ec14385bd078220ac1ac8353095e12dc1b383690a9641947378f9322ce44bc11780e7126a1c5c460454b88863cfc7c48f470abe126225bcc75043213e440887432792478a257c4af219d0d668899021224a3ddc72f90fd06b208b446080e9004224d438b44af895e110c01488f722cd12be7028f2d1bd63e921e0c07b035e21dc03b925b0976052c14385bd095e095c1e08587096e152c22183dd204d161e80a8f351fe2385480c835500662e84074822f00421c5a2a5c4b7088600a447b902a896f3cdc79e8df50cfa3c821e0c3c118e912be2578fc90b0e15f425b8fc51c8a42e47ae90bd208e54bc01085e3016d12de1ee8f5f08864332257ca3b111a3ccc8b1900a85db01ec0d7812302ce06e419594ad027a121c0fe821d10e60a1c43b840524060e7c0fd84330326052c2de8a631a1e0bb491688a885db3d6468d90b3107e42320dcc07b035e048c0dc41ef98a636e41ee81c59c920e9c86941b980f606bc0dc839f043a27da0dcc5d7035e01ec09181b9038a07bc03d81af043a496c18187152a720c9441288e1171d07be03d81af24a6087492f81cf24b60c0c09b8d43119a46e4a9c8325080a0ac403b82870bb2174466c90a108964b743fe8bcc838b01ec0d79253043a06e492f81cf00ee0714142872704fe01a47c081ee838b101403d8287035e)) (q (ReplayFast.packedGroup 6 0xddc34186d9250206443d0818d00e207141fe8678838b071486f8369072a0ea42a38ae4872b399c28b87ae86d31bac28b836906b107161d889012a6e07147248e55198639120e2d537072a0e9c0e28cc321e10e56863843d0981064600883951b3a064433884b08317088c0fc8855031601c42748697909a191a0d7c1af00ea0a0c48a837705520abc17d895b155a18dc14388a8835f01d40ae828301b2088c06282af06ee0aa40d794cb0f4236ac6d286971186062c1fe469782ba041c0a5804d0cf2240c34b8293285e31c46b18c432aca311c6ec467982da062c5c58b8d251615be96e8aae835f088c14381ae86d30da432183a7224506be243939305520ddc0ae81071b5606bc481869705f21b6c37186bf155a359c4c88d5f052e345a0d7c48708c60ddc0b6856f035e2ab433c87190316146c1ca87a0835f05b41ec81ae8adf1b1494084bb035e437c1fe89591446151c6db95048a2f399c18885ac835f4b740d7856f0a2d06be55a8aaf1b762404a9b825924fe1104809407581b2088c143816124be350c4fb813900ea22e442c832f0f4233a44a14075844627dc92f871505060a1c03a82b7035e0ddc48a895b05fe13bc2258309115101d614180d90446058409c89f724be24543d0913100ea0834aa28819079e139a476c34b233e3da4226927e835706ac12a8c9291c7213470148e19132461c86a8974895712ac3f648c9988e232489385232249232628e851f2251230e1fe924b11f123061f38d0c91730a1ca088db4916342b4348907a9153495c0828dbb25ba39fa385cd430e161fb4190931a895b12b478340c381860f9488348a584960934451c0111bf922866ed8c4291332ec468a488d99263bbc7488f1d01d63aea38fc5270e3d013600c804c90eb29dc6be404d9dbe43bc8618e5121920fac026483b881620ea33dd0ad1eae067c76744b586260c445764251896a48d4128867b096121ce2c9946319e921b68dd800081f716843e5406f83f203ec037470ba92a5064385428985122032412c21b104912e625c91eb2145219637a84fe90c30844127485f8d7e48c448748439cbe395c1f28de4907f026c0e088ee889f113c22a483ba82218ec7ef42ef9e820bbc5da4825843231ca40ac40b24891ff62dc84128ff3020c57647f38cca56623e7c6bb071118de09184ee8b6f18dc2db46f1943e28e2162c12d05891a5637886948c9f0ea41b4424984923d722c7d4150b1e193c32686e68ec325744c144f589ea511a35cc6b911c51d3e7ed926c81ef03dcac0406f80de40b23a2c31b26591d0619c8efa848f1bdcaaa40b98172091a39ac31d19211cce09a88a48bc300a42f0473184161d8238bc35510d906d60da8cb2848b091445c43ef87de323a385d4132a661c44562470784aa4002375d09f212e42c48448cc31d991b862cd859d0edd1b2e40e85028d872f049fd8bc88d7b31e49d244f389e60e5a35cc2d716a11aa65038b188d0307bc27f465f8c86197a33fd53305f62ab2200c1f303f6100216ec305154d068e23e81a303423a0a151c2a305b919f6769907f04aa401a336cb35173a305c6658c128cbf448c73d8deb1fd5197642b81d288a7114c167447d9e9641e40cf8ec081eb03d423e4649a312423a1c4c6490cba059c091809b235a047c90e94630711197632484130cbe047c05d865c8cbf233432ec65d0b25126628f84988c93165ca08865f0cda1c248d683390816491c0f581ed0552164ca3c86710592159426686488cef27c4861465fa35a197ca0885970ce2518c15b840b0cda0ce46518709248e026c0f48649053a0e22336d46328f2104c8ba828a8cbf164c2b2859728f2197c92381ed0999197e15b865f0b261594a3c8229082619b433b80fb01820a2a33bc33f051519b605d84cc8cbf165ca31933b0b261594a3c82b708161524152944309921332317c0870c5d1976a3c8565099919261db841307fe0e148ad4645810618d642f81e12b3507be10a8dc480db07bc0368ca88c5f133c97d84fe8c23462c8ca8d7b03a517ce32188c28be3110495945e9a49e2b7c5e583bd17ed17461c3853c8b9f0864a27442d814610b22d6ca9715be0b4c55a435986b248622d4ce431c66110471c438987120eda2c5c61f0591161e6ff816883b72a7c55c8ab3156e076c55d457da74a20ea294c529082d15be37d86ff17ad152e1d783b508f514a61d788fc8a13148428441b9831a06e220dcaf516062cac20d8b288a1705040d94501900a132201fc03f003913c636692c089d71bec32441bd837a431a270d3d9170913767b58f8e899b47d420944c983ea07b40e644c1803e3f148049047217642f401887f2896f3dcc6b044af8df61bd437f8c1e817702ec43a43918f3e0e42103c6d7040d11de07d864488e71b5426e4455a9b251ea1c8c3910c69113e21892451c3a4bc20ded0d71dc506ce0de81b303f110ee9b4804728923c9a207cbc7162a2e0c99f8bc0880301d40a0438988260e2420083fb11d90fbe26784bd17710fb693983b11d0e0e9c7cf83d7833a3c520bbca89156a2b745648ad502ee2b6a1e0c5ef24990ec672790c1074e43a21d4d1690751075e0eb92c88753444421e912686d345e488f844122c10d9e27590ec86b339c472c843d1cc1075e1ac844703ad0d6621d911c85e351d428982fb05f217cc90442ef899e) (q (ReplayFast.packedGroup 6 0x7de05f804d0506088c13e816702d247dc90e8dcb0c0e0a1c3d082a9055e0ad42068873040614548da824d0fda0f2c24b84e7086607da101c40d18221e7c570840305f20f2c24b84e703ef075c362830921c102fe0268283044609f40b391f71b960a1c1cf8407235a161c1db82a9055e0ad42878511282230440fb91ab2b0e13bc0cb81d7121a02fa0fbc8a51d5d076e6f48842838b00c471841bda4ee192a0d7c05b2ad106ae8358fa522fa03ac892419199f2472a026c0dd0099063634f86ab22b504f65e68b7105a6305a089cb5f17ee0b4c5da410597562d6c1698be8817f41e48258fcd21da0a5c8744071a0ea41fc220907080df51d439a84e8809b01c406c8223050e0a0c13e874b235a518c0268483128e552c206806f056a497c6a184cb00360ac424b84e712b6213408281910c1613dc1f6880f152a2b2c56687fb015d01be24191ad0e963f9442c8915080602fc0ae89030cb629d4037818f05be248c6758433092e139c2a9884d115204140c88fc70c9e0d642a08545074e4164a4b910e817f120c3a5816124be36d473e85110e0a3044277884d08960642026c07104fa1d2c14180d904460a1c05f839f080e0ecc240813d056a497c6a184cb0036125c27381130e9646b442682b524be052c06282b105564edc323882b009a12547b190d90a3a3fb209ec28704460364038828304fa02fc24083b3080e0e7c8d6874b029603140c684ef0e2221340c881ab02ba0abca65813d06760a4c3238c47114106ae0b08d43089604dc03a4191aa26380a0c6c27d00e20364111818d02ba532c09e86db0dc60abc35f418da35a01c413e874b0506036492f818d054e10d449486c4831b350c92f874b0446052c0628191056e2e243ea8303086606320c8c6750446058409b8d4324be052c14380c505fa0c0c0c6843300ea1acc2e5418d8036025427388e2817f46b43a5840d13ee121c15a80bf027a07dc36d86ed06761b8c2018463055e006c35f84e70d2e22a20c5d2dd175905de82e9129224a3f7414b908c827b0574101890311be196a03fc643197901d660885bb19b101c603882b500ea1204242807104460a1c38a8d4300fe20eca0a407f80ea120403880d90446350c2659283027204dc24283b3080e0ed41cf827d05060a1c158807f02271c4485b407fa4be088c38a827d050603640a582870c2a0d1491c87a1238a044c28d83cf092e01fa089d25f2472088c38a814b050e14f499a84bb00ff36ac03f90df0c8e2564511858311ca353203fc82b250a01fc8cf926508860964805407580e20ad40388223050e05844fb8139027a1934309840d0f3e1e8425587ed079a14f428d407184fa0a0c14380710766120403a840b0b2e044c0c5815d249a05dc35284e70b26159425c417781b20a0c13e807100ea044c143840b0b2e062c240924d0d0612141d98407076a11540c684970dd6102c2cb924d08aa063424b8473023e15d4154895323f647140b6817721be191c28b895911ce02340ed4177892e0d9c0bb418d8ce64bc20c5c22325061c5492f82b7026e48e41524113850e165c2058481090a101c8e986a7089e0abc0894177892e17a40e28e0302ee103c37d8d568227088c14392830e2a1c2a03ac071090212141d98407076a0e7c03a818d02ba0a0c06c822329961e84089863709ce0d1442f86db10a9044e111814b018a1b140898191155a0cec0c54191a50a23846238ddb1c9e111c72a418d873e0a0c15b843524be088c38a818d2a5a48e425d814b050e03146d5819121be145c4ac80471e4e0d2c9b48a2310da096c9ea419191da01fa0c6c6c50896044e1ec818d121a461c7014075855e0364141827d00e2120424283b3080e0ed41cf8223250604e43d087ed00ea0cb489884ef1d1254d203ac2a71a86088c38a83030296031419080750a6a01fc04acf271a0a4da402380010e5a1cdc8d48829087617cc15d88d880ff17a470181c50df601fc2d68d6525ba2e0a03fcd9122a63b247f68e8280eb350c11180751822176c0a580c500fe02543ef8c5f24d6190c2678a3b1bba388c7d988fb204502560a580c50bd2380c0e28cd1012a223443a8c4480ff01fc3ef8c5f022606340c883eb0b0637b41d08ef483232b9c7d0418d9dda407412c9120822728ec32f8f3b206a16d480e407f838a37b444688751dd901d694f844b092e380c96e840e80e301c424181af00ea057414180d904460a1c42c89151fca07e4101837705520abc17d807f299606440c69057290206ac33f88d506ce2e2a03fc91505f63f9413e828304460a1c9ac820d0e0a205482b862d1032386408984bb073610242a983f50056124c03f8b8b07fa361c0de856f011a221a03fc3690c8e0e541b2807f1dde3adc7748ead1de63a6c297849880ff0954045807f20323ebc7f89017045608121cace672a2a10bc96b834310010da6a9b8901038a36c411680591476022c1b29047217608160788f9a838b380c04692dd1569064610293ac80e306bc03a94ef055e0aa4111837702ba0a0c06c819129961e840d580711186240c17c8d5f1a5e359c3218b8c80e30a1c03893ac835706ac00c4191835e01d4a77811f055e0aa4111848702ba041c14180d9050e118c0c881f70db61b8c0e286c126b107162738593081a0f2400d4191890e11a423181f903221c446724191a726) (ReplayFast.packedGroup 6 0xf947778da9218603346878257203d03361ee83e501ba3bba061c575019a3c048d680c2819b03343ab910707ce453c07f804d1a1e40a40e5825721a503fe3ba80cd81ba026c8a48757220e0f9c8a780dd0ef63e1c29280cd22ae03fc22191410bd607046cc873281ff36648a78e69032608140a6891308ce11ac8a0912b01d20e8c07f420589120e7c84c81530cd505360fd914f1b3220fa066c757220e0f9c8a781cb21a6064c06e877b1f0e00a429280771b32365c226868f14a623148a09061020617dc21b8435040a4bac231809d13ca29b4895821109f203341d1880b029a03fc07287248ef736640e3912d038e1dd6026809a8eaf0dd48a44205838208144894733812e20fc03182048e331214234470b8a42534a15ec64b057911f6268847c870746b41c144998dca12622d9c31d22b902e62d980b88ddb0a1ca3145cf8436531c02685ce8dd71ccc9e345e1889a1782099c13319b11b8e5c487d48db70ce488c46cb850e518c38c92810b2111f610a9322889f113c95b41f788c607da0d1c1a308fa3b340ce8f548d4f46cc3e7469784760c2c9b7467f84324c3442e465f96462fd45fc8ccb1721120e32f8f7909063ea433f83eb07ba3a4c0b28f8a8d270ecc1fd88068cff3cbc32f8f7909063ea47038fa70cf300c4011852508560e9c29787bd145635240b9857723521704108884f289119b61d191c7194a20ca241c65f09060e0c74944839f4e19b432f8f791c0e10ac2418f2e8cdb197c7bc866d07be164c2b28f8a8cdb197c0214669857601ea241d5651eb50e0e3eb8d3d0706010ca3c8ca30905197e1ba8f9c8c0b00cc9f693e68bf35004a2a84030dba55ea238c5eb04090e4604d82a9055e0ad432581b10376048c2fc865f0cd225548d680430516307424e86d30dae025c03180690c0a2b0c2b9866d08e20ea428d838b07221042336c3b708061042334c27f0ffa201468782788cbf46b42fc82af056a195c02184948bf317e404b464982860b222fcc2af00c601a41ed85f9183a1b5c26045f98bf20f6c14545f98bf2025a21ec43d0c9242c221ec43d213e1104844443da31210f484245f9900a019c2fc86df04f117e6033880504f2019c00881bb0c9606c440281f902460aa415a86e50dae16bca8b82cb0d26119c2fc84b08c9f034498881588c970f6ca1a46378eea5122174c66905220ba2303c4490bd300a408d921b06e5172e24985128b77048c0b38485009a0f6c20b45958e12089a0e2c1c51f75161e293860c8adf03a49f64227844e0d3a2b1c6931c2d151646992388a83133c6a645378a361e0c05c45178e0a3dba16cc6b505b2502ca0e856128120d7c2b185948487005c121889e8a23472436587c2899b187c64182ce8733113445b436d8c6236ba03dd06d208a38bc1b6906f00f63afc1cc8fb9226e144203dc0dd07b6026c26682b7064a0a2c7a490451a1e38bc01081531f7200c4132918f20da51442088779073e01ea266c36d20de0abc82782571a1e3fd21edd1ad00850db62888e2f099a3afc1b682b70a2e55b483183db1f72411489b906c87b70f6ca4490688a2f133406e8ebe86db38bc1b68511a35a417a1b6c77b208a054c2668ebf0a2241a428b8597050e55b41b645178ef641140a984cd1d7e1444834832b25960db6831836d074e41b21b6c3db089200841b688968a23360c35d9358899b132c7fa8255209e1dec2eb91ad20be13348e99068899b38bc8228153033e0fa422480050e9a1f0c215906c8997175ca3144c1899a105a25cd03122dd12d636a88f28963439c14544338eae4652103c6e50dda081c7ef84328957328c145449983f6467224ac389082d02fe0fa8183017d120e06e828b2886227a234c04d082d115629b8b5c889f20440f192ce88770c0c76c42db8f460b6a21cc21b1ea11026204918088671b5c7724409881250cc88d440da342033a204c3e907ce3c421fec54721bd0bee73f858905f50fb667d945903a90f3e7e88d2721890ec6027923d27710ea636a8cb487434fec11b439da32a48dc32d4395809a529a1b4c9351a910d9e1b38e8d1e190d9e7b08edb033e43821b2c6cf0fe10d661f0910284470e34111432d896a2f6c18b8abc829300f40a4430995e2434217dc58317b10be610a880085ef19bc32d866f07c50b7e5778c030b022ffa14bc04d050e2fb40268287228508de11b8aa5060a2aca11bc30b06222e02111c141299508162338c1084070d54019872e83fb33f4a2441f788720e720ebc52f046d02566b4854c80eb095412d8d0a809b0254026807503fa494a03ac0dd009a048c03a41aba39e0bda0b4c791036501d60b3804d10ee0ac403a8287009a497c663840d0446058409c88cd02d2120c42c891503560cac272945707961e820d5c5351822100c2888db482d301d411189f6826f1b5c36f86be80eb01340918533009a048c03a40958246013203ac40704464b1c1cf8167076a013406e8877050e497c66391d30606088c0b0813704fa0a0c06c8193029603149d4832b054e0ac43888075012a380c578866d035605dc623866b1eb2190c7d440bf9a7e09e2026c0bf009a046205fc0dd009a059c111816923ee48746e5828704fa0a0c05f91ad03ee333425582a9055e0ad4287851128c6093460891ab040613bca6281d71219080e32b88c3141a2fa45f08e9d17d5)))) (q (q (ReplayFast.packedGroup 6 0x1d0c406881f0ebe2cd402982d515ee0b3458281911512328c59b90f5061a199432183ba8323084404181710616033c0a981a480a72ccc1d58a110f9e2694aa388110e86203c4258211166a014c1d68a89010632b49e48b37164e1c24193847b0bf6185469684eb0f3e2cbc30d8623070a1d040c88af688f70e247b743ad96661f3c4d29547102220b4407884b00a62cd446d88dd064a328c59b858121ea30cc2a186cf09d617ec2fe83890dc242a43de83b5211a210472043ab96661f3c4d28219044a014c59a92c7165e551c407880d10221fec3cc881f105a327459b90f5186632b42c0853f0a861b342cd8a8902462524a56832524be074457b8127097611e47a18295292e190c6444055850a2cca029cb1f166a156c5998053166a2c7c2a387cf134a1bec99c8811105a203c42587d304320154508849100920eac1d6837b0a0a259c597847b15ed14163e789a50a8e1bec5f2869b0bba43d467086db0b8901562a387cf134a1bec99c8811105a01542a387cf134a1bec99c8811105a43d41938b3680ab11d487a8b3680a72ccc2a387cf134a1bec99c88170f722044416880f10962c5402992dd00aa17142828a11060617ec2ba868f15ee2cdc25a8d1d1a8a2c122adc285162a4b743e789a5166a1bec99c88170f722c543ea811d05a6233c1888af7160a156c54447d586922cda3e7c27d0f5d0b7618882dc802b005411947af8f9e4b743d747cf8f5e0c4c59b831115121f3c3d78303060a2c144ad86750dda4e923e7c04d14221ebc2628b348f83160496047af850609f458a47aba72606fa1fcc3f912f50336937820c8097012c066475780961d5a238c04b08e1158e02585628f53012c70b46e980961ba216cc04b05b110ce0258432873b012c1ce4205809608120b4c04b02d10636025818c8f4f012c41f47a38096370a036c04b00d9142e025850a8783012c1e041b3809606ca23bc04b08ed04ce02581328f43012c8ed46f18096244a373c04b1b1913b602584ec8db3012c8ad46b180963042345c04b20a11a16025882681fb012c07e466980961ac232dc04b1f45192e0258be68c6f012c47f4233809608ca303c04b12bd13d602584f481b7012c06d40038096000a29cc04b0a71175602585d486bf012c1af45ef80961b9a2f6c04b0db116fe025865a8a6b012c29a45b5809617ba0ffc04b03fd07e602581f88b5f012c61845a7814a19fa2d1c1831135163e14685fb020e0ada2aac4490aa914ae1089314841308249504365a9e6151c1b2434785ae0d1a284c6150a350e8e073860684930e8c12485091eb90e8e12483771eb909266fc852b1eca09247b3858f1d0a0fac1d1458f84923d9c2c78f651e4a55947a5458f9b1605947af4555888e120a295c3a71ec914261da8f60849337e412483831d0909267b291ad1eba01dc1d8824907473d2c89b8f24815302a481b82551e3d0a2604284d7051213e219fc52f0c6d06fe0df944114420b4c3f741bf837e29aa19ec5af0ff90cee02586b50b1d04663218482809704641bb804a86731ae43788a608233012c1da811880eb188c275404b809601d462a42938a424e6a03ac04b00ea0a4c61f82af185a28c415882a718ba30e4226802e809701d41498a31004600c402193e1018a0cf402583a7012a013c396873723521f1ca2482a70675012e9f080c51462352c19c82af1976012c19f87371a4a1f1c15591c91ba90cfe2e382b11ba90cf603a804327c20a4c2f6833d01ba321a19ec0c5146200c401183a7012a013c396873723521f1ca24833b94620ac4157833b0cd2354219dc3990c86328219cc0771a720fa48e98dc683fb175c20b407580ea4fbc0fe8c43186a0954a0741fd80ea4fbc0fe8cf31a5e09543258c6c83fb0a4c03a93ef00864f84062804d03fa28c40188575067a0ce406a833b1a0235f489b85a10a810cee6af8d0704aa192c64341fd946218f47f282b5055602540fe8d4a812b00c401185210a5e0e9c04a41fd94620cec19e8d5f1a0e32ec692815305760b8450c40758a56010c9f080c5052628c403a85ed067e31641d1802300620e9c0fe433f8a4228c419d833f07c230a462193e904ae30d203ac521146201d412d83e1188501d619d833f1ac6142403a93fd1a3114ae6e88d5f00864f8406e825b190d14265188c59226e353a1d1ca311a6e34a2175c44d0a4e36b2135c35300660e8c7c140a984ae096c759405d8a46177c010835b073216d434586850f7a1efc45a80eb041205ac67b817119de177c073822f089a00a41a980a905d615643b7805d0ef614ac2d1405d805a017438940a98c460cd409680e7045e00a41a987a90f561e9c3cc884b03ce206c3e09225015214ac2df855504d6169a216c42b0f8e1cdc3de91a9074e14bc0189451289214249e9842d009d0f5e1d38a2a83430f5c0d0819f1dbd0f5e1eb90e88ef7485442892248eeb1bfcacd471f9ee22d8c224917086b71c7c1ad43b18aca51821d2c3a500660ec23abc93301b620fa399c5210bbe1a4422383e48db7148c30692a5108d03be1aa80ee8bef1f142c1842a87cb1834952884087c300c401183a711ea160c6a442f79c0a38b474088b51cbd081626482f68397077c406875f26a90536a4e86da819b02440d8872901b5030e06183dd07c203348d6911e819b46b406640ff81ba0e42066c0c307ba) (ReplayFast.packedGroup 6 0x3d5c1f580270a4a0d4c64f83a708561ef43e391a90e6e106c06480c71e4608ac29783d700625124a28857700a204b43118265057a08e43a592131e9e1e143c4805b0f32079c38980ed05810af603b9138821337dc1b58f5902123a0c15e8f4d004e3d5c22983590f8e1cdc3de91a90a4a3d541f4841b1e4603241eb803128925144028812d04b2484c3aa815886d73d5c1d88f4f1bee15d40848e83057a3d347aa8c9f08a63c8c1a1c05b2ab21f1c39e819b0f7a46f48d48521004e0fa4297803107ae375ca248c5b0aee05cc37c80c7025a188c2d0933d093615741e24109857a3d3408483831eb20e7c8a882c70f7a1f1c8d48737068637da084c109057a3d347aa8f5907ce0dac7ab85fb1e4619e46fb436b857a3d347ab84531eb23d541f385250a1a0dac3de87c723521cdc2198df688a70e9c6fb4433a2a20d0a0a0c1410ead106e6eb8f22868701dc027cf571e4600c4a289449009e014410880a3025a193a163c52506de46b47a683eb07ba3a0c0b28f4e857b0ddc1da8f52812f0f6c04b429d86563b6204bc06d0c2e328c6d789150c5a18ac0db84ab065624940dd8537012e1402103c12f263d06eea3184b0836f09f40368617036e2454382955f06da328c19589251e52415c2ba86ed09764cec20381bb16da368c27c880f0ff6081c5aa8bcf015e2f42103c8cf2a1906ee6a685a10b3e106c3d741b780da052630b86570287185c38289cc80db0cac03681491946050c1ed828b053e04fc0db82070d421ab415581bb0c920072103cca305160a7c25a81371956114c1678c4104ee07ac20b841308060e1c29b85ab0dcd06de03683db0a72105a0a1cca3029201b40a1828b0bae012cab082ab0595050e0258cab04fe081c0a1404ba66a012c2394143859e114c0f581fb232a0af4700406d853a06c41958149027e01b4239814280db0a1c14e840b02924e4c09f92451936328c376933b03620cac10f868b036e1a34163806d05f3122c143840b055246b43c884330f9e433ca6783430fde0be45e4434386860c144008b9a853b0cac0a485b7053a06dc16582c9096a0ad433741b7836e024439480da853b052419585b7053a13d42e982cf0bab0aa433745d3865616ee15584b489eb06dc0488f050e5213d22dbc32b043e05fc99a8143859e050c7954149994606fc65185b701aa0cac6b88583099e150493e85990b4220342aa87e304fa25ec043877507e64e1c1f8809d06c6286c1dc85390b76104c260840320a60e143789443029116ee26081ce8b6f328c143827f104a25ec2aa81bf1ae2133c043855ba6a613e22aac6a9287e332229cc1b1071114562688a508a0b05c411d889089d709fc58842b3a6ba1da2156c505156204741568ab109d61454156c2ad05a62a541a082b28a2b0a145584505850a13ae5678515009a27e415684c505062ac2156c50515620ab44fc84eb152a0b4408e45058506264c2aa8505159d13ae15689f9042a13ac2aa8acf0dfe0a0c13d899326562a12275cab105674b741818d950c8d0ab6156853915610ab62aa804d082e2b441a08533090a195c159921d24520ab417e84ea8aab0a1455892dd06062b441898ed915a514e61428acf009a14564c985059aaa09ec54244eb8c8e4b721a6c6d3069a0bf225cc37b0d8d129e0268287153228041688aba88671ac4490440d88ce12221ffc40d0f35000e1db8539076e037c06c8407000620e40fc439387fe53020ddc5b70a6d06c60d8869f0d56012ca7781fe83631a7c355804b0d6e17540d88c1d051506c634f86ab009607fc30a878281af0134255404b80961adc35a89048097175c2f386b70d6a185c1c981bb0362129c06b80db009610cca08863a894f175c20994430176129a1c9c0dd0bae518c35b86b5122e179c3558c1d09610e361c9838d100d129e6518eeb05150f361e68412849b3dc438f85551f2d073e12681ce88f715941df956c87830e7c20b43bb8b6a0f0492c8465094e07fa1d6c5d30d5e165a084c5d702110eae01383598a4a3762126c8c106b2446a0e7c4b9222d0536126814d0b7e143c28a813b1b09069e2cb86851b5d069696e82fa8213037420b4055843a497c0e7405382122c5402a81a514220b4457b8053192e2cdc189810925ba2c52084c28500aa04246518a890f9e26940d28a110422014c5998617064e020c6d784732a8e12ec40685670eea1d7c0a981e1034d042602982852a9e2a2459b8b330f9e32b44d2405587562c543e789a5034a28440848b1f02b6551c02a415b8092084440788110ea61d0c0ad81e30a55042602983ab162a1f3c4d281a5142208441d6847f165e04bc23d84f926c6203c40687fb0f321d7c1dd8a890212020c9668b050dd60b3457b43bb877613aa23dc05308f6553c544447b8976014c38684d909862cdc59886730c2e21e21d6cb2307562c541d68a8908f613ae6518b3688f70eac58a84d5077510ee083866e8777014c38687cf134a0a1460e8b3306064b821d6c0530f9e26940c984d7010a35bc277809b1d990eae96e830300a60c4c1828b37160a185c33a954d20ad06961d587cf051632740d243ab834a014c1428b1508764b720d2cb3700a61f3c4d283ab034a2cca1d5c28525b22c520d2ccad0b762a22029c55b00a5064626b887080a7014c3e7828a80a72ccc1d58a110f9e2694aa38811105a)) (q (ReplayFast.packedGroup 6 0x118c9f28ec480bb46b42eb91b307621f9c15a82b1034607541564051828201440ad8ec280a305046f0816b02823b4429283531d5615641168023074e017489f82b50ad24ad4297803107c206740dc82a928a23ad411e85df057e1dbc9b5872d01da2184028405d82d60e9c0a0805c83730e9c01185250ef246a43e2882106de160c320419d874e1494a2487730bee1de202eced11b560c0c15882a70ad23ad4226805c82d73b3c0a0cdab02820ac42b441098e5a04220a0c1411b22056e1ba80e2828336ac1538527004e0d4c0a083eb04b238447f7822f0bbe400c21587bd256a14bc1eb85790edd050682185df200a08b47208527004e0d8c1a990b3231a4ad469380310a5e08fc3b6876f0e6e04263de9567010e0dba080c15b2671002e0b591a905762fbc00581d681fb01343878416816707ac0fd91950f51004e35780b10026013435a89cc80271ad432b83bf0aca0a1c05886af0bde1584287804d00e206dc35d85950d6a02cc31c88072b2a12641cd801329560b2406f829b05f102ce13e80b281630a1c05880fc81670134a638287097615d406a93490aa902c6026828700e206dc35d86af0d6a0ecc20380b12abe0a1ca0884e7009a164c2b28109037224a40088013016607cc43540b1809a0a1c03881b70d761654a63848b011618e4345408b81aa0b042cf833880e3038c2eb86af0d6a022c05885d7037601c41b3810101220502080c6bb0bae102c0dd80b100e20d9c376933b09c6328c35a84bb020101c605881bb09c601c435786b50d062164aaf87a101ba06720ddc0b109c601c42eb86bb0d5e1a9435a8683071221646d7955f090a1e840ce9447288611543d3419d9d9e0d6476440b1a35a1ad4038819d1da63b3c3418ec301623b242ee84410a3e0f946f040b1833a01c476180b10bae0cc435d86af0d6a0b1c0dd8388858f3b0476988592abe0eec21a804f1d6a00a417541bb8d7601c40ce8ec10162175c2ba804d0dda1654a6382f118fe101c1d0419d8bae102c04d9439033a491421b84a908ce036a0cec5d7282252ac273847b037102c62eb86af0d6a022e0ce841680e302c435d86b50662175c35780712abe022c1b5819d809a2732058c08b0d6a1aec19885d70d5e01c4aaf836b033a1bb4352857d28f217b4232863908da06ec49485650162037c0fc41bb83d207d423b82b6833b1a94273804d0d5e55bca528345080e0eeca2f90a281171ad435780712abe01dc2eb840b0d7612ec65184e30116013437689cd2676040613e810101b206cca3c846d0bd9040667d83b5080e040468282c68117175c35d86b5092901c62eb83770e32022c1bb85d70286518c35a84e3194618f403b85d70d7612ec99d91ad00e2102c2558501037501c62058431018a101c03887cf04ca0b1a038c0710b5209548018ff9012a3eaa045c3770d6a216419886bb0d5e1a0c0ce91ad0776022c83f907500e241c42ee802706b5022e35786b506ee21640ce83bb020e0db42eb83310976022c32c91a5090a0cd4156808713164fcc4bb4335810602344ec89db12fe04bc8f7408ba35a01dc19886bb0d6a1a0c37685950116023433e82552a263fe42208ffc811701dc156808b0cfa09547fc8ffd0bba0cd20cec6b506da18f42eb83310d7615d4341804f056e46b421a8d05071a46943e7819d009a1654132837e871b41fc953907086ef175c1b3436b871219621b3c6bb0d6a121c245804d07110d66769851f0bba46b47618de108820f9219ac44106b50cc62eb80e3073e105c0268491073e1ad432b8daf0b1a0cc2199d07104aa3fe2198c71928a5038e71d805fa14e3efc833833101c6017c85483831d96175c0188d410a420f7c1a18d49214a031407e841686630e7c1d38377210d038e84a80e3076242a2071d09501c60594765405f8aae017a071d09500ee15d48d6908728da10ac3de91a928a20964132874b1ffd038612c811680bf0ccc19883570a3a14bc018822b235a421c01183a7085652642bb817307ae1ef406282110b8246a40eb9451025a028c3a380e11d9621841c8805f009e038c38940e1a37a016c92880e1185d0cce19883570a3a14bc115876b0f8a10ac833433187ba419a070c5db00660d543e491bd0e2610a49f3956901c2427422b88be85bb1bf437b8c1e82030404a3342c19ae22e5406a425180e60944a2e424d85ba399a036c5971ade09f48d680dd0b26159407e8efd00d9089e2aa839701f60352036c0fd235a165c113804d05061bb4126806d1c51093637682ad06ce0aa4365864714764032113c28306061adc157824d1c0506268d683b681fb0b0407e84e70b26159420594110b2e01340c4956f2a4206e20c4c2c101fa474c8d98597235a164c2b286832822195c1d685cd0c0e0edc15b818908de10d20c4c3ad044e1bb42739475009a24a40dc81e9031224cc1c682f9213a421c84a90ab19863b2a07ec2c1080e1bb402684bb043e474c8d983ad0b2e50442e682271e521af432b806d04fa036407e958b058f433c217840e8583079c8d98656857b00940108de283cf1a9c2cb410981f210d415b40cb866a0cc41998b428193020c12e80cb0f01013e02791ad1e99013e0648e83009e3d6408481e728c6474c79882551e95079e02785d71eb1032602783831eb1013e8a88df71eae0e9c16387c70e6e1ef48d4804f1bee) (q (ReplayFast.packedGroup 6 0x44a034c1bf009a31d410c8bcb0df22d4c03485ad010602641cf81130b061f2c26b859d1b9e159c2a1959b051200b4004803706e101a62de81bf00d2014c06b85a1012204f2034c1bf024616f4026808b0b720304195816710ee0b1c03484c0813306fc0268c7504322f2c08292c30a8e204441685c50b06044a045c13d011602462c081bf009a512c63a408b827a16045e581bf009a31d43669547101a204440f882d0b8a190c177869480db05c46ac4065927e41da00ac04d050e031400a91ad080e01b41d9833b0b2e1a148f481b10d6e165432694c70916115c31c8465011651a424b8090802b01b4143859708160054203828300ca245405887052abe159465b865308e60c0c1b68575055e46b40dd844b04ca02641438e03009a531c1bf83bd0d85005614394110b2e00540324099809a06dc65180dd0fce10f47014091a15a38f484882f921110196143859704fa0a0c026848b0dda0194195865b0c72089c1984065850e165c009840b01620134245840728221bb42c986710aca0ccc6848091072a50e404c82b7054a01940a380da8123087c0bf809104463c12199c283009a0a1c20082cf066606dc0024333a98e022c002433181ba001217cc02309b5004e23980130969089e0268287044e35c2178cbb5098a2fda175c48108690b8e18f8d9484130b5410440718d7e01c436042dd84f6014a159c17105650b1e091877080ab048c02a428f8826548c20b4131851e04c464442c1843608644e842bf992a038a135c7031f0901b6143806c82c3048c2994145828a3c3a09cc13902c103be11580ee847f1c0416e41b7850e06da11ec213068d08c615782b1090508be1aa8604831b18dc0c641f7889a14420e5c1fb08e1071614d82c88377112c3e741a3a12653c20cfc38f2716078443f880c833b147419f419b8b420a04ac9807709761d120aac4d52999054637a94a08283134ca4f81cb09f103a60a08a5b01d228dc189815501d205420aac1410a2a296a074c14114b60f6c52b828312fe03a4514830d26fe2942074c14114b614540a08a5b07b6295c141897f195a0ab418d80e92b0e0a340aa8a0f044208642c092bb1b9e1f0440786cd0b3e1e64aa782cd1e86293c52c8a1d0182190c644812707c503a60a08a5b07b6295c141897f195a0ab410c858114aa52343318f432a9e03a452c41558282296c1ed8a57050625fc65682ad0b02168424f8ccb2b2608e45148155291905ae18b820f09b216043e086cd1a0505060a08a3707b6295c0b58a508333025c156419586224b720b5d297055a025c330819512fd0506141897f04320f6c52b816b14b21be413d8a0f19464cdc2d080a3055a4aec9b88d33097605020cac0970506047451b416b8c2e05ac514819906060c740ca419987b605ac51481990cea145c82b94630af9066633a80970646185c491807120ad05ae0b58617012e1c14528954f065628dc7948a55097a10ba0cad2dd146d05ae1568a5109a60f6c52b830b25a625fca618151a50e28da0a0c5750b6628a208ad2dd01db2ef451b8bb30a762c42075c491044a27da00bc01700ce227a02fce2b00be054c71540e98c022942047c72b25c60b72030c50f22b101661688b4680a347f43d28504805318c43f4402587a2228c1e94005800a0ac400282b5009e01448d6805d00520ec48c9857501d205ac0d18333089201847fb822d00b2071401280e7055640e2012c353004a1c6c38e87130e721d343de808f022a012434c406181d209547fd814104aa33c40759002800b46b40148061066600a4028806101d2007c02e816b0cfa175c8d683b1232615d40028447009e0aa40768141045e177c0a8416b8e0e41e20a8c52706a60dcc3de87c3103a183434185910aa61dbc29788b0800b018433e802900a203a48d6805d0762464c2ba81072392068c3e38751101203b4002814081d3384412a8e30800b018433e805d020e068c02891ad00520ec48c991c90f8e1d4440487c3103a1cf43de91a917be009c0748ff720023fec348805b0b0e140c00281510a32066c28386fb085a031c3bd938c81d300c4030867d00ba01448d680290762464c8e487bd237a009c1a982550ece41cc0748cd70b9641d20a0cfab04aa3eea030c051235a017401483b123260abc027850d004a01840cf819500fa066484490011c7a425c858855f23921ef40a0828d0cf610b47e041418a4e0d4c027903f04623f02076cd111c4a40f481f90411f6a03ae1d3834280c300a402882af009e00948d6805d0a1a0ec48c982a700c203ac71990831ff23ef481d835700b608b401883f681d7013c0128c610bd2003407280e711ae38947da9041033610b2030c04f004a143439d873d0e9a1f1c08d80e711ae01ec171903a80bb014403887d6805301442eb802900e2165a014c0e300a246b402e83b11d9a3b4c7618029009e0abc6f082a91d9e3b043998eb4805337847618ecd1d8e3aac76987e723921ef48de88b31d9201842af83c307ea0f1424987c90052111c293822d0bae03aca09941903ee28b47628ecf0a5a09ac5a593e481d737847618ecd1d8e3aac76987e723921ef48de88b300c2157c1e284930f8620743e38c6b0d06259407682a71d6a178407540ed9d9247243e1881d0f8e1d443de87c9020e3b3422385270346202475a860d0a0619aca3f850717ca) (ReplayFast.packedGroup 6 0xbdc464836902ed050e195895a8023050c20380dd000a3f6c0084143880e0054141804d050e06dc157827d00223f6c3a7814280230abc154847f0766037c06c80dd009a5394308856301ee06ac008827d0496016606e80d9002a0ecc1cf80df0506013414381f919f60ad4245861f000a216448a863d12b60aa4180827900b2050e6c08a3b034a404202cc0dd050646b40268287018a076c0a18899144e025417d8583119e016204ac8c902ee008c04a83a51fc1084e15a88c88167037402682af0165017623f8147055e049420380dd0506013414380b30976017419c889d01a90176203801501ba46b49058fdb00b90496093810701ba0a0c02680e9087235c40ac81250ea60c0c3da880f0166479425d885b1779084607c880683f73f649fd8b1283a303a41568b61162253e45d941b380460e920a1c0c3237d0496026828701d210e40ac87530f6a1eec1338bba81f3036415780dd01f2087c09186550cb903e6091849101f2050c27240f98366048c244846b081a17e41e5850a81eb049407c80f509150716091809681f70a0c07d41bf8a3a374a0ddc28715d60c445ec41b1809a0a1c5f58bad098a292a0cfc2d11539066e06e8090831f1764388417f8afe13546e7416d8dfe16842e48831154104f626a80e8827303749054071922a01c207dc11302720b7409e8997022603ec01d413d827a044c386827b02f6328c02989bd1996279209ec113027309ec6aa8052822704f45e4870302262b74188813913c2554ca9d4163890a195a09ec11315ba04e44f08083041600ec26b827b0ab6014a089c17f14d204e44f0813d1792085c08981631829044e0c78139009205b41a0811d022600b20c7c17f14d20874091813d179204740b087150059058e0b184bb0dea13ec40b87b9048d05fe09c89e10422052c09e8bc9006e2f2401d8c1502a243e440b416382c605b609e8bc882c704e44f0821902460874381803b02c6303425f84fb102e1ee40b68349182905b609c89e106a235145cd41638076048c10e818503a205b40b18c1482db0c0c44241638076058c0c2818f15ba05b45cd4163807605fc56e81631f6d05fe26b8c9d10e22f220b6c4d702722784042856b060e32745e4416386060ca496e8bc8827b04e44f0803b010e09ec02980a3027a305410c81498dea13549c7413d827212aa09dc23b1aca4c140b8830b0d924afa09cc13b182a0a0c5e481390de600ea09cc13905062f2209cc04d068204e209dc04d14d20a0c5e4813b16da0b5c0a4413b850604745e4413982722db2089c13b02da09943e789e114d208440cd8bc9027a2b7404b811323ca2dac609413d827a066c5e4831102c61edc3b1817e833709ec0b6c05302da2f2465182cd29862b745cd89e101460c2c028875d02ff4c1401d416d86820a2c0268a69192e304c16b854901c504f66118b9a827732745e4954b18261bf402689e102760a2c8fd9279117a0714372828d17360c146a287b10f4a477c6068c9b15ba04f41728f8d047212ec8d8827882c729a411e8149992e304a09ec16d02e24c3c5cd413994d21f3c1418bc905ae304c09e813915b904f653482d71826084c171809717363054182823b048e1ec43d293bf051a539209cc283179229a41098c97182a091c3db88132715044e318829f059e53940fd828d05362e6c1828783192e09e460a823905ce091a048c0910b2d041608e8b0e81b714bc1494049853a105a01dc049176a00ec08e404980922fd413d828300a635544eb404980760a1408e8bb48077036c5da803b050a2fd201dc0db176a00ec02689d704f6014c0248ca308ea0ab418e8d331721012602985a1009a275c05185bd17f20c2432f937303360ab201dc0db176a01245ee80e90506275c108810517ee1c3401d8bf1025e553c15691a505ba028c2d08d33264a093c9b98b910e7e05b45fc91fd2642280a082c0db176a0a0c4eb80e90b7a0b545af827b059a014c5c8865f1a66328c15640db8682065415680db012e2fe41898e0281b701245ee81610246087438a811280930f6c5fa86ff01b603a46c788110e86012408289d70a56028c16e4105850601261ed8bf501b603a410a839f05e201244eb87cf1fb20524184404987b62fd406d80e905e22ed408e82d116be18c470183030dfe363c4088743101e1d4c10a804919c214ac03b81e302ae544c21d82ce81b70f6c1cf846881af048c0b1406b80d601cc2014099813202a477140b19fe6095475e40998152369a048c1b10135022e8fc806989be020c9c0406789b2067a01bc097023900b6016919b037e013463a821900ce2f2c37d827f00a600dc03b930d264900de016919b04fe00da033c02d2336019c13f8077006d019e016919b0e0606fc0268c75043209fc0299325198a1d0c1818311102216b427d84bb296100de0898037037e01340438c74806f06fc0268c7500a6028c01b85ad024652b443b8c69065612ec135959a806f06fc0268c750226086402984d7264a21c43a18bcb1022216a016c02d037e013463a954710221d0c0678087022500b60df804d18ea01a40ca85ad043a048c09c925f2a8e4b74467880d10220c0c18987e30e8620b443b8fb7027a01dc25d82c710ba044c033802d0b06218c2a285c507e616745a28037108101a65e586f9037e013463a821900d22f04052859f098e))))) (q (q (q (ReplayFast.packedGroup 6 0x9f40824013900235ca002c0110026001c0268283298e001413e811d06ca2c644008bbc800b09f414182870026004408e804d000a1bb4001874b1776124405440118026000c1418007009a0a1c00881b1012a31fc96e8bd7170a2aec52081710f2e044a008c27d0026001c14180110572089a008c0590022004c0028239000e013414194c70156017403840aba586202c8fe85a102da53cc138826f21be02ac0eb92dd05b61dda02cc0130006001c0268283298e09f402c40118026000c0268283002202546118a1a812b004c001804d0922001400883210dda46b4a6280dd012a329a054d1ad01ba414a038ca0915fe0b5c585405d8dfe233c5418d651621001602e80dd000a004c2ba827d0006001c0268283298e00441438071015203542d28c7e81534b0c7ec88110aaa23c441685a507fa1712038c05d01ba0014009857504fa000c003804d0506531c008828700e24b740548fd9243e23c2038d2dd01ba001400982830022001c026828700e202a655d80d517ae169437d8b851aca2eea038c05d0aea001c0268283298e171441b881325850176009805d04fa03740038283044e001202ec011192e03740028003100e09f4003804d0506531c8d69393099a123c1fd8dc9036201664788801148d00962c18d76800709f406e8283235a00542038007009a004c0018025044e001411c874b027204740764025802601342a44003802609f406e8283235a004400a8407000e01341db80e3044e308c9c988a5099a000c757840906060162001c407235a0edc012867301ba005425680030d663aba009c011002635ba02cca3b022900aea648bda80230a0c0038011005601640ca8007009a531c008802b00b201741ec92c10b4209f4547405d80ba0ab418984d50345017626c831503450166143860b009a531c26e84fb2582203436685a1103e016405a827d1505016613e8b1a80570a1c003802b15762f649c5880d17761dfc51f402b850e0162008c007050e00440154059a5b22bac0dd83bd180100ae01592d905f500ae14381bb25ba2f62008c007050e160c17d82ad07b221c2003c04d050e00440db8597000e013400881b7052e004402681b70506001c143807100ba00ac05480591b0202c417d83050b122e92058c04d002206dc141802b0b063602054c05d01ba013400881b707da0a0c0038c7d00e1025612d896880e30a1c16f82d705f5017600383030506013400881b70055001e141804d002206dc1438071012a12ec305821509f6205c3dc827d0162001c181872b0166085427d88170f721cac406881f050e02a42704007812a013400881b728b20a1c13e8095097601c410a8283009a00440db860b09f6203c3a980d901ba087c8d681f919f6049c08380c5009a084402e8007091502c6143827d012a12ec03882150506013400881b70c1613ec407875301b2037410f91ad063e4ea41f18107024e02c4062c1571d5e446c3a59053229902c606e821f063e03641f193a9009a00440db8211080e017431f84e4812b087c06e809500e20a0c0268011036e09f4058830303a60e740c280c501962f5478b82552065032e10f80dd0606074c0c0818503aa01340db91ad172e213420483d3080e03e2062c215050e1f3c7ec811281634b740268011036e01c410a827d05060a1c05880b396363f645ec40b1843e037404a8071042a09f4141828701522e143328c67022502a610a8d610d9a16840aa8b1080e302a425d827d00e102a613e804d002206dc141828701520134143821b250e0c4c53d9349142d02a652093d51415025618f923680e3013400881b7050e01c453d84d1022501c6026821f002206dc14180dd00e2025409e8a44812b013410d84b3027a285a038c303246e289a008c3310dda064c8d680c501ba09f43a5920b002242348598ed1231a426c013852118ae0dba008d1ad0dda037413e874b24160a0c071807100220c0c015401181ba087c0268205073a04840b4821100ba0044245407181ba087c026832b002608141ce812102d2122c0a3812480b3037410f8013246e4ea410884e5080e11fc31f402b850e0692009c957298601341a280df0056531c06e8c970e0a185c0ff955f00260c0c190827d0f4601642ba8005050e4b740388b17094e2eec09d8b8480e33f6437f8b111506359457f40598c2e0d1464b870503fe004c19080df009a00aca61907d2abe09f43d18303019a15cc25d83b9009a2734203804d298e0a1c96e84f9101620343f2875f216a01645dd93051709016602694c725ba032c0fd80590b062dfa02cc6ff298e4b740fd84f910161f9485a81710b060742015c7050c2e025c1958070800f00540a180110766037c06e8283050e02cc18183ed000e0aa417d85830b12184446781ab1749001e059830304fa005423f863d07660e7c06f80d901ba46b402680c504260aa415a861129ca05dc07b81ab0ac61e8c0158005015201640588535012a377c0038e0e812b05dc04a94250882459a059c015028618f41d98283235a0a1c06281a5016620ac72990cb21de431410981b281670044203801501be03648d681b503f2076c0e480b283b700548d681930c7a0ecc1cf80c5054e0ac40bb82f71192025449a917d2a0e3e92008c193076600541cf80df01ba0a0c8d68287018a00449d481431b02069441582a70562) (ReplayFast.packedGroup 6 0x8e01181088193082c0644141841e0502028c30b00a1069e9a7885c831b130c9694159876621aa065caa90106084a00dc7d700361adc06581ed248e0a5a065c5d702b217348f4828280371f5c06585cd034e1b7436a85d708160564135847f053a08f413f818d0d82491c27381e9054a47a400d42a5886a493415b418d8bae0632135c5d7019609ac3eb818d053b09ec14bc5d728c60a5a0d3c5d7034e1a14334826a853721dc04b41598bae165c0ac85d7018a132c32b826b064e0a5e2eb85cd022a45d411e421b999e3b2a0cdd0a5294645b20c6c327047905662eb80c50bae165c6b785d728c646b42cb9479033647a415583b70b1604541c2818c829b4b740db41319b36203c42587990df60b5409692ff00ea163c9e841198b02001a053c119009d00d619b80a30eb500360068035052d003606d81a1001a0c0c6bf40358342003418187b9006a1eec06d4035864a049418c81fb02e20684006819f0f3a04c4107815903ae08943d6878b06060a1413d814703ce053411d8505119600d40e88e11251604440534159833e1d643ce81a1001a33b409693bd25fe08540ac8031064a00840738125063207ec0b89215014f086c10b827b050a079c0a380a706ca1cba006c19f05a6036c0068297833e0c9409288170f2a0742006c31903f60c940928171050a051c181800d04f6079a006c7ad0f1608eca7e88ca8007000c006404d80060132149c003079901260018048851f000c160428d80061d82145c003051d0a2600183f8850f000c19e42838006130213fc003095509f600184b084e3000c412426f80061a02135c0030711099e001852883df000c0f74255800631ea127c0031215092e0018962848f000c4bd423d80060a2a114c0030451089e00189808447000c4c1421f8006268210dc0031115085e00188888427000c4df4211800626b2102c003138107f600189ba83f7000c4e141f7800626220f8c003133d079e00189aa83b7000c4e441d78006261a0eac003132d074600189e48393000c4d941bb8006278a0dbc003139506d600189bc8367000c4e741b1800626c20d5c00312f1069600189a88347000c4c241a1800626e20cfc00313d9066600189ae8317000c4c74185800626620c0c003131905de001897682db000c4c541698006266a0aac00313d1053e00189b4828f000c4f541438006269a09ec00313b504ee001897c8273000c4e8412b80062652092c003133904560018412820b000c4e340f98006279a06dc00313a5026e00189de81271bfc269929b270101fe18d918302f5012e2c1803a80334e4c0ee848e8017026c718804b1bc6005400c8e1304b2394c1d88e490016392c049824905520ad47138e5500fe382a049c04b1bc60f7c2eb80150006200c3de91bd125a4fda005c04b1bc6006470982591ca60ec472483df0bae38c400a852101261ef48de8cd70926002c12480db2366393c93983a301f1036e1248e550b8e144c713400b802a0ad41548e551c4e002c70540938096378c1d88e4907be009c00a852100060dbc1cf81fc803338c40258de306c6000c705804301b6394c1f58e4d0126006201cc3b30006104200cc0150a5e012c6f180270a420d8c723801906de0a4c3de86432352395401c80f98556389a06dc3630086518a025c0f901b646b402540db82ca39241ee809ba35a3912025c04b1c8a005428e8e3100060e4412480db07b6026c3ab81930382041472a864317fe16040fb410580060e4412482ab1c4e039c2f48e4d0886072c725404b9c8a000c1c882491c9e0f9c02540db80060e4412480db01f30e0c72940db81b6395432b83751c8a11341ed863d0006105c1cf92a7022615fc01d40db87b618f400a80030722066c729956d1c9246b47058e45126e0f741e080da80730aec01c81d681ef0d4c92183aa81df052c087819881db113c6cd40e189a6014a06fce8f1d9a054c6f640dda39e0c8c15586c481b31c144b880cd122a557c2da8c628187067c55f40918b0245fa02bc13f0039005600a907a8097112401d40158122015c86180150a4a012c124800307b639440a98fcf0062105c1cf81728123005402b90c307d6030c0b28ede802b438c87785d700ae430c02582490006032c1cf85970d06005416c81e721e218f495340158bae165c00a80908197175c062c003082d024687480572186012c1248edf034207541f482ac8097012c02bc37521c5012e02590ef00ae030c8698fcf00060e4476f804321c60244049c3b3082d024686185250aae016c1ab8e51006208ac00f90c900320eac3de87c9237a1c4c07791d92ad2109c2ed8457249a436a02bce51009643bc7e7800307223b7c1dc91ad2186010c29283eb21c6015c1d587bd0f920244864866d01c21f6a048c3b30121015e8d6805681230fec20a404ba35a430c72880031aba3f3c15482b5209a43c40a790e321920ecc0fe40158bae005404d8091009636bc1c4405780321a4ca62400d801a015c8e88092816b02149a640b38cca07c2058c01d05521922055c2a922b102a600e82a70c910256189888480e30444086809f014225b202ec0870291016626a92fb02a101364dc89d305a2261a009c12902561c82008c48701c5001e2788f42800b133c4fd400380060a0c0038287000a0044483818a802300140088003000e013414194c70026)) (q (ReplayFast.packedGroup 6 0x2e4a057c3db14f501e61ed8bd880eb0f6c60c406b87b6300202dc3db16f1013e1ed8ba4808b0f6c59f404387b6307a020c7f9033d00e61ed811480671ca41644029a44218641559280804f036c0418abe804714743b94011838a0a6a001c00302b638ca001c00300363902001c3631c1238fc297822b1c6614941a9801101fe45440b28e3707ba155c01188350f7a1f1c3b78751004e390c2ef85dd1c4a38e41ee88350f8e1d443de91bd009e000c2e59568804f03fc02782b10556002c71280e704ae046c70881932215008e02780e3089a110c2248e431c7238f40848756802337840118011009e0abc12d800a804738cc71f8e091bc2008c11c8575038614bc1158525187a211c3de87bf0f9246a48de8823004e38d413a91d90fb61c2c9f191c70c42167c2e08a65022e1e1c02d85572ad21b4433380f6804f38cc6f0884700861ef48de8de101c600e41fa83fb24a238da008cde11c66009c292857503861134221844901c6390c71c8e3d0bd600441b787bd0f9246f4014845708c638d48ec8e08805310c4a028493035e38da008c39f04ea118c008861d07260d7a011cde104b23842009c2330026008c1da8042804708cc0098405176600a440587e5004613ac0094029820a1e6c0358bbc80474c041bd8188802700a40118013046612140828bbb04322efc7ca82ef1cfe001a014c023002608cc2428bbd1776041405782ad0066020c1ff40238026008c0b3812305b9008e0828bbb0dfe086427f88110e8620343af8013020a059c083812310ce0ab2009cbbb0dfe041410c84ff1022205c3a18041177a00a40f0885d01a603140098083004501060228105046603a40208bb717761bfc10c84ff101e1fec972863d05be0e7c00d93fb0c12122c7f34041820a08cc5dd821905be2c440628079177a01149fd8d611766166406083850d8e010403a82791b66472c637945d020604cc25280dd0e2101d611982df1776041410c86ff09fe203c01d8079177a01149fd8bb300820ed41c280c50326115c425879901d20e7c00d8b4f11a244cc0968c8903b201d49e89341118a43f2020c2df04662eec082821900f22ef402293fb17660e1422b80e9073e006c145804080f304141198bbb0dfe086427f80c5032620443a18817005211fc32881e10046034a022c0e9020a086406282fb012e004c0764041969e44d49a09132804718f417d8bbf020a03a40208bbb04660e7c10c801b10ca4fec6b0880f101a204440b86cf0b3a1fec3cc87f5103e1d0c416802921ea07842bb885d00f2008c0a991ad22360ecc23f90fd00760bbc5db882f040e0a5422887cd083e05f2011c1df020a011402082df17761bfc10c891b123a4f44072800f046a1f44161944d169e1d2489d8bb68027041406b801305b20a5a009c10501ae01e404b80e9008a01045dd86ff0432246c48e8bbd1b3606f4407853f0a86212c0098bb717ca2fec457948b01e215e49fd401385ae115c5dd8bbd020a08cc10c8097037a150c0748d9b102e202c06b80c700f2011402086ff073e246c48e8bb3070a03bc9e881df03ca04b40948013169e1c4c117854b00463f52077c23317660e1422b810500f2025c074804500820e7c48d891d01de0ed401d810b0e2608bc011908081af025c08280e9008a010416f8bbb0dfe08cc1cf82191236247406b8bbd034e169c0de81e3013e2ecc29f854327a203bc0788457070a0ed401d810b001e08d411787c707aa3f52078c0e904662ef46cd880f0ff60e7c48d891d1af22edc417856f17c903be04b80e281b30cac09840d797761bfc082821909fe069c40b81e10051031608282ad010603a45dd86ff04de069c40681e10ebe0b6c08282ad01064d5401d403397761bfc0828233073e246c48e814b018a2ef40198bbf015e0ab4041803b09a6069c038c0710c6902be119810501ae08740918bb70e2a551c3108b4f101e04d43fd845d0832326c5dc80af007500ce0628bbd020a08cc1cf82191236160403382ad01ae08740918bb70e2a551c31093fb1ac22d3c40788110b36167409a87fb105a117c22e90f50066150c01d841d0e2d0316082823302c6058430b82ad00ce2efa035c10504324b0c43284f917762efc25d861704d619cc1f74029822a03141cf80e905ca2edc097863d020a08645dd92c3101e1fec48d891d00520dec22f86cf0c4a189c5508d610a3a15e49fc402985be2c442dc80c107ea036413c806b005103661cf80e905ca2edc097810504322eec961880f0ff6202c3ac879d05be2d3c23c92f70c52485430480a1013e4f1c16280f10bc646b401d80d902ae10fc077844502322efa06cc39f17761bfc48d891d020a01141db8721001e03643c987d1177e0a641c085310be90b96074810504320b940528bb3018a0e1423f818885cb485489d8b4e80274854392944900261de216fcbbb1aaa041216ec2ad05b7134c01d42d98656020c15642d787ea04520deca5f25861b3c0de42c7a4c6019c0db42c19ade0ae6106823387b60312106c3db01b3006c06682970656139c106862d0c2e2164190847f0766045411985b10792036425486c70dc5033630b80cc854b0ed41a5428581061bfc31a40fb850a03ea105c93d1ffd02d610580b481670c3c059429d8a4e17c214bc01b12b509ae2eb91d481bb006c06e41cb829607ba084c1eb0395) (q (ReplayFast.packedGroup 6 0x24c048d2dd0122062c0b08abe8123081c269927525a6203404880da8127053c119839f04ca023c09a8079027a051c30084d1022203240418f1d00623a9a047c5cf045e023c3db87b310261dfc12e827d24ea0392013c0270226001408780f705a204f2013c17725ba009c5e68a4501262afa0bbc16102760954958810f0315058696e937f195a2ad2058c397048e0354656827e815704fc05580b901610546005814f04660e7c132801b057a054c0188fd104ce3a620a7c23300ee0594079c039018316e406091f4812b0c7c122407781c646b407982ab012a01dc0308033053e14da03bc233076e0dec13d80ff02ce01dc06a82470292442ca63918f22020ce20a4c01b029103ce13d80ff02ce006c32b80f31a7a052600280eb128103ce11983b722ca09ec14f860f043903c614480eb81aa025c2c0827e815304fc05480b922b103a6043801281cf0c5c03c40e5827a0b4c07b40e1955a3654279403da5ba062a00ec18905460bcc1508243048a09dc0fc801d007a0cba04accb1012902d61888a428083160402040af860603849694025804a1d92056c01b1c0a3e9403d8f2c812b005c8eb407b831209942978ad680e30ad43968737235220a4a2485f305760aa403d405999be03aa024cb4115da2e9c699819e804b0c6469e818302f61b4c30782fe801f2a3c004cd5501a500160748005001e02bc08984cf004a04cc119839f00920a5c1818008809304ec08984cf010e009409980f101ce053c37d83ff00e2566a012c097085e328c0724009800a04ec43880e5001e02bc043831d02c205c40048730801f04ec0028219010e02540a480e50013028c13d8156800b04ec043813b0b060a0400480050312003c6518a16801f04ec2c18281112a224c10c815109aa01743e08007101a0094970809f0b3a166c28f877f061a553c0e08a150bfa1db2004c0390b06001409d8219001208cc1c286c70772037402c813b0092003c95d4049901a1f8c1f8800f899e29b2004c0050276086400780f314e6025c004804914920d945384009914e160c09d934b000a086437f839f016a29bc25f8c21004a468cacd9593101620340f0809f01420024366859d0b361ffc3f184a309420fcc29080ac81e7025413d8a3c801f04ec119800f0fee116a007c13b000a0e7c00784bb09aa133c07980dd14d903ce06085b90036084c0e7400f8b064d2c10c86ff257600948d1959b2b2620340f1809f01420024367859d0b361dfc3f180f307e60fc429080ad077212e423040058b0604ec043813b000a135c656800e800b08cc01c800502760a044f7888f073e0fd410c86ff257600948d195932b36203c40686cf0b3a166c0f1809f014200243fd87e307e60fc429083b9015a1b1c1bd838508c227f209dc1a302ee061407487cb0322168409d827b0355068e0c280e90dfe160c11384cf0506075c04a813b2a9e068c300854109ee1b34406881f0d290a0e04b842f194604ea120c3410311073e11581ce845b4ac408941dda666044a0e3c21926a6366a007c6ff04324aecac98dcf010e468c407880b101a205c99b86cf0d9a167c2ce859b2b361e943ff877f0fc607840f1809f014200241f883f306ae0e9c29080f3015a12841e38f9b0fc21c8c0e0876b05220ba400785e4815b0d5c05683c71f3646f439187bd0ed610941b840f3845a0982056c0ad0f7a0dc421184212445003e29083a706ae071c0e08261045a0b8400781dd078e1f748de881d0f7a0a741cc80f283bb1284056883d0539071e3f08845078e0a7425041c18efa090413040d183ba1754a724031a8a200c45ba40858b060352015c08517b604e40158067157900ae09a8013027202145ed828f10f620444168883163220343f184d501a22f1401581c10772465a0e0c5b90182004c00d82130456414a015c135002602145ed828f10f62044416888316322f2c0688bc50b72030440687e309aa00ac0c7801b00ee4e841f983f1175e0d8c1dc86c707660e148b781c7038216bc61340d1826a004c0428bdb051e21ec408882d00561162042c085157a02d606e92ea810b004c5e58139010a04d414784cf09fa20443a1880d0fc61bfc249892b01a2159c05a86350f96160c04f80a1004204342cd8f9b07e109fe4a58a2514f909f60638083025109d60538f9881bb059419580dd003600446d540dd9882037491a4145828a122a137c113180e4e540e8426b82861604092426784ce020c50285810265099e0eb85810309012e025811284b309940c4423f88ea0622065c3db019508f61ed829282270f6c089423587b60a32047c3db011d08be1ed823e84570f6c141422387b609fa10ec3db04f9084e1ed8266840f0f6c25741e587b60bea0efc3db18fd03561ed80d4838b0f6c37741c387b62bba0dec3db109106ce1ed8b76835f0f6c5b9418987b608f20c2c3db044505f61ed821282c70f6c554416187b628ba0adc3db1745055e1ed8a1282ab0f6c5e1414f87b629e20a3c3db0365050e1ed8184827b0f6c55d413587b62f5a099c3db140104b61ed8b3c82530f6c0aa411b87b6053a08bc3db028d04561ed814282170f6c09e410987b62c22082c3db1515040e1ed8ad881ef0f6c54c40f187b622aa077c3db15f103b61ed8c1a81cf0f6c45640e587b6290206bc3db15c5034e1ed8aea818f0f6c57440c587b6) (ReplayFast.packedGroup 6 0xc5c186816280c70c7414b403b803613a401d806e80ab51d401dc74b2b0900a602c847f007600a40638143055a24ec13d81048053016401d848100aa072c014827b03ee20041564029873e016423f803b09020154014838507ea006caa38d5510221d0c1568d3d010e160c77c8ea51e362d2406740298396115c13d8063258612dc40591fd0fca00a45438d55025500a60148d5500e62a32014c1f704d62994a8c823900520602039c4571aaa30bc9a09133272629fa031c1050226031c08181430f36202c8fe87e514ca546413993010472058c2a7802903b2003a02ac27b00a900ee240803b000900a600d8735063a00a201dc20f08fe016413d93930076018c039808d021e0254049816b168235540cf409584f60234269827d0126081c0219275062e348a049c3190036016a039c47f041e09ec9c9803b00c61bec039810f09a6216c40787530412024c322811a8127134c9c9827b012619140f84093a726083c6aa8801036101ce9c9811300a635540e48319026100ee107847f061605c403986fb0f2e359401d4073811a043c2698072811b044c0298d55037501ce0b8830b03521d743af87a5101a13ec36486ff262e04b2031c073021e018c585815b1aaa0812039c11300a635540da40638df6134c42d880f0ea60824322821080b719d439a924703d2226a02ac9ef0266355409d4037806e04ea015d46b0f05004e015805900260154025c04d000900ae01c8059031208cc04680c0802701641198093097646b4015863d128e001401b804b00b6021c009928700260c0c06883130d0e10ba02dc233073e006c6f88f1b1d4a3bc4290807a809700140f2804b085e4a1c13482d106060344343858300b500ae02c81890056463c01c402b8976018c11c802a80c7016404981e5250e013418187d9000900ae04984e50976016402680050fb20c0c943825f005634ac3c04059aa9e0164a8b86d3064a018c3ec954f0442024c04a8099013a074c0e681f90916142c233807328ad02b61da8dde813b08840f9818304f616fa04cc095064a018c3ec954f0132051442b4099812a545c36b832500c61f64aa7822103a607340fc848b056a0aa4285838b08ce10041d4823d0a35025619280630992048405d803880c70594a8b91d70dae018c11540938466328c06e80f303110216119918f246a0302026c037009a024c0428660812700dc0268093012a0624119839f04ca006c0098d3d010e160c75283b30c123be204ac1890466025406e80f2812b00dc0269547101a1dfc37f814b04e2062404a867f013a004c0f28b950b3209e411c8260812b03a401b4093806e0134aa388110e8612340094085806e013437f814b04e20624119848b0f564e4c04986b901820ee46b880850c5d024e37f82710b4e03c49fd40918c6614f2026c14b009a04d4048854903790246026813502261bec01b81890466004c04384cf0f36169c0a0880d02aa04f43f180c101ba0ee40f283f0809b052c245811d272606ca01bc233006e051c02684c5025101360898269041a045a01bc14b012200dc245814b2726091c08e403784660834048803704d2052c96e811d0606092c6ca804c811b0624119918f0b7215c491a80bf1032174404a4037812202340a58093006e0752049c09125b20742048c1b7012202340c5814b04e2122c0c482330572036c268858127f61fcc0ed81fd0b72060c04a8387065d0246046818b046611fc09c81b7272606640ec80d901b5023637f8233032a06dc0879275101e1d4c0b580db011a11fc09c820927260662046c14b041a122a01ec03d0106053401e808d252e004a01ec03d010e0ab2045c13b01064b744fa404180363f8c796401f829e08cc1cf8265003600540058041003e02447e8808b00610246005814f002a010400f8233073e099428e80910126349c03d80310cee0ad473240938122053c00a800b008208cc7e2808b07d61474005839f02e637341d98fca812300540a7800b0082007c119839f04ca022c01883b51f95022e0a780150016010401382970296054c0458288808308cc132801b1dc23a64a2881b91daa0ed476d402d80360f3a013c14f04660e7c132801b004e00b4020801500160244049811701063b840df8e98812708b40338146812301042e7813d01a64e5c3db881303b90106020813d0626034a020c31101cd00b60138287046600b455682430082251c35188c70e4e063c196864b011e0aa408f958709d2065c0ac819a811f365415b816709da0bd415084810db200fa020c027005a2ab46ca824f0b9e0a1c0a7822901c20d8400e82ed2b0e09dc27481970f52037c15b825b010617ec00380c2805b009c00a804102a200b4045c0ab04910106013800b002a0a1c0a78233073e09940a58947031e192c0208ee31fa6007c01840418036190c28f807b1fa2010474c402d804e002c00a814f04660e7c00d82290162054431e8249056a1ea413b80990a3e01ec7d6402784660e7c18182a7055e02a40138231005a18f4299808b25ba0244047804d06fa2afa048cbcd058e2ad2047c5810c0602b2045c113000a08d404582d12562016a045c079027a022c23e402d804e08c415380a906060a1c05886a3005a08e4048808f026a180403c4091805a0c0c0484027854e02a415782b106060a1c1198027029614cc351802d0472)))) (q (q (ReplayFast.packedGroup 6 0xc2c96984bb019900f601c8037007a016448f813b02ae285c10c858100a619941868c66807b00e401e813b02ae285c65689ee807b00f41198947008d00f631e8018807300f40a58037008201140268303193200e41858a8e808b0b04022404d82960134020c0190082011a026c2c1007a052caa7805300d22a3a01ec037005a08cc00186570bf633540294037807a00dc585403d8212087c00d804d161a0a5c30b803d060619ccaa284bb09c64b4c540404d9602042410f863d0061012e4a38232807b00f41118a80807b0a5c181803d043d011e0168b4080730a5c11f8040806b06240968041007200d423a80af151901061208039008200dc50a8b1919462a3402980830281010604b803900a600dc0968a1500822a3201bc0190311008600c8039005a2c6c02284c5142e198496e82d315fa0c444a48a8e8033006401680390432014c0108a8f00b2247c50b83252a2e04c436a86d315fa26dc1658cab27262c3445d8b39181e0aac154892116760de48514021807200b400c80452a8e20443a1880d0ebe23a4475808309a6219c0d383ff25a60444087810d013e02841818a17004225b200ccc9d000a0c9c92381eb194600e400d801905aa014c01b8a7f01de010608784d305090066193924703d6327437d80390202038c036801902622bca01fc00301c500f6084818d160d00e60d2802d03ce006c11181f703123274193813b248e07ac0298795021e203c3a9820903e200de16785bb093900b600d802d022a16040c4803700b20c94872830d043e009601282a900fd00de08a816b03ed00b6016812d164a00c6119839f0b02086426a817f0aa221ec043805d25c2001c2cd859d101a027c186851f0a9a1dfc0e08828805b0624018802d006b048c02c8166805b00c40168157064a016407182d501de0b8c24e8109061a0aac506403180ce2a34082802d8432014c30084d1023100a610c8215027500861cf80fc803b000c119401380360054005802d1dc1000e0098029031200d401b8027000600c40a78021073e08a400e804d06c2022c01f401d8312009c143814f0c7a00e401e8303155a007415b40399d9e3a5c769851f00f500de16080210052012a018c029031200d414380210062185c01b82b1091601041c582ab0a12214c0ef80390dfe096c04285a7046d00c601a80290562010455682ab2b0e0624013814f0061004e0148189029e004c01482b50312053c00d82af008e009c6d58277004200a411487a8808f008400d8297096a0ecc07a40218042057c0ae802903120a1c46386a3023e1ba40ac40398b9e0624042823727f6077a010c02124be011c369889b005200e40c440478052121401082b103120a1c92f84ed055605bc01c4041807a00ee0c4814f003e3b02010c02924be062401a8287003600ec0448303056e12d4010824d048a090c150835d0a790086014808906060adc175814b00360e7c046825b00820ed405688c90042011a046c02906060adc1758189029e0a92044c03b0052062401a814f02960e7c01e803f003e0c8401cc085007100fe00d803f000500ee0148189006a0a1c0a784850296006c1cf818f004e000c01d803d007f3b4c7678e970042148c768403b919a09e41818aad0486023a018c01b09d2065c76690af04b600f2010c18904ca01ec0188021014d00d60148189029e004a014c035063200d40368225069e0224014803b02ba0234acf834d0dd207d40c383b3007d0236154803b806a01b4112834f0dae1b4c15b925f119a0bac17f8251045500a6044803500da094c01480590075022615a806d044a0d3c369878d00690206002808105aa0b3407b816d1aaa29fa040ca8d02d23554063406d8052122c01a8319006a018c014805900da020401dc27b0075020601a802910fa01b407d870d069e245442c81e905fa1e8415491ad089501b601a870d069e07a40f682ab2b3e0bf436f827b0e9608aa01ac035057201b464e803480fb031c13e815b025a1a5c0764051841e020c05181ad0eba1d7c028880d10b6056a036c029091500d602c8035090a081c040807d01a6045c089804f01060c2c036407d805200d42428081040e0e7c0468093042e067c07c81fb03a21e54310830b02e2203c6ac928b0ff601f40448107021a33042b68127001a117c101800a8127355404181a703c2029404a808500a6024c586409584de2e64049c30b1ab1023602c827b001d020602c80750b0202040468aa703aa332c10c805327f6021456a408d8b021344046821926fe001c3008aaa811b13440c081690cca0c3430085c28103160418b820f195a3c4c34e81b50c02081203ac11300e64e2c406881f00ce04a4059817c80e7058c06381430cca0c3443740358052016424580fb03de09ec01a800f09a601cc022811700ea001402783370146020c097830b056501ce034830b03f63554586400f801e0492034c6ff09a649d49698005101a07ec08793c0806b09ec0f7933309a220343bf80350fe601a4037c16b0302355454040698196058c18b8262806b07bc999880d0efe1d7c40591fd101e1fec40b84d10e1a16042c2857b000a01a403785fb0bfe1a3c329878f0c3606bc039826b02c6035c08280350476117c9b380a304da05e412e8081016d01ce9c0810f2526032a034c5810cca1a240b1806902f901be7a1937d0b02) (ReplayFast.packedGroup 5 0xad42fd825900a609c401389190cde12ec16480d501d6001c13f400580060964029801b046600d400e80050022007c01b8d950027437c64a825b04350016001825900360074013800501aa03ac123827f057e00c46b8400584b2014c00d8233006a365402880050055000e001801d01c5000e119801b006a0a5c12c80190006014c01386572452168c02382b50c26087491a8039000b0ebc0018013000a00ee88480648027004c4a08a26805704fc01d829f009a1fac02b804101220122010c265004100660158018801f09940074027804e0062029c14f003101460558018809f0994040400d84ca0032000c2650001007e00f8018809b1e0c00c40498a6e0062023c501003101161328b88808302e400c403d84ca4fa201dc0bd003100de1238017072d00d60018189054e02a415882af0cae059c0a78005006a0524071403598a20a2407140218296062401080fc8053491c25a94d4802f005c0c983d90466000c0418035006e041c14281931a7a005c11980830036064c033806b09ae00a42778dec8053019c041806b032201e4014800304f6006400081c7245631f40e1402980063c4200bc017005206241198003010601dc1578003006f059c01b403984260eda00bc029007208cc0018083052e005c0c4819300ee00ec10d8c5102ce02d200bc1930036020c1198039005204dc36284bb052e06240018107002e00ec10d8311050a04d200bc017286d00a6193803900361b1425d87090d7e12d443482970e6a08cc001808303260d3c13d81eb00320b3c014821b186e01f201cc2330006020c00d8193056a00e413d800d18a2442c158820b01c6019412b8940807308cc00182b502ce020c0c48077006f31440024035832634f2016c27b003100a607f9439253a0ada010c189001b000464e8004800300144a380190002000c0b3891f020e0034010811309a601d408b804f06160142010c0d300e6044a006c00302ce48741128319005100060108019001a006c1cf80030b02059c6aa80e31fce39d4000807122e50036112800302ce478490e8d55001a00a61a782a90699008601080190052000c0b3891f23c20ad40248d55001e00341858a0c805335540fd40218042000c48f806e8043332c00cc189006a00e40108189003200b40148683193200dc26c823319b6015427483170006438201bc02d020a160411980030cae014c2fd84d1000d008600c802d0402062200cc0390312006402280631932080437f81e7151e285c041805309a6043c31a40198032008201ac319006d008601a8020807300dc0c440218042011a01bc039006e00f464e8ca3003604ec0ab89ef0082)) (q (ReplayFast.packedGroup 4 0xc340be400981c60b5400480170b02003c08d401780060684166849d03f60aa41858064802720042c0809a8023000c00d801d000200b40068005042a0714ac881170b12042a007c0030012127418b80128013038c15882a7055e09d40a9810f00110036001802d0466003410a800f033e04a42d08880801f000c071802d0cae48a4658870d03fe0ac415a82ab00ca250401d8175000f095c01e820a800b001c07140018006007401680010466000c00680170036038c6aa800f19460c9c06382d5000a03da007c003002e00346aa839f00360044007801f0046009449d8027061a01aa013c01f01890096021830d02b5008e00a90e500163f2c00c8022803f0094001401981c601947e582a905764122007c00301c6052c00780c7009e0b540b180f7061a1274009c2a900c9004600180e3064a0c6415882a7055e003c063807304ea054c004c05f1ce638340178e76800f0afc15a89408003000c00b801d005a195c91482c119621c34aa7823301f617ec00081ff0012355466a8163055605d2002c02905561272001c003003a096400d8233006a487448f8167000a0ad407f82a9000e492c0718013003d001e001801d123e096401380e2800b012c001c233007e000c1198259006a014c00282ab000e004430a803700c2012401940078556) (q (ReplayFast.packedGroup 2 0xb400d801d000200241608ca30006327409d8709064e016c0058005000e03fc15a8eaf008a1afa003c065000e00ea005c23302d208141cf830b002a43940058fcb00320672004c003005a00740008009027635ac01040098006006c00e8001005a003410a800500220e7c004826b064a007c0098023022e) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34358 : (runProg 6 (evenMask 217) (s34358,get4 s34358 0) p34358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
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
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z7430 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4918,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2010 104),(R Z5815 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2977,(R Z6744 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u22 Z259 22),Z4028,(R Z7643 u92 92),(R u22 Z259 22)⟩,⟨(R u88 Z1218 88),Z5090,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2277,Z6086,Z2277,Z2277⟩,⟨Z3175,(R Z6883 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),Z4460,Z7742,(R u65 Z450 65)⟩,⟨Z1499,(R Z5445 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6328,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R Z7013 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4744 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z5655,Z1788,Z1788⟩,⟨(R u22 Z2768 22),Z6572,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3533,Z7146,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,Z7451,(R u1 Z37 1)⟩,⟨(R u79 Z787 79),(R Z4984 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2089,Z5882,Z2089,Z2089⟩,⟨(R u63 Z3024 63),(R Z6791 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4088 u102 102),(R Z7676 u92 92),(R u15 Z305 15)⟩,⟨(R u90 Z1267 90),Z5128,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2318 u47 47),(R Z6122 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3209,(R Z6928 u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u90 Z491 90),Z4524,Z7764,(R u90 Z491 90)⟩,⟨(R u90 Z1533 90),Z5471,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2544 49),(R Z6430 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z7053 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z690,Z4801,Z690,Z690⟩,⟨Z1821,Z5701,Z1821,Z1821⟩,⟨(R u63 Z2815 63),Z6628,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3582,Z7168,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z146,Z3847,(R (R Z7575 u92 92) u116 116),Z146⟩,⟨Z1049,Z5009,Z1049,Z1049⟩,⟨Z2144,(R (R Z5984 u68 68) u92 92),Z2144,Z2144⟩,⟨Z3082,(R (R Z6827 u68 68) u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z346 79),Z4160,Z7693,(R u79 Z346 79)⟩,⟨Z1364,(R Z5148 u102 102),Z1364,Z1364⟩,⟨(R u48 Z2351 48),Z6164,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3226,(R Z6971 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4596 u102 102) u106 106),(R Z7805 u116 116),(R u79 Z551 79)⟩,⟨Z1606,Z5508,Z1606,Z1606⟩,⟨Z2653,(R (R Z6473 u44 44) u92 92),Z2653,Z2653⟩,⟨Z3394,Z7101,Z3394,Z3394⟩⟩,⟨⟨Z712,Z4847,Z712,Z712⟩,⟨Z1886,(R Z5725 u106 106),Z1886,Z1886⟩,⟨Z2870,(R Z6684 u44 44),Z2870,Z2870⟩,⟨Z3635,(R (R Z7339 u83 83) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R Z7609 u116 116),(R u1 Z213 1)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z5034,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨(R Z2215 u47 47),Z6030,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 Z3126 63),(R Z6847 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z406,Z4348,(R Z7723 u44 44),Z406⟩,⟨Z1452,(R Z5177 u106 106),Z1452,Z1452⟩,⟨Z2368,(R (R Z6276 u44 44) u83 83),Z2368,Z2368⟩,⟨(R u127 Z3255 127),Z6990,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4672 u106 106),(R Z7837 u116 116),(R (R Z612 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5619 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6524 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3455,(R Z7123 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z732 15),(R Z4886 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1932,(R Z5759 u102 102),Z1932,Z1932⟩,⟨(R u49 Z2930 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3670,(R Z7368 u83 83),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7434,(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z4954,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2066 104),Z5837,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2988 u26 26),(R (R (R Z6767 u68 68) u83 83) u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u22 Z264 22),Z4045,(R Z7648 u92 92),(R u22 Z264 22)⟩,⟨(R u88 Z1228 88),(R Z5095 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6092 u116 116),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3186,Z6893,Z3186,Z3186⟩⟩,⟨⟨Z460,(R Z4480 u102 102),Z7746,Z460⟩,⟨Z1504,Z5451,Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R Z6340 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R Z7024 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4753,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1798,Z5662,Z1798,Z1798⟩,⟨(R u22 Z2773 22),Z6588,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3542,Z7150,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z7465 u116 116),(R u1 Z44 1)⟩,⟨(R Z810 u112 112),(R Z4993 u102 102),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2099,(R Z5954 u68 68),Z2099,Z2099⟩,⟨(R u63 Z3037 63),(R Z6808 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4104,(R (R Z7680 u44 44) u92 92),(R u15 Z315 15)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5135,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2328,Z6130,Z2328,Z2328⟩,⟨Z3213,Z6933,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z513 15),Z4544,Z7768,(R u15 Z513 15)⟩,⟨Z1542,Z5482,Z1542,Z1542⟩,⟨Z2594,Z6442,Z2594,Z2594⟩,⟨Z3335,(R Z7062 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z694,Z4811,Z694,Z694⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5708 u102 102),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2834 127),(R Z6662 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3593,Z7172,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z159,Z3858,(R Z7583 u44 44),Z159⟩,⟨Z1069,Z5015,Z1069,Z1069⟩,⟨Z2154,(R Z5992 u68 68),Z2154,Z2154⟩,⟨(R Z3094 u44 44),(R Z6831 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z364,Z4180,(R Z7702 u116 116),Z364⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5158 u102 102) u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2355,(R Z6242 u83 83),Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R Z6976 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z562,(R Z4616 u102 102),(R (R Z7809 u44 44) u116 116),Z562⟩,⟨(R Z1630 u24 24),Z5596,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2669 u20 20),(R Z6480 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3410,Z7106,Z3410,Z3410⟩⟩,⟨⟨Z716,Z4851,Z716,Z716⟩,⟨Z1911,(R Z5735 u106 106),Z1911,Z1911⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6692 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3642,(R Z7345 u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3922,Z7629,(R u65 Z227 65)⟩,⟨Z1142,(R Z5039 u106 106),Z1142,Z1142⟩,⟨Z2223,Z6052,Z2223,Z2223⟩,⟨(R u63 Z3137 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4365,(R Z7727 u116 116),(R u1 Z415 1)⟩,⟨Z1470,Z5190,Z1470,Z1470⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6286 u83 83),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),Z6995,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4692,(R Z7841 u116 116),(R (R Z616 u68 68) u92 92)⟩,⟨Z1730,Z5631,Z1730,Z1730⟩,⟨(R u113 Z2738 113),Z6532,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3462,Z7127,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z742 79),Z4901,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1942,(R Z5772 u106 106),Z1942,Z1942⟩,⟨(R u113 Z2943 113),(R Z6723 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3684,(R Z7393 u83 83),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7442,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4959 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5846 u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2992,(R (R Z6781 u68 68) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z275,Z4052,(R Z7656 u92 92),Z275⟩,⟨Z1254,Z5115,Z1254,Z1254⟩,⟨(R (R Z2294 u106 106) u112 112),Z6098,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3196,(R Z6898 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z477,Z4496,(R Z7756 u116 116),Z477⟩,⟨(R u22 Z1514 22),(R Z5455 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2531 113),(R Z6401 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3316 u112 112),(R Z7029 u44 44),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z669,Z4758,Z669,Z669⟩,⟨Z1808,(R (R Z5673 u102 102) u106 106),Z1808,Z1808⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z6610 u44 44),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3559,(R Z7160 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R Z7481 u44 44),(R u1 Z91 1)⟩,⟨Z937,Z5000,Z937,Z937⟩,⟨(R Z2130 u106 106),(R (R Z5966 u68 68) u83 83),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4116,(R Z7684 u92 92),(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5139 u102 102),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2342,Z6146,Z2342,Z2342⟩,⟨Z3218,(R Z6943 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z524 15),(R Z4556 u102 102),(R Z7787 u44 44),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5489 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2606 49),(R Z6453 u92 92),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3353,(R Z7070 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z702,(R Z4829 u102 102),Z702,Z702⟩,⟨Z1846,Z5716,Z1846,Z1846⟩,⟨(R u127 Z2846 127),Z6669,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,(R (R Z7302 u44 44) u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3864,Z7588,(R Z165 u20 20)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5022 u102 102) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2158 u44 44),(R (R Z6012 u44 44) u68 68),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3118 u116 116),(R (R Z6836 u68 68) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4324,Z7708,(R (R Z377 u24 24) u40 40)⟩,⟨Z1400,(R Z5163 u102 102),Z1400,Z1400⟩,⟨(R u48 Z2360 48),(R Z6250 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6980 u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z576,Z4632,Z7813,Z576⟩,⟨Z1659,Z5600,Z1659,Z1659⟩,⟨(R Z2673 u20 20),(R Z6490 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3420,(R Z7112 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z720,Z4857,Z720,Z720⟩,⟨(R Z1918 u102 102),Z5744,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6702 u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3651,(R Z7351 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3992,(R Z7633 u92 92),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),Z5045,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,Z6058,Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R Z6873 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4424,(R Z7731 u116 116),(R u1 Z426 1)⟩,⟨Z1482,Z5432,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6301 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z6999,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4724,(R Z7845 u44 44),(R u15 Z621 15)⟩,⟨Z1736,(R Z5637 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2745 113),Z6548,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,(R Z7132 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z746 79),Z4908,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1948 u40 40),(R (R Z5796 u102 102) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6729 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3701,Z7413,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,Z7447,(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4979,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6785 u68 68),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z4072,(R (R Z7664 u92 92) u116 116),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R Z1260 u26 26),Z5124,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2303,Z6110,Z2303,Z2303⟩,⟨Z3200,(R Z6921 u83 83),Z3200,Z3200⟩⟩,⟨⟨(R Z483 u26 26),Z4516,(R (R Z7760 u44 44) u116 116),(R Z483 u26 26)⟩,⟨(R u90 Z1527 90),Z5462,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2537 113),Z6409,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7033,Z3320,Z3320⟩⟩,⟨⟨Z682,Z4765,Z682,Z682⟩,⟨Z1813,Z5686,Z1813,Z1813⟩,⟨Z2806,(R Z6618 u116 116),Z2806,Z2806⟩,⟨Z3575,(R (R Z7164 u44 44) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R Z7567 u92 92),(R u1 Z104 1)⟩,⟨Z1023,Z5004,Z1023,Z1023⟩,⟨Z2135,(R Z5978 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R (R Z6823 u68 68) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4144,Z7688,(R u79 Z340 79)⟩,⟨Z1341,Z5143,Z1341,Z1341⟩,⟨Z2347,Z6156,Z2347,Z2347⟩,⟨Z3222,Z6967,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z543 79),Z4580,Z7793,(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5498,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6462 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,(R Z7077 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z707,Z4837,Z707,Z707⟩,⟨Z1871,(R Z5720 u102 102),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6676 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,(R Z7331 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3874,Z7593,(R u1 Z200 1)⟩,⟨(R u22 Z1086 22),(R Z5027 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2204,(R Z6022 u68 68),Z2204,Z2204⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6842 u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4340,Z7719,(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5169,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u48 Z2364 48),(R Z6260 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3251 127),Z6986,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4652 u106 106),Z7817,(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5608 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6514 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3439,(R Z7116 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z726 15),(R Z4870 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,Z5751,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6710,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3663,(R (R Z7357 u44 44) u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u22 Z250 22),Z4012,(R Z7639 u92 92),(R u22 Z250 22)⟩,⟨(R Z1181 u83 83),Z5054,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2238,Z6078,Z2238,Z2238⟩,⟨(R u127 Z3163 127),(R Z6879 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4440,(R Z7736 u44 44),(R u65 Z441 65)⟩,⟨Z1494,Z5440,Z1494,Z1494⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6310,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 Z3269 63),Z7007,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4736,(R Z7850 u116 116),(R u15 Z632 15)⟩,⟨(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),Z5651,(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114)⟩,⟨(R u22 Z2757 22),(R Z6560 u116 116),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3505,Z7136,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z750 79),(R Z4912 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z5801 u102 102) u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2961,(R Z6737 u68 68),Z2961,Z2961⟩,⟨Z3718,(R Z7424 u92 92),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R (R Z7431 u92 92) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4919,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,(R Z5816 u102 102),Z2029,Z2029⟩,⟨Z2982,(R (R Z6745 u68 68) u116 116),Z2982,Z2982⟩⟩,⟨⟨(R u22 Z261 22),Z4032,(R Z7644 u92 92),(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5091,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2278,Z6088,Z2278,Z2278⟩,⟨Z3177,(R Z6889 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),Z4468,(R Z7743 u44 44),(R u65 Z452 65)⟩,⟨Z1500,Z5446,Z1500,Z1500⟩,⟨(R u49 Z2511 49),(R Z6330 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7014,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4748,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,(R Z5656 u106 106),Z1789,Z1789⟩,⟨(R u22 Z2769 22),Z6580,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3536,(R Z7147 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,Z7452,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z4988,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2090,Z5922,Z2090,Z2090⟩,⟨(R u63 Z3025 63),(R Z6792 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4092,(R Z7677 u92 92),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),(R Z5129 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2319 u47 47),(R Z6124 u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3210,(R (R Z6929 u83 83) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u90 Z497 90),(R Z4528 u106 106),Z7765,(R u90 Z497 90)⟩,⟨Z1536,(R (R Z5474 u102 102) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z6436,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R (R Z7056 u83 83) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z691,Z4802,Z691,Z691⟩,⟨Z1822,Z5705,Z1822,Z1822⟩,⟨(R u63 Z2820 63),(R Z6654 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3585,Z7169,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z148,Z3848,(R Z7576 u92 92),Z148⟩,⟨Z1063,Z5010,Z1063,Z1063⟩,⟨Z2145,(R Z5986 u68 68),Z2145,Z2145⟩,⟨Z3086,(R (R Z6828 u68 68) u92 92),Z3086,Z3086⟩⟩,⟨⟨Z349,(R Z4164 u106 106),(R Z7694 u116 116),Z349⟩,⟨Z1366,Z5152,Z1366,Z1366⟩,⟨(R u48 Z2352 48),Z6166,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3227,(R Z6972 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z555 79),(R Z4600 u102 102),Z7806,(R u79 Z555 79)⟩,⟨Z1618,Z5587,Z1618,Z1618⟩,⟨Z2658,(R (R Z6474 u44 44) u92 92),Z2658,Z2658⟩,⟨Z3395,Z7103,Z3395,Z3395⟩⟩,⟨⟨Z713,Z4848,Z713,Z713⟩,⟨Z1894,Z5729,Z1894,Z1894⟩,⟨(R Z2880 u40 40),(R Z6686 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3637,(R (R Z7341 u83 83) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,Z7611,(R u65 Z221 65)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z5035,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2217,Z6032,Z2217,Z2217⟩,⟨(R u63 Z3127 63),(R (R Z6851 u44 44) u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4352,(R (R Z7724 u44 44) u116 116),(R u1 Z408 1)⟩,⟨Z1465,Z5180,Z1465,Z1465⟩,⟨Z2384,(R Z6280 u83 83),Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z6991,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z613 u68 68),Z4676,Z7838,(R Z613 u68 68)⟩,⟨Z1712,(R Z5623 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6526,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3456,Z7124,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),(R Z4887 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1933,(R Z5760 u102 102),Z1933,Z1933⟩,⟨(R u49 Z2932 49),(R Z6720 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3672,(R Z7386 u83 83),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,Z7438,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4955,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2075 104),(R Z5838 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2989 u26 26),(R (R Z6768 u68 68) u83 83),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u22 Z266 22),Z4047,(R (R Z7649 u92 92) u116 116),(R u22 Z266 22)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5099,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6093,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3188,Z6895,Z3188,Z3188⟩⟩,⟨⟨Z463,Z4484,Z7747,Z463⟩,⟨(R u22 Z1508 22),Z5452,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2522 49),Z6342,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3295 127),Z7026,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4755,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,(R Z5665 u106 106),Z1799,Z1799⟩,⟨Z2774,(R Z6592 u116 116),Z2774,Z2774⟩,⟨Z3543,Z7151,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R Z7476 u116 116),Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4995 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2102,(R Z5956 u68 68),Z2102,Z2102⟩,⟨(R u127 Z3045 127),(R (R Z6813 u44 44) u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4109,(R (R Z7681 u44 44) u92 92),(R u15 Z317 15)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5136,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2329,Z6132,Z2329,Z2329⟩,⟨Z3214,(R Z6934 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z517 15),Z4545,(R Z7773 u116 116),(R u15 Z517 15)⟩,⟨(R u90 Z1545 90),Z5483,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2595 49),Z6444,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3341,(R Z7064 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z695,Z4812,Z695,Z695⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5710 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2837 127),(R Z6664 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3595,(R (R Z7295 u83 83) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3860,Z7584,(R Z162 u20 20)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5018,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2155,(R Z6000 u68 68),Z2155,Z2155⟩,⟨(R Z3096 u44 44),(R Z6833 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4184,Z7703,(R Z374 u24 24)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5159 u102 102),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2357,(R Z6244 u83 83),Z2357,Z2357⟩,⟨(R u63 Z3234 63),(R (R Z6977 u44 44) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z565,(R Z4620 u102 102),(R Z7810 u44 44),Z565⟩,⟨(R Z1631 u24 24),Z5597,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2670 u20 20),(R (R Z6482 u92 92) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3412,(R Z7107 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z717,(R Z4852 u106 106),Z717,Z717⟩,⟨Z1912,(R Z5736 u106 106),Z1912,Z1912⟩,⟨(R (R Z2885 u24 24) u40 40),Z6694,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3644,(R (R Z7348 u44 44) u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3926,(R Z7630 u116 116),(R u65 Z232 65)⟩,⟨Z1148,(R Z5040 u106 106),Z1148,Z1148⟩,⟨Z2224,(R Z6053 u92 92),Z2224,Z2224⟩,⟨(R u63 Z3138 63),(R Z6861 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4367,Z7728,(R u1 Z421 1)⟩,⟨Z1471,Z5191,Z1471,Z1471⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6288 u83 83),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3260 127),(R Z6996 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4700,Z7842,(R (R Z617 u68 68) u92 92)⟩,⟨Z1733,(R Z5633 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2739 113),Z6538,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3463,Z7128,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),Z4902,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1943,Z5786,Z1943,Z1943⟩,⟨(R u113 Z2946 113),(R (R Z6726 u44 44) u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3686,(R Z7394 u83 83),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7443,(R u65 Z25 65)⟩,⟨(R u15 Z764 15),Z4963,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5850 u106 106),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u90 Z2995 90),(R Z6782 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z4061,(R (R Z7657 u92 92) u116 116),(R (R Z294 u66 66) u86 86)⟩,⟨(R Z1256 u26 26),Z5116,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,Z6100,Z2295,Z2295⟩,⟨Z3197,Z6900,Z3197,Z3197⟩⟩,⟨⟨(R Z480 u26 26),Z4504,Z7757,(R Z480 u26 26)⟩,⟨(R u22 Z1515 22),Z5456,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2532 113),(R Z6402 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7030 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4759 u102 102),Z671,Z671⟩,⟨Z1809,(R Z5677 u102 102),Z1809,Z1809⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),(R Z6612 u44 44),(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,⟨Z3560,Z7161,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,Z7484,(R u1 Z92 1)⟩,⟨(R Z938 u20 20),Z5001,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2131 u106 106),(R (R Z5968 u68 68) u83 83),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4120,(R (R Z7685 u92 92) u116 116),(R u79 Z331 79)⟩,⟨(R u90 Z1333 90),Z5140,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2343,Z6148,Z2343,Z2343⟩,⟨Z3219,Z6945,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z525 15),(R Z4564 u106 106),(R (R Z7788 u44 44) u116 116),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5491 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6454 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3355,Z7071,Z3355,Z3355⟩⟩,⟨⟨Z704,(R Z4831 u106 106),Z704,Z704⟩,⟨(R u104 Z1849 104),(R Z5717 u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2847 127),Z6670,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,(R Z7306 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3866,Z7589,(R Z166 u20 20)⟩,⟨(R Z1075 u81 81),(R Z5023 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2159 u44 44),(R Z6016 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6837 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4328,(R Z7709 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1401,(R Z5164 u102 102),Z1401,Z1401⟩,⟨(R u48 Z2361 48),(R Z6254 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3248 127),(R Z6981 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,Z4640,Z7814,Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R Z6492 u92 92),Z2700,Z2700⟩,⟨Z3434,(R (R Z7113 u44 44) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z721,Z4858,Z721,Z721⟩,⟨(R Z1919 u102 102),Z5745,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2899 104),(R Z6704 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3654,(R Z7352 u83 83),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4000,(R Z7635 u92 92),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),Z5046,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,Z6062,Z2235,Z2235⟩,⟨(R u127 Z3153 127),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z429,Z4428,Z7732,Z429⟩,⟨Z1490,Z5433,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6302 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z7000,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4728,(R (R Z7846 u44 44) u116 116),(R u15 Z622 15)⟩,⟨Z1737,Z5640,Z1737,Z1737⟩,⟨Z2750,(R Z6552 u44 44),Z2750,Z2750⟩,⟨Z3498,Z7133,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z747 79),Z4909,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1950 u40 40),(R (R Z5797 u102 102) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6730 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3703,Z7421,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3767,(R Z7448 u44 44),(R u65 Z32 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4981,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2084,Z5866,Z2084,Z2084⟩,⟨Z3018,(R (R Z6788 u44 44) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),Z4076,(R Z7665 u92 92),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨(R u90 Z1262 90),Z5125,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2304,Z6112,Z2304,Z2304⟩,⟨Z3201,(R Z6922 u83 83),Z3201,Z3201⟩⟩,⟨⟨(R Z484 u26 26),(R Z4517 u102 102),(R Z7761 u44 44),(R Z484 u26 26)⟩,⟨Z1529,Z5463,Z1529,Z1529⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6410,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3321,(R Z7034 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z686,Z4766,Z686,Z686⟩,⟨Z1815,(R Z5690 u106 106),Z1815,Z1815⟩,⟨(R u63 Z2808 63),(R Z6620 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3578,(R Z7165 u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3837,(R Z7568 u92 92),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R Z5005 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2141,(R Z5980 u68 68),Z2141,Z2141⟩,⟨Z3068,(R (R (R Z6824 u44 44) u68 68) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),Z4148,Z7689,(R u79 Z341 79)⟩,⟨Z1343,Z5145,Z1343,Z1343⟩,⟨Z2348,(R Z6158 u116 116),Z2348,Z2348⟩,⟨Z3223,(R Z6968 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z544 79),Z4584,(R Z7794 u116 116),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5502,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6464 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,Z7078,Z3376,Z3376⟩⟩,⟨⟨Z708,Z4838,Z708,Z708⟩,⟨Z1873,(R Z5722 u102 102),Z1873,Z1873⟩,⟨Z2855,(R (R Z6678 u44 44) u116 116),Z2855,Z2855⟩,⟨Z3620,(R (R Z7332 u83 83) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3875,(R Z7594 u116 116),(R u1 Z201 1)⟩,⟨(R u22 Z1096 22),(R Z5028 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6024 u68 68),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6843 u44 44) u68 68),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4341 u106 106),(R Z7720 u116 116),(R u88 Z393 88)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5173 u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2365,(R Z6264 u83 83),Z2365,Z2365⟩,⟨(R u127 Z3252 127),(R Z6987 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4656 u106 106),(R Z7833 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),Z6520,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3446,(R Z7117 u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z727 15),(R Z4873 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1929,Z5752,Z1929,Z1929⟩,⟨Z2912,Z6712,Z2912,Z2912⟩,⟨Z3665,(R (R Z7359 u83 83) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z251,(R Z4016 u102 102),(R (R Z7640 u92 92) u116 116),Z251⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5055,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2240,Z6080,Z2240,Z2240⟩,⟨(R u127 Z3164 127),(R Z6880 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4444 u106 106),Z7737,(R u65 Z446 65)⟩,⟨Z1495,Z5441,Z1495,Z1495⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6312,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7010,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4738,Z7851,(R u15 Z634 15)⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,⟨(R u22 Z2762 22),Z6564,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3506,Z7139,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z751 79),(R Z4914 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),(R Z5802 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,(R Z6738 u68 68),Z2965,Z2965⟩,⟨Z3719,(R Z7426 u92 92),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7432 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4920,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2062 104),(R Z5817 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2986,(R Z6746 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z262,Z4040,(R Z7646 u92 92),Z262⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5093 u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2288,(R Z6089 u116 116),Z2288,Z2288⟩,⟨Z3182,Z6890,Z3182,Z3182⟩⟩,⟨⟨Z455,Z4472,Z7744,Z455⟩,⟨(R u22 Z1502 22),(R Z5447 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2514 49),Z6336,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),Z7015,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4749,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,Z5660,Z1796,Z1796⟩,⟨(R u22 Z2771 22),(R Z6582 u44 44),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3539,Z7148,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R Z7458 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z4990,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2093,Z5930,Z2093,Z2093⟩,⟨(R u63 Z3030 63),(R (R Z6806 u68 68) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4096 u106 106),(R (R Z7678 u44 44) u92 92),(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),Z5130,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2326,Z6126,Z2326,Z2326⟩,⟨Z3211,(R Z6930 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z4532,(R Z7766 u116 116),(R (R Z507 u66 66) u106 106)⟩,⟨(R u90 Z1538 90),(R Z5479 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2547 49),(R Z6438 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z7057 u83 83),Z3327,Z3327⟩⟩,⟨⟨Z692,(R Z4806 u106 106),Z692,Z692⟩,⟨Z1828,Z5706,Z1828,Z1828⟩,⟨(R u63 Z2826 63),(R Z6656 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,(R Z7170 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3849,(R Z7577 u92 92),Z152⟩,⟨Z1064,Z5011,Z1064,Z1064⟩,⟨Z2146,(R Z5988 u68 68),Z2146,Z2146⟩,⟨Z3089,(R Z6829 u68 68),Z3089,Z3089⟩⟩,⟨⟨Z353,Z4168,Z7695,Z353⟩,⟨Z1367,Z5154,Z1367,Z1367⟩,⟨Z2353,Z6168,Z2353,Z2353⟩,⟨Z3228,(R Z6973 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z556 79),(R Z4604 u102 102),Z7807,(R u79 Z556 79)⟩,⟨(R Z1627 u24 24),(R Z5591 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2659,(R (R Z6476 u44 44) u92 92),Z2659,Z2659⟩,⟨Z3397,(R Z7104 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z714,Z4849,Z714,Z714⟩,⟨Z1896,Z5730,Z1896,Z1896⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6688 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3639,(R Z7343 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3884,Z7621,(R u65 Z225 65)⟩,⟨Z1129,(R Z5036 u106 106),Z1129,Z1129⟩,⟨Z2218,(R Z6038 u83 83),Z2218,Z2218⟩,⟨(R u63 Z3128 63),(R Z6854 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4360,(R Z7725 u44 44),(R u1 Z411 1)⟩,⟨Z1468,Z5184,Z1468,Z1468⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z6282 u83 83) u116 116),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3257 127),Z6992,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4684,Z7839,(R Z614 u92 92)⟩,⟨Z1723,(R Z5624 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2732 113),Z6528,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3458,(R Z7125 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z736 15),(R Z4888 u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1934,Z5763,Z1934,Z1934⟩,⟨Z2935,(R Z6721 u68 68),Z2935,Z2935⟩,⟨Z3680,(R Z7387 u83 83),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7439 u44 44),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4956,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5844 u106 106),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R Z2990 u26 26),(R (R (R Z6774 u44 44) u68 68) u83 83),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u22 Z267 22),Z4048,(R Z7650 u92 92),(R u22 Z267 22)⟩,⟨Z1235,Z5100,Z1235,Z1235⟩,⟨(R Z2292 u106 106),Z6094,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3194,(R Z6896 u44 44),Z3194,Z3194⟩⟩,⟨⟨Z466,(R Z4488 u106 106),(R Z7754 u44 44),Z466⟩,⟨(R u22 Z1509 22),Z5453,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2524 49),Z6344,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),(R Z7027 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4756,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1800,Z5670,Z1800,Z1800⟩,⟨Z2781,Z6596,Z2781,Z2781⟩,⟨Z3553,(R Z7158 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R Z7479 u44 44),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4997,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2107,(R Z5958 u68 68),Z2107,Z2107⟩,⟨(R u127 Z3049 127),(R Z6816 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4111,(R (R Z7682 u92 92) u116 116),(R u15 Z318 15)⟩,⟨(R u90 Z1324 90),Z5137,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2330,Z6136,Z2330,Z2330⟩,⟨Z3215,Z6936,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z518 15),Z4548,Z7783,(R u15 Z518 15)⟩,⟨(R Z1550 u86 86),Z5486,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2597 49),Z6448,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R Z7066 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z696,Z4826,Z696,Z696⟩,⟨(R (R Z1844 u40 40) u44 44),Z5714,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2840 127),Z6666,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3596,(R Z7296 u83 83),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z163,Z3861,(R Z7585 u116 116),Z163⟩,⟨(R (R Z1071 u81 81) u86 86),Z5019,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2156,(R Z6008 u68 68),Z2156,Z2156⟩,⟨Z3100,(R (R Z6834 u44 44) u68 68),Z3100,Z3100⟩⟩,⟨⟨(R Z375 u40 40),Z4188,Z7706,(R Z375 u40 40)⟩,⟨(R Z1390 u92 92),(R Z5160 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2358,(R (R Z6246 u83 83) u92 92),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z6978 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z567,(R Z4624 u106 106),(R Z7811 u44 44),Z567⟩,⟨(R u88 Z1647 88),Z5598,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2671 u20 20),(R (R Z6484 u92 92) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3417,(R Z7108 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z718,Z4854,Z718,Z718⟩,⟨Z1913,(R Z5737 u106 106),Z1913,Z1913⟩,⟨(R u104 Z2888 104),Z6696,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3647,(R Z7349 u83 83),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3976,(R Z7631 u116 116),(R u65 Z233 65)⟩,⟨(R Z1150 u24 24),(R Z5041 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2225,(R Z6054 u92 92),Z2225,Z2225⟩,⟨(R u63 Z3140 63),(R Z6870 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4368,Z7729,(R u1 Z423 1)⟩,⟨Z1478,Z5192,Z1478,Z1478⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6290 u83 83),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3261 127),Z6997,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z4704,(R (R Z7843 u44 44) u116 116),Z618⟩,⟨Z1734,(R Z5635 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3464,Z7129,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z744 79),Z4903,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1944,Z5787,Z1944,Z1944⟩,⟨(R u113 Z2947 113),(R Z6727 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3688,(R Z7397 u83 83),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,Z7444,(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4964,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5851 u106 106),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u90 Z2998 90),(R Z6783 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4063,(R (R Z7662 u44 44) u92 92),(R (R Z295 u66 66) u102 102)⟩,⟨(R Z1257 u26 26),(R Z5118 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2300,(R Z6106 u83 83),Z2300,Z2300⟩,⟨Z3198,(R Z6917 u83 83),Z3198,Z3198⟩⟩,⟨⟨Z481,Z4508,Z7758,Z481⟩,⟨Z1516,(R Z5457 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R Z6404 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7031 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z676,Z4760,Z676,Z676⟩,⟨Z1811,(R Z5678 u102 102),Z1811,Z1811⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),Z6616,(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,⟨Z3561,Z7162,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,Z7485,(R u1 Z100 1)⟩,⟨(R Z940 u20 20),Z5002,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2133 u106 106),(R Z5970 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z6820 u68 68) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4132,(R (R Z7686 u92 92) u116 116),(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5141 u106 106),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2344,(R Z6150 u44 44),Z2344,Z2344⟩,⟨Z3220,(R Z6959 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z531 15),Z4568,(R Z7789 u44 44),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5492 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6456 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,Z7072,Z3357,Z3357⟩⟩,⟨⟨Z705,Z4835,Z705,Z705⟩,⟨(R u104 Z1855 104),(R (R Z5718 u102 102) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2849 127),Z6672,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,(R (R Z7320 u83 83) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3868,Z7591,(R Z167 u20 20)⟩,⟨(R u22 Z1084 22),(R Z5024 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2162 u44 44),(R (R Z6018 u68 68) u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3120 u92 92),(R Z6838 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4332,Z7710,(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,(R Z5165 u106 106),Z1404,Z1404⟩,⟨(R u48 Z2362 48),(R Z6256 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3249 127),Z6982,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z582,Z4644,(R Z7815 u116 116),Z582⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5605,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),Z6494,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3436,(R Z7114 u92 92),Z3436,Z3436⟩⟩,⟨⟨Z722,(R Z4859 u102 102),Z722,Z722⟩,⟨(R Z1920 u102 102),Z5746,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2900 88),(R Z6706 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3656,(R Z7353 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z244,Z4004,(R Z7637 u92 92),Z244⟩,⟨Z1155,Z5048,Z1155,Z1155⟩,⟨Z2236,Z6064,Z2236,Z2236⟩,⟨(R u127 Z3154 127),(R (R Z6876 u44 44) u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4432,Z7733,(R u65 Z434 65)⟩,⟨Z1491,Z5435,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6304 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7005,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4732,(R Z7848 u44 44),(R u15 Z630 15)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),Z5646,(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨Z2753,Z6556,Z2753,Z2753⟩,⟨Z3500,(R Z7134 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z748 79),Z4910,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R (R Z5799 u102 102) u106 106),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z6733 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3710,Z7422,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3773,Z7449,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u79 Z785 79),(R Z4982 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2086,Z5868,Z2086,Z2086⟩,⟨(R u63 Z3019 63),(R Z6789 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z300,Z4080,(R (R Z7673 u44 44) u92 92),Z300⟩,⟨(R u90 Z1264 90),Z5126,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2312,Z6120,Z2312,Z2312⟩,⟨Z3203,(R Z6923 u83 83),Z3203,Z3203⟩⟩,⟨⟨(R Z485 u26 26),(R Z4519 u102 102),(R Z7762 u44 44),(R Z485 u26 26)⟩,⟨Z1530,(R Z5464 u102 102),Z1530,Z1530⟩,⟨(R u49 Z2542 49),Z6412,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R Z7035 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z688,Z4767,Z688,Z688⟩,⟨Z1817,(R Z5691 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2811 63),Z6622,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3579,(R Z7166 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R Z7570 u92 92),(R u65 Z129 65)⟩,⟨(R u22 Z1026 22),Z5006,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2142,(R (R Z5981 u68 68) u92 92),Z2142,Z2142⟩,⟨Z3071,(R (R Z6825 u68 68) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),Z4152,Z7691,(R u79 Z343 79)⟩,⟨Z1349,Z5146,Z1349,Z1349⟩,⟨(R u48 Z2349 48),(R Z6160 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3224,Z6969,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z545 79),Z4588,(R Z7795 u116 116),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5506,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6470 u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3380,(R Z7079 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z710,(R Z4842 u106 106),Z710,Z710⟩,⟨Z1874,(R Z5723 u102 102),Z1874,Z1874⟩,⟨Z2859,(R (R Z6680 u44 44) u116 116),Z2859,Z2859⟩,⟨Z3632,(R (R Z7333 u83 83) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3878,Z7595,(R u1 Z206 1)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R Z5029 u106 106),(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6026 u68 68),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3124,(R Z6844 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4343 u106 106),Z7721,(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5175 u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2366,(R Z6272 u83 83),Z2366,Z2366⟩,⟨(R u127 Z3253 127),Z6988,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z595,(R Z4664 u106 106),(R Z7835 u44 44),Z595⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5615,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),(R Z6521 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3451,Z7118,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z728 15),(R Z4874 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1930,(R (R Z5754 u102 102) u106 106),Z1930,Z1930⟩,⟨(R u49 Z2920 49),(R Z6713 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3666,(R Z7360 u83 83),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u22 Z255 22),Z4020,(R Z7641 u92 92),(R u22 Z255 22)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5056,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2241,(R Z6082 u44 44),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4448,Z7739,(R u65 Z447 65)⟩,⟨Z1496,Z5442,Z1496,Z1496⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6316,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 Z3271 63),(R Z7011 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z643,Z4740,(R Z7852 u116 116),Z643⟩,⟨Z1770,Z5653,Z1770,Z1770⟩,⟨(R u22 Z2763 22),Z6566,(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3525,Z7141,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),Z4915,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2006 104),(R Z5810 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2966,(R Z6739 u68 68),Z2966,Z2966⟩,⟨Z3722,(R Z7428 u92 92),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R Z7433 u92 92),(R u1 Z6 1)⟩,⟨Z758,Z4953,Z758,Z758⟩,⟨(R u104 Z2063 104),(R Z5822 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2987 u26 26),(R Z6747 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u22 Z263 22),Z4044,(R (R Z7647 u44 44) u92 92),(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5094,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6090 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3184,Z6891,Z3184,Z3184⟩⟩,⟨⟨Z459,Z4476,(R Z7745 u116 116),Z459⟩,⟨Z1503,Z5449,Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R Z6338 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z7023,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4750,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1797,Z5661,Z1797,Z1797⟩,⟨(R u22 Z2772 22),(R Z6584 u44 44),(R u22 Z2772 22),(R u22 Z2772 22)⟩,⟨Z3540,(R Z7149 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,Z7462,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4991,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2096,Z5938,Z2096,Z2096⟩,⟨(R u63 Z3035 63),(R Z6807 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4097,(R (R (R Z7679 u44 44) u92 92) u116 116),(R u15 Z314 15)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5131 u106 106),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2327,Z6128,Z2327,Z2327⟩,⟨Z3212,(R Z6931 u83 83),Z3212,Z3212⟩⟩,⟨⟨Z512,Z4536,(R Z7767 u116 116),Z512⟩,⟨(R u90 Z1539 90),(R Z5481 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2549 49),(R Z6440 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R Z7058 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z693,Z4810,Z693,Z693⟩,⟨Z1834,Z5707,Z1834,Z1834⟩,⟨Z2829,Z6660,Z2829,Z2829⟩,⟨Z3591,(R Z7171 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z154,Z3854,Z7578,Z154⟩,⟨Z1065,(R Z5012 u102 102),Z1065,Z1065⟩,⟨Z2153,(R Z5990 u68 68),Z2153,Z2153⟩,⟨(R Z3092 u44 44),(R Z6830 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z354,Z4172,Z7696,Z354⟩,⟨Z1383,Z5156,Z1383,Z1383⟩,⟨Z2354,(R Z6234 u83 83),Z2354,Z2354⟩,⟨Z3229,(R Z6974 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z557 79),(R Z4612 u102 102),(R Z7808 u44 44),(R u79 Z557 79)⟩,⟨Z1629,Z5595,Z1629,Z1629⟩,⟨Z2664,(R Z6478 u92 92),Z2664,Z2664⟩,⟨Z3399,Z7105,Z3399,Z3399⟩⟩,⟨⟨Z715,(R Z4850 u102 102),Z715,Z715⟩,⟨Z1897,(R Z5733 u106 106),Z1897,Z1897⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6690 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3641,(R Z7344 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,Z7622,(R u65 Z226 65)⟩,⟨Z1141,(R Z5037 u106 106),Z1141,Z1141⟩,⟨Z2219,(R Z6040 u83 83),Z2219,Z2219⟩,⟨(R u63 Z3136 63),(R Z6855 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4364,(R Z7726 u44 44),(R u1 Z414 1)⟩,⟨Z1469,Z5186,Z1469,Z1469⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z6284 u83 83) u116 116),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z6993,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4688,(R Z7840 u116 116),(R (R Z615 u68 68) u92 92)⟩,⟨Z1729,Z5630,Z1729,Z1729⟩,⟨(R u113 Z2733 113),Z6530,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3460,Z7126,Z3460,Z3460⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4893,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1941,(R Z5769 u106 106),Z1941,Z1941⟩,⟨(R u113 Z2940 113),(R Z6722 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3682,(R (R Z7390 u44 44) u83 83),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7441 u116 116),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4957 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5845 u106 106),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R Z2991 u26 26),(R (R Z6777 u68 68) u83 83),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z269,Z4049,(R Z7651 u92 92),Z269⟩,⟨Z1247,Z5101,Z1247,Z1247⟩,⟨(R Z2293 u112 112),Z6096,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3195,Z6897,Z3195,Z3195⟩⟩,⟨⟨Z472,Z4492,Z7755,Z472⟩,⟨Z1510,Z5454,Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6348,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R (R Z7028 u44 44) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4757,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1801,Z5671,Z1801,Z1801⟩,⟨(R (R Z2800 u102 102) u114 114),Z6608,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3555,Z7159,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R (R Z7480 u44 44) u116 116),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4999,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2108,(R Z5960 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3050 127),(R Z6817 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4112,(R Z7683 u92 92),(R u15 Z320 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5138,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2338,Z6140,Z2338,Z2338⟩,⟨Z3217,(R Z6941 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z519 15),Z4552,Z7785,(R u15 Z519 15)⟩,⟨Z1553,(R Z5488 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R Z6450 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R Z7067 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z697,Z4827,Z697,Z697⟩,⟨(R u104 Z1845 104),Z5715,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2841 127),Z6668,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3613,(R Z7297 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3863,Z7587,(R Z164 u20 20)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5021 u102 102),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2157 u44 44),(R (R Z6010 u44 44) u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3109,(R Z6835 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4320,(R Z7707 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5162 u102 102),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u48 Z2359 48),(R (R Z6248 u83 83) u92 92),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3241 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z573,Z4628,(R Z7812 u116 116),Z573⟩,⟨(R Z1655 u92 92),(R Z5599 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2672 u20 20),(R Z6486 u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3418,(R Z7110 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z719,Z4856,Z719,Z719⟩,⟨Z1917,Z5740,Z1917,Z1917⟩,⟨(R u88 Z2889 88),Z6700,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3649,(R (R Z7350 u83 83) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3980,Z7632,(R u65 Z237 65)⟩,⟨(R Z1151 u24 24),Z5042,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2229,(R Z6056 u92 92),Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R Z6872 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4423,(R Z7730 u116 116),(R u1 Z424 1)⟩,⟨Z1481,Z5431,Z1481,Z1481⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6292 u83 83),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R Z6998 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4708,(R Z7844 u44 44),(R u15 Z620 15)⟩,⟨Z1735,(R Z5636 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2744 113),Z6546,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,Z7131,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z745 79),Z4906,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1946 u40 40),(R (R Z5789 u102 102) u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2952 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3697,(R Z7411 u92 92),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,Z7445,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4965,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5852 u106 106),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u90 Z3004 90),(R Z6784 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z4064,(R Z7663 u92 92),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R Z1259 u26 26),(R Z5120 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2302,(R Z6108 u83 83),Z2302,Z2302⟩,⟨Z3199,(R (R Z6920 u83 83) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R Z482 u26 26),Z4512,(R Z7759 u44 44),(R Z482 u26 26)⟩,⟨(R u22 Z1520 22),Z5461,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2535 113),Z6406,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,Z7032,Z3319,Z3319⟩⟩,⟨⟨Z680,(R Z4761 u106 106),Z680,Z680⟩,⟨Z1812,(R Z5679 u102 102),Z1812,Z1812⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),(R Z6617 u116 116),(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩,⟨Z3572,(R Z7163 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,Z7488,(R u1 Z103 1)⟩,⟨(R Z941 u20 20),(R Z5003 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2134 u106 106),(R Z5972 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z6821 u68 68) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4140,(R Z7687 u92 92),(R u79 Z335 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5142,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2345,(R Z6152 u44 44),Z2345,Z2345⟩,⟨Z3221,Z6961,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z539 79),Z4572,Z7792,(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5493 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6458 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z7074,Z3359,Z3359⟩⟩,⟨⟨Z706,Z4836,Z706,Z706⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5719 u102 102),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2850 127),(R Z6674 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,(R Z7322 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3873,(R Z7592 u44 44),Z194⟩,⟨(R u22 Z1085 22),(R Z5026 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2189,(R (R Z6020 u68 68) u116 116),Z2189,Z2189⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6840 u68 68),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4336 u102 102),Z7711,(R u88 Z382 88)⟩,⟨Z1413,Z5166,Z1413,Z1413⟩,⟨(R u48 Z2363 48),(R Z6258 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3250 127),Z6984,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4648,(R Z7816 u116 116),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5607,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z6510,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3437,(R (R Z7115 u92 92) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z723,(R (R Z4869 u102 102) u106 106),Z723,Z723⟩,⟨(R Z1922 u102 102),Z5750,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6708 u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3661,(R Z7356 u83 83),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z247,Z4008,(R (R Z7638 u44 44) u92 92),Z247⟩,⟨(R u88 Z1158 88),Z5050,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2237,Z6072,Z2237,Z2237⟩,⟨(R u127 Z3162 127),(R (R Z6877 u44 44) u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4436 u102 102),Z7735,(R u65 Z437 65)⟩,⟨Z1493,(R Z5436 u106 106),Z1493,Z1493⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6308,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 Z3268 63),(R Z7006 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4733,(R Z7849 u116 116),(R u15 Z631 15)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),Z5650,(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨Z2756,(R Z6558 u116 116),Z2756,Z2756⟩,⟨Z3503,Z7135,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z749 79),Z4911,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5800 u102 102) u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2958 113),(R (R Z6736 u68 68) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3716,(R Z7423 u92 92),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3774,(R Z7450 u116 116),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4983,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2087,Z5872,Z2087,Z2087⟩,⟨(R u63 Z3023 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4084,(R Z7674 u92 92),(R u15 Z302 15)⟩,⟨(R u90 Z1265 90),Z5127,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2313,(R Z6121 u92 92),Z2313,Z2313⟩,⟨Z3208,(R (R Z6927 u44 44) u83 83),Z3208,Z3208⟩⟩,⟨⟨(R u90 Z488 90),(R Z4520 u102 102),(R Z7763 u116 116),(R u90 Z488 90)⟩,⟨(R u90 Z1532 90),(R Z5466 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2543 49),Z6420,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z7036,Z3324,Z3324⟩⟩,⟨⟨Z689,Z4800,Z689,Z689⟩,⟨Z1818,(R Z5692 u106 106),Z1818,Z1818⟩,⟨(R u63 Z2814 63),Z6624,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3581,(R Z7167 u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3843,(R Z7574 u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨(R u22 Z1027 22),Z5007,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2143,(R (R Z5982 u68 68) u92 92),Z2143,Z2143⟩,⟨Z3073,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),(R Z4156 u102 102),(R Z7692 u44 44),(R u79 Z344 79)⟩,⟨Z1355,Z5147,Z1355,Z1355⟩,⟨(R u48 Z2350 48),Z6162,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3225,Z6970,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z550 79),(R Z4592 u102 102),Z7804,(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5507,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,(R Z6472 u92 92),Z2652,Z2652⟩,⟨Z3392,Z7080,Z3392,Z3392⟩⟩,⟨⟨Z711,Z4846,Z711,Z711⟩,⟨Z1885,(R Z5724 u102 102),Z1885,Z1885⟩,⟨Z2860,(R Z6682 u44 44),Z2860,Z2860⟩,⟨Z3633,(R (R (R Z7338 u44 44) u83 83) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3880,Z7596,(R u1 Z212 1)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),Z5030,(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6028 u68 68),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3125 63),(R Z6846 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4344 u106 106),Z7722,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1447,(R Z5176 u106 106),Z1447,Z1447⟩,⟨Z2367,(R (R Z6274 u44 44) u83 83),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z6989 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z604,(R Z4668 u106 106),(R Z7836 u44 44),Z604⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5618 u102 102) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6522 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3452,Z7120,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),(R Z4875 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,(R Z5758 u102 102),Z1931,Z1931⟩,⟨(R u49 Z2921 49),(R Z6716 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3668,(R Z7361 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u22 Z257 22),(R Z4024 u106 106),(R Z7642 u92 92),(R u22 Z257 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5089,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2276,(R Z6084 u44 44),Z2276,Z2276⟩,⟨(R u127 Z3166 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4452,Z7740,(R u65 Z449 65)⟩,⟨Z1497,Z5443,Z1497,Z1497⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6326,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7012,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4742 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,(R Z5654 u102 102),Z1783,Z1783⟩,⟨Z2767,Z6568,Z2767,Z2767⟩,⟨Z3528,(R Z7142 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z753 79),Z4916,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2009 104),(R Z5814 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2971,(R Z6742 u68 68),Z2971,Z2971⟩,⟨Z3733,(R (R Z7429 u44 44) u92 92),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34358 ok34358)
