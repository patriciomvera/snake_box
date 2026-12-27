import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s28742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 963853888912719896) (lf 10805813401) (lf 10805813401)) (node (lf 50033618214931) (lf 9298122893429356281928) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 801717706465624076) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 900827138058944536) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 1008892084880769052) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978131) (lf 122604942196748) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599003) (lf 13556596774) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 927848737836482614) (lf 14161207443) (lf 14161207443)) (node (lf 1024045) (lf 918833285130780716) (lf 1024045) (lf 1024045)) (node (lf 1153045214564941984) (lf 1004423675128807474) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 990900776652734534) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107389979) (lf 8043483056850111528976) (lf 6107389979) (lf 6107389979)) (node (lf 50033081294923) (lf 9150422829054728552500) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 882782497342062600) (lf 15772246187) (lf 15772246187)) (lf 3506487))) (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 9150395792063801491480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832787605) (lf 8855419052257054507084) (lf 14832787605) (lf 14832787605)) (node (lf 16712114419) (lf 108861046964236) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321394720901) (lf 900827138327379996) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852171285) (lf 9297969746852769595420) (lf 7852171285) (lf 7852171285)) (node (lf 1810525) (lf 122605479067668) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 882803390479368242) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516071190675) (lf 1080973874818842696) (lf 99516071190675) (lf 99516071190675)) (node (lf 1614019) (lf 927843783054671916) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 129757338239032) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 16375513192) (lf 3383707) (lf 3383707))) (node (node (lf 6241361933) (lf 7600869285471334072336) (lf 6241361933) (lf 6241361933)) (node (lf 8634058124478226456770) (lf 9150512901047276126260) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091621) (lf 97863514603528) (lf 139104396091621) (lf 139104396091621)) (lf 3162439))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 128655344099466) (lf 9297996766251510611992) (lf 128655344099466) (lf 128655344099466)) (node (lf 12617996332616565440534) (lf 9298239996915272777818) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147507) (lf 9932423188) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301723143) (lf 119859854393388) (lf 5301723143) (lf 5301723143)) (node (lf 31339772813337) (lf 7527172387765978988572) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 122608834625574) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 16375513144) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 1117005970372755534) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 1117005965339246636) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 13556768842) (lf 7449944167) (lf 7449944167)) (lf 3522835)) (node (node (lf 270351) (lf 8265060158517142978576) (lf 270351) (lf 270351)) (node (lf 12249124504285601153092) (lf 8265042165009354391606) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449731119) (lf 13556596744) (lf 7449731119) (lf 7449731119)) (lf 3490127))) (node (node (node (lf 9740205143286557491204) (lf 918841536031588368) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1974447) (lf 9298140881439586730008) (lf 1974447) (lf 1974447)) (node (lf 16711868617) (lf 107764957872136) (lf 16711868617) (lf 16711868617)) (node (lf 66528440295481) (lf 8707773011286746021908) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224996691971784716) (lf 900827139937992756) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1126004372998078634) (lf 8043744272225569259548) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103053652125) (lf 11409285162) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 13154189380) (lf 1958111) (lf 1958111))) (node (node (lf 1253401) (lf 1135039060579942512) (lf 1253401) (lf 1253401)) (node (lf 127008023044231) (lf 7379535394676855488558) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196226605860044872) (lf 16375513183) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3211559)) (node (node (lf 1237135) (lf 6715317487938654404632) (lf 1237135) (lf 1237135)) (node (lf 1062970472097464460) (lf 9298059835337991585850) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657395039200723048) (lf 7231790286609372577804) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277149)))) (node (node (node (node (lf 548869) (lf 3178861) (lf 548869) (lf 548869)) (node (lf 15100813465) (lf 1116976278525018136) (lf 15100813465) (lf 15100813465)) (node (lf 12470512451469747699730) (lf 9298140907827865796680) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9224480056519836713138) (lf 945832893065134092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740152582155) (lf 981891931351760920) (lf 24740152582155) (lf 24740152582155)) (node (lf 1089973376486105234) (lf 6641611578635998052380) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 67626072629275) (lf 9396019212) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250203) (lf 16375513126) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 1080971125167358006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389042205) (lf 1080962874132037676) (lf 8389042205) (lf 8389042205)) (node (lf 876647) (lf 1099000916571226162) (lf 876647) (lf 876647)) (node (lf 1157563659344281824) (lf 129755928952906) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14698127515) (lf 810727101253910544) (lf 14698127515) (lf 14698127515)) (node (lf 58829979639883) (lf 8265042163909842763828) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712109) (lf 990868890009567240) (lf 62129722712109) (lf 62129722712109)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3309941) (lf 1089541) (lf 1089541)) (node (lf 58827026554891) (lf 7527091320773662916632) (lf 58827026554891) (lf 58827026554891)) (node (lf 1810629) (lf 9298167931624653324364) (lf 1810629) (lf 1810629)) (node (lf 16443662517) (lf 8707773006888699510796) (lf 16443662517) (lf 16443662517))) (node (node (lf 702640716170477700) (lf 981891931620196380) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443154581) (lf 7600878299267658596380) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605901) (lf 12819005460) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719085) (lf 134152364916786) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12147925139) (lf 1135017070347386952) (lf 12147925139) (lf 12147925139)) (node (lf 1613893) (lf 1135009369000722476) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 13154115652) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 1062970465587101788) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 9297969740255699828752) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634058124478159274122) (lf 9298122882434240004148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368016167116) (lf 129749620293640) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375433))) (node (node (node (lf 4765048839) (lf 107212852977692) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 9150485864056349065240) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134471) (lf 9298276029010826690656) (lf 14430134471) (lf 14430134471)) (node (lf 7986667575) (lf 9932570644) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 138551552344108) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136281) (lf 8855337961075482624028) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766861) (lf 1826854) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105595) (lf 1098999263142838328) (lf 2105595) (lf 2105595))) (node (node (lf 3691175955) (lf 1080981571400237142) (lf 3691175955) (lf 3691175955)) (node (lf 56630687899719) (lf 1080983764853276716) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798663) (lf 1062972121162809418) (lf 7986798663) (lf 7986798663)) (lf 3277077)) (node (node (lf 188431) (lf 8265105194513416765456) (lf 188431) (lf 188431)) (node (lf 130305886871749) (lf 9150503894947532996662) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 14764703752) (lf 16175194287) (lf 16175194287)) (lf 3277139))) (node (node (node (lf 1812045835) (lf 1008885487810928656) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 2040033) (lf 778248) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515448) (lf 129752305074196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805715085) (lf 981891933230809140) (lf 10805715085) (lf 10805715085)) (node (lf 483381) (lf 9150566931048665137180) (lf 483381) (lf 483381)) (node (lf 778331) (lf 1004423674591936554) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 8707854102468317904964) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598996) (lf 6641512492847125954576) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466154191170060422) (lf 8265060175009817395246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1062972121699680338) (lf 7315742763) (lf 7315742763)) (lf 3162411)) (node (node (lf 1826959) (lf 8043483061248158040088) (lf 1826959) (lf 1826959)) (node (lf 12322848423038629232654) (lf 9298167921729048674362) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140753663541484) (lf 801717702841647116) (lf 140753663541484) (lf 140753663541484)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 8855220865286147522584) (lf 352291) (lf 352291)) (node (lf 16309248211) (lf 9150666034429723279432) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867061) (lf 1098955282677432332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42334217707533) (lf 1135014318682636312) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579221) (lf 6715425576528734748700) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139083) (lf 1004423672578670604) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 93465468141610) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 981891933633462330) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564847) (lf 900819985864507436) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 1564728) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 120960372670546) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 1008885487811002384) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233316286277107722) (lf 7600977391653600460852) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930605) (lf 81367618715656) (lf 68727060930605) (lf 68727060930605)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 8855256894083166552088) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1613973) (lf 8265105228598277226574) (lf 1613973) (lf 1613973)) (node (lf 16712114405) (lf 129751768203276) (lf 16712114405) (lf 16712114405))) (node (node (lf 918820095354028164) (lf 1135014318951071772) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11437512781245968695318) (lf 9297978754052024352796) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 53332555702301) (lf 1004418175557320724) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872513900345131228) (lf 1062957271447273528) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516071190661) (lf 1080976073842098252) (lf 99516071190661) (lf 99516071190661)) (node (lf 97926681079912863791333380) (lf 1117002666804314156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1004423676336767044) (lf 7315693637) (lf 7315693637)) (lf 3244301)) (node (node (lf 121506572181645) (lf 9150422809263519252496) (lf 121506572181645) (lf 121506572181645)) (node (lf 42336231399437) (lf 8855446060660679245876) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598604) (lf 945863679390810120) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3244363))) (node (node (node (lf 13745036271623) (lf 113262784528419) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026049777679) (lf 8855355973274968883224) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 105013292728328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 8117450179329202356244) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 918841538044854318) (lf 11745222791) (lf 11745222791)) (node (lf 8120639513) (lf 7896125283639350624284) (lf 8120639513) (lf 8120639513)) (node (lf 16980386013) (lf 134155384815654) (lf 16980386013) (lf 16980386013)) (node (lf 2105535) (lf 108864805060676) (lf 2105535) (lf 2105535))) (node (node (lf 12282175639) (lf 1080983770423492698) (lf 12282175639) (lf 12282175639)) (node (lf 118211393167559) (lf 1135030259721961516) (lf 118211393167559) (lf 118211393167559)) (node (lf 135255904018630) (lf 14764728412) (lf 135255904018630) (lf 135255904018630)) (lf 3424537)) (node (node (lf 1319063) (lf 9150593946049359642640) (lf 1319063) (lf 1319063)) (node (lf 130305886871693) (lf 9150593966940080570422) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 990907372917112840) (lf 16040911023) (lf 16040911023)) (lf 3473751))) (node (node (node (lf 5033517067) (lf 1135014318145765392) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 810733698323677212) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2039961) (lf 129755190755336) (lf 2039961) (lf 2039961)) (node (lf 140754200477940) (lf 93462246801446) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 1080971125033140276) (lf 3422724115) (lf 3422724115)) (node (lf 3959857197) (lf 9298167905236374257692) (lf 3959857197) (lf 3959857197)) (node (lf 1827035) (lf 1099000916034355242) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 8117477228414757322822) (lf 8658034801) (lf 8658034801))) (node (node (lf 87971199107220) (lf 8855121781696298680336) (lf 87971199107220) (lf 87971199107220)) (node (lf 40136939708425) (lf 8264961099116549947444) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 129755190755432) (lf 16040960235) (lf 16040960235)) (lf 3391789)) (node (node (lf 270365) (lf 9297861658262689251352) (lf 270365) (lf 270365)) (node (lf 113813078204559) (lf 7896125307828606435400) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896979) (lf 76972793577484) (lf 7986896979) (lf 7986896979)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1876101) (lf 7527082313574408159256) (lf 1876101) (lf 1876101)) (node (lf 1728709) (lf 8265069198701746569292) (lf 1728709) (lf 1728709)) (node (lf 13724918087124272316468) (lf 8117450174931155845132) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 81000834017453136196747268) (lf 878300893853155356) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 8043591149838238384156) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 122605478920212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 129753781469226) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836929063844724740) (lf 927851487487967304) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 565315) (lf 1116992771199516716) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 122609640030264) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 14764802140) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 6715425569931664982032) (lf 15944730714125) (lf 15944730714125)) (node (lf 113813212455051) (lf 8855355988668131672116) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016824868412175078228012) (lf 311304) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3227973))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 129205167022219) (lf 7527109335172172431384) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443482261) (lf 9298276019115222040654) (lf 16443482261) (lf 16443482261)) (node (lf 139104664461493) (lf 8707854071681992327180) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140973575) (lf 109964249595948) (lf 1140973575) (lf 1140973575)) (node (lf 135252682399922) (lf 8264979100320919928860) (lf 135252682399922) (lf 135252682399922)) (node (lf 12839366271999406604316) (lf 1062972117538930708) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1139548161054703836) (lf 14093533240) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10537312389) (lf 963883583041880142) (lf 10537312389) (lf 10537312389)) (node (lf 13490495621) (lf 1008918473160097836) (lf 13490495621) (lf 13490495621)) (node (lf 1941733) (lf 1098986074036666436) (lf 1941733) (lf 1941733)) (lf 3440913)) (node (node (lf 990879889489084556) (lf 8855337954478412857360) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 59929625468997) (lf 9298239976024551850036) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211047) (lf 909835981346619400) (lf 7584211047) (lf 7584211047)) (lf 3391821))) (node (node (node (lf 40133852209157) (lf 878297594512916496) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040452267) (lf 9150512885654113337368) (lf 16040452267) (lf 16040452267)) (node (lf 1761433) (lf 105015306240008) (lf 1761433) (lf 1761433)) (node (lf 16577781943) (lf 7748524305053594992660) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 1080971124630487086) (lf 1187857) (lf 1187857)) (node (lf 8254873643) (lf 9150503880653881835548) (lf 8254873643) (lf 8254873643)) (node (lf 139103322218653) (lf 1004410480452206634) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 909834883848290372) (lf 2056383) (lf 2056383))) (node (node (lf 12282159239) (lf 1117015865977405536) (lf 12282159239) (lf 12282159239)) (node (lf 127007083520135) (lf 7527082325669036064814) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642313) (lf 1826920) (lf 66528037642313) (lf 66528037642313)) (lf 3440927)) (node (node (lf 1269911) (lf 9298275985030361579536) (lf 1269911) (lf 1269911)) (node (lf 130306960629901) (lf 7527172404258653405242) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 134148204068872) (lf 62129856946281) (lf 62129856946281)) (lf 3391835))) (node (node (node (lf 13624254603) (lf 878297595049787416) (lf 13624254603) (lf 13624254603)) (node (lf 102816485367955) (lf 918820090991181852) (lf 102816485367955) (lf 102816485367955)) (node (lf 16711753881) (lf 1004384090159480844) (lf 16711753881) (lf 16711753881)) (node (lf 8255332411) (lf 129749620293670) (lf 8255332411) (lf 8255332411))) (node (node (lf 10134659219) (lf 1135014320561684532) (lf 10134659219) (lf 10134659219)) (node (lf 434221) (lf 900815587817930796) (lf 434221) (lf 434221)) (node (lf 1585337444088922204) (lf 1004410480989077554) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056881) (lf 13288407110) (lf 1056881) (lf 1056881))) (node (node (lf 3959644179) (lf 6641530507245635469328) (lf 3959644179) (lf 3959644179)) (node (lf 1477237857281687560) (lf 7527109350565335220276) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943819) (lf 76968364179464) (lf 16040943819) (lf 16040943819)) (lf 3309875)) (node (node (lf 6509830169) (lf 837753097467297816) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998018190) (lf 9150503904843137646664) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 93467883945996) (lf 16846332147) (lf 16846332147)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3260777) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 981868287690637336) (lf 10805813393) (lf 10805813393)) (node (lf 63228026183699) (lf 8265123239698251857992) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315731) (lf 8707664920497642422284) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 918841536568459288) (lf 13624500363) (lf 13624500363)) (node (lf 837769598330101906) (lf 1080949679992438812) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 67626072694859) (lf 882810539720867852) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 14093533222) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 963877534855512118) (lf 12013756563) (lf 12013756563)) (node (lf 1024029) (lf 963869282075574316) (lf 1024029) (lf 1024029)) (node (lf 843877) (lf 105015306682418) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 8707854103567829532742) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361555) (lf 8264843985735028801552) (lf 10537361555) (lf 10537361555)) (node (lf 58829174317131) (lf 9297996781644673400884) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224444023324234301610) (lf 891789696731021320) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178809))) (node (node (node (lf 1597579) (lf 3195253) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9297969744653746339864) (lf 1400875) (lf 1400875)) (node (lf 16443400389) (lf 9150566957436944203852) (lf 16443400389) (lf 16443400389)) (node (lf 136905641320629) (lf 891789699013197836) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112709673787525) (lf 918841536836894748) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170901) (lf 6863008536317934354460) (lf 12148170901) (lf 12148170901)) (node (lf 53332555817037) (lf 882810540257738772) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245805) (lf 120958225186866) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268876947) (lf 1117002671837872200) (lf 10268876947) (lf 10268876947)) (node (lf 1630403) (lf 1008908577555300396) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 134155384815672) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 134156257230956) (lf 3178761) (lf 3178761))) (node (node (lf 85837127537679366701088780) (lf 8264952072126085890064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8043708269824413548682) (lf 9298086853637220974644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057823949) (lf 458760) (lf 132507057823949) (lf 132507057823949)) (lf 3260743))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 1053944579064422538) (lf 7600959361861928157208) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12618104422856248672278) (lf 9298276025712291807322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 93468420816916) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 123158389325868) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136309) (lf 7896107269240841109532) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 122609103093798) (lf 14832853197) (lf 14832853197)) (node (lf 974959) (lf 115455700910136) (lf 974959) (lf 974959))) (node (node (lf 1677910035) (lf 1135020368882270286) (lf 1677910035) (lf 1677910035)) (node (lf 47834058006599) (lf 1080981565829988396) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 14966931530) (lf 7047274567) (lf 7047274567)) (lf 3178773)) (node (node (lf 778273) (lf 9150503874056812068880) (lf 778273) (lf 778273)) (node (lf 12249124496039062568972) (lf 8855337975369133785142) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194347) (lf 990902974870536200) (lf 16175194347) (lf 16175194347)) (lf 3162451))) (node (node (node (lf 9740205143287027277830) (lf 927848735286345744) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16174669969) (lf 8855446045267516456984) (lf 16174669969) (lf 16174669969)) (node (lf 14430052505) (lf 122608700391432) (lf 14430052505) (lf 14430052505)) (node (lf 70926621122617) (lf 115458653700116) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1224996691971784712) (lf 918841538447507508) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1126004372998078618) (lf 8265105201110486532124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811278492) (lf 14966669354) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1958079) (lf 129755526299716) (lf 1958079) (lf 1958079))) (node (node (lf 31337759285257) (lf 1135043458626453624) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466157489772093634) (lf 7600959373956556062766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860028488) (lf 16376389748) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3260711)) (node (node (lf 1564823) (lf 6862891440528599253016) (lf 1564823) (lf 1564823)) (node (lf 8707854107422429315212) (lf 8265060181606887161914) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657395039200706664) (lf 81373255860236) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3293533)))) (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 1134990677302935576) (lf 15100813457) (lf 15100813457)) (node (lf 12470512453668770955282) (lf 8855446071655795523656) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2007157) (lf 990868890009927692) (lf 2007157) (lf 2007157))) (node (node (lf 24740152582149) (lf 1080971123154092056) (lf 24740152582149) (lf 24740152582149)) (node (lf 1089973376620322962) (lf 7379481341585722294300) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357961242) (lf 14966423564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 1099008059235991590) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 1220629) (lf 1220629)) (node (lf 8388976669) (lf 1116991671687872556) (lf 8388976669) (lf 8388976669)) (node (lf 942183) (lf 107764957872184) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 134153975529546) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 819734300642869264) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385855918146) (lf 8855337974269622157364) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792478797) (lf 76972793364488) (lf 68726792478797) (lf 68726792478797)) (lf 3440961))) (node (node (node (lf 872488965) (lf 3342709) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 7600878297068635340824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2007261) (lf 9150666036628746534988) (lf 2007261) (lf 2007261)) (node (lf 139104933028069) (lf 115458116829196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7526974222789667537028) (lf 1008913529384468508) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152566751380) (lf 8264961085922410414108) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398229021) (lf 9932890132) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 13153894456) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86321931657349) (lf 927853686511222860) (lf 86321931657349) (lf 86321931657349)) (node (lf 55530505183301) (lf 918844280247222316) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852597349) (lf 14966882372) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 9003074078436385194076) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 7379517363785671557136) (lf 88521223348365) (lf 88521223348365)) (node (lf 1679437) (lf 8265123228703135580212) (lf 1679437) (lf 1679437)) (node (lf 1135039063399416036) (lf 134148203675656) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490121))) (node (node (node (lf 13355835527) (lf 107214463729699) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 9298059816646293913624) (lf 7315234829) (lf 7315234829)) (node (lf 16577650887) (lf 9298276037806919712880) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 990873288056438804) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 878300895061114926) (lf 13892722831) (lf 13892722831)) (node (lf 3825639449) (lf 9150485866255372320796) (lf 3825639449) (lf 3825639449)) (node (lf 121510733389981) (lf 122609640030246) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105591) (lf 129749620686904) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 1117010368419266646) (lf 5838921751) (lf 5838921751)) (node (lf 47833655336967) (lf 1135026961187029036) (lf 47833655336967) (lf 47833655336967)) (node (lf 6912794663) (lf 1099000918181838922) (lf 6912794663) (lf 6912794663)) (lf 3293461)) (node (node (lf 778255) (lf 8265123208911926280208) (lf 778255) (lf 778255)) (node (lf 112713566560397) (lf 9298077847537477845046) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 851976) (lf 16040943823) (lf 16040943823)) (lf 3293523))) (node (node (node (lf 2885787659) (lf 1080971122617221136) (lf 2885787659) (lf 2885787659)) (node (lf 63225878437907) (lf 9298239960631389061144) (lf 63225878437907) (lf 63225878437907)) (node (lf 1843353) (lf 1826824) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259417144) (lf 134150351650836) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 87970662170764) (lf 1008905279020367907) (lf 87970662170764) (lf 87970662170764)) (node (lf 483373) (lf 9298140883638609985564) (lf 483373) (lf 483373)) (node (lf 778327) (lf 105014769811498) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 1062957271447568452) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428900450345598984) (lf 6715299469142098378768) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8486466157489704943750) (lf 9150512897748741242926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 1099000918718709842) (lf 7449960491) (lf 7449960491)) (lf 3195179)) (node (node (lf 8191210140627507527822) (lf 8264843990133075312664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879339945998) (lf 9150666026733141884986) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 76969572352012) (lf 1990771) (lf 1990771)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 9150368770466037219352) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 9298239987019668127816) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250681444) (lf 7305793435686459179020) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42334217805837) (lf 85764860043292) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 6862999529118679597084) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733373595) (lf 105012756545548) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 107763548586026) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 83417800140907063963435012) (lf 1116999922454822970) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1056825) (lf 918834384642424876) (lf 1056825) (lf 1056825)) (node (lf 1925349) (lf 778296) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 14093713490) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 1116971880478507024) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 7896125296833490157620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722466349) (lf 9932275720) (lf 62129722466349) (lf 62129722466349)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 9150404799263056248856) (lf 102816082649227) (lf 102816082649227)) (node (lf 2007189) (lf 8265123242996786741326) (lf 2007189) (lf 2007189)) (node (lf 136905641205941) (lf 134149814779916) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 918820095555379332) (lf 107214061027372) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11437512781245968597014) (lf 7379535384781250838556) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725987057693) (lf 1004423673115541524) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 13288128568) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268876933) (lf 1117004870861127756) (lf 10268876933) (lf 10268876933)) (node (lf 11953940559313576148996) (lf 1135017065582231596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 107764958167108) (lf 7852564549) (lf 7852564549)) (lf 3326221)) (node (node (lf 720662262378037388) (lf 9297996761853464100880) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 59929625469003) (lf 9150593965840568942644) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399366860) (lf 990899676335603720) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3260747))) (node (node (node (lf 40133852209159) (lf 136352529055779) (lf 40133852209159) (lf 40133852209159)) (node (lf 1360147563759878158) (lf 9150503878454858579992) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1843415) (lf 122605478772744) (lf 1843415) (lf 1843415)) (node (lf 16577880279) (lf 882786897804951572) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 927848737299611694) (lf 13892706439) (lf 13892706439)) (node (lf 11511308765289750364184) (lf 8043699236229295472668) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101304989) (lf 105014769418282) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 7748524331441874059332) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 1117012567442522202) (lf 14429659287) (lf 14429659287)) (node (lf 127007486189767) (lf 1117024657037197356) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 14967079004) (lf 66528037642343) (lf 66528037642343)) (lf 3490073)) (node (node (lf 1319055) (lf 9298167898639304491024) (lf 1319055) (lf 1319055)) (node (lf 130306960629957) (lf 9150666024534118629430) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040714415) (lf 115455700910088) (lf 16040714415) (lf 16040714415)) (lf 3490135))) (node (node (node (lf 9597722763) (lf 878287699444989976) (lf 9597722763) (lf 9597722763)) (node (lf 102816619602099) (lf 819740897712635932) (lf 102816619602099) (lf 102816619602099)) (node (lf 16711950537) (lf 129757338238984) (lf 16711950537) (lf 16711950537)) (node (lf 2056315) (lf 11408850982) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 1116999922052169780) (lf 5570207763) (lf 5570207763)) (node (lf 3959791645) (lf 9150666010240467468316) (lf 3959791645) (lf 3959791645)) (node (lf 1827031) (lf 105015306289202) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 909835983359918150) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269787) (lf 9150269686876188377104) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 8855256909476329340980) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 134153237332072) (lf 16846266603) (lf 16846266603)) (lf 3359023)) (node (node (lf 6509830173) (lf 783709901133545496) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 8043699260418551283784) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 1062926485121449996) (lf 7718199347) (lf 7718199347)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 15302295684) (lf 8043591147639215128600) (lf 15302295684) (lf 15302295684)) (node (lf 2007251) (lf 8043744298613848326220) (lf 2007251) (lf 2007251)) (node (lf 13724936101522781798452) (lf 882782499758440460) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321394720907) (lf 819740897712562204) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825639445) (lf 8264952078723155656732) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956933029675162) (lf 860280997248581652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566573) (lf 134151828045866) (lf 8389566573) (lf 8389566573))) (node (node (lf 10182836931262867980292) (lf 963880284506996808) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 581699) (lf 1135007169977434156) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 122610311200824) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 129757136912476) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 6862999522521609830416) (lf 1946329101) (lf 1946329101)) (node (lf 129207314784459) (lf 9150503893848021368884) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091627) (lf 6979633160) (lf 139104396091627) (lf 139104396091627)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 102266259726474) (lf 8264979098121896673304) (lf 102266259726474) (lf 102266259726474)) (node (lf 16443285653) (lf 8855446081551400173658) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 1062926485121990668) (lf 16980549813) (lf 16980549813))) (node (node (lf 3154255887) (lf 112163272884268) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161174) (lf 8855274910680699322396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839492372788972978204) (lf 122607492284454) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1153060609204256988) (lf 14764703800) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12147990677) (lf 981897981551394894) (lf 12147990677) (lf 12147990677)) (node (lf 15369609413) (lf 1080976068271767596) (lf 15369609413) (lf 15369609413)) (node (lf 2007269) (lf 1099000917779185732) (lf 2007269) (lf 2007269)) (lf 3457297)) (node (node (lf 990878240020267148) (lf 9150485859658302554128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 51132458639373) (lf 9298276004821570879540) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 13288128520) (lf 7584211023) (lf 7584211023)) (lf 3359055))) (node (node (node (lf 40133852274697) (lf 878300893047848976) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384971407) (lf 9298086838244058185752) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101255881) (lf 122607492284424) (lf 15101255881) (lf 15101255881)) (node (lf 16577650871) (lf 8117459186528457113620) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 1116999921649516590) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816351084699) (lf 9298077833243826683932) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 1004411579963850794) (lf 16980353229) (lf 16980353229)) (node (lf 2023663) (lf 8707773037675025088580) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 1135030259721961507) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 9150395804158429397038) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 15838576735) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490079)) (node (node (lf 1269903) (lf 702645107706527768) (lf 1269903) (lf 1269903)) (node (lf 1062970472097464516) (lf 8265042167208377647162) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577380161132323242088) (lf 666609713215078412) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490139))) (node (node (node (lf 11476787339) (lf 878300893584719896) (lf 11476787339) (lf 11476787339)) (node (lf 133603213615283) (lf 927827290380140572) (lf 133603213615283) (lf 133603213615283)) (node (lf 1117015867253129368) (lf 122604942049292) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8255266875) (lf 13153894438) (lf 8255266875) (lf 8255266875))) (node (node (lf 10403094675) (lf 878304194132918326) (lf 10403094675) (lf 10403094675)) (node (lf 434205) (lf 819754091852234796) (lf 434205) (lf 434205)) (node (lf 12987084341976450695200) (lf 1004413779524010034) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056865) (lf 129755660517446) (lf 1056865) (lf 1056865))) (node (node (lf 6107127827) (lf 6862891436130552741904) (lf 6107127827) (lf 6107127827)) (node (lf 13490512069) (lf 7600896326860307644468) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 765688905285599240) (lf 16040943787) (lf 16040943787)) (lf 3326259)) (node (node (lf 270353) (lf 900803493190008856) (lf 270353) (lf 270353)) (node (lf 8781650092016033906830) (lf 8265069196502723313736) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 765688909446594572) (lf 16443662547) (lf 16443662547)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 1008889885857513496) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668972421186) (lf 8855419050058031251528) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315699) (lf 882782497342423052) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 927848735823216664) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376620331187) (lf 1116978477548273692) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 50033349713947) (lf 1004410478438940684) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 852006) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 981891933365026870) (lf 14161240211) (lf 14161240211)) (node (lf 3557138461) (lf 981883680853491756) (lf 3557138461) (lf 3557138461)) (node (lf 876645) (lf 1062954527366152242) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 120959835799626) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361547) (lf 9150287701274697891856) (lf 10537361547) (lf 10537361547)) (node (lf 58829979623499) (lf 7527172400960118521908) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 9395339272) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3228021) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 6863008534118911098904) (lf 32438747504683) (lf 32438747504683)) (node (lf 14161584277) (lf 9298140910026889052236) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 111060070252556) (lf 16980549875) (lf 16980549875))) (node (node (lf 112710479126669) (lf 927848736091652124) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154611) (lf 7379517370382741323804) (lf 16443154611) (lf 16443154611)) (node (lf 68725987057755) (lf 1004410478975811604) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 11946229810) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99516339626131) (lf 1135017065582231587) (lf 99516339626131) (lf 99516339626131)) (node (lf 1663171) (lf 1080966172666970156) (lf 1663171) (lf 1663171)) (node (lf 1089999768121016514) (lf 1004413780731969604) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3211529) (lf 8707854110164899299410) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 8855247882485865283600) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634004080183119200394) (lf 8265105214304626065460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 115454224302088) (lf 139104396091597) (lf 139104396091597)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 3020251149) (lf 8265042148516679974936) (lf 3020251149) (lf 3020251149)) (node (lf 12618104422856248573974) (lf 9150666047623862812768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 97866467393556) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 131954482479148) (lf 9731956875) (lf 9731956875)) (node (lf 3825655833) (lf 8043681221830785957916) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 1564710) (lf 16980353243) (lf 16980353243)) (node (lf 909407) (lf 120953259130936) (lf 909407) (lf 909407))) (node (node (lf 3691192343) (lf 981902379597906006) (lf 3691192343) (lf 3691192343)) (node (lf 56630151028807) (lf 1135024762163740716) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274535) (lf 1004418179181199434) (lf 7047274535) (lf 7047274535)) (lf 3195157)) (node (node (lf 221207) (lf 8043708236831480463376) (lf 221207) (lf 221207)) (node (lf 12249124504285601153036) (lf 9150485880549023481910) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 111057654333448) (lf 16175194343) (lf 16175194343)) (lf 3195219))) (node (node (node (lf 9740205143287027277828) (lf 963877532305375248) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1974417) (lf 9150593950447406153752) (lf 1974417) (lf 1974417)) (node (lf 16711868569) (lf 122608834625544) (lf 16711868569) (lf 16711868569)) (node (lf 66528306077753) (lf 120956211920916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971768328) (lf 927848737702264884) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1126004372998013082) (lf 8265123215508996046876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 945860936517435434) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 134153572876356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31338296188937) (lf 5756068777307456864272) (lf 31338296188937) (lf 31338296188937)) (node (lf 7896134315035445444742) (lf 8855337970971087274030) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 1004423677276291154) (lf 1925227) (lf 1925227)) (lf 3309863)) (node (node (lf 1826967) (lf 7379400274593406222360) (lf 1826967) (lf 1826967)) (node (lf 1062970472097415308) (lf 9298077849736501100602) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194349) (lf 666609717644263436) (lf 16175194349) (lf 16175194349)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 1008894837687255184) (lf 6715398552731947221016) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14698602707) (lf 9150593976835685220424) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867123) (lf 76972793724940) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 24740957921293) (lf 1116999920173121560) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 945860934504169484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 882798990016839722) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496403) (lf 1135014320695902262) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564859) (lf 1135006070465789996) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 122608700391480) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 8707854105766852788298) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 900799095143497744) (lf 14698111123) (lf 14698111123)) (node (lf 99739700883462732043010058) (lf 9150485879449511854132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722662957) (lf 1062926485121237000) (lf 62129722662957) (lf 62129722662957)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8043600154838469885976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810581) (lf 9298239989218691383372) (lf 1810581) (lf 1810581)) (node (lf 16980582645) (lf 120955675049996) (lf 16980582645) (lf 16980582645))) (node (node (lf 918813498284261508) (lf 1080971123422527516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 8855256896282189807644) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 14966489108) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 990899676335603768) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99516339658901) (lf 963882483530252364) (lf 99516339658901) (lf 99516339658901)) (node (lf 11953940561512800755778) (lf 1008916274136809516) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258181) (lf 945863686705791044) (lf 7047258181) (lf 7047258181)) (lf 3178765)) (node (node (lf 121506840682645) (lf 9150404794865009737744) (lf 121506840682645) (lf 121506840682645)) (node (lf 51132458688581) (lf 9150566944242804670516) (lf 51132458688581) (lf 51132458688581)) (node (lf 1080994218402152652) (lf 891820483057057800) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3162443))) (node (node (node (lf 13355901063) (lf 107214597963811) (lf 13355901063) (lf 13355901063)) (node (lf 1351139264859291660) (lf 8043699234030272217112) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14430036119) (lf 105012755791880) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 107762072190996) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 878301994572759086) (lf 11745222795) (lf 11745222795)) (node (lf 8120639541) (lf 9298059818845317169180) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 122610311200806) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 1099008059235991608) (lf 2105583) (lf 2105583))) (node (node (lf 10268893331) (lf 1135024766928781398) (lf 10268893331) (lf 10268893331)) (node (lf 98531217785703672605851654) (lf 1080987063388209196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 14093639762) (lf 16040911047) (lf 16040911047)) (lf 3326229)) (node (node (lf 10551960966120767406094) (lf 9298140877041540218896) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 130306960629963) (lf 9150512902146787754038) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943791) (lf 15838576648) (lf 16040943791) (lf 16040943791)) (lf 3359063))) (node (node (node (lf 5033271307) (lf 1116999919636250640) (lf 5033271307) (lf 5033271307)) (node (lf 92484965266054652776169490) (lf 9298275989428408090648) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2040009) (lf 122609640030216) (lf 2040009) (lf 2040009)) (node (lf 16712130805) (lf 8117513229723985657876) (lf 16712130805) (lf 16712130805))) (node (node (lf 1204243) (lf 1008905279020490804) (lf 1204243) (lf 1204243)) (node (lf 483357) (lf 8855446047466539712540) (lf 483357) (lf 483357)) (node (lf 778319) (lf 1062954526829281322) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 1098986069003403332) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268893333) (lf 6862873421732043227152) (lf 10268893333) (lf 10268893333)) (node (lf 1646665) (lf 7379517383576880857140) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 1062972122370768988) (lf 8255266859) (lf 8255266859)) (lf 3309867)) (node (node (lf 1318945) (lf 8855139800492854706200) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339913230) (lf 9298239979323086733370) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 882782497342275596) (lf 7852679251) (lf 7852679251)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 1482885) (lf 6715425574329711493144) (lf 1482885) (lf 1482885)) (node (lf 8929206034056095482002) (lf 9298276015816687157320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389300) (lf 7453367388276404027404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 81000833945388945089052676) (lf 85766403620892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187605) (lf 7379508363183486566428) (lf 3557187605) (lf 3557187605)) (node (lf 120410684874907) (lf 122604942589964) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615725) (lf 111062083518506) (lf 8389615725) (lf 8389615725))) (node (node (lf 10182728842672787832836) (lf 1135014320964337722) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 175930450837536) (lf 1008906378532012076) (lf 175930450837536) (lf 175930450837536)) (node (lf 1990885) (lf 1826872) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 129756465823826) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 1134986279256424464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410416455883) (lf 8043699249423435006004) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792233005) (lf 990873288056143880) (lf 68726792233005) (lf 68726792233005)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 9297978751853001097240) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443482309) (lf 8855419053356566134862) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 945832894541742092) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171471) (lf 107214463729708) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 7527109337371195686940) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718491165) (lf 105013293416468) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975708) (lf 13556596792) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147957909) (lf 1135019264605519907) (lf 12147957909) (lf 12147957909)) (node (lf 11953940561512599404548) (lf 963882476215304236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 1062957277017636932) (lf 16443613413) (lf 16443613413)) (lf 3375377)) (node (node (lf 8117288054694580748428) (lf 7527172381168909221904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688525) (lf 9298167918430513791028) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 107759119400968) (lf 1957999) (lf 1957999)) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 878285499884830736) (lf 13745036271621) (lf 13745036271621)) (node (lf 1360147563759845390) (lf 9298077831044803428376) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1761481) (lf 14965587976) (lf 1761481) (lf 1761481)) (node (lf 16577880247) (lf 8707745989688981749780) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 981891932828155950) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 8265060165114212745244) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 122606955462698) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056431) (lf 111063828348996) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 1135026965952036954) (lf 12282159251) (lf 12282159251)) (node (lf 113812943986823) (lf 1135039055815114796) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129454243913) (lf 1564776) (lf 62129454243913) (lf 62129454243913)) (lf 3391773)) (node (node (lf 1564833) (lf 9150666003643397701648) (lf 1564833) (lf 1564833)) (node (lf 121509793800333) (lf 9298239977124063477814) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855513644349823500462) (lf 120953259130888) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539287))) (node (node (node (lf 10403029131) (lf 83565836787736) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 837755296490553372) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101141145) (lf 134155384815624) (lf 15101141145) (lf 15101141145)) (node (lf 8389615707) (lf 11945787430) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 1135006070465789987) (lf 5570453523) (lf 5570453523)) (node (lf 8389091373) (lf 9298239962830412316700) (lf 8389091373) (lf 8389091373)) (node (lf 1827023) (lf 122607492333618) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 115462009143366) (lf 1056889) (lf 1056889))) (node (node (lf 1946378259) (lf 9297843639466133225488) (lf 1946378259) (lf 1946378259)) (node (lf 57729259970569) (lf 9150404814656219037748) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 1099008066416705644) (lf 15906726091) (lf 15906726091)) (lf 3162419)) (node (node (lf 2214797329) (lf 810731499300421656) (lf 2214797329) (lf 2214797329)) (node (lf 999912930287337614) (lf 8265060189303468556360) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111830139851395719213236274) (lf 1098955282677284876) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 8264952076524132401176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728661) (lf 9150548943038434689100) (lf 1728661) (lf 1728661)) (node (lf 13724936103172250566708) (lf 8707745985290935238668) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 112709673787531) (lf 878301993364799516) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852204085) (lf 8855247889082935050268) (lf 7852204085) (lf 7852204085)) (node (lf 9224371956933029609626) (lf 1004396185324437524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389566557) (lf 11945836594) (lf 8389566557) (lf 8389566557))) (node (node (lf 10182836931263069331460) (lf 981894683016511560) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 614467) (lf 900822184887795756) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 12818645048) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 134155183489116) (lf 3416479) (lf 3416479))) (node (node (lf 51129237020685) (lf 7379508356586416799760) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410282221707) (lf 9298077846437966217268) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057873101) (lf 11408850952) (lf 132507057873101) (lf 132507057873101)) (lf 3293509))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 128655344124075) (lf 8855274908481676066840) (lf 128655344124075) (lf 128655344124075)) (node (lf 1098999269451923604) (lf 9150593986731289870426) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9298276040563618513076) (lf 1098955282677825548) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301739535) (lf 113262784528428) (lf 5301739535) (lf 5301739535)) (node (lf 135252682399894) (lf 9150422815860589019164) (lf 135252682399894) (lf 135252682399894)) (node (lf 12839492374438441746460) (lf 14965735462) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1056879) (lf 852024) (lf 1056879) (lf 1056879))) (node (node (lf 12147925125) (lf 1008919579315667022) (lf 12147925125) (lf 12147925125)) (node (lf 13758931077) (lf 1117004865827602476) (lf 13758931077) (lf 13758931077)) (node (lf 1876165) (lf 13288333382) (lf 1876165) (lf 1876165)) (lf 3490065)) (node (node (lf 990879889489035404) (lf 9298059812248247402512) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 59928551661581) (lf 7379535399074901999670) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 945864778902454280) (lf 7584210991) (lf 7584210991)) (lf 3440975))) (node (node (node (lf 9739988966106397196292) (lf 878301992559493136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071961176664260750) (lf 8265123213309972791320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711950551) (lf 12818251784) (lf 16711950551) (lf 16711950551)) (node (lf 9150697582724241866934) (lf 111060607123476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 1135014320159031342) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001260109995) (lf 9150512887853136592924) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832738461) (lf 1004413778987139114) (lf 14832738461) (lf 14832738461)) (node (lf 2023647) (lf 115461874925636) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 1135030264486920288) (lf 14429905047) (lf 14429905047)) (node (lf 118211393151111) (lf 9297969756748374245422) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040712) (lf 15839518828) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522847)) (node (node (lf 1564827) (lf 6420169582758764707864) (lf 1564827) (lf 1564827)) (node (lf 990904631520952460) (lf 8855337977568157040698) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662171752) (lf 6567707499954620760076) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178845))) (node (node (node (lf 13624270987) (lf 878301993096364056) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 963856087935975452) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 1004400582834143244) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 107759119400998) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 900827140072210486) (lf 12013707411) (lf 12013707411)) (node (lf 1024053) (lf 837768490630152236) (lf 1024053) (lf 1024053)) (node (lf 12987084341976450695200) (lf 11946156082) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 134153707094086) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644171) (lf 7379400270195359711248) (lf 3959644171) (lf 3959644171)) (node (lf 13490503876) (lf 8043618184630142189620) (lf 13490503876) (lf 13490503876)) (node (lf 16846250187) (lf 801717702841434120) (lf 16846250187) (lf 16846250187)) (lf 3359031)) (node (node (lf 6509830161) (lf 918817891967926296) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 8855365006862502707272) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 7231925394598193938444) (lf 16443662515) (lf 16443662515)) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 1080947480969183256) (lf 10805780625) (lf 10805780625)) (node (lf 12470404365078690807826) (lf 9150566955237920948296) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16309182643) (lf 9395699724) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 963877532842246168) (lf 1155085) (lf 1155085)) (node (lf 1089971177462849682) (lf 1134992876326191132) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 67626072694811) (lf 12818939916) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315707) (lf 15838576678) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 14161436819) (lf 14161436819)) (node (lf 8389042221) (lf 1008905279020367916) (lf 8389042221) (lf 8389042221)) (node (lf 942181) (lf 1062972119552196658) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 13556842570) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 12550643867) (lf 12550643867)) (node (lf 50032947060747) (lf 7600959377255090946100) (lf 50032947060747) (lf 50032947060747)) (node (lf 62129722712141) (lf 945832893064773640) (lf 62129722712141) (lf 62129722712141)) (lf 3375425))) (node (node (node (lf 873778601320824964) (lf 3277173) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 25841543503883) (lf 7379517368183718068248) (lf 25841543503883) (lf 25841543503883)) (node (lf 16443400341) (lf 8855446073854818779212) (lf 16443400341) (lf 16443400341)) (node (lf 139104664576181) (lf 8117477196528920117260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112710479093893) (lf 963877533110681628) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 7527091322972686172188) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555816989) (lf 1004413777510744084) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 129754318340146) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537312403) (lf 1135017065582231619) (lf 10537312403) (lf 10537312403)) (node (lf 1728707) (lf 1116994970222805036) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 13154902084) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 9003074072938827055186) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230805) (lf 9150395787665754980368) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634058123378647646346) (lf 9150548929844295155764) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127590605) (lf 120952453529608) (lf 139104127590605) (lf 139104127590605)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 7315234859) (lf 8855337958876459368472) (lf 7315234859) (lf 7315234859)) (node (lf 103367511432038389123694614) (lf 9298240000213807661152) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896983) (lf 8117369114535909539860) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956871) (lf 136352529055788) (lf 9731956871) (lf 9731956871)) (node (lf 8120639543) (lf 8265042150715703230492) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 778278) (lf 14832853149) (lf 14832853149)) (node (lf 14093889000144529899614) (lf 1062970465587003448) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 5838675991) (lf 5838675991)) (node (lf 43435608825863) (lf 1008926169741606956) (lf 43435608825863) (lf 43435608825863)) (node (lf 7449927751) (lf 1062960575552520266) (lf 7449927751) (lf 7449927751)) (lf 3227925)) (node (node (lf 221199) (lf 8265069165716397735952) (lf 221199) (lf 221199)) (node (lf 12249124504285601103884) (lf 9298059833138968330294) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194319) (lf 14093533192) (lf 16175194319) (lf 16175194319)) (lf 3227987))) (node (node (node (lf 1138699) (lf 981891930814890000) (lf 1138699) (lf 1138699)) (node (lf 16107552912) (lf 9298167903037351002136) (lf 16107552912) (lf 16107552912)) (node (lf 1843401) (lf 1564680) (lf 1843401) (lf 1843401)) (node (lf 13872528070710259515496) (lf 9932963860) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956877) (lf 963877534721294388) (lf 9731956877) (lf 9731956877)) (node (lf 9224227823600260169882) (lf 8855419025868775440412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1004418177033715754) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 990899677141106756) (lf 2105473) (lf 2105473))) (node (node (lf 10330320810210796666888) (lf 684626311150501904) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8486430125394151096454) (lf 9150485876150976970798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1062964973599031378) (lf 7315742795) (lf 7315742795)) (lf 3326247)) (node (node (lf 1564815) (lf 7526974227183351070744) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 9150566947541339553850) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 8707529812508821061644) (lf 17248952557) (lf 17248952557)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 319523) (lf 7379481339386699038744) (lf 319523) (lf 319523)) (node (lf 14430134419) (lf 9298167929425630068808) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867109) (lf 1062926485121597452) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 42333143965709) (lf 1134990677302861848) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639475) (lf 9297942725255005323292) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825607806998102042) (lf 1004418175020449804) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 11408965674) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944596496389) (lf 900827140340645946) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564855) (lf 837769590141796396) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 122609103093816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1062960569982451786) (lf 3195139) (lf 3195139))) (node (node (lf 12550627467) (lf 918813493921415184) (lf 12550627467) (lf 12550627467)) (node (lf 99740291179273090748661770) (lf 9298059832039456702516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930637) (lf 1098955282677071880) (lf 68727060930637) (lf 68727060930637)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 8264961083723387158552) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2007237) (lf 9298276018015710412876) (lf 2007237) (lf 2007237)) (node (lf 139104933028021) (lf 9396092940) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 918820095555379338) (lf 1116999920441557020) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057741) (lf 945860935041040404) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664527069) (lf 107759119401016) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537345173) (lf 1008918479804039244) (lf 10537345173) (lf 10537345173)) (node (lf 11953832472922519257092) (lf 1080973869248479276) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852630117) (lf 1004418178778546244) (lf 7852630117) (lf 7852630117)) (lf 3195149)) (node (node (lf 121506840682637) (lf 7379535378184181071888) (lf 121506840682637) (lf 121506840682637)) (node (lf 59928551710789) (lf 9298140896832749518900) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416012) (lf 13153894408) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3195211))) (node (node (node (lf 108861718642823) (lf 109964249595939) (lf 108861718642823) (lf 108861718642823)) (node (lf 1433647) (lf 8265060162915189489688) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 122604941836296) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 7748515297854340235284) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 900827139535339566) (lf 13892706443) (lf 13892706443)) (node (lf 66524279119897) (lf 7600977378459460927516) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305037) (lf 129757338239014) (lf 15101305037) (lf 15101305037)) (node (lf 2105567) (lf 7453376426261984362564) (lf 2105567) (lf 2105567))) (node (node (lf 10268893319) (lf 1008926176385433690) (lf 10268893319) (lf 10268893319)) (node (lf 98531217821732469624815622) (lf 1117015860944044076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 14966997074) (lf 16577781959) (lf 16577781959)) (lf 3375385)) (node (node (lf 1319067) (lf 8855446040869469945872) (lf 1319067) (lf 1319067)) (node (lf 121509793849485) (lf 9298086854736732602422) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 16375513096) (lf 16040911055) (lf 16040911055)) (lf 3424599))) (node (node (node (lf 2885902347) (lf 1134986279256350736) (lf 2885902347) (lf 2885902347)) (node (lf 92487031301390908245950482) (lf 783712100156801052) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1646745) (lf 122610311200776) (lf 1646745) (lf 1646745)) (node (lf 17249018101) (lf 8707854076080038838292) (lf 17249018101) (lf 17249018101))) (node (node (lf 1812111379) (lf 1008913530995081268) (lf 1812111379) (lf 1812111379)) (node (lf 1024059) (lf 9150593952646429409308) (lf 1024059) (lf 1024059)) (node (lf 1843423) (lf 1062972119015325738) (lf 1843423) (lf 1843423)) (node (lf 1056893) (lf 111063962566726) (lf 1056893) (lf 1056893))) (node (node (lf 10805780629) (lf 8264825971336519286800) (lf 10805780629) (lf 10805780629)) (node (lf 57729259987013) (lf 7527091336166825705524) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 1099000919389798492) (lf 7181262891) (lf 7181262891)) (lf 3326251)) (node (node (lf 2214830105) (lf 9150287705672744402968) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717255) (lf 9298276008120105762874) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 9395552268) (lf 7852679219) (lf 7852679219)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 1876149) (lf 7379508360984463310872) (lf 1876149) (lf 1876149)) (node (lf 1810643) (lf 8043708269816829296716) (lf 1810643) (lf 1810643)) (node (lf 13724936103172250681396) (lf 107761535320076) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 81000834017446539126980612) (lf 107212853051420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852171315) (lf 7527082315773431414812) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956933029675210) (lf 1099000914021089292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889492573) (lf 11409358890) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10182836931263069331474) (lf 918844288233209928) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1597507) (lf 1080963973643681836) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 115461539381304) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 134154512400466) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 6641611572038928285712) (lf 1286173) (lf 1286173)) (node (lf 129206509478091) (lf 8265060178308352278580) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016382146554406048989228) (lf 81370839941128) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 129204361715851) (lf 7379535382582227583000) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832672917) (lf 8855446074954330406990) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 990868890815528972) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973579) (lf 107214597963820) (lf 1140973579) (lf 1140973579)) (node (lf 104465887019158) (lf 7600896313666168111132) (lf 104465887019158) (lf 104465887019158)) (node (lf 12839492374438441861196) (lf 1062954525352886292) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153060609606910172) (lf 990902974870536248) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 99516339626117) (lf 1135019269370642508) (lf 99516339626117) (lf 99516339626117)) (node (lf 13758963909) (lf 981896874993221676) (lf 13758963909) (lf 13758963909)) (node (lf 15906676933) (lf 1062972120760156228) (lf 15906676933) (lf 15906676933)) (lf 3408145)) (node (node (lf 990879889489084564) (lf 8265042144118633463824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 59928551710733) (lf 9150666023434607001652) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 1062957271447273480) (lf 7584211051) (lf 7584211051)) (lf 3342667))) (node (node (node (lf 40133315338245) (lf 878287698908119056) (lf 40133315338245) (lf 40133315338245)) (node (lf 11745452175) (lf 8855364980474223640600) (lf 11745452175) (lf 11745452175)) (node (lf 2040023) (lf 105014769303560) (lf 2040023) (lf 2040023)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 1008913530592428078) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840811) (lf 8855355975473992138780) (lf 3959840811) (lf 3959840811)) (node (lf 123709890863261) (lf 882810541734133802) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056415) (lf 8117477227315245695044) (lf 2056415) (lf 2056415))) (node (node (lf 14429642899) (lf 1080987068958376032) (lf 14429642899) (lf 14429642899)) (node (lf 127008023060679) (lf 1135043453861691436) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 852063) (lf 66528037642341) (lf 66528037642341)) (lf 3359007)) (node (node (lf 1826977) (lf 9298239956233342550032) (lf 1826977) (lf 1826977)) (node (lf 130305886822541) (lf 9298276005921082507318) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 129749620686856) (lf 1974385) (lf 1974385)) (lf 3359067))) (node (node (node (lf 11476770955) (lf 107212584615960) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 900805692213264412) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711950489) (lf 860268902083624972) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 458790) (lf 8389615675) (lf 8389615675))) (node (node (lf 82814444134824463330082835) (lf 1135006070465912884) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389091357) (lf 9298275991627431346204) (lf 8389091357) (lf 8389091357)) (node (lf 1843297) (lf 882810542271004722) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 120959567364166) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107144219) (lf 702640709660016656) (lf 6107144219) (lf 6107144219)) (node (lf 1477237857281687620) (lf 9297978767246163886132) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906726059) (lf 666609712007053320) (lf 15906726059) (lf 15906726059)) (lf 3195187)) (node (node (lf 270361) (lf 819738698689380376) (lf 270361) (lf 270361)) (node (lf 1071978770998050958) (lf 8855355999663247949896) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 7231889365801174908940) (lf 16577896691) (lf 16577896691)) (lf 3228003)))) (node (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 8855247886883911794712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832787653) (lf 8265123241897275113548) (lf 14832787653) (lf 14832787653)) (node (lf 139104933028083) (lf 9002893890470824935436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112710479093899) (lf 878304192388087836) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 9150395794262824747036) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 105013293023252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389501021) (lf 107764085456946) (lf 8389501021) (lf 8389501021))) (node (node (lf 86321931657363) (lf 1008916280780783688) (lf 86321931657363) (lf 86321931657363)) (node (lf 680003) (lf 918836583665713196) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 129755190755384) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 15838576744) (lf 3482023) (lf 3482023))) (node (node (lf 6241361941) (lf 7527082309176361648144) (lf 6241361941) (lf 6241361941)) (node (lf 129206509461643) (lf 8265069185507607035956) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104127639757) (lf 11945787400) (lf 139104127639757) (lf 139104127639757)) (lf 3342661))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 128654538793098) (lf 9150422813661565763608) (lf 128654538793098) (lf 128654538793098)) (node (lf 1761367) (lf 9298167939321234718810) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 9003074034455920082956) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 117660831105068) (lf 5301723147) (lf 5301723147)) (node (lf 3825655861) (lf 9297996768450533867548) (lf 3825655861) (lf 3825655861)) (node (lf 15101305051) (lf 122608700391462) (lf 15101305051) (lf 15101305051)) (node (lf 1056863) (lf 15838576696) (lf 1056863) (lf 1056863))) (node (node (lf 6641530511650192507012) (lf 1080977173353726030) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8412634141899923931268) (lf 1135019264605519916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1062972120894373958) (lf 1892455) (lf 1892455)) (lf 3522833)) (node (node (lf 270359) (lf 7896125277042280857616) (lf 270359) (lf 270359)) (node (lf 59929625468941) (lf 7527172402059630149686) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449960495) (lf 990900775847247880) (lf 7449960495) (lf 7449960495)) (lf 3457359))) (node (node (node (lf 9740205138888510980100) (lf 900827137522073616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433745) (lf 9150566928849641881624) (lf 1433745) (lf 1433745)) (node (lf 15101255833) (lf 14965735432) (lf 15101255833) (lf 15101255833)) (node (lf 2039929) (lf 8117477200926966628372) (lf 2039929) (lf 2039929))) (node (node (lf 1224988445433233416) (lf 878304193998700596) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 855786745484361882) (lf 9298086840443081441308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980353181) (lf 12819185706) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 120959433146436) (lf 2023615) (lf 2023615))) (node (node (lf 7896026202252887867526) (lf 1117024662070427760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127007486173319) (lf 9150404811357684154414) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196222757368004680) (lf 16376127604) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3162407)) (node (node (lf 1826971) (lf 6641530511643681980440) (lf 1826971) (lf 1826971)) (node (lf 1062962225558880396) (lf 9150485882748046737466) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200723052) (lf 666609714423037964) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244381))) (node (node (node (lf 11476885643) (lf 878304192119652376) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 981870486713892892) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 105012756152332) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 13288128550) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 918841538581725238) (lf 12013723795) (lf 12013723795)) (node (lf 368669) (lf 900818886352863276) (lf 368669) (lf 368669)) (node (lf 1585337444088922144) (lf 1004418177570586674) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050865) (lf 945864780378947654) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107127819) (lf 7526974222785304559632) (lf 6107127819) (lf 6107127819)) (node (lf 1663051) (lf 8264979113515059462196) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 76969572139016) (lf 16846250155) (lf 16846250155)) (lf 3424567)) (node (node (lf 794657) (lf 927825091356885016) (lf 794657) (lf 794657)) (node (lf 63228026216531) (lf 8855401035659521736776) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 97865930522636) (lf 16577880275) (lf 16577880275)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p28742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8402b80e90151015e07d80f903d5001e06c80bd00aa015c05d8007034600b4014822b0a7a14141eb8e6904363c7c75f828d05460aa47538f2305a63a1a282c029016600a429e8321043604ec19f8e410f4a0dec72b422b805e00b4014822b1c9a3b8c29c8eab04360a3415482a31dca3a7c1698e7a891f1dd441c882085a7199416942f38f921d7a115c02f1e9a00bc01680291ca608ac28241a39bda0bca003c1a30176015c02a80bd01b2001c24746b98ba60fda2b5c4f50ba60fea1c7c6b90d921aea004c04d004d001e01680070f0615ac1c783ab079639740048dff1c810e3e01480ad00ee01e47208e5d0ace0e3c721456b8a7a00a438f821b07560f2c14682a3055215ac2948e891cee3a0473a869b0cca00242f787b50c2a1c5c414456b8a521514400875f0ec21c3438887ff0f5e157c0048f0b0cca3ad2004c009000615aa3c1c02f005a1e0c726476b82a205c21c7c5290012000c2a288010ebe1d8438687110ffe1dac3d7855d0f8a164c1c74783805e00a43c1821b05523b946fe8e7a8f0714ec0178ee5005e1e0c6fec5290a8a20043af870d0ffe157c3328eaa8ecf13d41fb45058a0a086c1548eec8a0b14ec7764007805a399c282853d1cfa0eac1e5802904360a8c0048007000600047428f071d7a37f4752471b8e361d9a73ec0290e3d1e9600480070002152c10f834d0eca1f943d2422b84360a8c1158eae9bfb0abc2b3838f1bfa0872115c02904360a34003800500023a841158e7c891f02ec6f6848e9c3f3b643b44e018d8e17844208811908620426ffc8011bfb1d8441d87ae9bdb00ac01684311bc5378641c87ac891f015c02a82f3805e00ac179848f1bd91c7e29e821b08761c7a409c2a90a76086a3d0c70d0f41200600380010a8a087a38fc13b0e3d1f2641c87fe8e3f161421b813513b6279c2c9859513da27c438ec6ff0d750f0e017802b1c2d0bce17983c28adb20e43b441a38ada068c06c802d0e3e1c743c147c5800e000c2b4822c8e3b14f40cb80290166086c1eb828d1c8239dc74382a9054614a4744871d1ce9054e0a981ea8f0700bc73d47558e261f2238fc1a30ada1d5438f47778a860d3238ec69b0cca17bc38e86148eab00a429e821b051a00ac0168ddb1bd60aa41518df51bd214ac2f786650c321c7600380050e391c8638888008e3f00bc0158dec8e3b2084386877505da09c22b6c1a31d0914160178ee0878700ac6f841a38176015c02a80bd01b2068c0cb83c30a8a0004003821f0ec21c443d7802f0a0a00a40048003016602a41d5807700f23a4c1eb8e990ad63a52282c5450002001c10f87610e221ddc014848f0a7a086c146802b005a378c70382a30a0a37fa2b5c567071d14160038005055e0bb4136448f8002001c2a2821f0ebe1c343ff802f005600b40148de11c0a141410d828d1bfa0aa424782d28a0b149c29d855f091f199470f43c380520bcc05480771d2d0bce015802f005a00a40038005000238047a5828d1bca0aa47068e3d04570abc2f7821d04de1d8441d8776834702ec02b81cb038e0704017802b005a001c001800105e61e0c2a2821f0ebe1d8438687110fba1ffc3b587c5045a08ac282850d0ad215ac2b6856f0aba157c37885df1022204c40b87210e3a1c7c3eb88410eaa1ee43f686c703460f0c32182f7091d3b6641c88088f071e0c1798197017602f406c8ed89bfb37841518dfc9db300bc015802d0052380405980a900f23b642b4856f1eb53b6601480a900f202cc1d58009000e000c000822d0ed21dac3b6870d0e221c5c40487610f6a087c1c78f5d0a06166434f8ed907aa3c127a8c83b0ec11e0e17980bb000e000c0008783043e1d84388876b05ae08aa7a6c53d0a723baa3c1c00700060004284822d1ea21daa179c0bb00ae072c0e381c1005e00ac016800700021e0c2a2821f0ebe1d8438687110fba1ffc3b587c505e6141428685690ad615b42b7855d0abe1bc42ef88111026205c390871d0e3e1f5c42087550f721fb436381a30786190c185848f9e9a13fc24784b685e702ec003800305e608c23c1c7830176001c0008f57043e1d84388876b032e02ec06c802f005600b4014800700060bcc12382310ade380405980a900f23d6a700ce011e953d5e3c18197017602f406c800700061424179824704621db438b87b5005e00ac01680291eae3d74700ce01054637927aec0290012000c05980a9075601e41c78f5b9db20f5c7844f598e2e1ed27abc21b0a7a3b827a9c76110761daa3c1c3050176001c0008783043e1d8438882d70eee1dac0038005000609c428682308f0702ec2a28197017a036400380010f061ebc7a8c7110ec208741578ebc8f071514284802b005200240018f511ea60eac054838f00f23c1a169c00700020abc169878304393d5641c875e9ea700ac71747838ebe20e43c14f51816638ba7a7c5450abd3d36004800508113d2e10d853d1c353d26072873b8fda16ce40c873a82af055c0ad80268b5f16cc28985ae9e8f05640aa80269e8b053c0a680269e871a040c4849a9e8302ec0714f3f8b2a02441e24a33859a0afc1658a329e7b0ee46e44f3b81fa3ce62fe82869e6f07440ec81b89e6b06140c483a69e673ccc74e82971d813cce14e828f1d513cc60e981db03713cbe36886c9030e0b8a796c2cb059a2232197c319065d) (ReplayFast.packedGroup 6 0x20023a4c4e70e911f2618c87c890730dcc7cd48318a5e37b2416c52f1bf9209e7768ed8903f0edc7c44819877a3e1a40bc02f1c4d0cd618c83348fe30c647b5477786361dda3f2c03510751f6e37e8e4284db084c136422f842208ba118c211046108b6108822c87270c741c9479383f63d021a7c31b069d08861078220843f083c10f421d841e0872138c21304e10cc618c833088130c7c204434d86360d32202c31f0809101e18f8406891b13a424643eb89da0faa3abc7930ead03de3c980f68f231e4c3c8473f8f261cfa0e6c7f103991f063f887c08f571fc43ed473d8fe21cf23c2c7f10f551d4e3f8875280231e1400847338f0a1cca395c7850e551dee3c2877a8e2b1f9438a47e38fca1f8a3e5c7e50f95203e40c88168f7f20643df45f5906217d23e7c8310f9d1ff641f883c8fb320fc3ec47b9907e1ee23b8c83f0ee11fde42187f68e33210c38c47d790861f5a3e6c8430f991eee42187ba8efb210c3be47fb901e209a3f0c80f0fc11f7e41687de8f6320b43d84731905a1cc23aec8390eb91c2e41c870a8f8720e43e146c7908e1b1a3fcc8450d8d1fde42086c68beb207c2fa450f8ff2143a3fac7f70a1d1d763fa850e8eb71ff428747598ff6143a0e6c75b03991d5e3ae81cc8e831d640e647198eae073207bc74101ed004638c80108e2b1c54008470f8e1e0042385c70b0021122e274848a888713ac221444789d6111a220c4eb08811116275844487d313b41f443ed89da0fb21c6c31d07190e4618e839087170c741c5440b863e102a27dc4e709f513e627384f89fb307fc7dd4fb5861a3ed2169c4f105a53e761868f9c89fb07f427e4ea18df63a827c1c56f1f053d961928f649ecf0c947b34f6f8c0e3dba7abc3251ead1e0e18c87829ebb0c947ae471786421c5a7a6c4f11e993d0e2668f4284bb0c4412e43fb89ea0fea19fc321067d125e278849687530c941d443a3864a0e8a1d0c32507410fd627a83f487e713d41f943f989ea0fe215cc30f05710af618782bc85cf0c3417342e1861a0b8216fc30d05bd1056193841486d30c8c1b4445189e6114215bc30f056d0aee18782ba86d70c8c1b5436786460d9a1b1c32306c50d961918364874b0c941d243a7864a0e9a24fc4f1093d126e278849a893313c424c449d89e2127279ac3251e69140627785009faf05a47eac7eb0ea320c43a84fd3806a0cca7e8cf7d06651f4e3f887d28eff20c43bf4fcf8c323f361998fcb8f3a20a27e4c0f11f553f1e12b8fc580f608fa7e1c74b10513f062cd85a10a493efe341867d05153ef606880cd004d0cce18c83329f77139c37d84fa9f731a0426686b49f6f081c0b84fb58d060b8227fc4e709fd3ece2e285c30a493ec61878151056d3ebe3f5882f906220ba7d6c6cb0da61ac27d5c319006a04647be8332957b2c9c55e82eb150928fe51f82eb14113ea619285810a492c9e17f82ed164d0b8e18682e29f4f073c0ec81708edf1e143b74fa583ae07940b84fa39f3e08040ec81b69f430a2c0138233031e0b92137c21304dd3e7e10081709f3b1a0c1714f9b8a86011c2af8f9980c23e5e40287298fca1ca27cac0bb04a90b9618682e49f270c3434182e49f23061c0dc4f8f8b02020c1204f8d8a760a9410d4e298a5a157a70ac5d10b9a14924dac9b515820234595470d84921c325bacb751c2a38641d78e389c2b2dd470a83ad1c39389e1ba852d066538561d98b759c52389c1dc8e14942b28cc50a82c505a22dd250aca3314420b1c50a4f8b807a04fa616cc21185a12946134f89876a0ec47744f8780660cd27c2c30d0bf217f41704f83842201c411743358a620cd2386c3bd0a6215a418c821100d600cc386479d8fca1e727c0c53b0c791d2e3f2874a9eff00e410d4f7d8f3e1d363c2874c9ef7146428d868e87ef13bc06583f69ef316f405d825289fb139c37b84fc9eef14bc34d85988eeb20e43ba4f759eea16442c98c289eeb2ce42c78b509ee7032c0754f719ee23b8c2998f229ee314bc2988ee49edf041c20a4f6d8e4a1e5a7b5c02f06613da6191804b01aa0daa7b3c07907453d960c4818507451dce42187729ec707540f380ea902320443dd467f8cfe19f429240b3894e2cda057c0af002a02ca7aec07907493c267848ee31eba3b52784cf0907620ebc7184f099e120ef47124f619b5e3d7e6e683af1b813d761db83af1c2d3d6e2de85e08d7313d406a86b89eaf01e41d34f4d8d0a104424d4f4b9b5e37341de8d849ddb3bb477183bb1c613bb61dc83bf1c2d3b667168f1b077a3b7a757c78f0fdf1fc43f74ea183fe0c5274ac03700ae009a73ec30d0d16170c3724e5389e20c3434686e49c8718b435a41bd8c0e041c14341bb8376073c0de48098a1e20242cc483b853203c408d472590761c926ffc6830dc937f634c83bf0b310cb618c832c9013202441c87f49bdb1a6430d480b86320cd2400c0a9034a06ac0f547c986621f162cc87b58f321ebe416880a8f5b144c11f47698d36186a389c713104e186a386c22f0ed21c343ca83348f4b1eb441c87948f0714cc01a83348ec3181434682888ebf03cc08d474983e6073427d875710861f9a38fc80f0e911c5e01d833e8e23051c321816b0d7719ac282c7530fe220d2169c681093508ae03b80a8834714ac39287290e221c5c41188050c32142c2af40fb827e)) (q (ReplayFast.packedGroup 6 0xa243b086070935417e302849aa0ab0fac3dfc7bf0fd940f60c18127036940ee29c85aaa04b03f41415015817a02ec5b54ffb864e0c9424c4841830e06da0a6c4dd03b2053c0a68ffb206e21027ffc39d032212727fec01d027d1ef681e87bc9f0f3e1c07147418ea21d027fbc03701513d0604b8f3b8e661e7a5dbc7210f2d2ece8128314975b3d0427d4ba18ea22e6e3c58314970316043b34b0b8a9e0da254fc6811ffd23ce19b83dc84a7094c4798265176d23ce54f905f09b22ecc1298f3b014a2e6c07380a101362c2c10188f30b262e841758b81061a061c7ce8f931fee128c5d684f11e8641d40f54ff79e3615dc12f823e9743094c54f8f3b014a2e6c585859320be13645d986fb03fe039c04384a1099a13ec5d687e90fda1ee440783c50bbe0dfc1c085b50ece2e8279dcb0b04a62a7c10190891e76417a7efcf3101d53cee26f8a9e974f062426081b8971b082c5adc7011fbd288611f823b0b0240524d3c2650b5d110629c821a84a72c2c54f8253030e420a129cf3b04a609845db4253a0762e6c79d8a9f20be13645d986fb04a62d6c04389a703fa2c2c2c98ffd05d62e0434182e5044601dc12c80ad006e06dc0eb8201144240ac5c690551fee128c5d08bad07f23d0c1a0835107fa2e9c0a384ff088241263e787eaa0772a7c82f8b0b05d62e043419061176e061c79d8a9f20be13645d986fb16b6021c4d381fd207641f481d8f3b20be2c2c1758b810d060b9412c823504ae0b8c5ad8a9f013e029c18884d917661bec1298087134e07f4479838f1aba1adc2fe90710d96080431b8a210a4a40ac5c68ff70aa20d4c5d0503ba0763cec82f8b0b05d62e0434182e504b208d412b82e316b62a7c04f80a7062213645d986fb04a6021c4d381fd11e616141c786b70bfa1b2c3679071040228848158b8d0c6e0cdc29283db0aa20d4c1d4503ba0be2c2c1758b810d06094c5ad8087134e2a7c26c8bb303fa40ec24e8ba106fe16ec05e904907d53cee54f905f04a62d6c831826696b7269c54f905f09b22ecc0fe8b0b11e61bec12981bb1e6e3cc45ad8c8b190e38b41758b81030e1a0c7c882e505c6080407e8a2120562e3479d8267046a08cc8358b9b09462eb409c849d004e0e94845c355009d41ae54f8b0b16b60bac5c0818720be1a0c47982530376322c64382e31e76099c4d384d9176607f437d906a9e771bfc35a86b70bfa3cec2f28fc10cb21b925adc253153e417c26c8bb30df6269c0fe8b0b01222e6c5ad82672116073c835cfed20d5422e5858a9f04a642267c8908385d62e025adca9f04a606ec82f85a52105094e54f905f09b22ecc37d89a703fa2c2c25084e1099a13ec5cd82eb0fda02445c085b304a6061c34182e501c22d6c11a8233017a0e9c35c8ba0a0bf417c58550878fda13fa54fcb0b05fe2a7a842c4d50a01420e1c7843b07c91f663ec87e8a01308143839008a08b081426b9044a10302f4070507f89b60f9283ec3d10d722e8483dc5bb017a211a825c58f209541e63e690778fce13fa83acf4703792eee0c18185004d1af60a2816a84a707f405d80e10e6a16cc3b987ed09f61af437682531776088c1128b8120e7061c7c95071836e07ac7a38f3aa0d723cc75082eb17023e4c11a906aa0df060c09381b6a0db1e94199506b8d06061c7ce8f371f22080450a82bd04fe1b2c32c86b70b4e1492834c6f703fa13fc829c5bd01761f9c3f687730b66203c7bc905301c1419e36586d30d6d419634186b69ffb02d406a8ffd108d418e37f8b0b05d62e040c386831f261adc03b859b047d418637f90610b4a1ada830c4e120bf0c045dd505d8ca61b9282dc38120b317041f546018c021b9282bc5c104a541562c984fd0fd21dc412650538492177a828c03d0435413e0198098a09b1a2c172504b817616f442350499f0e0382823c0bb01c141163838500a08715dc11e415389e6054a820c12b023e009a81fc7c10d8d40f63e7844489b31c0426c472f8e421cba81dc68103123ffa81cc4ff1faa05aa81bc0a7027206d281ac2bd142940ce20d86b0a0631b6c2f4502f86fe0faa816c70109aa3f82815c05b01ca40a639d84fea04f07840b850258ea605aa811cf470579408606183eca03f1644423501d8d1a127a80dc6490296111280cc1510575405e28a828685031a1c0c5828105cd40560c9849ca02709f415b501182a20af2807c3530a49403611f82e6a017051c0b5500989a61402803c189093940162dd83eaa007076c07550018cea12327ffc39509393ff62dd8ba09ff7080409781b49ff30e5435c4ff783fa16ec7eecfdd0bbd3fd61058ff3899e14022f1c1930d1a12722eec5e30d7a17727f8c33707c93fbe39e878e9fdb1e3c7edc7ef09fd136626c8fda9fd7169c31b86b09fd316cc0714fe7901e17827f2c07901613f8e340849c903b1e4440e4fe1841614027efc4d10a013f767c484fe9fb7081428047538ea61e3a7cdc38106863bba1bcc34306f13e263f7881a8e7f1cfc0714f878f761cd212ac5c104a93dae3aa879a9e9319d42454f418ffa1fa2776c79d0eb13b6603d80830ecd390e0fe80911e9213ea713c7150eb137f67a484fc9bdb0734363484781c2177c39fc73f103921162e383f8908714cc7e74841813e009a41fc5c70bd120f605e80e29077041c303828881f700dc07d4801806e) (ReplayFast.packedGroup 6 0x44c4296913b18f200d4199879f0f2e1d34390913318fa44e464b842b1922067c08d829b190131f627984f101da03cc0788c8f18fa181c20a513d81fa3e2a89dd137192a1b5c36781d703be1b7489d803518f20aa41518c81192e19c4171866521262af289dc28d192a44c42968c8106661e7c3cb874d0e4244cc3328c9705520a9463c8c7d01e2046c0cf842b19213dbe1938f6ea27319946404c7ba17a31ea89bc53920a144d627884f50aea0e82899c52d18f615142af913186ea313a897c643028e1bd416883150f161d443e7882f02d611141b9866aa25b1a340c982e4a14327a485089ea9bff1bfc6ff512b976e1572801c1cf20051c163828fe0a25313142d8511b8092087a87cc06d076a446a87ac50d08151de63e58778a1db43e420250a38542066c3af50258d02125a7e7c5770b593d462ba83a49ae716041d34d718a8a011410f4d678a860dcc023834c9abf0a843b4819b10521d2c3af4d398a8a41aa69ac54306e6157a387cf510e1d34ce3a681189a5b1b4c3658d178c721aca685c65b214533de05285ae99cb0abc68f4cd781ea17cc2054cb7875e159c2cc48378aea16c23bdc791106d1d6e138877b0eb532be0fb831499471bd433488370f220c5264fc6f50629326e1818b28991b0ee419a4c8388fe102a38dc71b0f3d31de285826e850b1c2c3a14229861a0c3c1148283050a005c411c5150435161e41086148453344464f828d04522c9c6858cf721ea33141078587190634b4876831f0bda1da466b88210ad21d742a28d328b0f0a34662820f0632161c6578c770bda43b434d8c9b0c3615a4410875d0a8a32d22c3c6d10b0a1b64359830f0dbe161c64390ed0ce233ac123869b16ae0b1c58d45878da2161436c86b3051a331410786df0a8a199433885870bda3234876869b19ca091c5ab458786321864410882910461d743ce87210f06161c2ad4c9f964e357a630c163194508a659382291abd2c9e186830f1a7108a66858cf721ea0c3436886df0c1631841148cb71ace00d407985ed1a3e0a7c3388b271ae108a66858cf70452327c63f4d0b861a0c3c1519024993f07540ee81b30c160c3436886df192619c4628c665157908a6873853921ea422466f8c51193e345c01a85ed01e60c64662820f1a3a31742a28817008a1e547aa870b0eba08a410f4ca386ea3eaa593c665164e18647e1811a98a3437c146860b03c61b440ea86df0ce205c46aa830d0cca28fc6518caf18a217b401783751f9d328e0b18c6698c3182c0f1830d0da2075436f8d350a7242246518d0b1a6619c463081710cca058c51f4cf799ee14ac2998d3299ef0c341878cf70a5a35cc69cc5fd054a0a1267bc26919ee0a9469c5127802e00840565125803602b2891c017004202c2890c04502c601723b4c5ed0ed1283616382d11419447e28a851f0b61447633286189eaf0f447ab482d8ad220b288dc47f0721446633281a2a22f0c44133511580be3e5c2ae51139eda0cca888c02f06663db402f510f81e2327a886c4170939442e3ca83328f471c4c3d15109826a05c2883c02f0f3e1e5c395872100c20b2471451058a3216c2881c5110a3216b2282c50502d1440636886df21ff18d4338463d8a3e18f22c5c58b0eb943f6023816300c133de186830f1a72438467b409780d6025a7edc5810106090a5e4ca53058a2f223c0d0a71fb61e0287dc0f30bda102287cc7550f4543de27680c3039925ae163896a9eaf15d47ab50f5861a0c3c879c1070c0e0a2a878c3d7067d43be34d8b56a1db0c3418890d8a1d7058c41c50e9858a2c62873c30d0622410a872c1191f861862871c53d1efd43862fe8284a1bf14e47bf50dd80d6026286dca9305de2a8286cc07704750d3e1b98543008e0d3a86bc36f0a8638a286ac5f301ea1022869cb6d058a285a868c7fb0c31433e39d90aea19b19dc3fb46018c0a1802865c7071fc1432631286371c29431e3218666a18b030c82c50c38eaa143a860c643028e11125d6cbad0d4142fe03e807307bd41560fe80bd20aa13fa85ec045005e01847b6832e801307ac08080088e9f190c0a381f902d21d3c3e6844521770d041be50b983261a3424d50b7818a031c01350b58412421638090849fdf3fbc18a50b389460e0478250778f7641da840c1fd210142c619b843ca15f07f427f50ad828e190c22150ab894a308a854cf47004e09d415d4e9580ee3a52613cc271eea2d3281cc2c92071429e16481450c8a0aca613cf75188e165461341bf8c86427441a87ef0fa613fc0df8442a14b42945a584a7150d429625284b314fd428e0ae8450a14312944f8509f83f205aa84ec6430cd140e60a290389daf2dd440f8ed7077a3c32080c105020207aa84dc5930b1e2d5a84cc4af0962128c57550979416163c50350958b2629aa849c13b036542460dc8f91030a090281cc6f303f240e2847c30d030e07aa81ec18705c90cf626e80a7067a0f9235ec05b0d7940de26e9037207a009a5c0c23f0b962e02846c5d301aa0fe2844c2a320a1420e03b900f8aee08fa7f5c1871f392a7e15f89ac94433ffc0c98a2105c9104619b84db0d020e5454f8feb092e0f6c0ed84110b3e403c1fa507d8e76038283dc6f703fa41ea83ac1230266009a838c1fd2052038a82fd05f031a0a0a835c0450441418e02d816aa0bf06f482f8284a0c3))) (q (q (ReplayFast.packedGroup 6 0x1514281853f09e613d41b18cbb18aa0db41bd80f102c63eac65f40978216025a409cf550e451ebe03b823e8f4f10cc656475b8e561e9a386c537007643c234bc0971959184e30c8c7d0ab508b6116832c812f10b404b443b83fa37f204bc6d70d9e10ec6569143195a10ec04b803d1026184c6ba869f1add184e34e869b1ad9025e656803d0876025c6ac86cf0dba204c33886131ade346c3328d1b03ca1b7415e8ccd17ae0abc680869381fa0a8c80b90888c271b3c36e803d102619c46ac86930c2634546ac8d630cca0a7409d82528c2713c4309869705fe2baa34bc613007a1a5c690824719aa454403b8d0f016211fc1ed84251a311a5e17f81e50dba2bdc16382bd15611a4e27781d703be13c464b8c81037219946248c43094e2bda320cc4115e9184e27784f116962a1a21dc097195a184c15490df18f210ec64246139aa6356436b86cf03be1b7435a8c8b21be0a8c6b18d1505c619c434e866517de0bac5ab45eb827602ba284c0f50be61d6a04bc50922a2025c89a83c91986338c27884f50aea0ea4033913507920eac8b48d591aa634ac635879f0e6609146504097995a32e4284842d012d08b65db8e28812f10c46ac852922a2025c1168ce919b20c6420e8ce710321e6c3cb87fb0e42184c2f685ea8c2745446ac86931c52435c1b6914519b517ae34c8612845b10c46ac841d045a17ac2198d3a8bd73564218841d045a1a4c29486410bd610cc6b585f30e1a342416a80fd05460a22349cd590a8a10cc6684641863215a41088640845b15a41088529045a0c644168cb31aca17b4320ceed103108b62b48249042214a46978cbf045a34c204bc4311ab214a48a8841d0866025c66c8d2f197e34c469d8211049215a4116c31f077e1a642f68808812f45441bf822d012e33c43328cd4812f0ef401982491a0e025c637422d86da0dbc1ba914518c9025e2b4824900d60ef4019852909de139427884f50f92333c19886970d2619043ca879f0f3215b439987af045a437404b8597095a12cc05d85d9186640fc82c4c6f9ade31bc1548cee9a0f09241de8033083a20b46b28c6f0bda333a416c319105a1ed440c4cef8ad2197c29487c9199e1a442f58f80999f15a4108852906320cc43ca87990eba1ebc2a985969973356465c8ccf0a5a14ac8b68d36999f35642848cb9083a35a48a88cef1a7e333c27884f51e760e842b28513086234dc019910b063e08443ae85f32112341a79dcf3b005631ca79dc3ab1ab2142465c8d3f1e760cc469b916d1a7e45bc40187fb0a7a10746b4803d0bda086c14691070c313cee65c8d3f0f2e1c8479d916f999e157c690866522db10ec6ba51078cca348279dccb9010e10b41f24ccf8a8a333a6a5c021027d34fe1b691451a7e0dbc2188d36988331042538c4696972d442538b4a9a9303d41384d4586ea1fc2635c52d18d533ee1ba9106998700cc0158c628a1314242168cac996f15dc1204c6b86620dd46354c9983fe1bec18a8eaf1fb129fe79d833088071c2c201875c8a13142465649358a8a32623d2cacb094e3032284c4311aa629fc0438d590dae1b3c20e8d2b063214b401983bb0a121e946a28d4b0bda202c3ca8cc30eba084c67d8cb70d620f8c6a486991269330e2a28cc28f4b3564296916d077600cc87c87a51015142620e85091a9d45b620e8d4e8a13350c53f85091ac541c629683750abd2fce05e90708a13354c69583bb00663564296880b0f2a1f0c66b847f0ace1e5c390808709e245bc8b8837517e60f8c284866522d91426284855ea2e3316c65b8c72a2df354c69583bb00663564296880b0f2a1f0c3cb87210a120db42af8cd70ace35643328d2122db32dc67a4cbf8a8a32fa8b5c0fd051131be1ba8c6e996f14e48444cb38a8a3332658cc9d1f75329e2bb85aa994b1bdc7ee4c9d9f12177a53fcd59086632cc65383b500da327453f8423194a14b401991410f3e1ccc650c1a1013129fe659808703ae077c0da8cb108fe13c40d08a7e993b10cc6598ca7196e32e418e8d5919421e5429a8245193a45ac10d803f18a6205c6524ca18a6a32cc65383b51eaa091464e916b043600a401f8ca118a632646528375008a1514110852d220e202a8b5c5770a6a1b5c0ef82a50c760b8c2d582610479335e23f8cd6996f0ed46ac852922d632c42118ca50066202c3cc87af196d45ae2b3831d21f237843ca8819085e3292153c5fd01fa0a9c1444cb78d3e092c65b5169879a44d28b3c6670ff320bc3fc50a18bda42843af516586fa11ea8b1cfaf0cd53f5e0a381f90dda3f5c27d516183f2457e0b487510fd613fa001c3af0ace1f1c3aa87b10f360e440018334a2bb0114385515b8ace0ecc23f838a8e271c4c3cd51058a2244128accb97152e129c5ca51578762202a8aac0f3022920b6124882ca2a7147c20a4d339a661e7a8a8c4f109ea453e0418581075145362fe82888183006c05440bf817e0304385514b83ae077c89b90df0369452629d8f7ea28f13cc2788f6ea28b13cc27884f506c60d9428c801b0751450e89886b0a2830eec405513f8c761ad2850cfc30c35298631d8a5da14244fc52e84b314c144fe25384ad14cd44ee09d81b6a273030c82b51339ede10f2898c03d10253f9e7be8114992b06c40574c8f991e0c52648cf890bc1323e7f3878c98fb1fec4014c79992a) (ReplayFast.packedGroup 6 0x488e1638a30a44330441688a46a15335bc854521f8a9a0d8a2eac5110ba9487600d80131e8e013a90dcf0f075a3baa90cce5d1cd20ebc7264f2d9e5a094c168887aa42f0ba417d82fd157d285e16882cd142d48561668bc4a4271bd437c8c108bab144c2ea44b5896a12b460f4f018af20e92773c5591baa3c041b88ee69f0317f47c0521180ea01cc0f5520f80960d9a8c7c6430686463c222520d8af608fa905c37d08c60daa904c07f03d547ae7a291eb004d481e0968fa2a40b069405852038026006c05852018986125a8ffc6e923fb12bc27d51fb89a6432a8bac5a522e947e625784a517291d2625381770e9147de19390b912a947d62bd823ca3e71f4c3c751f18b22164c5ce5059807208aa3c0c1f9236e1fac41786f3028a1e0482c9038a3df1b5436686b307b21ad28f6c27b0c111efe1a184ff0f7e40828f5c12102e147a60e88500a3cf0b2c12951e5a3ca29c41768afca3cb0bec1748a749e870b847a182e2a3c7063c11f51e189b61ac28efc037027d47762b885aaa3b7061c13982e2a3b313740dd51d78daa1b3435951d58ae216b265fc5cf197d122624483eaa3a709ec1714fd595060c0c5aa41679faa059a8e8c019004602c28e7c2c5163547362ac91bea39709dc15c51c98d9a1b6c3118670a2830b1458850e985a243a282cd0592281471e19386070a49471643b8524a387231c29248c3918614928e0c1a9016146fe16391409de709dc80c414b817a052a767cdb91de60dd476743ed899212720a5c14b068619241f651bd9d7a3acc1b78eaaa3770b4416689f4a3730c0c54044cd899a401a282c5050cd146de37984fea36b023c53b51b39d2e0dd474951b1882e127a82cd05922bd1d6e023834f0eb6017a8d7ce2f235b199471951ab8f7e32e28d4cd851c5e1ef61ba8e1687db1ef41f651a785a20b145e951a5821610f28d1c147233146861398f9ca33f09cc8cecf9d2337076415d42b1828a0ac28ccc3430c8611128cbc1f90f01465637b84fea3271bdc27c519194e60c0c58d518f83920fb28c3d1871b99463602b815ea3171914164866a8e831d040b44cd1819633428c4c2cb058a2bea668c07500f233448bc83f49d931a7c34d8ec882bb057415e47858f0a206a77dcdcd1e3e0dcc77d51879dc60dc477d511b8a96446a68bc6d50d9a345a8c2c67108f52f0e5e182c5148d460e7658da906ea3ac28c0c3db015945fe37991428d77191435d86bca2fb011488e517b8a8a35c4179c2f30ab945e6026844d06d145de0fc8645028a1bcc27f87eb0ea21dfc4179176a0b300b482c5177856205a414c8668a2eb1b5436684d50d612c6637987cd83f213fa060c01301811ea616682bf16310de61a18379088a1f343d4517385a22cc28b8c2c713ed45be36686db0c6619c28b6c0bf104145a6586858f1601458e07e8286a2af136c26f80ae9f2f3e5c02f46118c223b328a2c1010829450e8b184fea2831914335511d805e017c7b6cf6d0fe13ebe7d784fea20f0f3c7ae50fd905e205287cc7ed101e176a87ac79d1a892ca617e82e9165143c603b80aca1d72cfc1778b1ea1470a1408d507985ca40f40c780b0a0b700bc1ba9059808a35c481fc81300bd40ae10181b2a02f093c6b84fdfa2560cc27d5c0f118dd3d0e03f823e8a130c7c2844c618a5a318279dc1f520551f2629887c89abf14ac88e476985421da2671c52f1abd1af60fa86bc94431a34510414d83a2053266dcce319b533360f98ccc997b07f465e4ef98066455a62ac52d18a937fe1868dfe9c5300c48514dfd806645026d6c0c320b535be0ac82bc974f08145d348178632205a6b6c0cb108935a62788f429a8b14b46a24d6580760f2c7f24d3f84063f7a158c645056134de27d87bf07d934c60c4849a9a3701341b24d0983b207440da4d078af20ea2680c54d06cd33c602581ea818f080c06381ea99df33bc6788ce306e63b82678ccdb1b5d33be6778cdb1b5933be6718ed099d3151410f4ce386ea0dc477c4cdb9b960dbc6dd4cd58c020a22668c4f5019607aa667c1f702d1333625384fa910f221c2924ccb83e207ec0fb896499871f7c3e34cc18b02020c27084cd074d32fe2e58524997b02ec83e84fc9977164437585de997302f42dd83ec9967020424983a6994301dc1204c978d0609cc17181d9056d320e10180a51ee531f616382c514c931ee379909c87071e44750431b86361e843ae83831acd31e6295866521d531be2f7826e98d71bcc0fc9079215931561b78fd295c713cc27884b1094e306a570c4ef09e613c45688ae109462b8a620c4a514a930ce0798c82976f03cc0788cfe8bf713cc27885fb08292d2e28c823c95d711fc87a90f8905b008400b80a88f4f00b487e450b854220b20d1c54518aa151465e8b4b19a21e9c2a28cbd169633445758cbf06ea00bc0d1828d0a06142c0b1853b0856106c1998cb319961e543cf80f30f861d342058115095606747bf8c7a95d7151465e8aeb1697068c14f869695d710bc6684935886232b2416c19f0d3a428240cc7250e89068e2a28cbd1032451c62a81a3005a332c079882c83471e9c34b8545197a334433286cf0dba19c462a84ef09e6042c01681631f4a11ec416836d001a068c03048198a8a150c65e8097126a2064660482d82c61514281850b18c2046465f874b085e20a488e8cd09033)) (q (ReplayFast.packedGroup 6 0x2cf2988c5450ab925be0fb81fb12dd09be2a282af0abe1ffc7aa877504420034137530f851a41227a0cf410fe13f2e77c8fcb24d54c362f6840a9d5f4b04757925e8c4318c43108524a6170c442e886e4a61316942f4530789923ffa900c19124014c1615282e2a6070b441638a2ca60314d42d452ff83261a3417152fd8b9e0d6c1fc52f1864a14d49785201831a009a1cdc39b24011aee16486baa5f70d4c2e783f8a5f30fcc1fa86db03c2114280ec19320391a1634286890a494bde2e387669bfb14cc6fe52f581960fe2979c03901514bc62ba85248f971794372456f8f9620a2038c4ed09d201c42b783929abf0a7c6af438b87164b7c97352ef8e0617a2976c3f1241d4bae1e892e980f202b21c6c4ed09d20e32202c5ed09d213ac2024cc389d213ac2f692e719861012973c4e909ce4b9a972c4e909d617b49728334a5cf1a6425b52e59ed61012971c07300f21d9a1c5c4ed09d2159c1c5438d80da0e32970c19d0971101e27484eb01e6101a96fcde10fb908be1eb80ae82f306c47f2406f8ada01bc11781790e154b762f9826e8723159c1c84cfb8a8a01143ca8cfb1eaa41aa824c03f0a7a086a222d1952092111276cc5c71db2403a96dd1f51fb61d9a96cc30f0ca21b926b9c0831ae546d632786709cc302448da4e55833a4282301ce6f1caa0eb473045ff8c0617fc37252d78bf217dc372477b83f61bd43bd8314a5ab049409b8fbc84ab030c12a41178df6045a969c64d0c961492968c31503921e2c3a89062a59f07ec1628ba10d794b361a0908ca59715dc65052c98e063f04325861f0ce14b1e2dd85de9fdf07ec7f752c58c8619aa7f7cfef01c54b0e13392af81aa174c95786b8a0c707d483147538ea6497a960c6f7215d3b5e37982cd1dad4afe37e86b0a57b0d4484650f78de242bc3f587ed105e203c33384878d861782032c2d11d41018e2e084e90f161e3c3c387cf21ee1fdc24384428003019400080628f331e0c3cc84baa57704dc05381baa57315d41d452b786c6487c95ac54f0dc94ace2dd85bd16c54ac6095811f06223ef40f5818520814abe7c7825ca55b012c1b250fd8ab216f487e90c6a48b1bc492242f59172243c17a8928a55316ec37885590bc2205440d87cf25514aae7f780e0a5531f048c752a7864a0c8429085170b560f6a952c5590cd54a8e9518aff05fa2cca951c2f906022e3a950c12f036d4a7e45c8026a53b144428c85aaa1fb43f42f0529b86c60da4025876695fb2bf41778b0ca53315cc2d552978c5a19c294ac4df071d4a4e36a86c90bd1494637892509c47137c3d5c63b071d047637a811783fe388a002c11d000a045a2edc3810b761bac2c784a90cea176c40d87ab0f821234948c1c707d54a3e1778af4a51b30ec62384ad15d9448601691208ed314bc3b44ce38062338a7c0c2a51f0144f6151913ca39719548e542b185920ac2810c5c120413bce32a8ef2899b1a04266415d8cb60572201c31f0805002619180088637150c18d5267a4ce4652945cebf1c0e0ef475552898de613ea3dac7b50659059e0fc8166a50f0eec7034fe5879e3f92942c57907412c7e58f8a78a50701fc16d810303294a067c783dca4ff12dc3ccc7df0f3138961d68e249f9b14cc01a8fcd0c3949f603c83d101613bd67898ef506e6371a64ec6f7193a464a658c6f7196149d693a925ea4f709cc7da50f98dee43e427d527999322cb293bcd7f06ea38126c1cd8306de362a897c1f7225d49d640e924ca4e710b435a5271808a40fa937cf451f6d49b61ea86b0a4d717b430d4d178daa1b343598d170c4e3eca934ceab1b460dd475e51b3a3663672515c2c71455210e01a88429cff011c0228e7ea3c318ec8f052678dee3242559cab305fe0bb458e4ab394ee0bac5595265826a3e9a915c215004d45c6874917114112abe9158aaea4c31bdc9304e999c62091474c4b1f85da0bfc58f5257a4ae2a0c1758abaa4570b44915526385fe2792930c5931fb949468ca8559192149162ac85e0a45318ec92891d698fb31f492282d1145d45ce8b989faa44f48a4913525f8df20c5292ec2c705a228a2914c2d12451016602c816aa4b7464c7f6cf890bb9388e7f68ea096470dc47114ab996462ae41758a80a4b318bc338525785fe0bb45924b2385fe0bb45915253813a028c7a351e39f6a478c7ce5251a4a2136c929525583a2078407552538daa1b3489f525184ca15c4927c2170b59493637c85dea4970bfc17689f8a49307fc0fb81f113d52fa65f482ef06062ae25f4cbe905da2bc2923c40f08f52abe55782c513dd491663e8bd0a44f489c446524394da49061628bd69f5f0ec475a4edb8de63b5e7d78c7a96eb1314358481f96ea3b5c40f83bf07763b6a024c049044148fe09d81baa47b04ec8ec437980b61564321814706f148ee0858168a473134435a52378982401a4bdc2ef060625ea3bdc77b213948d60ff84fea2871bcc321914292e748d416582cd12e548d612982d112d12a7e72482951d39266654f82cd058e266254fca9f04a5466e0968f9e935b09cc8cd82e292d726b4168896a935b25cc16289aca46748cc17e830312f148ce4c382fb135148c626783da9a9317bc6a4522f837210b40d9522d9d820a84724522b858e2782914c2c710f9489e162890aa21b15341b5449fa21a127a912c0cb07e9) (ReplayFast.packedGroup 6 0x1d7427d8ce9043e1f9c2df90cc80a71bb4021817d0f9e07e4146831706420c9c44e884d027610f425084dd098e13ec47f89050fd21ee402980f3005a046c3a1871f0e961f0c3cd88290812430463d92c50a863154307858b06360f020bec5f10c1a19a2029c1f90dda13ec3f387d706460c9419381691fae05040e2890320021154228838111fa1b6c480805b07f6032c42e40438efe1f3c0fc828d06420c8c19390ad008605a40a2889d120604ec22a8e4f1cb20dc447e404383f21bb4273831706420c9c085802d087a128427d87e70fe6010c077811b0e861dd40be86a1030205fc10f884d12061c2c22a805311f9087e32282b104e219a20bec317064a0c9c80e84c7113e212444e817d22ba429a021c7d7094200b419283271e921a8480e84c7113e151c44e90cd0cd60ac499490a704a215040788043043e046c3a587648d430c841918327128a241422a918b123a0dcc1ba8ed28a9322444b181f90de6152425084fb0d2b1fcc3c880648a9322442a4896303f214241908327087a042c58c87eb0ea20b440b4454986460c9c0a381452709142619083250c161424448896303f21bcc2a4842b1ff6255434a84fb094624dc1ee80a5215e21c234ac7eb105e0b4434a45498a12258c448860b116210ac2a446958de60c8c19386948a931bcc191832705a2152434ac66918f619149c24549906a1fbc66691f705da2452284c50906020c0c44b454786460c9c321864526d11426284860b0856151c18085488a8f0c047fd810b0dda148c28b80230a42147400c8323238a23040fc867509f61fa43fe81bb0d4216149ba9371015a22ec4628d6d040622f40db838102e61232284c42b0a1204ec2a345499ff61294460454786023fec29185170a4214748e288c7118212941688e4a8a1310cc376860b09ee0c8419293ad26c2394472f93ab05aa142443988a903f219d427d87e90ffa1a842c283af07b6228a284c3231cb60c9472f83211ca20c9c73686ed0c16139c0f9830b09f61f9c3f487fd0a121a8433a88c08a130a3434a85670a620a9472382130a12151c2a487f6a75b0c94193901d27570bbc181889ea75316d41f953a781960fea377c6ef1fdd244633b867512214e962dd85bd127a4d5446b53a389a6229287cc5bb21f14e8626988a0a73f16f449f539d85fe230a9cdc65105714e666f087951df14e5e00887b707254e4e05e939311ca4d5446553958d5e16c29c9c0bb0186216c9c8d38311c94c9e13982b9056e1b4c993538f99f635129c6c5bd0b7623449aa892a9edb4d5446d454b9eda0182024c54b00914e2e89881baa71319c49c3c6d30d654e164868d0b12994d969b280230642138405290eaa6cb13249b2538386460c949125381898a4d929b9c5a526e54dfe0fe80e0a6fb074c917537b83fa41f683e84faa6f316f4658537783fa32c29bac321064a0f6a9b3cf0306de3ba28e8d1d11e114d3e1918325269d4d869b0936711614dce190832509b60f6a9b8c5910b1e22ea43fc889203a21fa9b7c85f26db0c841918ceea6d70c84191837c92b34dac4ac86f712bd4dae37886f312ad4d9e9b3895ca6d3227468588a6a6cf129c4aa5365864a0c9c81253638b7632929b0d361095a12cc4a7536191561294454535f8fda16cc840535d827610f29add04500460c8400c832501520f72260c4c11ff54d662d987ed25814d5e23f8dd2a6ab174c191832501aa0fea9a9c1d903a206da9a8c323064a171c1fd534f8b8e0fca7fdc1891ff54d3636a83fa8ad703542b5531984e64c627e5c5331f954d2e2c78cb0a693080484753478a6a16b29a2c6ad0d4e1b926a3c3bd0762351a9a1c6fd252d4d062b885730dc9427e0a282c9213d34de2e08d36a67f1fac3e790c0a51f0bfc4c34bed8d92182255dd28f15760c0c5f6528f85da4a3a31ec5130c794cee1d78eb4946328c4162933a873f033c1cf533d8c3e18ac292533b857e287a518cb73059628c2895c54522554c7698e8e2ea6730dac99bc51907514cd62d885751f5d09c62f78270a66700cc998c52d0a8a3f7a1cfc39f0ecd4cbe2e3910ca36f164c2588cb0a1db07f48db426f8bde0a4c1374fd19fa200121a7d0ed069d3986730898c892315f424883a6a5b7020c2c0823e8b1714bc2f6858b24d54a963a58004a4eb190c9524e1f858a49d22ccc2470b32387c7c1435d8b8e0d741fc52178476033c96d50dba42e436a817c28d22910f863c787c10b7602f481780bd0f1e1e3439e880f01c24b1c043858507c14176279905ca65b180414550e58bda03cc872532b889e0daa2f9c5f31dd90fde105807907ee1b8c2e78cd08383080c0db40e5a34e29a206fc0df03820392243c6f10f161e34417880f090e19aa994c1450ead4c9e0ec82e29f0f128c1c0848c8fb307ec05e8f871971123627d87d90919474e34391d2a64b0114991c52d06ea44427f6cfed09f94c86270838ea41308ec03d9208a63f16f4648c6f719224b0296ed31f1c65220e441802694a74b748f38a52a5bb0b341688a18974307dc5d040f581ea4b7298fcee5077a3c8a98ecee1077a3c7a98dc575074d46368c681ea9f5f381c7d78eaaa1d70f7495c83e497cb43ac18082eb17c9426e84d8b530b2a312a2d4c5210a2e16a298cc651057509d613a82b6a62f2eec0d95315807e14f419f470f8e1e087a989cb13058e)))) (q (q (q (ReplayFast.packedGroup 6 0x457c30591a4843f137c19083270c764d720b4c1690a46145c290851d05f247120b4c147059e190c37a81f717360b3c3a8882f02d20a8433441818de243f20bec321064e1bcc0fc850502d2182c3a8843d0fd61284944417b864616f42e088f11ada23920b9c1f923fd010e02180dd8a2e006410d4043808611ac02180dd02e604d418085230a2e148428e91c3023a0b1c45b830302a23e7c44b417382f622c4021846f12520c8419191bd008608044b1813502e505ee17f88c882e71dac163890c82d717043df4059858e0472021c04300b203764ae85230a2e148428e83011185016602c8323064a05f40c080dd08ce114c0b588af114222b42ac8173097e133c45488a3244a176c4524173915a0c84192817b0b52228c2c7921b1e5105ae233820b02d6148418b832106460c9419384c10276134c21e817b1082182c980891102e6087c491884f1236247448b84a90b1e180c7948f031dd23c9478685530aae31541ff83851dd9087e15982630b1e0c8410f8eeb1dd215642548952843f0c8c128821e84c724cc496938d0ab2190c8b34251864a12a41d689530ab23c3a10fcf2906de3c0a0b9c17b09820c84191892112a224c425488c50b2a4d9c79440dd88ce0164190832301ba33bc45040dd88a601640be818102d60c84193813b09a610f406e81f706420c8c677888082d71bac374895e81bb130410f8323064a0c6c0ed80dd0b6a0fec49f888510c624e448c89410ab2016c168871081bb13040b582b3043e182c06e817304a2459c131886b0ab2217a131c0bb04c64d544428939225e2462131c8d90ab2233a0b9c86d128202ec7b640dd898205ac18d8173056609c40dd808704a22234491894b10da051c02d87190e6a0372128c5230a2e148428e83250c86221c43289491236098c128431b840a145c01185210642006419281b50b564602159c4eb09d225120b5c6730cee19d448891db02d62474433895112a624142ac86ba84e3130410f820506460c940db817303b637b41fa8885028e24e210fc4ed043e220449189211236217c48e81470dd2190c2dd80bd03ea19d43638ded0fa61f04856848507d5087e1908323064e087c131834304e20acc195805b10d60c6c436432b86420c8c193888d11160c6e2ac8ee708fe3bfa159c323064e36fc23f8dbc84e3219c4a8888906f2254a131c5230a2e1484190851d06460c9c443894b10ca25244a2805b0ab24d5c773421f8a46145c290851d064a087c1a18887129621944a4825180b615646e2421f86420c8c1928ece83030c8c192934f08ce0604128885710be218c26084d3208a114c4338861043e2192128c4670e0e4d3c191832523f6432c7fa88a51142228c25f845311523e6c453418188ce4d3c2918025003e145c01185210a3a00641918325030221cc440888508a613042699045110e2224441821f86860e042548ef0830303649a7831706420c8c192832708a606049d188a51272214448c935b098204ec02d892b127612a46e18dd11b7e36546d98387070a10041ff8349069600d41958e2683030c940c088a12742130409d9045123a245c1c084a91cbe370c0b18eb683030c8c02d8181068636ea0c0c453064a229c26084d3208a251449683810952370a0bfc05b017a07d40a391991fd21f420bec05906420c8c19283271122258c45884c10276134c4aa843d0c16119c2298929129a05f44b0934f23f641144a18871126e0d0c02d83811b7105f632186f10ab2199c41a88330fa6203c8d1894326aa3d6c46e40598086065c181895d02fa016449b417d899e05ec9ad92a682f7432c953416b864a0c9c43f40598756145c2908321064a16c48e840438a920c0c2a486ed0a12009400f802306420064193804310e604ec21e84a109ba131c44188890cea0164442838109f21f9c3dd87d71b5a400443c81c7200a222c0b5826310a905ae37684f90fd21ee479f887680b3223427385230a2e148428e8323064a016422a9383110e215432181fd09f605f43f34059911a13dc2738323064a0c9c23d8d0b09f221f43f387ed0c8a16cc3fb85b507f602d4065885503fa0384048887680871524376850906420c8c192832703f2010c457813b087a128426e84c709f624cc4a987eb0fce19d43a8877f0f7605ac4a58d0b08aa242c4918059128205ec9a883fb12be16d49a5417b86460c9c685890b019621b491386bc80b3051442981f9062e3e1c6d68381038e05ec0bf83e907d60d141a386c3058a0acc02c870e82d707e437684fb0fce1eec33a814702d61b0c324890b030225047c38381252106060fc84e726aa4e0c46d886d01761c640c0891304e60aaa0b5c4f7087e11ec37684fb0fd61f3c33a87e709ce0c8c192844307fe05ac4a0817da7521fda0b5c36d051a0e0419083251e1639744218ed48087010c3a887eb1631010e2a4850906460c9c0218d0b028713dc029c32106464592021d22703f21bb4273831706420c8c1938053087a128427d87eb0fce20bc02187d7213e05ac44e884d028207140a3814309ba131c48188ff120a114433a90011e9218fc3fb838502fa19a433585410812183c8614053821604ec0b481451139010e0fc86ed09ce0a3418b8321064e1dfc021817d00a6051432282b12316429c0b48669042603c42958545008a042c016875f087a1d0c2508f550eea) (ReplayFast.packedGroup 6 0xe061f284cb07510de6065876686df3cdc15b434b84024a821a4c33707c50d1e2dd86f703fa3f721a2c6ff26110d0e0fd925e8667135c798432b8ab2121a193c1e104b90c962dd924c864709942d64321855e380a18dc5cd04b90c5e00c900301422eea17ac2e305be15fc3d742b38cda19bc3724271981e2b1c2568c0284ab00d412a42638c9a154212acfe70665094664c8b88843f0bf456d417f8df2323a00fc1f70ea6333a00cd36b003e4db400c417d8a660cca011c203245d007e00f81168033008c00c401fa6da007c9b5888108e2006200fc01f02fa0b2c46f82eb116905f600f817d058a23ec17588b682fb4dac00c83230ca2007c190804919de0bd206ec7030ce1012637e925880871b5435a402388d2247a00fc2c500460374024885d02fa233402189070df64dac00f90af0e761e4a0bed355120205f4130890882fb21740fb80190df205f448390af0fda16cc071846d003d05f642e801908ba240c0be87d9068611cc47e417d803211cc00f4049858a037416a825f119a0124132890880934e0c48081f700320124234890680931be42e08fdd232a1f9c3b987bb04aa44e481090c50092091c7a98f8281bb00640bf80dc808711a400c402385960b1400c802326aa010c05e890102fe2392021c2c50596008c021825f10b9030e34184db0fb5010e00c817f058a0b2c011825f10b5008e1928019064605f432880230086467c465885b018648944724023816a0064011852106460c9405d80bd1196234c98c827304e1010e0be80b5043e010c9a8826510b2030c431404382fa02d400c80230a420c8c192804304c6216442d931904e60944138c1d907f61b54806426380324e0c128846911ad094600c80c308d224f210fc01902fe23e2021c17d0032087c021817f11e1087e00c8651016a0c8c192885910b6030c431934d1359010e0be8327064a407410f88d5094a4e0c0218fd90fda203c65d88b2843f030c9c8801902ff09cc9cd417d86460c9446680bb01862174912890082f7194415e416b805e152a0b4c645058e19a2087c6d30d69010e021939f11a501660fb925e80a71fdc33c867b1011010e2dd85c111b1006600c85230a2e148428e91c30032010c17c82ff04a6087c4574019803211640bd8169021e010c0298865023a0b34473821f02d622fa029c053021e006422c82070ed604bc09a88a705f6239a029c10f02f605a400c845900b2240a012c4db0879007e47e805b10b90066029845502f60c8c0298325064e4be4021801926e6175c68581690de64e04190826502fe33bc3f587e71102247447e8919122e20bc3dd82c90c8a465c8c590391b5a19a4295917a80330c8c19380531a1605ec0b4810f00864e04192817d25f2094406c86f32702009400f80230032098c58c84f91112129c251887326ca220a131c321064633bc3f387bb0fd620bc379888111fa24640a282c9231640e48b0802d0f021d6c81042518de6139c190832302fe4dbc67787e703fa2204490891d11fa24643dd81450c8a16ec05e871909121fda0bfcb1921da21520bec45500a7014c0bdc10f08a6119c9b6891a82d3043c4a3832306421154677891e821f010c9c08323064a043c2358169129e05ec9b9934f125e24f41c08eef068611bc48f417b8086043c235816912ae4e944ac9381129e190c2758325064e11bc48f85591e0e3c4c2418e0082d71bcc85787f30f2218ec09a82eb1d420b1c17f82ab113e09cc44e4169a6da05a40218025003e008c00c816b10be4a7c87687f30f220bac750890f05fe0b1c34188a102fe476c47e416b88de043a0b4c10f08de11ac0b4936d123d05a608780430de605a412892350fd620bc0bd8263113205ac0be88cb0c16431c2ac826111e1098e37992350fe61e440ff82cd062905f61908327025e137c21e417ba70205ec17d88e882f71bcc91a87e70f761fac3e782fb02d6232c9aa88e5231e05f42dd838104e105ae0ff86f3064605ec0b588e51ada4944478425182d211bc470825111420c1445c425188de05a44708321064e04bc26f843d0c1606060ff8ed682ff009400f80230032238417c929e82fb1f9c3dd87eb0f9e09420b4c6f327020c84193863b043e04d4914843d03fe48d426d846f0fd61f9c3e787bb02d205fc0c0817d114a22841c08251a3320d0c0e483e8830305a4379891d127605ac8c788d50b7609844a8417f82d21bcc495891702d6463c46885bb04c224c20bec1770de648d43f387bb0fd61f3c0ff8025003e008c00c82ff02fa3e1c360918f253d05f691488bd02d30c8c19293a6821f098c08788730a46145c290851d05fe47120a1c7011fc1043e08787510f160b4437a8cae821f050c021810f028e098c31d85230a2e1484190851d064e0b44667810b087a13449ce88aa828710fc0a1413f8a561e8c3bb410f828e098c0b480432702009400c813f1132043c474885b02fe23bc37993930e91043e0b482630032009409f88990c86051c0f7817f11de31ac379884b00861a4418b938311ca3cb40be82511db6450c087810d098a17b429588e90c3645b43a4417f80860c84193870109a210f4233860b11c205fc7f0885a82ff05fc4729355269e232c0c088f084c705a4021821f10f63cb4131427191c64dcc47842638086087c26f825109b223ba128c14706420c9c37981f91db6)) (q (ReplayFast.packedGroup 6 0x42c0eb81e502e20ff44338cc9008a00b41b680610e46083c079831f0e16018c19b82c308fe21b48a883ab037e3364035886b190921c60eb81e502e213bc279847a90db018c1d58d0f037e10bc69242c38dba079415e81d7021605c425084ef03be13c4516886b036a29744f4862d0c76067452f8a1b05863202435c53b094213bc0eb81df09e200e40db8a610435219e03184a10d9e13bc27986dd0ce242c423d48659bc21f0c5754809901212cc2528a9890c71e0c3ca877501e217bc7d585330f060c143cd82c921a1214e0cf885281eb0abc07a485fa2a60ea242ecc5322aa31b23d2c7a5180d08b6296822c90b700d47e84853806a046c7be832e87232c1458384a51619003e1c8800f261920ce4c38981094a260a3fcc53b0bfa1b86143801704351b5e29680351015139662d8d4519f10c163c180351a6506fe6ac938f1991060605e85bb203d018e03184ef10a606045cb84a103ae077c0df806309de214c0c086d7172d06fe89d885e830306fc0c086e10d9e17a20dfc1bf09de214c0318b39060a2b520dfc28d0942452a031c85300c606fc42e82fb05f229e20dfc0630dae217a031c1bf0302214c36e84f100c61fe427282cb10660b44431863501b91fe603181bf10a61b5c52986cf0dba4a5a36bc4a110c9018e03184a103ae077c89d406380c6128436b87f910661f6c12947f990a613c43fc82f910b51fe625086d70d9e075c0ef86b5086606da031c4a103ae077c89d8853037e06043fc806305f220ca3fcc4f3166a2c044fe81ff0de61fe41508eda80c7214c278806305f22e52031c26110a6128436b86cf03ae219c03182eb147241cc7c890830d6d018e27988530de613d40fc82f917262e44321814700c5219e17c8b5880c7018c75048658dae1b3c89f4851808a33220dfc851037d218e8558c2e90a307940eb812f02e106fe0df885314f2217c25086d70d9e0be435a863b10b906060c0885309de214417f8b3890a306040dfc85309e2129c17f8b368303060442984f1037e2144431885b05f204ec419486389de2ce442cc301185121460c0843309421b5c36786b48ff3051c8b044e5988229320dfc85310b22b8456b81bf13ce11c456c8ad7255211bc56041bf90a613bc56a86f710be216425086d70d9e07e427f87ed101e0c942c286b68303214c25081d703be06040da886510c62b5c36b885f0d9e128442c85bb0dee06fc35a448188e22b620dfc4f110a62b4c428885f09ca182c31d862d10ba2b643218867037e427424087f890cf079436e82c3057a2a9a431c18110c632b2432ccad0942077c0eb8181036a214c2778ad510c70674645485f90a613bc27881e91852307c2568ad483d3218456d84a515a506060f484a109de060442f8863184e3572431c4ef09e2214c25081e90302217c61684f110a6216c20d84f110a6218425088630b221a746ba486383ae077c0db8ada90c3129c2598c249067214c27784f110662e7242fc6d70d9e40ca0c0c18109e213d47b38d42830307a46a7885309e211fc6108b37030230942c88d5c830313bc2788853183e13cc60d84a10dae1b3c358860b0c7618b45ca81811845217642984ef09e2456242dcb37094a2cfa0f4c4a10dae1b3c2d781e90d69215e28f85150b5907a627884f51ece214c25086e10dae07a427981d703be14d42d681b70a3e15dc89182e5082a32b412e885719ba067c42e485790b61b5c0ef82e510a6215c23f84a719ce217655a8a79044a2a3242dc85309e2067c569485990a613bc27884f5182e30642538ace90af214c277819f15a9214e4298d43075a34ac21789351ab2214c6a184191ac6353c23f80f30bda4c343e188211abe3452429d13510a52156009912490a713c427a8f671aba0efc645485195c62b82427c30d09de1c04341854c909b12bc64c484b817a415a424c30305de278a3e5c5e70f95210e2ce85a30a2d18ce2cf85a70cf5188e31986230a2d20d614f816321c920ce8fc8b9709522eaa404ca9b095a2eaa3fec36919dd1f662de8ca48fa7013467847d18d4206d23dfc18703811e8e1008fa703651e4e201910a8f03034c013477789b60e3a1a5c4c703120d2a3afc3cb1eba3d9c3448079007635940568f65098e07042128d30881703cc205475b905e0e1a3a4c07524091cfe85c910720391cd60f991b68e231b6c36686708d8f12bc9a5456383ea016c39f92448ac3158c28185608a9b153495a401980324cf2310c0190c411a1600c86848d7b006490046bb80324c5a350c019177519fe00c92c88cf70064969467980324b5233bc019256119ae00c90228ccf006493746498032345a322c01924a518fe00c922a8c1f006490e460d803242a2301c01923d517c600c8cbe8bb7006486445c1803242da2dfc019208116a600c90748b17006481b454b80323a522a4c0191c29053600c814c88230064208454780323f022a0c0191f65149600c8fa08a47006433f452180323d1a28ec0191e89055e00c8156804f0064013451780321492284c559218d141626e8ff087030e041ef44f98dd6412a260c1fb062912263789274890b1a045ba448383fe3aba22ec6fb246910062a7932a86bb034c1ae43ed8d020fb21fdc1ff12dd09d60aa8274873f172c1cf43e980323ef21f1c6f5239906fe37981be8783034c84543878dea46fa1c2c2cf22ed) (ReplayFast.packedGroup 6 0xb9c3458516921f3c8c3328f1e921b00b463c490b8b2a4252484c54d06cd241e6d18ebd06e63aca32ac6590caa145a482c6bd0939240e120851f051524062be83fe82cf059c3e648ff8aee145a47ec02102bd23ee1ba8df691f338746c683751c7523c6225865c8243074c0f0812102e123be91491dc889f013422748e982ba11ea473cb5f058a284a30ac5ef0c292396114867691c716c433e851691c348f498a48df8cf619c246ec093012225f246dc16d02de07aa46cd1af1c0d235e93b8e0c91ab04942e0426f8cca14ac13748d38d6a1b4c2a8852291a31b9436b85b0919f11341be48cd85ca1a2c10948cb91821b4c02448c980ea02a2463c539194d231603a91c091870b145ea48c18c5e22fe37e86b2917b08d4109c217042522ee0ed88b983a606da45bc6d30d9219c245ac30105fe2b32459c1af035207aa458c301251d1cfe03b85811f1e1cfc1d448af85fe2b22456c20d03d522ae29a93949153147436e48a78d5217ea452c03b07ae02b2285c52b005a142a451c44d06c922862968fde913f01142a29114913b283c1688b66913318040564897a64e2aca448c0e901ce07aa446c9ab058e26ea445c7a915f622261638252910f262c1638992910b1a1424b450f8a1e43ca441c0ff02bd03968d3922301c922061628bcc90ff1a7c34e8f2290fb13c4143487b85de29d22ccc5690b3121e609a82aa90ef3aec34f8ebe90cb1a1424e411b81e6067401888650e86046a3fac5ed18651ec60ce80312141159e41d850f8bc63dba007c52f0ace0c7423f85ed0fea143c3d88755001d21ce2e08027082a027435e839d010921c60c7802690db0e7424c486b896612945624867831e21760c58026889f113c5854853842e16c2428c5c101d504c60e990268243048409883e8881b3ea42bb83de873710341cd48098a9220061f4825c8b97076c7b28f350b960fe23fcc04706e61f4a3f2c52b1e9d1f4e0b1802d00c11f2e16d81ea8f2f14cc7e9474d83d232621d2c3a5074615f424d406380c61f4a2a6c0630a991c5603187ca8567018c15946e580c64d0236ec06326911b5e03193448d9f018c8c6469780c6482233bc0632659191e031930a8c37018c66a461380c619da300c063242117fe03185fe8bf7018c96b454b80c64ada27ac06325b1031e03180c689e7018c6ff44f180c61802004c063001113be031908e89cb018c2a5410180c60402247c0631001110e0318e7c80af018c02b40fb80c603ea1ffc0630dc907ae03181ea8587018c2ff914485831ae45c0425580c61f4c1b341e9a13207a20ccc0ef0332046a0f2c2d1022d077e1ff86470885068e2368252823303c438a40978a660952031cd15012e04640318d531ab21a5c0d186650852105c16141a38d2e025c36e86cf0ce20b040318d530346058c50482ff060227bc26f8a6c834733246ac809718ea14ac0d186970dba1b3c33884e5042e0b0408c80631aa6079410782bd22e2123c0ef831f0bda357c309882110521d743a585650b1238a46398c4f0bae0f642d6448f8bde0abc7d5848f1abd139604b86cf0dba19c416081e50dba40d2161cc751a7635ac0798c608583018c6a9842d1f49084e8e9851683bf13cc2788c5b1ede31b20ebc0210481046608c8d14837f004c7fe411999921a5c14f8d59051a025c8248d3b18ea045667d8816812f018c2158d5280c7025c0eb811502c213bc36e86cf00c619c4279847b06da219c8a38cad0232058c6ac852d037e33220ebc11502c2018c4338419195a04640b18c6280c7045408c81d70592332415782c1085e1b740f282bd1ab232b40b18063075613cc27a8c6318b61b5c15285fd050e1e5c129801d0e4211b486b836518c9075e08c8115059612840eb81df036e1b740f282bd022a058427784f309e2084c23d86350c5a20245bb4213885e106c36e81e5057a0454656811902c6058403183ab06da11b450a82a5176e214c631411980c60eac6568d590232343436b87970e421e6c3fd879f0e9a1e542968319022a05840d184ef09e613c4161847b06da15742eb84e510ce348c8a38cf504261f9414c85ef032e20c43ae861b1a4215943488809042e16aa272ccad0836346407986dd03ca0af403183ab1ab2046468686d70f3e1d3401a819f02360a3414a87f919e90b0e32f81191a1a35640d1907118bd046608a816100c61b3c27784f30dba0b0a08ac11900c6079436784ef09e6075c36e8115012e318c0b882c3866e10bc8c24291a54a20a208ac115006a1a5a08ac291012e1b3c27784f30dba04543388fa508f5045636e81e5057a1a5c6ac852d00c60eac405879f0e9a067c08a800501da03c4079828d0bf63ce467f42919ab214b403183ab10161e7c3a68119012e3324148841b10ba067c34b429186da3564296811900c612848589147037d095614c8fc8837f356462f8c7518b6199413741198d2e1b3c36e810b058606fc08c886b083619c208cc10b058606fc8a38d5900c60db419b81191a1a33d429680f1033e095208cc063066e0db408582c3037e451c0168d5907562144393872b0e3e1e7c27280f105220462428c02d10a20182435c10b10e106fe0eb81e502e2018c1d588671a3206fc2178d2e8587075c0f2810b02e2128427781df0dba13c41618871268606dc52e42c39992018c1d5836d066e0b0c85e8d0c8587))) (q (q (ReplayFast.packedGroup 6 0x29b2687c0ff0515187603b80b08c2f01e41ed45078c3a141c30b481990320012686c37f0789204696388111971253e09e894e81f7039c07d4d0b84b248321cbc39719fd33e67c48cf899ff17c41bc4cfb895a272a67cc5910bb9159e2b392db22592b9e5738eaa999b17c41f9485d85c20b8c119885c988b497c18a86f51889323e28f8c8e90970fec4254c538e9a0bfc56a4b6998a62da46664cf58a920972678c3e9063520963ef882499d34cbc2f4421f843e2a5c1818b9c843f0bec10f4ce7899e0f9266ec6a90d4624a260cc5d322192e466b986b896d30eec71249c186a60e5c28b493f8b3a1a3c38a486383b2218a425c31519321e1c3b989c116d2212c60c4281916a2e420c5c18b0501040e36d893e81ff03fc0814cd998f616ba66bc6df0da219c266ac5350dca1a8c2d545798af20e82480c6fd0ce10e0606283808af315e44804ccd9c2e0ed476a46218c421c42657cee1195e3c1a664c2d123cd134e269923e91bf1bf446f4cbf8dfa1ad2494c30f125132ee716819b1cc932be1d88e2e995b39ec6f783b11d011246780849107fd103628c85130a3e1032121c1870485326e59e89fd03ca2ce2647c5150b55322e87982aa990b10ac31492f107b932062f883f898f714d435486e50b5931e632a866a8e1f03c4387486383a206ca320c4f70c810a6614c886298c307dc63046138402184a63ad1f122d12a4e54991e496ff0be45bf4a9385f22a4a477c26511dd0666018819890c312c443041698dea05a2284c6f10a1130b63438c2c8dd31bc4374439b8d120e6a436c19110d931ce0aa901298db05448cd4401809a1002632c31d272d1c3e107870e98c700bc7a04c618b7a387a037c21100dd035e85f80d698bf4cec75f449389260f7a1d4c3df0752316e26183e4989f313c17e83031535315629082ba98a73c1471683b11dbd313e57882fb1769310632a82bc94930b2c5244c33982a0b445254bc1857e485251ac2d1058e28d2517cbc1143a0afc5174bc1858a0b2c5b84a27a1a60afc1658a26948b2f041628a448207040c0f54c2d84f60b82612cd1f1a4e0ef463f45838a82160a121c07f0485308e54a8303171d30868d884e2975b1bb45d64c1f9b923b7c1ba8f1898372cc41668afe982f2cc4604c2c716211ade35b842b141d301e8dd91e71411300e50282d1169d2fd66e481631cc9244e48983fe95fb2ca457e4b2d822e2cb25f0c69b1b9d2cfe04d80a1004d29e659f830314f12f66542830316ad2f361768c9a9793045c5a74bc58ca243fa5ddc6ff068a16945dbc6d50d6d2ece50584af13f919fe33f88ca93f3282c17789f8973746e45a84b4594fa0c0c5a24b95828e2eca5c9ca0b0606276a075c203014a03aa5c8cb33060629da5bfc2fd05f62a1a5becb0d060629c23dac7150dca14d435185b08b2f14c43da859696f719542a8467f8cfe193402446238b8617143118710925f15344974acd8bd220fc6834837879220da435c52d113d09c6138886b159a129c6044b79841603aa35ec6bd09312dd60ec80850a412a8617c830115410c5e18b81b6956b0bac17f8ab49647026c0508b2296cf09cc16f4b5fa5c60daa5accb7d16f22dfc8598b7a95270bac17f8a92966f16842cd85e70cf6237c351871496470c3c290802703d6040c15d4adb86022b6a58cc4df0375162e92a8fb6818f02941018f6324aa400c07580c70b1524b605290031259193e1b18a390c9e1b943114937a0063d8c7b98936961709cc80c4b0588b20d92322c64524a92bee76c900f00360daa575cff508f5195e32b855095cf4a1c75d4ae38c5a4afa570c24723652b4e36886e30bd10bce2a282f31a712b165628e76959f1b2c8184ac5805e227a55fc8b5030e27a2249c3a909260f9241ac02d10692a367af8db6874701e41e7849307450ebe73d83af1d0129862bf823c94370bfc50d4a5f8496091c6fc42499d1e381c1248ebe949b32645cb48a380c6228c0f54a39916e46d42a548fb8496091c51c88fb1af528e612582471bf528b617f90da94370bac1808abe942721244f84a0f8dfe1aca4f4c30105d62f824c0c98114920b1c51349ab8b361684291892893170bac5ec4981858a0b445e2496f842a180a4b1c11717e9258692e8bc892bf15d43b3495d88960fca4acc5730d1d255e32a82ba8bff17ec2ff45838b06145a4aac1d503c605c2374c6f30dd2311a4a9c0a3013a199a3a4c0370e9125460b18e688b1703142c546418c8212cc2528ae6922b196c3064443861a0ffc2218914929f04a401347799a921de486a493f8da624fa4a6ceb91d3a3ad47608ebb1a921de466b494ba48e04224a4ceab0cca3b92329c6ff0ca60ffa4a3ce491d72381c75a811b1d7525163c189439ed643ea4a0c6e50b5524fe2c18654927b43cc21e463d8a6a18f42d5493b8c0202c249cc5a70b3e195247ec01b11f924de031836a8ca715341b486530a8d24d61cc8766926716940574931866e0df2497c06306d11eb6009801b0f5a086a496c203036924ae22a836a925319541ff49199232360c1ba8b229247233c0f5491f923e0df2490c4e3082e407248fc4612219247632880489237448c8ef49199c26386c1b98d80922f15cc48ac6870a2d0e1660783851829244e82e86570a2d0e165c78a4b070a2f1a488c03921e117fe2ff843c85cf006438842818502) (ReplayFast.packedGroup 6 0x447c8828be50dca4c9c47847639afe381401787631bd5220e2ce85e70bca099496d823d047e3f1c1ee9327110601fc47e84dd1159220e1ab891712251d8e2a28762904713c42fd82aa8ec738344508e048707035c1be85e70bca09941c183ab015e449c13090830a72437c01c80ad00ea1d8c3d6c59b20e61f5442591310f5a208a425c6b502761b4c9a982ab057a3efa411c8a70d4615342a347638756099401c80ad25c6006c1be910512550e0e06b85e70bca0e0c13090830ec616948398c9b05d6045c5f147d5810e06c435786a7055624a4472476384ca00e497585390c522f948828d908c5300e486f853906fa167404f83d918f21d8c09d862903ba1eb60ea81b68c530df43d682ab0c52106c22a88431a420d647bd86a109311eb67c0893c8ec7061c16f8d9104f20d6431f438386fa099405785a50b3a437c3a68a1b157a2fa4424837d06820e0c22a8b44870743041c187d48e9b085446492f3004203041868213264e35d41ab815e8b071d8c165858289f7358c27d83bb077a3b1a27dce0f0772382a271c36d0bae0fc675e8eab1cee4ccc70343af837644c41c74223885a0e3a10fc30109f5064610f84e31242064411d421f9242298461040d7875e0db413285d725262b3c130821f01ae40f411183f1107e1bfc3d6874d263a209c21592dd0cca158440187fb0d6e208c8b846b7857a076435b4823946625ac28380910b2a38c23d6d28b17c90fc61f8874d104e3c242508f650d6e14148b846b7857a165e0e8922e8a0b25ac048849e87e34a2c1248c9a8447141406bc37d159e0db4132820d01ae0d4c1aa883f0dfe088c35b882314a6258410b8215057209dc335839f0a2d088e41f86ff159e4a4c56985d707560f941ef8399085a10ac1f8859704461eb450d8c068f5b0aac07f863e84470b8417280ff03b218fc81a40d7959e4a4c06b86ff04461adc3d68823a63a209c21584e325ba44b462847ad94a625844d68be48d6f4a2c1248a7884472b3c94983e50942088c35b82e510920b4455e46b783b20af424ed17109230bfc5574223849232645cd40d784ca08345678ad30bd2170c11180d70926209c7848cb3092236b403e89228927294c4b08217057209dc2a040d78bd2170c1ef80d70102124a06bc37d15a609946d68063119e035c0f54223a5264a2c12486b7173629e46dc83e4843f09841be8acf075e4b6c78483df043e127436686ff0e9a088c5f28767030e4df23a6c96114a635bc15c82bd042a0a8c50942238dfe1b9c96d83df1e12088c1be8be51e5e1d3415190890f5a1444495474d84ca06ec250884a893b09849498ad30bd215342e18d0b23ea005400d802100fe33a410982e302ba208c143421f875e098496d83df06fa4a4c10f83510b8e20fc3b392170dfe076c49082e3093a44f47c09132843f0ebc13092db07be3c241be8acf043e2584529815d1ade4c9c5a5836a843f098496d821f0dfe2f9449085e318a61d3459c421f84c24a4c56985e90a9a170c68591f5002a01fc10982e31f1a283c10f47cb91061f2a3b1c25305a228722c1c2cd14c9123e4b58c7d091e16cc3f6845c89f70bac4d9449f92d631f40fe848f0e763eea247c1fd208e42045068b6a875f123c01c808706da09949498acf06fa13ec0579127122202b481e801b00ea01e42c1932f19d24b8c37386ff06d6144428d853f1efe127c09d8415075e10ac15281b7057207b48b8896b18fa2f3c9af84fe875f175c155828b055a2f941d78a8d1d0e41ac7aa87ff1ee2157478f43af8bae3d847b883af20d61d8c7aa87fb0ffe15747908f130ed2399a2c1c03904ca02b403c891106fa021c0ae835706a245c450a896b18fa160c0fe8bcf210216cc37d908689f70df45679293091e00e4130808704ca115427d809f09ba19ac5dd83db22e228544b58c7d25b6085c09d903d191642c46988629159a27043738d4f179f0c045e782c71871322e20d8c8a89f70df41a09293007209949248d9520b24bcc46486e70dfe0b9403c83db09422ae455e8a1b109213ec99f8b44891f098422a848e9b77137c1c787ab2291317e1508c5e9b6f40f446686d30aa1123e01c826525260df424780af122235ec056903d003633a437f8be4891f0df49498ad300720db413285d7075636ec04f84dd07b64b6c2cb848f1a2f049c0d28063004d165e68b8db7048e15a42cb8eaa9a2f3a447468d171ce136ee01c826520b24bcc464807905ca0f6c55c8db9894232626dbcecb1d6239e468bcd172661160e10b85230b06189c5074d75841a35d26d6c5e906fa018c9974d9584ca02bc0608ce91261364622186d3207930f62568c3c891f074c0e8842d0c2e123a6c1c42b0d65360631a91489af74a2c520803925d135d630092f29adb3e642ae4d6b8c4a18dc28b4d639d623ab41df8e0498bf1a6c8504a4198be3aaa509c1d10d7521264248a1305da2902347c57f0d1d357657091869ab303fc1434d5387b202ba6a7d0cf21012f7e1758bde9a9313c43474237846e097268dc15d06c6346c2a782bc9a873f3c8ea825c9a7735c482d8765012243d2699c2b908020ada697c5d31a55113e15c844f056d34ae06a825c99e305740f08f690cb20af211ac23519e1349618082eb1481348e29c8fce9a430ffc2a6865c9a33195415c4d17805e00d46c84a5194a2164452a4d158b22)) (q (ReplayFast.packedGroup 6 0x2c741778b328c97192c326c5d701ad192e2a080750e0e099432580af09b244145f28539122217946c8464b80ea150493490450b4a119c140454189f607742a0462391ba39822a0c2650bae35ec06b450588ce01d20eec07503ba13ee03a8ce700ea411413292f300f248c2279c9fd05fe279a1abc07503bb099480480ae80eb01d40ee865127361c0c338850502f605548a684f30bfa182c0ac81e102ba0c3c27d83570b0a179438a86231ca619cc16e83ab108610cc236842b04c64d4c1b292490ece0f446278b7f184646cc24f8245161a0e445d6435780ea07743288703273619c42fe853b0a8217a20eec07506ae077459b862d19ad0776282835704c214e410d8015201e004c89b90df09f601d438181dd236a19c4326846d0ffa289a0eec07503ba192c1d586228c9701d4236842b144e06ec8d9849f048a46245c9435780ea14141ab84fa83bb07740ea830d036628b457e43578e0617a441f8ad30e2214ec10d8013123e0d5c51344f385ce13ca311c7030cda1ed227dc50500ea188c49184fb1a222cda27dc2e70e06192c3158f7f09f619b43528c2507fd248e31183ab0a0a248c29c90df2669248e3118265075635ea311c5d70a0a188c86f80d68c47175c28280750c461c448a480d68cff10ac0dd42e78b861714173464b916e283a311d2ef00e9141603a8703178a01d488085048bff38fc6f9826f1c05151e31185e88a0b01d413286230e0619fc2a391b50ce222dc325864d0bfe210c2828923042e214c2bb857508da034c51c8cef114222d44f48abf1b6d034e3b38ccd01a60da2491c0750e0619c4325864d108619fc2eb88530aea3ebc06b4921a39e282a484cbcb058a295247dc9db058a29ca47cc2c5162523c608b8b5091cb3b24766869d1d8d14160579127122240f433b8039055602b40d5850491a3292c1628bc691570c044f8468f85ba1a3a450d14113f5087e10f805b1a49220e8c1824b11ad1d8e12291b28bff01d42b0c62325dd151e31a80748a0b23f4300448f942e2924129435d855e27da03ac0750a0a1d8c282807504ca15841ae88e912d626044b0809123510d762b080750a0a0d74130826511d20eac50a896b130233bc23d8449091e0d6c642849f011a2abc26e935c893f37bc70b8e2f271e3612247c96b142a123c24f85468ac301d4282835d04c217941328087007217fc05692e30ac2123c67745ff86ba01d428282610bce179447483d904ca00e497590df010e2604677848f08f64b8c1ad876725e6210c0f3813b0bfd15e62f385e511a21ed421e435d8a0a01d4132835d0af211ec0ae896b22e2220c4b080910f7b3d2c3de931c8a8f0234557813b271610f224fd17112d6128426e8547093d220e282807508f605748b882610af20d741ef92db109521b647d88f890972b8474c47ad86ae0f7c2f4883f18b6006c683476391d245c21aec2610af200e4282807504ca0d74056801b010e09945698cef06ae123c36692e286bb141403a847b02ba2854130857908f600e4043826515a633bc224844d091e35d42e3835d25c6137409d80270d4210f4152894a891f346c24745798a0a01d42b0c8e9130115762eb83ab01ad14162eb92691d7a3aac73b8da30a5a44ac40b43f18ec638321c1c11713210d5e9498cef107e242206bd26907e101d61ab838301ae099403a90df180e15744b9407586ae0eac1c180d706fa179c2f2853900ea14142cd8561061e26ac32a892906a62344340857916d11586132917112d615760488e2f1b0a37bc08a8e168a0b035c1be838306ae01d429c83ab0bce17941b682650bae441488f85b10ae615d45b484a104c21414156815d04ea0e7c215836b008232bc656854504423d543ff85610aba14b44a44505a2e225ac282809106a2321c69040758a720eac2f385e504ca021c0579127122200e413080ad003601d497187ad075644141b5815d091d1ade1d585b1075615cc2ba8c2116d10d5e1ab838301ae14e486f8a1514a6301c2d2859d0caa1adc424c2ff1541138e15c82b70caa07842ba8b7486af0d5c1c180d706fa179c2f2853904c20854271859b0b4a258418789ab02ba19544948353115a0af434085790fab07845ba44e38706035c1be85e70faa138c1ab923c89c70e0c06b837d0bce138c3eac961061e22821cfc355073e18fa271c21504c2035c29c835707060df42f385e50b3a138c3a69171061e4c9c32a82bd125231e415c81e116ea0e746a4474d94364c9c248462992d6151e0468aae89c714e4873888286af0e0c06b837d0bce1794132853904c2420c1ab84e30b36169431d88e5015e449c3ea884a89c7035c2f285e707060984841835700720df413284e3220a02b400d8b5e89c7035c130908304ca00e4975838306fa179c2f2859d0c521d34271830f143645c2271c0d706fa17942f3838304c2420c1ab826500724bac31480c125e64b8c1b5854f0a360f6449f886d07fa286c55e884917d231ac5a2444393260b444b3435784ca00e4975853906fa05741ab844b12c245c422185a50c52286a1c1c0d7070614e42a3821b002a138c1d58faf15ce15d4894931a8a8f035c29c838306fa179c2f284e307563ebc57385751156214c3538d110a9a151a271c38309c5151e2a3852324e6208a472c4f324f630b42a7865c915b166c2f2823d15f6153c27948a190a6) (q (ReplayFast.packedGroup 6 0x46723dec81900c11ed63608cb08f5b30f462446698de619a23bdc97d15961dec56142979732267c2418b96852b0a5472282a11d510a5614a82971cd51e0638d8d388ec7076c0e981b28dd3304c1818ac88dbf3b8473d8d391b5d19de37486ed0dee312a067c0cf0f0106fe0df836a8ca73c4c6e383751db919367908ee506ea373a021c6cd0085186e3668550821f1b2c08741ad86b6195a0d3c1ad034e07aa1a7c5ed069d185e78383751b81181629186b48c07181481e45bf833638da243c48700b111460ab8195004e114402581ea8b4747cc86045798af2497a2bfc189093115f613c88088af320742ee455d8da61b6c36f89128a3b153428b4313825e3e7a0ebc57d1eb9064625784a305a2310a06bc57f05ba075c33b407581ae11c403a40d7832201d4097819101ae01d40a9c4df1f45035e03a8191025e035c03a81911f3e05340a9851d0aba01d40c882010ed6222c1b6814d1f3e09943d1891106263dfa2aec36d220a45e4677451d80ea06443d1819100ea035c1008f9f029e00e4301807912aa0db42ae8cee862714448bc8d5c82a749a406bc19100ea04bc06b80751f46064206bc19100ea04bc06b807512aa06441008fa70262054c0a6911f0ed6441432e807512aa105c29c857881af035c03a819104022b3c5699011062604b40d390510a8214441be806311b616fc067920a8627064418987a300e912fe09787a281af0c4c2eb928b01ad0c4e03a8191036200e47cf851d00ee0c4c100876b252640f425f847513d2305a25fc4a108de27a430d431380ea06440d88f9f0072147403b8079013e4a4c520903d17c906462d18075032212fc2d0859b0c960c4c37f861724d233bc22c864d1116098445687632351193609a863b055610f435a81071f7d168e25f81910d4e01d42d0831306da33bc2f285a320a2086c4aa80130ca5168e25f83130bca33bc0c886a700ea16842cd864b0dfe116421689551046348225fc19106261bfc03a8459097d0c4e30b85a30626248c13281dd03221bfc03a864d0b42166c325854104c21eb4559868323c60a9435a47ad97821a443578ab323c6422435bd1af1c2e38cc7e68de28c9b064403a864d20221b4c507842b20cd193649185a3032201d42a08ab30d06283c8988fa726090c4e0c886170625168e0c8861700ea058413285d70626168c49181dc8b4738347028d7f1bd614b4017849f808a15146b643138b4a41fa0c8c191093e0c4c30b807504ca49a429c85b10aee46cc8d48245103e29e224fc07508d60c4c0c8861700ea14e42d88577093e3ec48448fa7209a1adc5f2449f80ea127c237892b0a81127e0c883130c2e14e42d885751f5e1932189c191093e49a413280750b46167432586170f6a1eb413083130c96221a189ccef068249a41b68245011a46cc96d900f1db20f7400d83650942117c18987068f5b127c30b91a88e0f1eb45cd455d9f4e04c497b88a2893f099403a81910b461674325855d1246305c446849f011a1b9e55282c71595127e2ae83ab0c2e127a1f8c8131a71064603a88ab0322117c38384be832322ac37383f10c2e01d4132819114f21ef440fcb7f1086221c0478fb1150e29c4177827314e9064645586e70c2e0984436884b25b6064440f486d8c2e09945f288b10f5a21b40468ada90db21b496d81910bc607a471b8e1906ea3622443cbd9058e4642373c61719ce1b9a421c7b5132a25ec9939232862707f4180831315be2a3c05e8d368f5b0c0417f8af08dcf0fc430b807504ca2b3c1ef9011110e098496d884b0f6a210c677834106da2b4c22c87ad168a1b9c85787eb0f9e406c8c8488780ea2b3c808861707be4a4c1f88923182e150413092db026a3e9c1728a1a87e3157430b807504ca175c945926907e211bc0ee455d8c2e15721f8c8d707e1185e13286171266248c03a891f0c2e179413292f325c6437c060888712572acc45a9327182d248e2378074923f49a4455c07508de0a0230bc265015e22ac30b92f291bb0b1c55148ab84ca02bc03a88ab07b22b4c132803711923fdc03988da91570994057807507b20f3c09892f725263e9c132846f20b20b940608ab3110f2c146774835906a094c1638b7090872d3c1638b14907f08243b546b38a461aca41ac2bf059a2f420a6c20102991ff65df82c717f11ed645888868c97195480846218a3a3e7a2a0cbc10a82094a30dcb31181249e22e1c12104b915061638b6c8a0b029c04f851c829b04bc0a68170892705b43008ff686af03f430d41dd8c4626d203ac07508d2077210fc2ff1155077610f85c30a0a07742f2853900ea0d5c383826509b2166c057854112c2260424991a8843f170c28281dd0bca14e41ab9105223e16c42ba821f01a60d8c6779173091e26042e2d32713d1087e0ee85390b8616c42bb91050a0a179403a83570e0e09940ae9171130212746778d91043e112c63386e48b87077429c807506ae1c1c822859d093a195415e81d11fe5152e332852b1069150649486550d4e47a415e44fb8896348225fc36d252620fc569854b19dd07760ee80750e0e17a42e185c50c41124e4b5809122e1077627d807503ba0d5c38385e9107e2b3c24988271e1212fc9424357a4d2192c1d5854100ea0d5c7d78ae70aea32cc28282610a724b6c2d884d90ce73e4c55943578c960eac1ab467193d2) (ReplayFast.packedGroup 6 0x99452848dd91ba0bfc1758ab690cb0fb494e886494bf12c4456468f89e21a3c1ff4a49a07e34e2110c5450441262e29c91d492df3e5c2af4955848a092c67641a78b82069a1b4c54d06d1254e60a82c7178d24f61e891ef0ecd243655582c715dd21c60b6805711b621c434b49038a7216b246eca7b05da2c82333c2ff05d62372091c07f01fe0b6c48140978246025c050812f0136199a2d4c98b1655081e36586d31b06419a04bc097061e081c0a88fb7024618042d48135086610b46b7810f0b172dfc2c548a385f20bec53b45d58c5a1dda0a7cab31f3a0a0204bc097026a048c4a992031f4e2554098846f08b2053c103896f00ee01e445588a319de19cc140409788e211bc0a78097085a10cc89b838f050249a4424888a812f11bc091820704ca00e486f91490436144428a813112aa199c6ac807919a2097c2ea809691130afc1668bd28ffb22245b9409792a611c42378fa712aa04c4103814f02c203643b388a319de3dc404b87fd1ec239fc8888ee11c9a3b944868ed0915f00bc889458b90922df2099c93d0555048e103858b0266048c42840979d8239248de8eab012e3a7242fc25d1a5e487a389c8af165d041629987128103041404044958da61b2466a40818102125442f49c1825e28e42148d08829f081c51c814f149200ec29e821b12de11bc4e04a49840e495451cc43102e128ce18082ff1561284e5ec830105fe2bda456cb4714262ce2255c8ad09564562344d0b91f1e09043448496945b16bc88186049383027438b49ab8a6e3f3a39ac5bd0e6912d60ce84bc895b429425644ab896a12ac5d5483b8f9e42ec860410983c2042406745679ede159c41d494b8a9e0daa27fc6ed09fd252664c8b14926b297c74c492b9c62066c734487d815e06bc44c486d90da21f228ec6e50a39223664c89a289f715cc27d86e491031964323461b89ce13ac2768c308033006433d8646896b22b454d44a98d96186a0f4c4b503d22b5457884a915c921864ec82ef1361207640e825281bb19ec06e44c7898e48fa03ec07d190119de169931a87670c3c446400f8766003a2e7c2d1110106063758180896b218425a457b85f22ca20d6c5cf035908de27b8676819b033411b425b8af6096a46bc203164522f666b8a38911b1bfc4d5431784060c5a409c8bd1199202623780088fbb16dc2dc875c895b2d445a384ad15011b7e12290dc8053174c014884a8d6f1fec28343f98bc61a047ff8cb6864f1adc5778af7094a2ba2004c4670011062613b8655057a1524193402986aa0fe2004c18900520a5c00483d90a724164416857d042a252a2bec04323b90a0e0d0819f1bbd041e13d857c80130a5c19b828307ba0a0c29c80290aea16ac021821508aa0624106829704ce24c4004841d02521b7c400400986220aac85881071ede0fa424a839d00110a0e29c8297066e115426d929d050506260148455052e48f409d83d109ba42c40c484cd1ede0aaa0c4c13b253a323c0c481cf055614e44328f6e8053119c01447cb864e0af23d6cb0d14e212cc5834139802a352a093c139024e009a370c82d23bd1b7e7c7808325b642e495c802706aa423235bc7ad0966129c6214029a26e0a5c19b80288c0714e43704415902632ea0c4c1b70306062420a402988aa180c14b836d0a723dfc8ec924907ba15d42d58691005225241298c0712e6207404686b6805314e47bf829707ba15d42d58691043600a400a83ab06da1f2c95c847d245a2854156892b102612ec3ee87e11eaa1e6c19786de8f97099c10d801306fa30641068311126a035496189c110121f2c14a4603852e136c94e85390507231c8ee88d681fb03f4141459783b2165a141d1630c060a0a3eac4d703750a5e237829685772ad458f4297911a0a5c92785750a723f3c10a908908620a342d78691027602bc20e842d021e28b43ea82ba945b2da44b08932942f2a04541848312ed284e2558a80941f15dc8f1904293e3045c50249b5a24e02bc839828a81af035c1ff49b3972234ba4bec701247124d66958266911b0a5c29c85ad0aea16bc7e7828d111a10a420c810f126a02bc4a3897d22e22abc4b08813012638b24bec2150faa0af249ac215247e02b4039893492673ae47608eb51d563f2c703488d8a723f3c8ea910306fa115444648d786fa223646b8266852f11bc29c85ad0aea412449980af220616bc44689b312fa28547d78296936714e410d801710ae25f41438f3292fb440c29c85af0b5a15d410d801700263f3c8ea885713663e4c14482b703c225f24d9d1030a7216b42ba821b002647540ed897da09211543b3836b06f925ee048897884b7096c7e2494b9002099a499d0df12652526129843d07fa115408b8a1d174a31148f990ac927f094c4fa81e5160d24ce89b8932926b14e46a1826692672c642d747e58cca1f922aec6cb0ab924ae14e8f1c924700147e18506878305641e04917922e0b9248fc9491dc1207616889de896b12d440e48d79ed2097245cc3731ded22b68ac84a309622a62455c76707ea173c1b446078c0e041c45540ab917602aa455c0cf0be21d9a446c7010a4648e21fcc0cf07f121b618682829097009c067893490872a7454489df18c22a42411ce4d1cce0dd46c9481f8356345a40ecc29095630fa409c19f0342378a2e5c3f90b9622e2404c65504fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c07380e902961ac435a86e50d061a047ab82c30b4e027405180a508aa31e40ca85ea8d631b2412f908301d2190c0a5846701ce043c29c90df042a1ac415580ff0d6e167c04e8931216218fc1ac91c68d6f437c10a85390b0a025c13288570cb241e46878d6f11ae492456646b1a1be14e4321814b021e422409d82b91f6a49f422a819581ce03a402b8ac3012e057c4488601032a1074812466181ce03a4272826513560df43a4806285873d5c1bc8265220628b429b837d08aa0dac16180130036480c40f843c8cb309945554643951a134426d84df012e49242c2826508aa14e48818fcf0b5a47542ba837906d6004c901821b2006233456645eb858642c2080c10110e517a620a8052892715d424945e190ce3e4a2ecc5170a9203322e5c535056617262b988e28ac7008400a82331001155e3c1829f0d6e1e6a2a9c19b00a50c1614f8304892714dc1e485ac82df05bc24940fb81f61b822a1c6511201124e04b84928a130f5c2f544ff833a0012260ca8900a5121e1e5871688eb244c1b4440b8dfe17a21f5c3fb01c10ede2e58f5c87131b2c9c3434d90be15aa192c44b125d06e667a8266830b06e40c2812685cf22dc35842d98db61b8c0218c7b025502fe079802d0a861e843e187dd0eba359c2058389017e0faa0dec2fb05f2014a0a5c6d10db21ad204cc1bd2172417a029c14b13b611ac0298a8080d70cac1a140538296276c04b897703fa014c54386ed09fe1fcc3c8806b14e613041638471150901ae0298a8705fa0b9c538405380a60264542405380a62a0c08b82cd058e29c453982170dfe052c4ed815100d6310428c863b0d6501ae2cd85a11881014e1a68099150a052c4ed809712ee07f48ca87ed101e1f9c2eb84f7142e0b341638a7114e64c9c0a8805321ee17743058585057a34b436586590d65014e53a82c714e60b3453886910ee61bdc2eb84e70296276c04b897700d6154c2ab866100a60eac1928a6f0b7a3de416c87f6864b054415e85c31f621b2c32c8217054a348c359405394ea1bdc2eb84e70296276c04b88951126014c19292c314f5014e2ec8052869b0edc539847514fa196c1a64475950e0264542814b13b6025c4bb81fd232a1fac417847514ee14242ac869b0d3a496a23ac14b08de276a1dbc099150a052c4ed809712ee07f48ca87eb105e0edc53e82c70296276c2448a7e876f052c22c89da8133052c04c434d8296276c543858b05de2c2c53a414b82962a0408b834d059629c21a6c34d150e058417388fa870f1fb40e48fe8869b052c540811702c20b4447d82cb150a247453842e785de4c9c53a417f83ee190c1688ca28297119c53b814b08d22a120a5c453225e29f2071c2d1090d01be0fa805b0dea0b449688fee80d701bc53b82e7150a038c54182650b8e25dc53d814b13b601ac02d81f5107a1ce43e791a308a629f20a5c0e31506171c53d826512ee01bc53b85b50db605fc540845f14fa052c8088a7282ff038c54185c914de171c53d826512ee0b9c542806f14ee1b6c37990af17e61fac3f3882f0f7640841b9834c81c70b9c542806f14ee16d4922881b0fde05fc4bb838713b6038c9548a7d08be4b04540438782fe25dc1738a850b6a01bc53b924510361cf402d81f50ac620f405d8b0482ff0b9c542806f14ee15642da809713b607dc168817e85cf0b9c2348a8085cf13dc035809988e2276a037c09900de11d4540406f876e01ba04cc9db08ce01aa037ca8508f22a144ed847300d72a041738099150601bc035897681332a041738a8504ca171c236809885cf079454040e394f6174c53780bb13b60e1c54080e305ce4dfa1c3c5c7150616d436d847514ee49142ac8815105e0d36808838714e5038e4ed8a7b0ba629bc05d85c7150616d436d81fd24a229dc2318a7d21da4c7c3f587e70fda154c3e787730b663e54071804500560184808872314e61e841a6901a876f11bc0f289da85cf16cc3f690ec813325dc53d8a7700b62fcc37b86f30dda2a0c54282e7150d01be1328a8303f2058436a85b50db632942c281e5150a045c16588fb14e2232c4d6887b150d01ae0fc86f70b6a225444992c1194a1f9c3f687f30ee61eec2d9880f0bc214a40358a6f0ba629ec5f990551972420402a83b700da34d4397809880d714a40fc84e701763e547bc937f01c601142a28569005601ac02d855f0ffe3d54385806f20d605243ab4b0594de174c53d4a7f88de29da461c575268d21c62a2800e8e7700cc53f904e8dbb230c535461382ba2582120c2c505962dba0b6c20d0d9d04ae3668bb6823f1cec06f407b82da04ac08f82010482006c03d861310e10906120823f07d21b7257dc9bb011a2b2a226c44d02bd2bc627081ba95df06b423d46578892195a574c02d0f7904260ed810895cb016c4f84adf8e0213542d3860481f7025c07d4adb8d962fb20d3c43122c904de53c837c824b080c0dc8125026e069a566d25711ba4d8c55c4ac388620df255bcd9f1d4a0dd474f4ab58d8645fa555c5ad0aea33fa2b3c56708792a961eb83d5071d2a8e1eb926c954301dc5c04a99814a2a22547d29d194e245a544c20315112a36214837c9513400c0d94a7986ce116c1b54a619b9e3c841b98efc82bf01340af478586e638821bbc559248a1e141bb4a51a13630bc2c88c2a9217025c132890b012e) (ReplayFast.packedGroup 6 0x78c51c93150db20c340f386d1061e45c40a5870d23c20a1c0758a1a829705c40b781d503c628e4187910122e24c54186923d143618ec26d814a85872e84667422982c613fa0b8c1e303aa08a416181710abe34422e7c5cf145629622afc55f04520b0c1b68cc5061a319c6548045005a058c92587bc8abf08a414690e302dd08a61148c8686230ce40cc42299ec60a1c8738cdf061e3444236846f048a45c2113ca15012e26620b7cc671a4e05bc03a911701b2025c18890e706323314107802f008a157c68e8cd306ea416c122822700be08a463f872319e60b0c887870a8abf349c0b790e700ea445c06c8097198a0114188932319d609141148c930586157a2f5c045005e14b42a2837512dd157e662830d061e17ac6754311a1ce3314186830f0622157c6758d1d22e2335c8988b270bd732d46818163055e0b5c512455fa64a3312188ccc5061a0c3c62e8c5722e2335c5938c59055e0b5c587416f9aaa01d488b80d90622319c04b80d9198a1514693852d061e00bc022837500be1cac403855f0cbe05ba188cd27198a1b8c114831118e21b84017804506ea2922188c52d198a0c3418885eb189a43641238c568dc7092c18683110dc625547ed8d468dc73314638938f1a3d1b866628ce51a09044e07881128d631ac46f381a11cdd1b3e18f80f32145041601a81048d6f00e430e46b1833e066c71c45bf833e16fa33bc19b1c2d19860f88c9e82fb013c31f4105820a05f2329c69d1cdd1906462889110f917c66b992ff1f1d17ae022802f06ea227c2c9911c8afb00e405845678a6e124c20c8884834b026c0d28521112114561d5890b012e099484b44e5812e2baa1a6c0d50699132616184e487f301fc87840cd8b9a033203fc26500fd03ee16180fa81a717c406943a79d4231121d0c4c907f1090e10f8b92847b1944306407d874e01f41d041ab80fe15dc2d3823d0d4606ac380801904cd06ae23384d50e02169c26c90e700fe15dc1338259035608f430586a30c7610cc66e8d6b085e153450a91bd22920a0c3bd41ab8e02169c87385770356244a11fc82d21d508f638084d508ce06ac35a4213851a251a0d5c5a70aee1b4c36a86830a4608f47c78cb70d72006c22983650aa101fe12f807e81934b2c940407f918e090c03f904303561a0c65f407f848601fc69192db210623ca03fc1ab0486410c84180970ace11ec28a8577047e01fc00a92db0192010c5078441051a0a8c10986570af7251c20a8aae85070a0c705819b1c95159e12181428a2b410c2bb823f00fe468400a84408a13134423d424389b6348a064c577040603248418243208640ac2168f908193145406480970a12439c26c8203035615dc84880a5259601dc05086830f7e13bc0ab8cbf0cc211ea28ac4df0a13097c84185af194e137496d853707b906ae29a85771f9e3f1c8738ca70d5e1a8c35484cf11fe1534640825f047e3ffc21781aa899f439c45385fd04b2283a142c6fd0032237a0ccc537106d03be077828503310fae0fe902907d5104e867937e87eb22ec1ec876287e7137445d439d840227021b8c37122361c6c3f8438587ae06542d743599b0a1e1471743398b4a0ce498a8074867301d416fc2df0c760dec21485a10dfe179446942df8672168410d426f899e11ea0d5d14f00ee0f72059c053115a297c05941a783b6074c0da416fa2e234420b6c1bb00a5056e69792ad10bd049e320928c80af12cc67d4037858600dc02b82a3024e23247fb80c100e605bc0ad846908ae4e6c0b6415b824e3fdc01b84311192015c151815b0182114c233807300f222ac1b28cef08ce416416f8ab282b7049c7fb8079006e0b0c0b7841d085a10c40578057054644c40d3815b00f2030435e80731192416416f828d08f610fc057905907b614e42be825d03560d641c282d71d2e39cc74d91b304dd0e161c2864d0ef2194a1accd9f1d4a3a7c1ba8358870b2d845ed8b1d17ba41a44d743599d523a9475186650f4906ae747894d05ae3a720d3c43100e9056e00483da824f04ec02b40fd82b20ada03dcd2513f1015e828851301fa41640d582c300f63f1c02b407b81fa41640d2807703560b0c824803720a2144c03d881f0f5e0fa4013860f2262328428a916305c622dc50a91bd21be06c40f5815b071e069c23392a280f70b0c03d40fda262412486f835900ea099c0d8838f03560694161812700c6034430780fd04b5049e898904921be414428a835900ea099c09381b1071e06ac0d282c3006e006c01080730c02200446d86db0daa1c4481e916b05721b3c50a844d08aa114c47291bd07090d66161882d02de3e2a161c4311a4e0b0c88b80d918ce331402293231aa90b0e5698265226e142403a428795a6445a12dc57b04b62c341758b8284b71a441808afc81fb061c07e82de837f0fcc12d83f482730a1c1328643032a440c02182c3027234fc801837908aa3f8c7b79049012e10f40df837c8587190c0ca923f04ca0a1c8818585012e119c8019249058614e4691891715990b0e13288570a72196209cc455050e09942498643032a025c69f90030ace107409c8676850f0cdc3bb85a709b606541ee82650c86124c22a82c3032a09942ba85ad09260df492a90030c863d34340849b08260e7428b8359004e310410a82868acf097c2b342c3a11244ca0cac643021e)) (q (ReplayFast.packedGroup 6 0x11962328ad9058e0b345538a970cb62c2c15d44b586023122253caff171e16445c5427d814e027c13e411f823e43b21d2cf65074909f613e8026884f1bd433e44258e723f92210d00908f60e7418985050e2d101e21784291e55015e4198057139a129c4e944058c2611ea1f8c68320060b921ddc44b0e350a9e4f782cd13bd0a2e44085d8825718dc09586ff09be419414587ab21c10a2e26f812b0dfe4194153935320ce0af2095c4df271610bc14583db04ce029c04f812b0c5a13642fe83f120e6095c7d488a90776423497e835308f50fc61538f8f117609721ddc41b0e7d0a2e145891120e50a2e83385fd054e4d4c1dd90f1002e0af414543bb8256419c1dd43eb81760faa1ddc5fd0eae26d21dbc6af27161a8c354838d07fe1b8429a91d5014a176c133438d871a1abc9c5438d88660eec1c686db0a6a0ce41db8fcf20e618b426c83f1051a437a1f8cf5706f2025c357863b16b20bac49f43bb86720edc29a8fcf0d5e22ec2fb81b8876f0ce435788bb0b3e029429a85f70a2e029c133877325963e347f5438d8bee1b6c35784cd1ad24bc42ba854f084e06ec1e883b68007000c3a041cd800607321c5c0030e3106d61008fa703690b9e37e82e6869f0fe442b89b4864722dc65f430d9322025c502417980ea11b438640719666265402d8a0a800705e40018071007231a401791311f1a355c6898cab198e33f41ba8163008a0abc1f88060858315d497583d10645070e29a86a90b3e153428b4071838601c465541c38006070c20d8d4c8387000c2158179080e1f1c3ef8329191213a427381c325c235420e5c09100a505e6001842f1a5101c62198003858201c46ad8d61000634a40bc8d4d080a1f0c41084370ed232aa0bcc2c10006107c69440038582072c64480711ab635842748039082e3534202830d000632ac0bc8d40861b10143e188210ed10b066b080711ab614bc6a882c11a520ee497387e10f36202c0178c68858335440388d5b1ac2072c64482c10a7a0c32160c3ab07960b02186cd570e2e13a42758c6908320dec6a6834f1a790b061c58d40839735840388d5b039635341c68d510d320eec69482c10d320eec694930f0d320efc27384b50fc220343f1882910621434186438d9ac201c46ad84b70397072c6948421077e330a0e5c033077a4b92038c38d084a01c46b08c891a8234a429981ca871b10940388d61191235041c68421885235421c6c4e909ce0ed4210838c884b01c46b08c89084a34a4188c311092510966ab84250d220eec6a884b90f36205c63444258aea10946a883cd0a7216c225cc755080a12de20b8d4c884b1a741ddc4e909ce37f41dd927e88431ecc3aa87e1080a12e46a6819d0583109465541cb87624e641c641c3991235441dd8d2880e313b403883d10aea240a038cd61058213b40e581c3075a35040388d28875b065438640718582338403887b30fc21d543fd8d6109da072c34884051a9a0eb46a8842119560a842838d570cca344a1d6c4e909ce0eb425b41cb89d2139c2d783ab07a20f646708d411aa201c43d987e10d3a12da0e1c4ed0582021c2c28d6109d2139c40a81cb0c361a440e180af1aa60eac6708d511a8201c496f84b68c3716bc1d58ce11a8201c46f087950f0600dc65541cb810e16140e581c30b5e0f5c69441cb845e34a20e1c6c509d2070c0e586bf09ce13642668c3b108e272a276c2650bca01d438688a508ce4b8c22a861a8583420c1308585010e01fc34684ed00ee15dc7e382c1102b00e497544ed8d8a13b40e181cb0d7e139c4e38847186d1a36841807f010e161436284ed09d2070c0e586bf103e20541e886b90d1a27144238c34903f0984841481583ce13642d7468da5961a3403f85e3246e354a042d00301091fde2d786f312011efe63a8b09173216545dc47bd88da4c523d0c6550dc11de684682668cfb07ec955433b885e0cea24ec92910d90cee235833a868b18a48b8433b89aa412419d83451f5a01221a2c33b209218cc024433ba05a1c0426a84d906760d1401f850103a61274551822b0cfa06e224ec4d5071e135482484310ef20f2420c84d9093a084a3c2c77304cd1dee3ef87468ef31354380850103a21de21a2d17506891de63bc8fad05791de684281d10676167c62047738ba209723abc7cb04cd1d4e0f88052834b1b2c22584e48297052c0d2464182961902080c14b020111d60a58474864b052c19245cb8296172a092c14b02490da60a583688247052c091468f82961a3a28ec14b0a3913ee0a584fa81af052c06b44518296114239cc14b11651cbe0a588988e37052c69040ff829603fa38ac14b128112560a584948de7052c66c464f8296193a372c14b12751b8e0a5889084ab052c12a40638296018a2a6c14b0a991b860a587148567052c15946d982961b9236bc14b0dad1a5e0a586968c03052c30045fb829617ea278c14b09e10ffe0a583fe83d7052c0f546d1817a0faa31cca090ab2281a313c09704cd157e50d8bcd00a513fe9288559156905a6158816904d2182c15543578c4e18e428b430f94320afc514427d802e09f462a430d84963dda143c14b0d961b4c36d82e506ad079e03f80ae837f423496d81be83c70f2c97441d591462bfc17f8a9482e307d43a9906282df0dd478f414b82de00fc29e821b1a2205c40b7910103aa) (ReplayFast.packedGroup 6 0x186a095c62d03ad048e1db812a81df076c09140bf863e02fa034c06901dd13ee28f84fa8b6309cc15c43258d960c92092c1252055048e0e781228aff09cc15b45738bf64bc2279c4f30afd024e047899301262612279c08f0126262216fca51167907a637691fc82e3016c37781c902e106460c884f309b206140f44191832227f20f4c117149d06461808a5480e701cc98a83ad08de1ef414685e70a6e0b7c2d886d90ae6441488f8311009e10c420c8429085e115423384970162251c32e81e923b60642315c6531cad01ce2d78429262a18ac21780728c5710c44d3804f200640ac18a80d30829186e01080771001179631d813b055516866648a6d059a288a2cdc0d30285142e6648a1f059a29a21ffc8890ff90c3e120830e84ef0b2c4f741ef946e0b145de40198c5600620bac6fd0c660ffa0a4c5750c3616c2086c53904ed036e1b3846106d501b6328866a80070114017852d0632083c03683b10e76318c6a2816b03de036c3ca8f550e1634e40a4810d02ea000a1d9c375005e14c43b28f550f3a1ffc198859326210e364709048836f081426b81b682db042c250819d02d90a8609382710ab20c9a006c7751eaa0abc637800d0441079e3c088168397004c00e920310a1023e04781ca82630ce4082818501a6354c09884db0d5a1abc881885704ce079c8da8981068a4c54691838d12320a1e697920e83cf034c08284db0852099c42b81851a460e340ad81db19de19ca098c6a7026216842cd87a08263136c06981310a72348c10a91d504ce09d440041318262041406986af03ce002424784db14a625cc0c28d53050e099c603815d0122348c0ad8918850f002498a41e78d5e150a098c23903ce14e426d80d31f9e04c432585710b86099a098c4db0a72034c3568fcf0b5a099c36c831b1f62076c143813083cf17941d940d389b61ab4321842904ca0414357825f0a720a840f384d10a16034c45e8cee8a17025c1328185249216145228bc301a614269b187d916c5079e04b818509a2079a150c2a10dae190c04b826509ce196c28442a184ca262a0f3c25f012e492413284a10b0a039463e9379096d078e07281e30b76173a082c4db09be0ce4357810508da190c14b41058852195c28586a70d5e1a4421684171c9204140f3803920f22aca082ce111c0a382415085ed0209195e21486af0672021c348842d082e14e42d68575245a24ca2bfc31512f6014a069c857220647542d686d70aea2574069450b885249a2273c5af0ca21bcc2a14485860227d2240c29d053639aa18bd2cd08890b06316832284ef00e416041d78dfa1212055cdc911723c62039c46d071e1204404404fa62a02ac233842f08de412423681d7083210a4218803b0c9201cc9a9804f062e1a84878872f03da09dc240850b0afe2f940c88c7d22e202c425184e68aff0e14724450ba07a41344299292870b02c475c8da31d82142c75e4277885210c43249353009e0c5c217904905564c54233846f0a7a20240dc8267071e09dc12e85b503c623947478ebf048e23c20f1c96118fa45c493080e48163399475d8f111b923c642a58f1c815700ec30e93150a7a10a482480af01623594237842f08aa099407483850c0223f42fb82730f56157a039c0e700e602aa0ebc4290c92195c20c8d310afe1b540f181d68caf00ec9018d6508321af20f1d2f503c5194e1b98e668c930dec98a461b867216b230cc4950d5217ec0e14613896e45c455780e50e6a31f22fbc1030571078e01d81e28bb7027403b80730f09165e29785070c321a642f68f108a9f1a6c329450d905a08ac40044eb8e863d543ba8c7720d512d61ef8f09062908e628885190c95063e2af858b031e474c28b8239209910865a082d113fd06461d684eb054606440dd842900e9064603a808709d60a8c1328185065214f4130815d201210a49a988bb02f60af462084210da62b3c2ba859d06f621148038be50b0a01ec16883fb10c2405407087370f720f1c0c884b5180513ae13284eb006e01d482484ed885e0aaa275c597056d13a603d84c986020bac1688bee89730afc4fb44659e361a6c78e438d8a72348c0dc4185830a0d3e316890109be043a173c62d05cd06161a7818509c20e34053809f07f2419c053809f0cd50fe649c866a875b412403a438d869e0614270838d1e6e0af216cc5e50c9106160c2834f09be0fe413382d9075a0e36833838d021d0eb66b783ac87f30ce494a906702560ae21d6c2bd0f9607440f08f3709924d4a050c1a90142026c29086e2830b0eb41a784df030a419c6b743ad869e0edc26f810f1ade0616101906f167e06140dd434f942a12e426f87ab0c7648fc09d82ab0a72085423283f9069e41cc1d6813288cb137c02184d9018e167c1eb8465087a11ec32b91c689cf4c0c1758be68973285426f83390f5512de50688e688cb0edc004431588ca0c5408b8ad489030ce438e4315862a11ac4f3431589020c54568912f08ce2b02232c481058e0b3425c8aa688bf4c9c15d431589020c54168846513cd0c562408315023a2b5218ac31504ca25fc25b8ac10902117c03789e6862b120422f89e705a21bd40fb8315096e2b041958ad6896f12042338ad508c607944f344818902279c25b84e7154e0b1408b44e78902279c25b8117059612e615d9327152d12de56a846915b1))) (q (q (ReplayFast.packedGroup 6 0x2a4c341858a851310a41c740198d4600620dac6fd271106560858087037504e60fb85a3193d04ce2dd86f720a9043e233846d04ca04cc3848455036a0a240998645021e029415b855f04e6162a099c10f05120cdc1be846d04ca065424a86a905e6189436d89390775043e144833706fa119c03f809704ca1614801810f253a0d4c06392491f262b32087c2892006495419b837d08aa01fc49b820306d6190c2d3859f122e35ac29185170272043c3048957083a04cc549436b8512119c23682650e120cdc1be8455126e080c801807f036a0ace2af8b670b150a261b78265070a0df429a807f092a16bc88188570de6230c2d691d505661aa41db8cff0802112c27d82b706d618ec00e920307e20a221c2c42f06df09942d781950c86050c42b807f012e16148018d3f1f26492429c865915990cfe1b2801308810bce35486370c4a1a8c28e42ef821e034c1c44173812e28520b6c09704ca184c4b040c38a7a00fc10d80c308623792061c0c3021613b2061c4290a7a0a9471e8d8b1be201141078e0d02c600b4146803f1c6e16fc34e800515d21d1c3a2874b06da1f7c3928829067e10648908507075638d433184bd0d9e02dc209406587fa01940cb80c316762d3425882f280cb0fac0298065030a2d5450382cb16120b14177406580ca2d4c0b9816d16a905ce02984d9070905b60b68469169905b6061836e80cb014c1c68b4307d6281c0328b4d225e101a032c3eb02e62d540c280c31676281c1c68b4300ca32643c584a30f9e2d240b690ac82e70fac50380c316761a540b940c387fa2d3406183eb140e0e345a1912f00ca2cbc3c583371075030e5a980c307fa2d341f58a07086e32640c282cb058a2d5458482ef962e0bbc9938b24886f030c2508437169211e45aa82ef05fa1a7434f8b25161248fc2f192ff25760f44134854688f31bf43168fb8886f030c1fe8b4d07d612945aa8423830a045a061c3fd169a014c17984b316aa030c92b42f3871a2d0c1798c9887fb0ff4203c467165d0ff61f58a07071a2d0c897846916a50fae23583eb080e0ff45844407837a0ba417e8201164a2d5426f884087fb2d341c68b4308e22d4c08b82f3058e31b458b43eb826a04bc0de8b08871b0e3422c8a06871b114c5a6845703ca2d4a1c2c11716990dbe4268b3a864318ec4be42f3837a2c2492b8fd505e60c848d08b17058a0b1c503847916a50c860ec832108de281a190c2d106dd0bce5978321039e07641798a07225e0dbe1628b5326322c5a190d1a1162e0b141638a0708e22d4a179c1d922110b7e1d580af16d10aa629c8714852729a468a8a08845f426c16f41b5a53a323c0bcc5390cba1c520b6c3fd1ad104b609781b481eb01d41d6822f052605b4217817906de03d42b0838d235a284a07ac28d042a05e42eb836d0ac20aa46c68d790a524c443ff88030eea1fec07a8d8f025a0bca07acf8d084635f407a8d8685e735dc6c786650ed2284c1c28d8685530db410b821505520c8429483eb086e0bcc1628529093e00b473586650d36101a21bcdf51bb6199434d8163080f284c3d18a6c87d70db410a8f8d080e0fac6ed81630c3611bc12144079bd237740b1802d093d0c866f38df302c600b40228061093e1c8c2958f551c7e08847c6832085530aa484485ff0a52101c096c6650d3604b45ab84c9058a4c9c5eb44079bea3aa41f5c2af05e504b6332869b142604b4536436f82f238ba0b6c293045e0eb403a816d1e3e10bc0bc836f086205e415583eb0a9e39aa1f5c1791cce1a6c125841f02c61e8c505436f842e375c6cd83eb1bb2101c84484371b42375434d824b03420abc58d836f00a5101e6cb8ce3083e0e146e943eba262365c20f8435271505b6149822f075a08540bc816d080e3e348988acf252615846e6824b07d5101e6e786650ac2154c6e6416d852608bc1d6807502da101c10b81790bf618cc218842f1cd518ce08582ab0216186c20f8e868c3710d40dd45fb82f242241528e6b1d16153e0b1824b083e1e8c03d856104e645c2203c16d052601d42a784068aa7092c877454f8a961064741440b90521d2c114440782da01d42188e4082db0a4c1d6828d042e01d42eb854502da1994295855b10061fec203840b211210a42a785068817182c21882aa880f151429586650ab6200c3fd88050e96058c2838303000905b603a83ad052600ac2188045041e0a340bc840b083210bc21484071e4e39ac358816d0d9e022416c45479e463e34753440b80ea0a4c218842f1cd6175c1d6828d0a52102c3a2872126220db403a8179071a107e12585528817058c0cd800487d70aac15c91711f4e1e8c982855e870b107c0dd42d982c6066c40c912085270eb403a8293085e3b04146842905b200ac1c28ec51d9614bc2188e4905ca10647614385851a0b64218828d08323ae475f8e490a5600ac05882e58d32395216ccda91b4e36ac29786990862106472487b11b490a4e0bc8e06845f0a4c1d6417982f2013c03a4179875a08bc38181790a8d08be130822f013e41141d6803904ca00dc043807507ae0f543108acf0c1a0b64724842f08320e1216cc4b718fa25ac37d83ea845f099405783ad045e1694149c2d9081508be01c8265119208ac03a822f25260b942af40198dfa0062006c293001905b6043816c864b1b4c19241d7802a) (ReplayFast.packedGroup 6 0xca40898e49005a412498a8e771d7a0a34063820f0a8a14a4217842908323b0475d8eb905ca003c08a8d651d6904361d98e768097043c1d68265012e10f428580e5033223bc0258359021a33bc1bc8d1a8097099404b843d0a1608540728275075a4954025885108eb15fc15e82a504060bbc55d443d84ca043c73b83b306520d648248493262a044c14683d30832251a1d9cebd1b4603640069269005e21aa1d6c52704ca025c06c853d001a085c28592691b462b1475e439d825e3e8a1b2c0ab091d0c160b1830486b3043c3864081810210f219cc55f0b16090c4d6849121d10c9e16d86968517155c6e74261876635c208ace071c5e08fc6c281151bdd08fe70b84311c2e378c2178e171c6638bc6c284191c56152c7034153808216ba055c0dd0186189c8b98153047e30cc64b80aa847f0c048b94199818648820a9cab3030a27a207ec63f054603f20a8c21705463462067c0cf023703740ea810981ba02ac24780f582a20c4a06ec0ab01ba45cc07a81850b8903d644b80aa81bb02ac13a815d02a208e4808857f0db604842e18f8f01ba4a6c0be40dd8156404436986cb2396085c14540cf815622740a8831315160bfc57c40c3808203d2055c0ab019e030c26f86e6819f26042a080c3240e1b9a055c0ab12a5030e17f8c1681570c0460b408b825e054a010c021047d012e27185771a310106025804119de10a4020807506da33bc38683590672066448380ab085e298414f808b02c6370408d84191de9022e03a829f033a33bc00284190e963bd441485ed0236357c783407599b6044c3158d92809701d4025832902260f5c1e9836b00ea012c28a832902260f5c2d291d91169012e17680748083153c1d6828d00ea0bb420c83c907a60f5c218842f0082030c0588f071cce046c78940418672012c1d680750a6e0bb41e483d307ae16740678265085e03741308431051a106468d83410162251c0848fa708b20e7424c8365095a015c193804111b20b1c332808b0112023444d8e6b0d9e3c5a084c3fb0b9e12dc63e90210df641da067c075085e037421884191a360a3423590090af5012e2e383390a9e01d429b842908620bb40cc8419007e179c824859d25ee076c02580cf0212126423a827909e225622a9c2150c19153e1bd80748a3b114c6004515866e01d2287c33b05d9012629c867b088201242d544ed8652044a275c37500191306298852d1e3d12ce0b78dcc894b1ed45d642f385e622fa232c58b030e096a205c2cb14150ff60ae854308f50e1e37e838687870e3c21682aa86bb099404b82c506b90ed6490858f11f10d76484859317a90cae04b917085ef0cac02c42ed885e01ca0b3c05b02cd0886097818483ef21fc23241199b9619946d1411388620032073cbe11b9901760878808801b3aac0fb800d1c2e3b8402e8e4d22623b9448f852b1cf6019c74f83b50d3a10b476f4067806e025c01c8693029644f202ecdaf001a385c01c8eab03ee00b40b1835d1dc6017473d81131d56058c772891f0d36248a02ec00d1c2e065c01c819f1dbe3f9476a831d06ba3b8c7558163005a39ec107804500ba08ac9798e9300ce091c073869b05ee3b947c18f8d0eda046474f40e7801a385c01c819704563a4c05783ab1dc214a4176859880bb39ec02281971d56003470b8ee10072036404b80e701d2017412187231eaa088415682af1d3e3e3407f8fbf123e22fc17f8a0886bb003470b835d032e067c76f8d5307b2034c4d3435d801a385c73d8539021a437c7558163005a00e40fb835d02273e3474f80f1055e13ac089435d808a3aac0b18ee1005a042c772891f055614ac2a588391dba3b443038449082e2ba4287836d1a350036043835d1dc636bc1e185391d5607dc03a8ee107fa3b9448f852b081639348448e9f1cf600341da872d0d220c0c252440b9dc20ff448f8ee506ba3b8c29c80871d5607dc03a810b0cee102c74982450982014c3b187a3030a323c0dc440b9b5e14e47558075194e348c34884db1dbe102c28343fd810e0d747718daf0a723aac0fb8075226239341fe8677000a125404383c30e8e1d1439887250ff23b4425283b70d52014c2a682451d26133c47f44a5994e16bc74983ab0dbd0d760438eab03ee092c73d84a51c9a0ff420f8863097e06144fa8a0b042a1a6c7728f8d1d3e0adc1ae44a59dc214a475581f722623b9448f869b076a3a7c34982a304a6150c58643b58bde00342c341f7853a0a6c77291311c9905a60fb8145247605a2188cb2d24be0cac5e44229812e14540c8414984ca33da039c4290452013c0398dc91b0a0ed46e08537029108a621880730c92013c29b9315007e1064214836d043602c41468311128e1294393871f0452446406183b51e0d129625283b51bc61e9c71044a59cba1e9c77742299cd638cc1148ec0863718ec0048776859f364c6e6841f1b090afe2c0831a854f0a9c4ef82c515210a9e16582bf13c109de40e82a7059e09da24fc51f0bf217f47a144798d024c1a21bc07925e5104e1638aac880f3cf46e6440192a237321fecdaf02c639321f5c01b1a010e1e317868307d623020b3c1fd0f9a0e1c0b343f18dda12bc83e43eb82621ad21ddd16f0a9107e60fc9266810b0314042438d87ae013a1c2c7b906df343435c436b837617a21a9d25715722acc27f8abc85e7)) (q (ReplayFast.packedGroup 6 0x2e3492482ff012e27ac024809704be1f644ee414b812e003c0c280c70002050c1b6808505fe0a9c557838705d6278a0a1cb8d01b20c340078097030a014c17d924b13ea1a0c0a185851182325c8b841438092014c0f980970fb2097c4f94001818e00340078097000214b42608533021e27ec0a1818524c5050e04b810f13f609942d78a4b1e4244c454c830b13c9049e17789008003031c00680d9009622bc0004119836239a2089c097030a029411440c7807e412427680c7021a013c54440c78226031c093855e818f031c824800f012e0462093c10f085e0a22089c0c7209213b4007809706ca10a498a842f125a044c08cd32709220caa089d049051a012406c8abd0abe15645528e851b96399c16c8114818f097c82484ed001e025c3de8a99085210642178705058202c42af93271442297425682c514650286007804904ca031c11780a10656164492040c785a2003a050c645056d003e0638ebf001e045480180a11c9240ac20f40a19b4639dc0228ebd01b2044c82480a08227003c08a80c70206400c92a812500a606842168eba818f003c75e900324aa368c08780c7022644dc1518375024a053a063c00f04ca031c82484930852106410940c79b4639dc0228ebd01b20286991800c801f003c0508ebf0a523af2050c00f06b200342968ebc801f3af46d180d91cee01140508e770a8a083c1ac8ebf009e0f541e58ebb1d6a10bc20c8ec1001e3ae2050c00d24d2444204ec46713f50216042836d19de19446b78d1b019605740bd88ab24aa01e446b857c810b0db404b88e906da33bc68d80cb04162de404286cb0da6196c1928fe106d206a40e5408586da33bc68d80cb16f20fdc01c866a80ff09942cd85ae8097012c04e8da306b2097c132849300fe021408785370b0a012404b9049042a4c5405588ef08d2031c11e837924921424522409d9b46012c6e5809d1b9e04642768d93053e36643f288030ff60b9204ec42f0097012c04b809d1b4622842369170813b012c02480970142368c5138173021e37342c9809c8143097c0258049012e09946d180a10756164c6e6810f00fe16bc4c08d9d030a034c1c38dc9028607bc522822509622a2a050c04b1b46025c10a809d12c20434248409d9b32372c2a2800d0cbe08b2025c00d0096028404e8127264e2f92093c215021a4c9c2af410d95322354075409d9b46043404b818508be19143488217188215942cf8dcd0f9200cc01a81151b26027489882ef0aa50286006804b1b46043404b82150142061448e9173021e3d842038fe51e9502861d5800d04ca16bc7b084071e9602847f2410d9b4604346e6824b048e04546ce932704be4362086c10f047602aa025c04b021a03ee6d180972262452407d8d92821b012c00682ad01b200bc0868e85008a017c3918f5520d6087429f8503049e45f4898853b2292400c5448caf263a4b6c48b8a92821b00bc15680d9010239dc04b91312292390407dc11524aa2a240cd817b04ed02069388d388097012c7bf803921be144c12f87af010203ec05081c1071e119207dc58b15260bbc6b785e08103025c0a580fa8097495415e82ef04b6162c6398203151200f44284049812e09940258049021a049c518865102f635bc0aa9255167e4524040412780960854093865102f635bc0aa891d00da076492a8b3f00ee0aca093c2e102ea09940328049024e0034260828d021a0564025865f012e2f0c41181631b32372c2a2855b0ffe200c3ba87fb05e62adc07882af05d609b2179c28d054a1934172c0e70a0d0b86236804a82eb099403280970092012c17081b502e90b8604b82650c5e05d61808a6a824f012c236804b04ca1ef410b8159009211a42ea86350852106406388b70162049c24d8497090e400a086c0490096197c75f8ebd1cee043429485452092156c1468803085e106421487fb0b2e3b020acc2650096025c0ba8159209228c4086417582f64e6c033925482b30994032804b226210c4086804905464e6c0da815882df1a6c0b74159812e099418086dc80930994032804b012e043c03f853902b222dc11d81750d2600f489b843105c2012408685190a3e15d45e18cff236633bc327824524ae1bf40a4811482eb05d4086835905da10a420c83c9042641220bac04b04ca08ec0ac8711116e025c51882150092146417282ed0852106449681750e0a159c09380b085cb09940258097047628c410a80490aea14640878bc302b21c4400684572536336a11dc26509ce19140bd415984ca012c337866d0c5a0aa2081c24b1d7d0206179858a80970eb4132809705ca142c07280810096056438b803b013a183448a86cb09c9012e132809705ca142c07280810096097c1d6815901d2040c322804e820709d4300857f057a18fc11d83c10ebe040a0acc265012e0b9428580e504ea020401f81588103025c13282e501ca142c025825f075a08540ae82750b820ecc0408159a4aa214423a82b68103099413a8215010205643228521167e187403c85f704e6495a040c0e906fa09d40ae825f0dc6180415b8c41057a03f41528327073e040c1d180808767099404b850b042a03940cc8cef1a3611ec1058b7907ee2a842a985210d96040c212850085cb043419482e506da012c6d18ebf01b239dc75e8529113e00b40898e4885cb012c6d18ebf021a) (ReplayFast.packedGroup 6 0x99a0ccc0010419063e000897082ef00044344175800221ba0b9c001133505b600089a882cb00044ce41598002268a0a4c00112d1050e0008988827f00044b341278002264a092c0011361044e000896c821f00044cb410d800225d2084c00113a1040600089bc81ff00044c640fb800226da075c001139103a600089ce81b300044e140d380022682065c0011349031e00089be818b00044dd40b38002267a052c00112f1028e00089d8814300044b2409b8002261204bc0011305025600089d4810b00044eb40818002261a03fc001131d012600089d2807b0a9400b8f38806b125426781c28047030c00ec035003a01246058023180a2fdc2518c99007a1c4c033c18504423e8a024c001137200f400e8c0b006a01240438713069e2cbc13381091d421e3c39e908117fa03541758bdd1fd6012c091893c80973fac091838e80931c4c91e8b8b05f2019201ec001004630140248c130cea007460586ed094226e40fe803d17ee019c7c3848d17fa0dfc35c8b650176012a033c01d181607f40e3804b87e20244032403d89ba2b24024803d1825012626f8712803b007460984d1003a304c3808fe1137211a460880491592007423581990cc21e2c41787cf0ea21e1c52381f1004630140bb921308a62ffc0a3817f05f604e480581df258a0e2c02880bd027d008e02586e90096008c340832103a9012e011804989b200d201ec30b00c9008e011803598260c0403240239816131434087db18220794523834b0e2500761808b2e803709d431f400f8896252a005c4490049000600580c7001e025c132825f00020074042801b0b5e01fc011818502d9006e00580c7003a021400d8115001a003c04b84b3006a0ef41874023a262099401185ae803b0004898800b001e025c132801d021e16bc1b2802381a60c8a00ec00f0036000400e8097004600d42368a26806b00048988023116e1a4c00d900324aa049409382e30abd008e00086930036002c063800f012e25841958f090be224d200ed00324aa025c15b802322790006063800d003604540198001001e036400e804b02c6399c7208081059217aa00ec00f0002006c12f800b018e0034024809704ca021441181631b96156400e85390b5e475403f910312061a440c280d302da172c2ba8b6905150076007800102c6031c006809708023d2c01a824112c21a44317828a8037002c00080c7001e025c12f801b007a15f4891807900ce025400e804b010a1134677401d801a058c90c801c812b003c0008079001600f435b920303b200e40638049012e099408785390b5e475403f910321be3e4c06992e30c7649242e49179120a2fd41fe8cef016629142d492b324c1019e005801b007a076412f800f012e0994898806712360bd404a810f0b5e01fc09382ef080a0ae430940958786157a01ec03900160004063800d001e025c06c8185013605242908035080237347438f1f2262243c2f540358002003c0248097076a16441ae401b81d200e40058001018e003400780970dc6190437281870e922fd40c2814908020ee45f2400b806a006c1d58001018e003400780d90096058c017801d22623dc488e87f100161e7c399803d032e029404a8114807b031c01a800f001a0eac00d804b0002058c00e91311ee21fc43cd87fb01b245f404b913d1e66031c7b88001001e39d47438e890d360b4430a403584ca00d40878c8f0a7216ac2ba8cff0b0a006c000800f0092025c12f804b06ca4acc11d8165194a0a0452280a5066603aa01ac00f0036025c01a810f01a60b041b24035801e000400d804b02c6031c1d5800d003a44c43bb401d9cce4e3c720401b86da003c063801b04be025c0c2800104ca0074898863b2292208c08a81630536107c0cd80fb1085007604b800f030a40b49248049024e0ff463e84b70eee16143ec401b818e00d400d836d19de00f4065858b04be085c00e818f170100761b68cef007a157c10b8c2d072e145a00dc36d018e33bc01a803d06c60d9c22584490026006c00e80a10146157c2c5821704be145c343849f23d9028e0638cef01d21124225800f012e028c22b83388147144c342868b08a102861b680c719de00d41b38013007a400c0508513081a086c466855e8143031c1b68cef006a09941b3903b018e006c1d4403d84060294641900304a900d606382650a324a7401a803d014a0e04075403d807a00d412f800f0002031c411816306da33bc68d800d04ca4a742598519012e0b3c3d78ae100a60c0c490403d84be031c0068265253a12cc28c8511000244c401e905121120434050855f116e3d0a01ac25f04ca4a740638cef0a7e146c28880cb190633fc0d6835f25b60e6401a894f20a100d6063800d096646cc2b482110982000418c800f1046058c01a82cf01d2028c1e7802702022fd407f8dc7191a17cc55b400182860004063800d04ca031411485af096503160a18001018e05640b98c83018e00040a18173014a0f9426580eb018a33bc1b68113266e4bb20b9c0970485044e063800d000212cc0a1800f012e0f7c089824282b333bc1b6809704ca14e494e8c8f0b5615d467f920f01d6090a0a5cab710460a6432641438286003c04b818500020db4063814b02b216140b982eb037a278c4ef8683118233bc55781a50b6105ce17f814282b3025c00781850286)))) (q (q (q (ReplayFast.packedGroup 6 0x22dc34086c909b60a341338021079210c415580d721e6170c04b89468043032401088008017002c20e800b026e009402080730342010c0058129027a0fa414f81370006057426d84a906c21a4c218885d0191009602180730b3e000c2d3855d0082068402e851721122b6a005c1370dfa010402180730b3e000c2d3855d0342017410a82ab02ba136c14680250a3612a41b0800b0a4a0f5c1e48415081e11645788aaf128d009637e85a70b3e136c8e38459004a0ca41eb83c9047e2bc412a8946826f010c039859f0006169c2ae80410342017426d86b481bb1154001409780060574020818d01c9017635486a30c8e0d5a021c073000600742cf85a70aba003c020801308920d6c29185170342174c35c815d0c320f2430486930049004e007804104c9000e0018013003900669ac937e802701040d080030082002429c88c7191e06e406881d3042a004c0398129003210a41eb87d10abd006600c80410006231c004815b19de19c200cc46d000601043848c8f253a231c00c827502f100660208c8f0027010429c821507d206e2004c041253a231c29c8215020e16ac0c582348007002400180730b4e167c15288de8007002403980030082004c23d81a1211a174c30c80410342169c0e086b9079200647b79089004900667ce887920a23e9a009c073001208942cf804100ba4bec6b54009801e18ec03984db0086002409b80170082068400785a70b3e192c04b8019051a000c2c2846f026a21e410a8f6f0b86099c8a78415128e0374486919500264d8c3f585590eb62aa20c6c585036231f412a907b0b9d04de039859f0b4e003c00c8041052e11ea004c07309b6167c2d3800f0032010490383b7001211ea04bc04100ca0bfc039859f0b4e003c00c804100ca025c57981e513da045c3258412812f010417f8aec803318bc46f401783e2025a009cadd26c62bca001c003002e01040094017826e000c039801700824a74647853525e2106c44240178032003c00b8410803318ec3408041197e0172001c073026e066c02081a10b3e006423c86810d22093c23e83ab031a0f241e88395001e085408a800d07f200cc0ce8f8f03264bfc9828693082a000c0558c1f0c9a1e64411419d8082003c03981a10b3e006423c824f02b633bc06e8002831b11e41f683a1069a07640ed818d02b605f4007419b8082323c4638539037216ac0ed857510c904de2618072812f07fc04b40998616312200ec00f033a035429c82a6802f010435486fd00b900562fe86a30385004e236805c801f14e400e80410882005400b800f0aea3d4495c85ab079a1d8404c864b188207640e881e120c2126c842827f08360ff40d081ab0371003e00e91370882004c82490df00820904007826f02a6440c09b819a84df11040098539226e412486f804107ba136c8ee929d25320adc53c815d107e13d41be826e801f007429c84410482437c0099049008201cc1ee84db23ba4a6415482b7056a003c0ae84f506fa11ec189858a8483412486f80410d961b3403983dd0d5a231c12082b6835714e40208577118e096416e8285093a1aa402e414b8a5a0dc2001c115001a368c75e92691cee14b46b88d3b0eca000c3ce8eb506620eac7a84035808206ac463401da0920aec00e8453006a0cfc6774035a26e0aec86f80350756066c0a94035a1be04540068033065e1e547aa801d08d20aec2358041006a068475e8da3202e39da01aca15091e346c677401d829601cc02082bb085e0034220913700260a3c00e8cdb06ce00d494e428f953e0a6c1478e44829701cc1d582bb209244dc006814b052a00720a5c14b24d100760208585003a05945c48347170d0aee15d8073085e01041be803508da18f201ac041092a0edc0e180351f0a2a4a15dd04900820df42208013001e0aec154929d01b629e438442bb801e0104480805c856f01046478602856701046474225808203540d041a78ab2496a0cec041034101ce039842f033a01040d340738082067403981a7834e06840208d230a72215c0dc80d101aa003c1be41a780821fdc3798224833b01040ce81cb041e068429c90df0c7e47540eb419d85da01040a985391a46066c8448fb5085a0104481857510ae348c29c8b6905763cc40dc419b8082240c2ba88571a4614e408a800d0566066c0ce81a7037106760ee83151046067460f419b820a03640ee83150336208a159c3b11f5e185c0ee80d98f460612049c093062a2cf404680d8854f01042d591dd12bd0a96020861f0d46070c132423b84762cc2151c199250607aa00cc5a70032237a04bc1fb012d0006000915680970004025429f80021e12010c00100410a6600086d0852f000418d428b800210da144c00105bd024e000809284db0004279426780021432132c0010ef1015e0008056824700040914071800201c212fc0010c5109560008344848300043ab423d8002332a01bc001006d06e600081b88477000457d422d80023252115c00107f508a6000888c80130004004422580020a5a10ec0010c45077600081dc8437000441642138002110a107c00110a90836000838281830004060420b80024bca101c00120b107ce000891083df000445841df800243c20e5c001224d070600092c2836300044b541a5800208aa056c001015902a600080a8815f000405741a18002) (ReplayFast.packedGroup 6 0x11ac0a44035862a06f417f8b00802b064403f8b2b00de2cf2007c035210a073c26a808d0e0201d400780990d063e4c7ce86b5002a06fa04cc1c1001d01d603a8035806a136404c84d1015602bc41340ab89a200d40ec409989b20c540468b5b03da08240c8846908ce114c52980ab0f16026460e8bf100de031a055cc9f24be088204cc1470ea220bc6678111043e2e142448252806b00d4046c01309a21eaa03ac33b09aa0f6c1f284d90515015e03c8041807202b2019ca35248500960c68033035a015c02080dd00ea14ec012407580f2106c1d240579982012c7c740419a5e0682012c625000a0df41ed81a10a9201e422a841b0e7e09740ed80d105a64ce2009c00308ce0026004838d032610a4218815306d5002601281a1049e004c0068cef001203740948057015615d475e8eb31b46041473b8289029500260048670802700940094035801e068401a8d2e804b000c0d080250e0201d435c83ef0aea02342b9819b0081023642781c080eb000c3808129001e346c046805780061c0429c8041006a421426a863b03a60a7c3024025856604dc01a85390049013e0608c1904cd00d60018189006a42d409e403b801a00162178431007639ac02783d51e3a0f2c78583ab071a4124760828d1b9e058c20c81f71e2e067c23f80050ef612ea01dd049051a00dc02783cb07560f541c68087071e07dc155841901620cdc03e803b028204040a0852f00fa41241468329063e17b4935882110521f8c02b8b5112b607fc03a80f3097a1f741a0847106ee026202bc52f20920a3493588211bc203c47d3920708e2126411b82a100ae353c8ad8f06828339a478a8f1f1b9a152c75f40f181e204067318dc71e263ae43328163033e0a442cb40f18a5e01f418f85ed24d620843e1810100e205040788175010a16243ee875d0aaa07e20a0c05b111e08642c487dd192215543ae41019b261fd46e040f392b6299c024805b1b9a372c6e08dc710e2366201dc04f066e0f2c1d5803b071a13dc22981a10d7201d468d815b01de06dc0d240759df63bd403a819f0a5e49ac41284bc81e304342c8818e818701f42c8802280fb030c525807d08d6303a061c0f102c2030a078c10103ea01f4607802301e21be45ca851c81e301f460780f108d23052078c10100461be40f18b3301124a8c080802306861e2c3bf87cf0df2014402a8927124a0a340a082c3214603c407982b1215a2f1c0ae8c008113022405b867c83c7065c1404141828205140a38bc71802196c15e407d822e01f4061cb331496234416585c5171d01f62388101182a43b43f987911d42040401180cf20d22cca019c4db098a01f426f8435087215946b986af0d2202bc0618053022a00344958033077a078a061c6af126901f631b86a50d5618946b5854d00f9009606180248387030c0e1429f81860a7a160c0c306a508be061822e8527030c14940658186019215dc0c307fd0a8606182a0856f030c52840d78186035a15ac0c30bb50aa606184a6854f030c3df42a5818618e20dcc0c3037108de06182368537030c1d342978186495a072c0c301c9070606181c0851f030c8d342878186309a0c7c0c3031d0a160618a9c84ff030c51e427181862faa137c0c3142109b60618a5684cb030c53140e9818603a2065c0c3019509160618a1e8483030c5d8423f818627b204ac0c3012902160618084845b030c5dc422581862bd2110c0c31855087e0618b988433030c53541ff8186311a0f8c0c3189507be31d82aa83c714c43e2833483b310bc1c740a9886619fa02ec05d0151036611080d882f304a42c54153871a10c40a981d902f1054e0a987d500050766235800282f314dc0bc81d9043e0a040f7824500b636720ecc38d0229070e1e085d301aa097435c92fb03820afc0418c73004e086428b827f1a31068606181a082670d241bf8132836b02bc08a4131815e023c08a41298c5a1bf40da88b7000604a435a8477026106b606e83ae835702ac60d419d8a6649aa09cc2d10271066e56f80028083010448141938a1e000a0c6c0dd2529062e06e93208313010469141798082329a025c0dd009504f602088c6826f010494e412988e6000a06ec4d90005035e11581e280d308b43b54031806201a2064c1891a31025e2978c5e811b15c427d4073875609b202ec12f0c41010e98e800d06ea3d2a010c5050e71000e06e800280172b1c04680fa8007002c020800300e600841cd903a804301cc021802100ba0f4c2188419085e02c2010c02100160a0202ec00300e60eac9348cef08920174275800d183e3c4c216842b1cce1934079830480bb000c677844924d210fc02e80971b6636c4216842b1046193407985ed081215bc6af4097800633bc224805d087e01cc2968dc91b8e0f341ec842d0856185c08a8d930c9a250c77c405d800610fc03983ab1baa36d46e9842d0856365c4a28dd88087000c22c84570042002c0208a5d054209c402b805b1b9500960d082870371008600580410042061c29c8a8e804301040d0807309ba01cc00580210082329c29b80c88043002c02080210db61b341544021808601cc12e867907e9002e021800300e601042cf85a70aba057400586c90daa148c010813b0bca0fcc06b829e8043010400586d5000601cc341859f0b4e010c0ae855d0342017429181ad042a)) (q (ReplayFast.packedGroup 6 0x10632f8035140a003c505858f004207ec03d8069008215e2034d32722e10106152809c806b068401080350122021c01881fd0082282c36385bb13fe0eac50582fd0032131c4d94041804200d4048803109ee000c0fe81851932128c1df8a030af2022409582a513f500d60d08035006200840fe804100de0db4039806903d101ce01880350082008427b859320f6000c52d81851d7d01be2c9802120f607f4521830114b606141a784ff14b101a62c987ed101e17743f487b9022a065c27b800303fa12bc18384a51e360f1c295885b023101061d585d3022a4b8c0204035804207f41d58875006a282c5d9858f03d213e43f587e913e61f3c3dc83c7078a0dfc034836d00de0f9c2b5834106a228041f884a50d8e072405b80b90a661b0c2dc85b7088e10ec003809880df00840fe8035141607a43f6880f0b1e1bdc96389fe80d30eac01a8bb31416163c01081fd03d21fa43dc83c506fe0f1c3f387bb09f227cc27b800313f61ae44ff8f5f19720dcc87c4035806200840fe8185006a0d3c4fd84ff141100d601886f7004202240128a03094632f49bd89f3017a1ae44ff4031804200be1d581308043008405082ff027d00860108019005e0bf4086402f8042006426f804b05d2044a010c02f001e0084086402f80060084711810c80430c0409f40198032119c00c802108d2094a010c019001e00c4017807d00de0084511403186022bfc017801900de11ac242402f805e11a400c402f803201d412980cb005e05942ac80e2805f119c00c402188d6006600c8003005e24fc01a80210f5a175409584aa804300d425080210032050c017893f13ea00c400182e7161a12bc58084832312096c3288d6f057a09f479b4035804200640a1802f127e27d401886f7006a042c0b3846d15fd00d60188019005e27d40108143127e32648c48651057a07446b78179030a096c23280030366021c13e843b054e2542017c0190062000c0178c99006a05e42c5888b0077081c8084035840211c41ce84bf029a01a4445402f894200bc001838f0c16419c2388253006200640a181fd08b22c0c76d9011111500be00c839106961eb2010c065003300c400c802103ca094c09483010459008600c82450032032c01882ff050a01fc100812f0cbe43b43f987911d421dac15d4019803200840948031022e0bfc0554019804204a41298035006201cc125811f00e600c401a824b003202e401781610b2616340b58035049600ec08a4073805e11bc0b2402f805e01cc17f80a480e700d42c9802f01660084270804b05d605ca017c031004204a41298559006a164c00190f72582182c3f58389105e0bfc1f190111522062c5b74021806a0c0401891f10b1600bc039824b02da006405a839d004212fa039c2a902da1bdc511824b1e7500be180803523e2162c2c9858d0062000c1b684dd066e01cc1f2833d001a021c196879511ee23d40b692c120d200643f68b5d016e02e42d9802901be03b4017870a80e700d48f8830102da162c26e803100062e8c0398087026501ce180816d017a0064018403580e611bc0188301006a05b40fe936317463294361906916ba288c03992bd1752051c18b4035806a1284001838f0c16419c018812904a602340f2811702924044113408d8252094c25081fd21da32943f586c3105e19a40948253058e0bfc04680ab830a09da046d011073a2a42039c035094200c4001807302520e3c129860b011a05940fe90ed20d232943f586c3105e033c334408d8252094c2ac85dd10361fbc22e4073806a162c180807d094200c437b816d073a288c79d819502cd00d618080310dee02ac01a8073025201f42c5847114463cec0b392cf010e042c5bb886302f501ce01a8031015607f437b84fd20a6094c0d380cf04a100d601880ab09fa4ddc2dd85b50d821b0c0fe86f720a601cc18080ad0252094c0468a4d006a0b1c52980d9073a2dbc1008068811b00c41808073015607f437b84fd20a64ddc36186c10b6a16ec04680ad8dee2d745d18b9d1ff24af484680d5175e2ea41a08767088a0dfc0e2848c811b000c04640ab80e60c04001816d0166023626d8f1a80e70c04018801102da0234043807301b208a2046c0310602004464e91930b7616f43f480d3070a043a044c0250999004637b81fd09fa4ddc7f680911c861fac3f387e90fe6414c36186c10b7616e42db937b0fae1dc43dc81c7039202dc05c8007078a0f1c18e83750a5a023404c848b072631943db8f5901121d6413580110be902663c9906d07250236108824c802314b41ba831d011a0224126821105ae004404c83930f6637843fd8795033a1e5c07b40998916100c410819c811b1edc4158393033a122a044c76f00a308c41264031811a2ed40288031143a2c1c0018129106a3ec4808838902460bfc54d407f88e2094a02ac4df009501460ac82410062287404c825300d611bc5c4403182b209040b08031145e0d0c3c5877f160e1be40448b71028a068412780ad0156014402a88ed0586068c85382b101c615143874031834202b40ac807f02b207d412080b106861e3c0ae8ba5028e073437c867d0156014447588ed00620b0a058cb0702c20bfc54d818506022ed203fc0bd00fd02b60ac8b8900de026412940ab82c2368c2c1809982522ed4046c301160d01fe0e18b9e80eb) (ReplayFast.packedGroup 6 0x2c000800506fa1154027400b80161ae40028039000200f401781af0352018c01a84632416017415a8022806b000401e802f007200d40198087030a08ac02484dd004500f60058033007200f4022404988c205740374045800a0004009837d07b6072c0ef820f00460fa43b9920b01b6057406b403d8016001401c80010026116c1be83db0045002e01980050072000400980790516015c012805d06fa0eac1e7803d0cbe01cc022800b19e234cc33582bf1f1a19540fb82170b4100f60028057075600e4039800100f201741458025006600f4036807e807b001402b83ab007201cc03c805d0516000401e8032808b001402b83ab007201cc000837d00f20174145803307de0d54697884b1f1e31cc01ec46d001500ce12780050066368a01ac00108b6013c26b80228067004c0068ebf1cee098475e402f800a0df2011c1cb03be083c60c8800801703940c28591006500060008035001600040118ae1001600040118011005e1564697800b0022197c0099183230e00e468d80e50576170c1f5805c805f008c000800b15c2004c78f40238002001401a400b807a004432f811b00461bc401780c30b26003c4b1811717f603ec05e81fb0686109c1f084e1001500f60008d2e805f004432f811b00263afa000c03d002200bc01f84bf059a006410a821705fe0c041638045009200043334049842a085c0098fb1047240447c686cb0d6501162af9327156100f601e807c807f00e4025403d805e0854024803d007e0114025c07700b9011600884bf023a1c1a01fc0130116080c02284290f5500f6024803f042a00bc009803d0116012c4b1814f1f1a1dda024c46b005d00fe932802f8022197c02a847b02ba01a401f80751b4600bc0308066805f08ac0088013005e156427f8ecb00d60122017c02f00b60c0404240758dea197c63e80e503620614857855919f200ca01fc05500d2004432f847b02ba1bd4009803f18fa28540d8825f0e9a3cec3d584db000d00fe008865f00aa11ec03482030456095c1608045046600fc218842f083210a43448157054600c2034c0110cbe004c01e836500c2019c02589630eee18ec0ea406781520632030c0131b76080a02ac00f00fa01540348281157e00dc0db81f280ab003c03e80110cbe01843a684d303e6019c03a805480c3003c03e80131b4649a42188005085e10a42698e4905060184121407d85f20062034c00f09a60a02024c0490b2203a2030c16300b6239404040458026220a01ac0131269004602280350022004c03080691e3d0186275806100d3092c08a406180263732026c6350031004601a8011025210c42149049007e10bc29e81bb08d211c438880310332157c013c1a1020e0b6c13c85631026095c0f58027009a098a01ac037034200440228013000a208c9348cef00c2056c10181f30756003426e8d810069018622b8010806b19340fb855680630a5403440118062068417f82f9003200440458abd042e0854000c08b002604d43d581ef09b600042628429020e35cc25a401185f20c0450981f101460c4c1ce84bf08d614142508c49056e00446174031808a0184018803500b601ee18080a2806b0c045364031806a01140308013157a28fc26f805b0062049201ac013006a1ddc0c68093036900d601a863b037a0062030c07b00c2368c0c281bd0032325c24840618382018203dcda309d206840308a131b4601ec0c3807d060e0064577881280fb01f4536407f85260c04264807d99924c9c019407b942606840308d2f01aa081403d822f211a1ae426b81c101063e440c384ef014e06dc0ab80f90a42057a03dcda314260684030801300ea01ec8988f23053a04ec00c407b974e1f544d94075834234bc0f98037036e061c0e04067813e135c01b81b711764d4c232818302f9018603380450026373412581151b460154030406780263734123824b1b3a04540f982031b46138403340558682346c0728033036201542e74061800a33ba022c045001e00f2022c04500c20d3c01e4061808a00f400985d503ba06d2025c3ab043a06d2022c03d181a0114250806100962f7a030cc0d159608ec3d284b117f211e41058114808b03140fe80230dee13f482980cf193100f606180131b9a3c7c7438ebf008a01d469c82ad055e3a9c3498e6902c600b4030872b100e1f94791803d0a8d01d60098dcd1d0e01143b28f550e521ffc3f28f2322621f4c7344073802637340068f1f1d0e4e3c75f406f8362173c0728181006501a61558018800f001c0c840558dd61644408404182823c8a01ac1231fd500c617887ab003100be032805500ca00bc132830108460862003c0070082086401a826500ca00c425084b1047e012c175827e8063001c0208219006a099401881851931015617f823e80830084003803504ca07f4032809103d212bc2ca83f10fd202ec05e87b904de0dbc1364035800e00be032800f06020862003c021005e008402080910b2601a401a805505aa068412786f10cbe0084028878d101e177c2ee85b70ab2001a028c301068600cc99385a0800f07ec3c787890e7a1dc406f80e1000e02dc05c80610e4615b40284035808200d403d800f05d628ea034c03500d201bc094846914cd01be536800f14c901a61808041806a281402084691411010601a8a050082006400782fd1415))) (q (q (ReplayFast.packedGroup 5 0xb60328c991ee900ae032805b21d20bdc09340018342002c000402986220192013c63b00310056073800d02de1932008c011001610c4216803708da119c00a400788ce000c2368455006e10b4218800b02162b9c1f28007167a2cd43a78b38802b000c6038ae707ca326a008c01508d2000c2168433116e2b8c32f8011003200740fb840a803b019410689f1165a05c44784015886200d4011800f003a301c01b842d15ce0f9400a402380ca08ac6038310801310bc1b6800909da001420c8429073a008c6e58415022a399c78f8f131e4200ac04b4023871e07dc20a8af70ab20892010c1350031004e236800f0006004c0108023001606840cc8c9b20fe0df4060821b041600e413380290c02233c8864023875602bc945402180260df41a0800f00160684236801f80ca45c4601821303864b048d584208027002c007800506f604a400f82130026045200fc115041a004e04789311935002e233803d0016004c010846f0332007c0168242803f068401188490abe00c410a8217004d004e010800b007a11bc00781990342008c00980310712007c03e8683042a085c64b827b04f2041c292823501de018c2a88516803f007c0d08ab9052e00cc37b824b255e0a6446e4021804218ec03e4021801611bc023400b8342002c010403d808a10b40d0800b00790116898846f227a0114023c24308da119c016c02d0e0d01160228013078501160098223109100ce00b81a1255e237455c9363052d008601984dd0079007e00f8020808347241dd403d8066068400080131fe100ce0d0800108ce010401e812d000e06840198013003e00b414380450122383c6c68c7d0b06058c0178de6808b00cc003802d10b101060d0846d000100f60d0800108da06840008033002611bc233842b085a105c003802d050e010201ac001034100ce01a80130066040c08a4033806a00cc0d040358342002c06c402d803e0584009802d25821fcc3c8848303ca0bfc6648035030a081c55e919f155d00d60b08051099100b608b8cc905a20a3c175932704e1007e0d08001003e03a423681e50129007e01681a1003e0002016c2ff02c20684000802d08da108c01a402d8342000423681e500f5007e0b0822b06da05dc37c846d08aa042407582d1028e2e5409c817f00b2007c023878b0f1e00b402f87cf105e1f0439190ad258a17b429580be806b079404d402f84ea054406680fc804700d401782590b9a174c000803d0a92011406491c90045011601a858a807b00d410b8848806b004c01a853b23ad00d603e85d10b9a1b3400983570d6500be12c800b00260922011c46f047a0954037400b8072) (ReplayFast.packedGroup 4 0x2cb2005c54309020072003c049097100160028467000a002c00d8007004e000c478842b10ed001e00a800500360034003801f8006004c1c780250316326c2148a40800f27c45e4822b000623c44728007094200c44a4826905621df43c3829a801b368c156801906f639dc75e81e70019006e00a8005001645c400c800b0682007a00ac46d000b00d4002801b22e200544fd8b11166200d403280ff06861e2c417877f0ea201b200ac03522e2368c00a8ebc8037006468d844f007a070200cc03300aa015c01c804b00c6183c00d805d16f6018200ac02b05490016002846900d500162348129006a00644908041006a01341818053002a10a40028050802b000c00a4019825200640198651273600bc0bd806f007a35bc0e880690d76157a035c03502520072020c03502520104450801c808301ac33840198342010400c402f834200bc00c401f803e0682008c28d0021008e14680228037006c00c406f8aa60062036c169003101ae993801880d3075c0d040638a920682030c5d90341017e0ad81a080bb03340d0405b851a301a02cc1a10242006202bc3e90341015613a801880a348fc00c404f9de60062025d1cb003101261469188808f0a348a64045a126006201ec273003100e610b8018806f09640d04033842a0062014c0350051)) (q (ReplayFast.packedGroup 3 0x9c005803f00221ddc0018043262500461c49010801b001c002800d007e00440108fa700260804022401380021d4c0148001110d00460028007007201640068037009e08e400c8fa90ece346a006c00d001f00040d58b2c801b1164005c05f19dd001e2388005800a001c0058467001e40bc006806700250036000805b002223c421581bb0019003e23380030002016c00f88f111ca128400684dd005a18445e4400d8612014a005c007000a000402d8da30046003c17e8070800f11b42348001000a004400680070ca20af415c800b268607840aa841b0bfa011c3378631085642e40dc80630d1d00366d1820d15ca) (q (ReplayFast.packedGroup 1 0x5c005802900761ea2006c005001203d43d4926880172dfc004c00508de00142358007000a003c0048007000a0004006808b0ea600a4007800308b2) (ReplayFast.packedGroup 0 0x14235800508de001c000800900060014007930f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28742 : (runProg 6 (evenMask 217) (s28742,get4 s28742 0) p28742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h30 h32 h40 h82 h84 h86 h88 h96 h104 h106 h108
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),(R Z4946 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2096,Z5778,Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R Z6968 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4084,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,(R Z5084 u86 86),Z1280,Z1280⟩,⟨Z2301,(R Z6056 u92 92),Z2301,Z2301⟩,⟨(R u127 Z3153 127),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4440,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5331 u86 86),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R Z2504 u104 104),Z6436,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),(R Z7791 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4763,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1873,Z5530,Z1873,Z1873⟩,⟨(R u113 Z2745 113),(R Z6721 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),Z4977,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2169 106),Z5808,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z2994 106),(R (R Z7002 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z284,Z4152,Z284,Z284⟩,⟨(R u30 Z1307 30),Z5114,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2348,(R Z6124 u92 92),Z2348,Z2348⟩,⟨Z3198,(R Z7594 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z488,Z4580,Z488,Z488⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5355 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6488 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3341,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u30 Z691 30),Z4818,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1918,Z5564,Z1918,Z1918⟩,⟨Z2790,(R (R Z6815 u68 68) u116 116),Z2790,Z2790⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R (R Z1074 u81 81) u86 86),Z5001,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2211 u44 44),Z5867,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3019 63),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4296 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1397,Z5148,Z1397,Z1397⟩,⟨Z2378,(R Z6260 u83 83),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,Z4644,Z512,Z512⟩,⟨Z1765,(R Z5395 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2595 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3410⟩,⟨⟨(R u15 Z728 15),Z4872,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1945 u40 40),Z5613,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2826 63),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4016,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5050,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 Z2276 108),(R Z5990 u68 68),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3080,Z7150,Z3080,Z3080⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4384,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1495 u94 94),Z5178,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2394,(R (R Z6323 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z565,Z4728,Z565,Z565⟩,⟨Z1811,Z5444,Z1811,Z1811⟩,⟨(R Z2672 u20 20),(R (R Z6651 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3500⟩,⟨⟨(R u79 Z751 79),Z4908,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1974 u104 104),Z5671,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6891,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3810,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z791 79),(R Z4950 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2107 u42 42),Z5782,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2961,(R Z6976 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z250,Z4104,Z250,Z250⟩,⟨(R Z1286 u81 81),Z5088,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2315,(R (R Z6075 u40 40) u104 104),Z2315,Z2315⟩,⟨(R u127 Z3164 127),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,Z4460,Z455,Z455⟩,⟨(R u30 Z1519 30),(R Z5337 u86 86),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2514 49),Z6448,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3316 u96 96),(R (R Z7801 u40 40) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4785 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1885,Z5547,Z1885,Z1885⟩,⟨Z2757,(R Z6727 u68 68),Z2757,Z2757⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3848,Z35,Z35⟩,⟨Z1039,Z4982,Z1039,Z1039⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5813,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z3001 106),Z7014,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4172,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u82 Z1334 82),Z5119,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2356,(R (R Z6142 u40 40) u104 104),Z2356,Z2356⟩,⟨Z3214,(R (R Z7617 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u106 Z495 106),Z4588,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1712,(R Z5362 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2542 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z7849 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z706,Z4825,Z706,Z706⟩,⟨Z1923,Z5576,Z1923,Z1923⟩,⟨Z2800,(R (R Z6827 u68 68) u92 92),Z2800,Z2800⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1086,Z5019,Z1086,Z1086⟩,⟨(R u108 Z2217 108),Z5871,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4312 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1404,Z5154,Z1404,Z1404⟩,⟨Z2382,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2382,Z2382⟩,⟨(R u127 Z3248 127),(R Z7684 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4684,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1773,(R Z5409 u86 86),Z1773,Z1773⟩,⟨(R u49 Z2608 49),Z6624,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3417⟩,⟨⟨(R u15 Z735 15),Z4890,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1956,Z5623,Z1956,Z1956⟩,⟨(R u127 Z2841 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4033,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3094 u44 44),(R (R Z7156 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u88 Z393 88),Z4404,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5185,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6336,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7764,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4737,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1815,Z5477,Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6668,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3517⟩,⟨⟨(R u79 Z755 79),Z4916,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1999 u40 40),Z5704,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6919 u83 83),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4963,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2115 106),Z5786,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2978,(R Z6981 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z263,Z4120,Z263,Z263⟩,⟨Z1291,Z5102,Z1291,Z1291⟩,⟨Z2329,Z6088,Z2329,Z2329⟩,⟨Z3177,(R (R Z7431 u92 92) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z471,Z4496,Z471,Z471⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5342 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7819 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R Z4795 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1896,Z5551,Z1896,Z1896⟩,⟨Z2768,(R (R Z6736 u68 68) u92 92),Z2768,Z2768⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,Z4988,Z1049,Z1049⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5824,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z3005 106),(R (R Z7020 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z298 u86 86),Z4188,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1364 u31 31),Z5126,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2363,Z6148,Z2363,Z2363⟩,⟨Z3224,(R Z7650 u92 92),Z3224,Z3224⟩⟩,⟨⟨Z499,Z4612,Z499,Z499⟩,⟨Z1735,(R Z5380 u86 86),Z1735,Z1735⟩,⟨(R u49 Z2547 49),Z6556,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3375⟩,⟨⟨Z715,Z4847,Z715,Z715⟩,⟨Z1931,Z5581,Z1931,Z1931⟩,⟨(R Z2804 u86 86),(R Z6842 u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3665⟩⟩,⟨⟨⟨Z146,Z3942,Z146,Z146⟩,⟨Z1148,Z5026,Z1148,Z1148⟩,⟨Z2241,(R Z5958 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z7133,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4336,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1413 32),Z5159,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u106 Z2386 106),(R Z6292 u83 83),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3252 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4700,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1796,(R Z5414 u86 86),Z1796,Z1796⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6639 u40 40) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3434⟩,⟨⟨(R u79 Z743 79),Z4899,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1960,Z5648,Z1960,Z1960⟩,⟨(R u127 Z2850 127),(R Z6870 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4048,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,(R Z5074 u86 86),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6022 u68 68),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7295 u83 83) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4412,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1505 30),Z5189,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6348,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z7772,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4748,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1822,Z5517,Z1822,Z1822⟩,⟨(R u113 Z2727 113),(R Z6702 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3528⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4920,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2016,Z5755,Z2016,Z2016⟩,⟨(R u49 Z2926 49),(R (R Z6929 u83 83) u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4970,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5792,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z2989 u42 42),Z6997,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z272,Z4136,Z272,Z272⟩,⟨Z1298,Z5110,Z1298,Z1298⟩,⟨Z2343,(R Z6108 u83 83),Z2343,Z2343⟩,⟨Z3194,(R (R Z7472 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z483 u42 42),Z4560,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6472 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z676,Z4813,Z676,Z676⟩,⟨Z1901,Z5556,Z1901,Z1901⟩,⟨Z2778,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z2778,Z2778⟩,Z3635⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3866,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1069,Z4993,Z1069,Z1069⟩,⟨(R u106 Z2181 106),Z5837,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3009,Z7032,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z305 15),(R Z4276 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5134,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2370 u42 42),Z6164,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3228 u94 94),(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u106 Z503 106),Z4628,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u106 Z1753 106),(R Z5386 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6566,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3394⟩,⟨⟨(R Z721 u94 94),Z4865,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1941,Z5585,Z1941,Z1941⟩,⟨(R u63 Z2811 63),(R Z6848 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3672⟩⟩,⟨⟨⟨Z156,Z3992,Z156,Z156⟩,⟨(R u88 Z1159 88),Z5034,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5978 u68 68),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3062 127),Z7139,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,Z4360,Z353,Z353⟩,⟨(R u30 Z1456 30),Z5163,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2390,Z6312,Z2390,Z2390⟩,⟨(R u127 Z3256 127),(R Z7745 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4716,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1801,Z5422,Z1801,Z1801⟩,⟨Z2664,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2664,Z2664⟩,Z3463⟩,⟨⟨(R u79 Z747 79),Z4903,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1970,Z5663,Z1970,Z1970⟩,⟨Z2860,(R (R Z6882 u68 68) u116 116),Z2860,Z2860⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4064,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1267,(R Z5079 u86 86),Z1267,Z1267⟩,⟨(R u108 Z2288 108),Z6032,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3137 63),(R (R Z7341 u83 83) u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4420,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5317 u86 86),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6412,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4754,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5523,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2738 113),(R (R Z6715 u68 68) u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3560⟩,⟨⟨(R u15 Z765 15),(R Z4940 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2028 u104 104),Z5759,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3797,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z4947 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2102,Z5779,Z2102,Z2102⟩,⟨(R u113 Z2955 113),Z6969,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4088,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1282 u81 81),(R Z5085 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2312,Z6062,Z2312,Z2312⟩,⟨(R u127 Z3154 127),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4448,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5334 u86 86),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u49 Z2509 49),(R Z6438 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7792,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4764,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1874,Z5531,Z1874,Z1874⟩,⟨Z2750,(R Z6722 u68 68),Z2750,Z2750⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3843,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z4978,Z1023,Z1023⟩,⟨(R u106 Z2170 106),Z5809,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2995,(R Z7006 u116 116),Z2995,Z2995⟩⟩,⟨⟨Z286,Z4156,Z286,Z286⟩,⟨(R u82 Z1322 82),Z5115,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2350,Z6130,Z2350,Z2350⟩,⟨Z3208,(R (R Z7614 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z489 106),Z4584,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5359 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6492 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R (R Z7832 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z693,Z4822,Z693,Z693⟩,⟨Z1919,Z5565,Z1919,Z1919⟩,⟨Z2791,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z2791,Z2791⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1075 u81 81),Z5013,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2212 u44 44),Z5868,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4300 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1398,Z5151,Z1398,Z1398⟩,⟨(R u106 Z2379 106),(R Z6264 u83 83),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3241 63),(R (R Z7675 u92 92) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4648,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1770,(R Z5405 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2597 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3412⟩,⟨⟨(R u15 Z730 15),Z4874,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1947 u40 40),Z5614,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6859 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4020,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1218 88),Z5051,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2277 108),(R Z5992 u68 68),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3084,(R (R Z7152 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4388,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1496 u94 94),Z5179,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2398,(R (R Z6324 u40 40) u104 104),Z2398,Z2398⟩,⟨(R u127 Z3261 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z579,Z4732,Z579,Z579⟩,⟨Z1812,Z5465,Z1812,Z1812⟩,⟨(R Z2673 u20 20),(R (R Z6652 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3503⟩,⟨⟨(R u79 Z752 79),Z4909,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1975,Z5676,Z1975,Z1975⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6894 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z4951 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2108 u42 42),Z5783,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2965,(R Z6978 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z259,Z4112,Z259,Z259⟩,⟨(R Z1287 u81 81),Z5092,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2318,(R (R Z6076 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z7397 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨(R u30 Z1520 30),(R Z5338 u86 86),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2515 49),(R Z6454 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z7802 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),(R Z4786 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1892,Z5548,Z1892,Z1892⟩,⟨Z2761,(R (R Z6728 u68 68) u116 116),Z2761,Z2761⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z4983,Z1044,Z1044⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5814,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3002,(R (R Z7016 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z295,Z4176,Z295,Z295⟩,⟨(R (R Z1337 u92 92) u94 94),Z5123,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2357,(R (R Z6143 u40 40) u104 104),Z2357,Z2357⟩,⟨Z3215,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z496,Z4592,Z496,Z496⟩,⟨Z1724,(R Z5373 u86 86),Z1724,Z1724⟩,⟨(R u49 Z2543 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7851,Z3359,Z3359⟩⟩,⟨⟨Z708,Z4828,Z708,Z708⟩,⟨Z1924,Z5577,Z1924,Z1924⟩,⟨(R Z2801 u86 86),(R (R Z6828 u68 68) u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1096 30),Z5020,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u108 Z2223 108),Z5872,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),(R Z7114 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4316,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1406 32),Z5155,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2383,(R Z6272 u83 83),Z2383,Z2383⟩,⟨(R u127 Z3249 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4688,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1774,(R Z5411 u86 86),Z1774,Z1774⟩,⟨(R u49 Z2610 49),Z6628,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3418⟩,⟨⟨(R u15 Z739 15),Z4894,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1957,Z5624,Z1957,Z1957⟩,⟨(R u127 Z2846 127),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4040,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,Z5055,Z1254,Z1254⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3096 u44 44),(R (R Z7157 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4405,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5186,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6338 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7766 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4738,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1817,Z5486,Z1817,Z1817⟩,⟨(R u49 Z2713 49),Z6672,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3519⟩,⟨⟨(R u79 Z757 79),Z4917,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2001 u40 40),Z5705,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,(R (R Z6920 u83 83) u92 92),Z2912,Z2912⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4964,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2116 106),Z5787,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2986 u42 42),Z6992,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z267,(R Z4125 u86 86),Z267,Z267⟩,⟨Z1292,Z5103,Z1292,Z1292⟩,⟨Z2330,(R Z6090 u116 116),Z2330,Z2330⟩,⟨Z3185,(R (R Z7446 u40 40) u104 104),Z3185,Z3185⟩⟩,⟨⟨Z480,Z4508,Z480,Z480⟩,⟨(R u32 (R u30 Z1619 30) 32),(R Z5343 u86 86),(R u32 (R u30 Z1619 30) 32),(R u32 (R u30 Z1619 30) 32)⟩,⟨(R u113 Z2526 113),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),(R Z4797 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,Z5553,Z1897,Z1897⟩,⟨Z2769,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2769,Z2769⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,Z4989,Z1063,Z1063⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5828,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3006,(R (R Z7021 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R Z299 u86 86),(R Z4256 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1366 u31 31),Z5128,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2364,Z6156,Z2364,Z2364⟩,⟨(R Z3225 u94 94),(R (R (R Z7653 u40 40) u92 92) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u106 Z500 106),Z4616,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1736 u42 42),(R Z5381 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2549 49),(R Z6558 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3380⟩,⟨⟨(R Z718 u94 94),Z4848,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1932,Z5582,Z1932,Z1932⟩,⟨(R Z2805 u86 86),(R Z6844 u68 68),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3666⟩⟩,⟨⟨⟨Z150,Z3966,Z150,Z150⟩,⟨(R (R Z1153 u24 24) u31 31),Z5027,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5960 u68 68),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3056 127),(R Z7134 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4340,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1418 u20 20),Z5160,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u106 Z2387 106),(R Z6302 u92 92),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3253 127),Z7735,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4704,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1797,(R Z5415 u86 86),Z1797,Z1797⟩,⟨Z2652,(R (R Z6640 u40 40) u104 104),Z2652,Z2652⟩,Z3437⟩,⟨⟨(R u79 Z744 79),Z4900,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1967,Z5650,Z1967,Z1967⟩,⟨(R u127 Z2852 127),(R (R Z6871 u68 68) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1262,(R Z5075 u86 86),Z1262,Z1262⟩,⟨(R u108 Z2285 108),(R Z6024 u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3124,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),Z4416,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1508 30),Z5190,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6402 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7773 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z618,Z4749,Z618,Z618⟩,⟨Z1828,Z5518,Z1828,Z1828⟩,⟨(R u113 Z2731 113),(R Z6706 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3536⟩,⟨⟨(R u15 Z762 15),(R Z4937 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),Z5756,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6930 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4974,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5802,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z2990 u42 42),(R Z6998 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z275,Z4137,Z275,Z275⟩,⟨(R u30 Z1300 30),Z5111,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2344,Z6110,Z2344,Z2344⟩,⟨(R u30 Z3195 30),(R (R Z7473 u40 40) u104 104),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R Z484 u42 42),Z4568,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5351 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6480 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R (R Z7828 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u30 Z688 30),Z4814,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1905,Z5557,Z1905,Z1905⟩,⟨Z2781,(R (R (R Z6776 u68 68) u83 83) u116 116),Z2781,Z2781⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4998,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u106 Z2182 106),Z5863,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3010 106),(R Z7034 u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4280 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1390 u92 92),Z5135,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2373 u42 42),(R Z6244 u83 83),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3229 u94 94),(R (R (R Z7669 u40 40) u92 92) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u106 Z504 106),Z4632,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u106 Z1755 106),(R Z5387 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6568,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3395⟩,⟨⟨(R Z722 u94 94),Z4866,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1942,Z5586,Z1942,Z1942⟩,⟨(R u63 Z2814 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩⟩,⟨⟨⟨Z159,Z3996,Z159,Z159⟩,⟨Z1171,Z5035,Z1171,Z1171⟩,⟨(R u108 Z2273 108),(R Z5980 u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3063 127),Z7141,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,Z4364,Z354,Z354⟩,⟨Z1490,Z5164,Z1490,Z1490⟩,⟨(R u106 Z2391 106),Z6316,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3257 127),Z7746,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4717,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,Z5429,Z1808,Z1808⟩,⟨(R Z2669 u20 20),(R (R Z6647 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3465⟩,⟨⟨(R u79 Z748 79),(R Z4905 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1971 u104 104),Z5668,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2880 u40 40),(R Z6885 u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4068,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1268,(R Z5080 u86 86),Z1268,Z1268⟩,⟨(R u108 Z2293 108),(R Z6040 u83 83),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3139 63),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4424,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5327 u86 86),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R Z2477 u44 44),Z6420,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7780 u40 40) u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4756,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u108 Z1846 108),Z5524,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2739 113),(R Z6716 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3561⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4942 u86 86),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2029,Z5764,Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6943 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z4948 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2104 u42 42),Z5780,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2956 113),(R Z6972 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z4092,Z244,Z244⟩,⟨(R Z1283 u81 81),(R Z5086 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2313,Z6064,Z2313,Z2313⟩,⟨(R u127 Z3162 127),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4452,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1517 30),(R Z5335 u86 86),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u49 Z2510 49),Z6442,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4766,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1879,Z5542,Z1879,Z1879⟩,⟨Z2753,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2753,Z2753⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z4979,Z1025,Z1025⟩,⟨(R u106 Z2171 106),Z5810,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2997 106),(R (R Z7009 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z288,Z4160,Z288,Z288⟩,⟨(R u82 Z1323 82),Z5117,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2351,Z6132,Z2351,Z2351⟩,⟨Z3209,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z491,Z4585,Z491,Z491⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5360 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6540,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3352,Z7838,Z3352,Z3352⟩⟩,⟨⟨Z702,Z4823,Z702,Z702⟩,⟨Z1920,Z5573,Z1920,Z1920⟩,⟨Z2793,(R (R Z6823 u68 68) u92 92),Z2793,Z2793⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1084 30),Z5017,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2214 u44 44),Z5869,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4304 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1400 32),Z5152,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u106 Z2380 106),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3244 63),(R (R Z7682 u92 92) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4676,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1771,(R Z5407 u86 86),Z1771,Z1771⟩,⟨(R u49 Z2598 49),Z6608,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3413⟩,⟨⟨(R u15 Z731 15),Z4878,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1948 u40 40),Z5615,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6860 u68 68) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3699⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4028,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5052,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 Z2278 108),(R Z5996 u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3086,(R (R Z7154 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4392,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1497 u94 94),Z5183,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,Z6326,Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z582,Z4733,Z582,Z582⟩,⟨Z1813,Z5470,Z1813,Z1813⟩,⟨Z2700,Z6660,Z2700,Z2700⟩,Z3505⟩,⟨⟨(R u79 Z753 79),Z4911,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1976 u104 104),Z5679,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u88 Z2889 88),(R Z6898 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u96 96),Z4953,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u106 Z2110 106),Z5784,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2966,(R (R Z6979 u92 92) u116 116),Z2966,Z2966⟩⟩,⟨⟨Z261,Z4116,Z261,Z261⟩,⟨Z1288,Z5093,Z1288,Z1288⟩,⟨Z2319,Z6078,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z7424 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z460,Z4468,Z460,Z460⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5339 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6456 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,Z7813,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z657 79),(R Z4789 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1893,Z5549,Z1893,Z1893⟩,⟨Z2766,(R Z6729 u68 68),Z2766,Z2766⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z4986,Z1046,Z1046⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5815,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z3003 106),(R (R Z7018 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z296 u86 86),Z4180,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1341,Z5124,Z1341,Z1341⟩,⟨Z2358,(R (R Z6144 u40 40) u104 104),Z2358,Z2358⟩,⟨Z3217,(R Z7648 u92 92),Z3217,Z3217⟩⟩,⟨⟨Z497,Z4600,Z497,Z497⟩,⟨(R Z1733 u42 42),(R Z5378 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2544 49),Z6546,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3372⟩,⟨⟨Z710,Z4836,Z710,Z710⟩,⟨Z1929,Z5579,Z1929,Z1929⟩,⟨(R Z2802 u86 86),(R Z6839 u68 68),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3922,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1099 u18 18) u24 24),Z5024,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u108 Z2224 108),(R Z5954 u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4320,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1407 32),Z5156,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2384,(R Z6280 u83 83),Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z7687 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4692,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1788,(R Z5412 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2632 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3420⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4897,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1958,Z5630,Z1958,Z1958⟩,⟨(R u127 Z2847 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4044,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1256,Z5056,Z1256,Z1256⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6008 u68 68),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3100 108),Z7159,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z406,Z4407,Z406,Z406⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5187,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6342,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7767 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4739,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1818,Z5511,Z1818,Z1818⟩,⟨(R u49 Z2718 49),Z6696,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3524⟩,⟨⟨Z758,Z4918,Z758,Z758⟩,⟨(R Z2002 u40 40),Z5706,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6922 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4966,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z2135,Z5788,Z2135,Z2135⟩,⟨Z2987,Z6993,Z2987,Z2987⟩⟩,⟨⟨Z269,(R Z4127 u86 86),Z269,Z269⟩,⟨(R u30 Z1294 30),Z5105,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2339,(R Z6092 u116 116),Z2339,Z2339⟩,⟨(R u30 Z3186 30),(R (R Z7461 u40 40) u104 104),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R Z481 u42 42),Z4512,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z5348 u86 86),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2527 113),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R (R Z7821 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z669,(R Z4798 u86 86),Z669,Z669⟩,⟨Z1899,Z5554,Z1899,Z1899⟩,⟨Z2773,(R Z6744 u68 68),Z2773,Z2773⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,Z4990,Z1064,Z1064⟩,⟨(R u106 Z2179 106),Z5829,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3007 106),(R Z7024 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z300,(R Z4260 u86 86),Z300,Z300⟩,⟨Z1383,Z5129,Z1383,Z1383⟩,⟨Z2368,(R Z6158 u116 116),Z2368,Z2368⟩,⟨(R Z3226 u94 94),(R (R (R Z7660 u40 40) u92 92) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u106 Z501 106),Z4617,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1737 u42 42),(R Z5384 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2572 113),Z6562,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3392⟩,⟨⟨Z719,Z4859,Z719,Z719⟩,⟨Z1933,Z5583,Z1933,Z1933⟩,⟨Z2806,(R (R Z6845 u68 68) u116 116),Z2806,Z2806⟩,Z3668⟩⟩,⟨⟨⟨Z152,Z3976,Z152,Z152⟩,⟨(R (R Z1154 u24 24) u31 31),Z5028,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5968 u68 68) u83 83),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3057 127),Z7135,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4352,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,Z5161,Z1447,Z1447⟩,⟨Z2388,(R Z6304 u92 92),Z2388,Z2388⟩,⟨(R u127 Z3254 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4708,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1798,(R Z5416 u86 86),Z1798,Z1798⟩,⟨Z2653,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2653,Z2653⟩,Z3452⟩,⟨⟨(R u79 Z745 79),Z4901,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1968,Z5651,Z1968,Z1968⟩,⟨Z2855,(R (R Z6878 u68 68) u116 116),Z2855,Z2855⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4057 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1264,(R Z5076 u86 86),Z1264,Z1264⟩,⟨(R u108 Z2286 108),(R Z6028 u68 68),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4417,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1509 30),Z5191,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6404 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7776 u40 40) u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4750,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1834,Z5519,Z1834,Z1834⟩,⟨(R u113 Z2732 113),Z6712,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3553⟩,⟨⟨(R u15 Z763 15),(R Z4938 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2025 u104 104),Z5757,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2935,(R Z6931 u83 83),Z2935,Z2935⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z4975,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5805,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z2991 u42 42),Z6999,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z277,Z4140,Z277,Z277⟩,⟨(R u30 Z1301 30),Z5112,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2345,Z6112,Z2345,Z2345⟩,⟨(R u30 Z3196 30),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R Z485 u42 42),Z4572,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5353 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6482 u92 92) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3331,(R (R Z7829 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z689,Z4816,Z689,Z689⟩,⟨Z1906,Z5558,Z1906,Z1906⟩,⟨Z2782,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2782,Z2782⟩,Z3639⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3874,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4999,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u106 Z2187 106),Z5864,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3013,(R Z7035 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z309 15),(R Z4284 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5136,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R Z2374 u42 42),(R (R Z6248 u83 83) u92 92),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4636,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u106 Z1756 106),(R Z5388 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6575 u40 40) u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3397⟩,⟨⟨(R Z723 u94 94),Z4867,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1943,Z5588,Z1943,Z1943⟩,⟨(R u63 Z2815 63),(R Z6850 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3683⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4000,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1181 u83 83),Z5047,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u108 Z2274 108),(R (R Z5982 u68 68) u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3068,(R (R Z7145 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z375 u40 40),Z4368,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1491,Z5170,Z1491,Z1491⟩,⟨(R u106 Z2392 106),Z6320,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3258 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4720,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1809,Z5430,Z1809,Z1809⟩,⟨(R Z2670 u20 20),(R (R Z6648 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3467⟩,⟨⟨(R u79 Z749 79),Z4906,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1972 u104 104),Z5669,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6888,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4072,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1273,(R Z5082 u86 86),Z1273,Z1273⟩,⟨Z2295,Z6052,Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R (R Z7359 u83 83) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4432,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5328 u86 86),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R Z2478 u40 40),(R (R Z6423 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3291 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4758,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5527,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2743 113),(R Z6718 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3572⟩,⟨⟨(R u15 Z767 15),(R Z4943 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,Z5765,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6961,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R Z4949 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2105 u42 42),Z5781,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2958 113),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,⟨(R Z1285 u81 81),(R Z5087 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2314,(R (R Z6074 u40 40) u104 104),Z2314,Z2314⟩,⟨(R u127 Z3163 127),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4456,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1518 30),(R Z5336 u86 86),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u49 Z2511 49),Z6444,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4767,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1880,Z5543,Z1880,Z1880⟩,⟨Z2756,(R Z6725 u68 68),Z2756,Z2756⟩,Z3614⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3847,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1026,Z4981,Z1026,Z1026⟩,⟨(R u106 Z2172 106),Z5811,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2998,Z7012,Z2998,Z2998⟩⟩,⟨⟨Z291,Z4168,Z291,Z291⟩,⟨Z1324,Z5118,Z1324,Z1324⟩,⟨Z2352,Z6140,Z2352,Z2352⟩,⟨Z3211,(R (R Z7616 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u106 Z492 106),Z4587,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,(R (R Z6542 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3355,Z7842,Z3355,Z3355⟩⟩,⟨⟨Z704,Z4824,Z704,Z704⟩,⟨Z1922,Z5575,Z1922,Z1922⟩,⟨Z2796,(R (R Z6825 u68 68) u92 92),Z2796,Z2796⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 Z1085 30),Z5018,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2215,Z5870,Z2215,Z2215⟩,⟨(R u63 Z3030 63),Z7103,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4308 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1401 32),Z5153,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 Z2381 106),(R (R (R Z6267 u40 40) u83 83) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7683 u92 92),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4680,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1772,(R Z5408 u86 86),Z1772,Z1772⟩,⟨(R u49 Z2606 49),Z6622,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3415⟩,⟨⟨(R u15 Z732 15),Z4879,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1950 u40 40),Z5616,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2840 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3701⟩⟩,⟨⟨⟨Z194,Z4032,Z194,Z194⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5053,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3092 u44 44),(R (R (R Z7155 u40 40) u104 104) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u88 Z382 88),Z4400,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1499,Z5184,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6328,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z7763 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z587 u44 44),(R Z4735 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1814,Z5471,Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6666,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3506⟩,⟨⟨(R u79 Z754 79),Z4912,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u88 Z2900 88),Z6899,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4956,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2113 106),Z5785,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2976,(R Z6980 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z262,Z4117,Z262,Z262⟩,⟨(R u30 Z1289 30),Z5101,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2321,Z6080,Z2321,Z2321⟩,⟨Z3175,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z470,Z4476,Z470,Z470⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5340 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6464 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R Z7815 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z658 79),(R Z4790 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1894,Z5550,Z1894,Z1894⟩,⟨Z2767,(R Z6730 u68 68),Z2767,Z2767⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1048,Z4987,Z1048,Z1048⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5816,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3004,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3004,Z3004⟩⟩,⟨⟨(R Z297 u86 86),Z4184,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨Z2362,Z6146,Z2362,Z2362⟩,⟨Z3220,(R (R Z7649 u92 92) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u106 Z498 106),Z4608,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1734 u42 42),(R Z5379 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2546 49),Z6548,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3373⟩,⟨⟨Z712,Z4839,Z712,Z712⟩,⟨Z1930,Z5580,Z1930,Z1930⟩,⟨(R Z2803 u86 86),(R (R (R Z6841 u40 40) u68 68) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3934,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1129,Z5025,Z1129,Z1129⟩,⟨Z2235,(R Z5956 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z7131,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4332,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1410,Z5157,Z1410,Z1410⟩,⟨(R u106 Z2385 106),(R Z6288 u83 83),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3251 127),Z7733,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4696,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1789,(R Z5413 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3432⟩,⟨⟨(R u79 Z742 79),Z4898,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1959,Z5631,Z1959,Z1959⟩,⟨(R u127 Z2849 127),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4045,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1259,(R Z5073 u86 86),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6016 u68 68),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3109 108),Z7168,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z411 1),Z4408,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5188,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6344,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7769 u40 40) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4747,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1821,Z5512,Z1821,Z1821⟩,⟨(R u49 Z2719 49),Z6700,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3525⟩,⟨⟨(R u15 Z759 15),Z4919,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2015,Z5707,Z2015,Z2015⟩,⟨(R u49 Z2921 49),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4969,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5791,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z2988 u42 42),(R (R Z6994 u40 40) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z270,(R Z4128 u86 86),Z270,Z270⟩,⟨(R u30 Z1295 30),Z5106,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨Z3191,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3191,Z3191⟩⟩,⟨⟨(R Z482 u42 42),Z4556,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1659,(R Z5349 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R Z6470 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R (R Z7822 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z671,Z4799,Z671,Z671⟩,⟨Z1900,Z5555,Z1900,Z1900⟩,⟨Z2776,(R (R Z6745 u68 68) u116 116),Z2776,Z2776⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,Z4992,Z1065,Z1065⟩,⟨(R u106 Z2180 106),Z5832,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3008 106),(R Z7031 u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4264 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5130,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2369 u42 42),Z6162,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3227 u94 94),(R Z7663 u92 92),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z502,Z4620,Z502,Z502⟩,⟨(R u106 Z1749 106),(R Z5385 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2573 113),Z6564,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3393⟩,⟨⟨(R Z720 u94 94),Z4864,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1934,Z5584,Z1934,Z1934⟩,⟨(R u63 Z2808 63),(R Z6846 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3670⟩⟩,⟨⟨⟨Z154,Z3980,Z154,Z154⟩,⟨(R u88 Z1158 88),Z5033,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5970 u68 68),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3061 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4356,Z349,Z349⟩,⟨(R u30 Z1452 30),Z5162,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2389,Z6310,Z2389,Z2389⟩,⟨(R u127 Z3255 127),Z7744,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4712,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1799,(R Z5417 u86 86),Z1799,Z1799⟩,⟨Z2658,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2658,Z2658⟩,Z3460⟩,⟨⟨(R u79 Z746 79),Z4902,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1969,Z5652,Z1969,Z1969⟩,⟨Z2859,(R (R Z6881 u68 68) u116 116),Z2859,Z2859⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4060 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1265,(R Z5078 u86 86),Z1265,Z1265⟩,⟨(R u108 Z2287 108),Z6030,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3128 63),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z429,Z4419,Z429,Z429⟩,⟨(R u30 Z1510 30),Z5192,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2454,Z6410,Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R (R Z7778 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4752 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5520,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2733 113),(R Z6713 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3555⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4939 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z2027 u104 104),Z5758,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),Z6936,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z4976,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2167 106),Z5807,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2992,Z7000,Z2992,Z2992⟩⟩,⟨⟨Z282,Z4144,Z282,Z282⟩,⟨Z1304,Z5113,Z1304,Z1304⟩,⟨Z2347,(R Z6122 u92 92),Z2347,Z2347⟩,⟨(R u30 Z3197 30),(R (R Z7590 u40 40) u104 104),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z486,Z4576,Z486,Z486⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5354 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6486 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3335,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u30 Z690 30),Z4817,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1913,Z5562,Z1913,Z1913⟩,⟨Z2787,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2787,Z2787⟩,Z3641⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3875,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5000,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,⟨Z3018,Z7036,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),(R Z4292 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 Z1395 32),Z5137,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2375 106),(R Z6256 u83 83),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3235 63),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z506,Z4640,Z506,Z506⟩,⟨Z1761,(R Z5389 u86 86),Z1761,Z1761⟩,⟨Z2594,Z6596,Z2594,Z2594⟩,Z3399⟩,⟨⟨(R u15 Z727 15),Z4870,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1944,Z5608,Z1944,Z1944⟩,⟨(R u63 Z2821 63),(R Z6852 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3684⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4012,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5049,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2275 108),(R (R Z5984 u68 68) u92 92),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3071,Z7148,Z3071,Z3071⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4376,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1494 u94 94),Z5171,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u106 Z2393 106),(R (R Z6322 u40 40) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3259 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z562,Z4724,Z562,Z562⟩,⟨Z1810,Z5441,Z1810,Z1810⟩,⟨(R Z2671 u20 20),(R (R Z6650 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3498⟩,⟨⟨(R u79 Z750 79),Z4907,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1973 u104 104),Z5670,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6889 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4076,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,(R Z5083 u86 86),Z1274,Z1274⟩,⟨Z2300,(R Z6054 u92 92),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4436,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5330 u86 86),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6428,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),(R Z7784 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4759,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3575⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4944 u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2095,Z5776,Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28742 ok28742)
