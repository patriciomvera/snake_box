import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s33392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 846766893926055972) (lf 57349)) (node (lf 6509830161) (lf 963877534184423468) (lf 6509830161) (lf 6509830161)) (node (lf 56630151012359) (lf 11543314476) (lf 56630151012359) (lf 56630151012359)) (node (lf 6778560549) (lf 122607894986800) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3522871) (lf 1098971775351783466) (lf 2885787659)) (node (lf 15637749925) (lf 123156241842248) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 138550948364346) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 990900776048754758) (lf 7584211047) (lf 7584211047))) (node (node (lf 46731190542357) (lf 3162467) (lf 7453367409167124955186) (lf 46731190542357)) (node (lf 1071952929991475342) (lf 11677319184) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51132995510293) (lf 9298140911126400680014) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908754148) (lf 9002749775282748817420) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14698111115) (lf 113260637044752) (lf 8560235113882099269700) (lf 14698111115)) (node (lf 67623924949019) (lf 136349643374616) (lf 67623924949019) (lf 67623924949019)) (node (lf 139103053766813) (lf 1004411578487455764) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 8560027921910960783380) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3522841) (lf 846766897147379748) (lf 1335431)) (node (lf 10773096719422698307588) (lf 107214061240366) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874311) (lf 927836086473392172) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 882803389875388466) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957921293) (lf 3260741) (lf 828760191729549360) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 131954482479188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412361) (lf 16643981396) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1098989367538212938) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910035) (lf 3441009) (lf 9003056040948131495986) (lf 1677910035)) (node (lf 11289920813158002606098) (lf 1135009369000722448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711868569) (lf 8855446079352376918102) (lf 16711868569) (lf 16711868569)) (node (lf 66528306077753) (lf 909804095509233676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 774708756574732316) (lf 1044943972449714246) (lf 86322065875085)) (node (lf 33539064438813) (lf 8855220867485170778140) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 122606552743972) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 9002812830075578630164) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1220741) (lf 3227941) (lf 1098968476817391652) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 14631067738) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 100067235512366) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807456308923179341512744) (lf 1004418177973239864) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3154239495) (lf 3342667) (lf 909834881834975280) (lf 3154239495)) (node (lf 33538393350157) (lf 1135030264486920288) (lf 33538393350157) (lf 33538393350157)) (node (lf 132506252353743) (lf 8855401025763917086774) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507124957392) (lf 122609640243282) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 31338296188949) (lf 3187075) (lf 8117504242315940200504) (lf 31338296188949)) (node (lf 101717107957927) (lf 1008923970718318608) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1004393985764278284) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114409) (lf 9002839847275296391180) (lf 16712114409) (lf 16712114409))) (node (node (lf 8117288054694580748428) (lf 107212853379100) (lf 9003056054142271029322) (lf 8117288054694580748428)) (node (lf 516155) (lf 1134992876326518812) (lf 516155) (lf 516155)) (node (lf 876645) (lf 1098968476817285156) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 9002902902068126203924) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1368199) (lf 3359023) (lf 828753598149492774) (lf 1368199)) (node (lf 31339370061863) (lf 107214866546746) (lf 31339370061863) (lf 31339370061863)) (node (lf 6241787917) (lf 12214403126) (lf 6241787917) (lf 6241787917)) (node (lf 7315742795) (lf 945863680263340100) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422724115) (lf 3539285) (lf 990906273405468720) (lf 3422724115)) (node (lf 103365704188044) (lf 783718697226534928) (lf 103365704188044) (lf 103365704188044)) (node (lf 102158438020456222074355730) (lf 1117010363385823304) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 666609713886167052) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416458905) (lf 89620666875920) (lf 7453376426261984362564) (lf 12416458905)) (node (lf 1405154423445192728) (lf 94568200896536) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8389369947) (lf 945832893937762316) (lf 8389369947) (lf 8389369947)) (node (lf 16980599003) (lf 8117477196528920117260) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 981891932425502760) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 131952670539816) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 91266713640998) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 6272640672762163413028) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 90119) (lf 3490065) (lf 7231925407792333471780) (lf 90119)) (node (lf 1319065) (lf 1008913530458210348) (lf 1319065) (lf 1319065)) (node (lf 98531217821732469624815622) (lf 119858310889516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 108858027065392) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3309881) (lf 828755797172748330) (lf 9597722763)) (node (lf 32438747504683) (lf 963883583041880142) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 15033172040) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 122608834936902) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981044251920580612) (lf 3342691) (lf 8560172053591711318066) (lf 10182981044251920580612)) (node (lf 26941189333009) (lf 589840) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761367) (lf 1008923970718318676) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 8560036924712169029644) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 119859854393360) (lf 9003002007648207601732) (lf 18143888187405)) (node (lf 103916399648939) (lf 8855401009271242670104) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 1004417076045676564) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067049149) (lf 9002758786880050085908) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597579) (lf 3440925) (lf 882795694166409252) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1008913530592428078) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477237857751474244) (lf 1135001672419442732) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 15503777959) (lf 1004417078058942514) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 3211591) (lf 97863783039024) (lf 80999653353768227677749252)) (node (lf 33538393350187) (lf 1135024766928781398) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412305) (lf 131955757547606) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084186161) (lf 990906273606893648) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5838921751) (lf 3539313) (lf 7453367412465659838520) (lf 5838921751)) (node (lf 133602945163411) (lf 119852807815184) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354475983000) (lf 8855446081551400173658) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872496543863466164280) (lf 76973062094860) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506572230797) (lf 10469269532) (lf 8117504252211544850506) (lf 121506572230797)) (node (lf 1423205656064114732) (lf 113260167282716) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 12987084341976450695200) (lf 1004410480049553444) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 8117396136133673811988) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 828753594659766310) (lf 11074117765)) (node (lf 127005338443943) (lf 16107462768) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315529803) (lf 11677630510) (lf 7315529803) (lf 7315529803)) (node (lf 136904835915945) (lf 882808887433527356) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11745222791) (lf 3408207) (lf 1044942872669356080) (lf 11745222791)) (node (lf 59927477723173) (lf 774702701744422928) (lf 59927477723173) (lf 59927477723173)) (node (lf 131956429430990) (lf 8265123232001670463546) (lf 131956429430990) (lf 131956429430990)) (node (lf 1990771) (lf 1044957723861254236) (lf 1990771) (lf 1990771))) (node (node (lf 10268893333) (lf 3416479) (lf 990893080339775544) (lf 10268893333)) (node (lf 135801968418983) (lf 1080983764853276688) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 801717705861644300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712016057) (lf 7305793435686459179020) (lf 16712016057) (lf 16712016057))) (node (node (lf 8117414157133615890572) (lf 981891931620196380) (lf 990906274479308880) (lf 8117414157133615890572)) (node (lf 17248526521) (lf 774711500521963560) (lf 17248526521) (lf 17248526521)) (node (lf 942187) (lf 882796792805621798) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 8560226080294565445652) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3178801) (lf 8560172046994641551398) (lf 11208417415)) (node (lf 57727649128485) (lf 963877535123947578) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315431437) (lf 123157516910646) (lf 7315431437) (lf 7315431437)) (node (lf 16040943787) (lf 1044942872669577284) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3391835) (lf 990907372917112880) (lf 10134659219)) (node (lf 61026184060971) (lf 1080956277062172688) (lf 61026184060971) (lf 61026184060971)) (node (lf 1089990970954113218) (lf 1080987063388209224) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867109) (lf 666609717912698892) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946378251) (lf 94568939094032) (lf 7674755369545411149892) (lf 1946378251)) (node (lf 12416639145) (lf 7895981166252251250712) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057749) (lf 1044912086343999500) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 7748569336651822268428) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269903) (lf 11544059948) (lf 1269903) (lf 1269903)) (node (lf 5704851525) (lf 1080956277062434856) (lf 5704851525) (lf 5704851525)) (node (lf 1597603) (lf 122606955397162) (lf 1597603) (lf 1597603)) (node (lf 2105569) (lf 7674593222366639472676) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 7674674287159932289060) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1135001675037114412) (lf 319523) (lf 319523)) (node (lf 127007486173319) (lf 138550008840236) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892455) (lf 114355585286192) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3522875) (lf 8560172049193664806954) (lf 11476787339)) (node (lf 96218878664843) (lf 1080977171206242382) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 13825114190) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 1004417079669555274) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657349) (lf 3309929) (lf 8560199075189475590194) (lf 86321931657349)) (node (lf 62125695672361) (lf 14630469648) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577650899) (lf 1135026961187029076) (lf 16577650899) (lf 16577650899)) (node (lf 16712130743) (lf 6936741460621285212172) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569877) (lf 136350381572112) (lf 7674755370644922777670) (lf 51131384569877)) (node (lf 138001394393259) (lf 6420241642551826022428) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 1004423673115541524) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 936830091722620948) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3359007) (lf 891802893421166628) (lf 1089541)) (node (lf 1026915284316102818) (lf 13087719478) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7181393995) (lf 8265123224305089069100) (lf 7181393995) (lf 7181393995)) (node (lf 66527500754985) (lf 122607492759602) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 94567463469188) (lf 3342663) (lf 936849882931986480) (lf 94567463469188)) (node (lf 24741897609229) (lf 1080983768276009050) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416017) (lf 136354072559706) (lf 5436416017) (lf 5436416017)) (node (lf 111225344864161882050265136) (lf 122609506025552) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14429659287) (lf 3252619) (lf 882806689282687032) (lf 14429659287)) (node (lf 1089973376418857106) (lf 138546787188752) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 9150666047623862812768) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 9002812825677532119052) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914654638221) (lf 819744752848519196) (lf 8117513259410799607882) (lf 103914654638221)) (node (lf 16980091067) (lf 123155772080156) (lf 16980091067) (lf 16980091067)) (node (lf 17248821469) (lf 1004413778584485924) (lf 17248821469) (lf 17248821469)) (node (lf 115457138689183988937637950) (lf 7453367392674450538516) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 91266713255974) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 16912769148) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5033730061) (lf 136351119769646) (lf 5033730061) (lf 5033730061)) (node (lf 136905372803241) (lf 990895278490615868) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175854093) (lf 3539279) (lf 1044943972181000240) (lf 26939175854093)) (node (lf 95119232770189) (lf 1008889885857349648) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033618231379) (lf 1008919572671742024) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 1099000919389798492) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393367) (lf 3539325) (lf 1098979471933669432) (lf 12416393367)) (node (lf 1107986675685277846) (lf 1117024657037197328) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956382669815962) (lf 882782499154460684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615723) (lf 8560172032700990390284) (lf 8389615723) (lf 8389615723))) (node (node (lf 778273) (lf 1134996726765027356) (lf 990907373990936658) (lf 778273)) (node (lf 17181409440) (lf 9297933724652820332584) (lf 17181409440) (lf 17181409440)) (node (lf 1990885) (lf 909818390569893926) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 8560235087493820203028) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11342651525) (lf 3227955) (lf 9003001991155533185062) (lf 11342651525)) (node (lf 101716168335525) (lf 1116994973108994106) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 12482838586) (lf 1695823) (lf 1695823)) (node (lf 8389501035) (lf 1098986069003329604) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013723795) (lf 3318163) (lf 1098999263142838320) (lf 12013723795)) (node (lf 91277957943850287122137102) (lf 837764092583575568) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 981897974504915022) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798484) (lf 738667307924226060) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85232590957988797898440714) (lf 1335312) (lf 909834884116725828) (lf 85232590957988797898440714)) (node (lf 12416524441) (lf 100065759117336) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 1098955282677751820) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 9002947933666353479692) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1826959) (lf 837764099630121004) (lf 1826959) (lf 1826959)) (node (lf 15302435010) (lf 783720897994670124) (lf 15302435010) (lf 15302435010)) (node (lf 7852597349) (lf 1004411579963850794) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 765702099828031524) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 7231970443788607258660) (lf 1335429)) (node (lf 1368227) (lf 11677491246) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 9150404810258172526636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 7248535600) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3350935) (lf 9003001993354556440618) (lf 13624500363)) (node (lf 102816082649227) (lf 119859854393428) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436465225) (lf 136353267253326) (lf 5436465225) (lf 5436465225)) (node (lf 16040911023) (lf 1044946171204460618) (lf 16040911023) (lf 16040911023))) (node (node (lf 83572884127876) (lf 3342701) (lf 8560235103986494619698) (lf 83572884127876)) (node (lf 11216124826914660876304) (lf 16912449552) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116164807) (lf 1117024657037197396) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 9002776796880513089548) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 10939990040) (lf 8560226107782356140102) (lf 85837127663781805736280084)) (node (lf 1126003273486450842) (lf 8264916049926136627228) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778319) (lf 1098959680724000788) (lf 778319) (lf 778319)) (node (lf 1153060609606779068) (lf 1098959680723877908) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 936838889694953508) (lf 2483200005)) (node (lf 1368103) (lf 688195) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 9298167914032467279916) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129453998121) (lf 891813887665029176) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3490121) (lf 1098979471933243440) (lf 1171471)) (node (lf 59926403964941) (lf 1080987066810892384) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 138553498501216) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 1004423677276291154) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642887) (lf 3449251) (lf 9002902921859335503928) (lf 14429642887)) (node (lf 31339772796951) (lf 119852807913488) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357895706) (lf 1004384090159480844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130745) (lf 7674674273965792755724) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506572181645) (lf 89620667236380) (lf 8560280153176907939914) (lf 121506572181645)) (node (lf 12684992669) (lf 963856087936204828) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 1004423674189283364) (lf 17248821457) (lf 17248821457)) (node (lf 2105567) (lf 8560172037099036901396) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764917767) (lf 3244331) (lf 9002812839971183280166) (lf 4764917767)) (node (lf 1384489) (lf 927848737836482614) (lf 1384489) (lf 1384489)) (node (lf 6241787973) (lf 8265069182209072152622) (lf 6241787973) (lf 6241787973)) (node (lf 1117020816129425576) (lf 909834883244310596) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 82209907429036952849072140) (lf 3293523) (lf 945866977925742640) (lf 82209907429036952849072140)) (node (lf 103365704237220) (lf 85766739034128) (lf 103365704237220) (lf 103365704237220)) (node (lf 102158438020456222141603906) (lf 131948912214088) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 1099005867393450088) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253525) (lf 3473791) (lf 8560199080687033729084) (lf 1253525)) (node (lf 31339772715033) (lf 9297861658262689251352) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 909804096918732812) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255266875) (lf 8560181039900245147660) (lf 8255266875) (lf 8255266875))) (node (node (lf 188431) (lf 878297596123529256) (lf 9003056064037875679324) (lf 188431)) (node (lf 581699) (lf 102265856147496) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1004418176765280294) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 9003001981259928535060) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 92369178378372) (lf 3359031) (lf 846770192460939306) (lf 92369178378372)) (node (lf 128105521160359) (lf 113262784528456) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300615) (lf 119859250413626) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 936857580520210502) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161436819) (lf 3473761) (lf 7231952437086679138354) (lf 14161436819)) (node (lf 96218677297294) (lf 1008900880973791248) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135158341) (lf 8855401038958056620110) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 7305649320498383061004) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698127515) (lf 107214597963792) (lf 8560226106682844512324) (lf 14698127515)) (node (lf 1116994424628641944) (lf 10201235480) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8389369885) (lf 122605479002132) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419804) (lf 9003001976861882023948) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2214830097) (lf 927836092177694764) (lf 2214830097) (lf 2214830097)) (node (lf 125357547602052) (lf 9150368781461153497132) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693637) (lf 1044928579018416170) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8560054952304818077732) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3408145) (lf 936838887815643172) (lf 90117)) (node (lf 10805813401) (lf 981879287706239020) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821735768226848834) (lf 113261241024556) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 103360468844592) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3178809) (lf 7231925411090868355114) (lf 5033271307)) (node (lf 15637881001) (lf 123158389325896) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 13825065032) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 1004423676470984774) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182728842672787832836) (lf 3195235) (lf 7674728338052042227762) (lf 10182728842672787832836)) (node (lf 26941189365801) (lf 1080959575597105168) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327672045589) (lf 8855446074954330406990) (lf 64327672045589) (lf 64327672045589)) (node (lf 138555110105316) (lf 6272640659568023879692) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14698373275) (lf 10939432976) (lf 9002956971651933814852) (lf 14698373275)) (node (lf 94902964506261946789871642) (lf 138548666662936) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218653) (lf 909808494965243924) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792886373586534460) (lf 738671709997269012) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1597575) (lf 3326235) (lf 7305793448880598712356) (lf 1597575)) (node (lf 10773348923201055662114) (lf 927848737299611694) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 57729796874309) (lf 1008900880974020652) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1004410480989077554) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946296333) (lf 3293509) (lf 882803388063301680) (lf 1946296333)) (node (lf 8633913991695749628042) (lf 138551552344148) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434569) (lf 16912449620) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 1099000918181838922) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677910023) (lf 3457393) (lf 1098976173398786098) (lf 1677910023)) (node (lf 11289920815357025861650) (lf 113254932742160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950489) (lf 9150593984532266614870) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515496) (lf 936825693676109836) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 103914386186389) (lf 878296495806578716) (lf 9003056051943247773766) (lf 103914386186389)) (node (lf 68723570860077) (lf 100066027552796) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1004403882979688484) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 7231952420594004721684) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1351813) (lf 3260709) (lf 765703199339659302) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 14631329882) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 102266258800686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751456828358694338600) (lf 101162318291000) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5301985295) (lf 3391821) (lf 936856480001851440) (lf 5301985295)) (node (lf 59927477755949) (lf 1117024662070427760) (lf 59927477755949) (lf 59927477755949)) (node (lf 131956429430990) (lf 9150666024534118629430) (lf 131956429430990) (lf 131956429430990)) (node (lf 140753663541456) (lf 1098993765584724050) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1261025489527685140) (lf 3219847) (lf 8560226100085774745656) (lf 1261025489527685140)) (node (lf 135802102669491) (lf 1117010363385823248) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 765688908842614796) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114361) (lf 7674692288364302270476) (lf 16712114361) (lf 16712114361))) (node (node (lf 8117414157133615939732) (lf 963859940924637212) (lf 1098989367538319434) (lf 8117414157133615939732)) (node (lf 516151) (lf 94569274638376) (lf 516151) (lf 516151)) (node (lf 942181) (lf 1099000915631702052) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 7748542319452104507412) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1630343) (lf 3408175) (lf 9002839861568947552294) (lf 1630343)) (node (lf 57727649128487) (lf 927843788759089210) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315529741) (lf 113261912113206) (lf 7315529741) (lf 7315529741)) (node (lf 7315742763) (lf 1004418178778546244) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570207763) (lf 3408215) (lf 1044949469739221040) (lf 5570207763)) (node (lf 1433647) (lf 11274616848) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 1135024762163740744) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 6789068428839538032652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1515673) (lf 107212852920336) (lf 7674737355146901635140) (lf 1515673)) (node (lf 1405189058262908968) (lf 6715389545532692463640) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 6241869853) (lf 1004418175020449804) (lf 6241869853) (lf 6241869853)) (node (lf 16980598971) (lf 8560199054298754662412) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319055) (lf 1135014319756378152) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 136350717116456) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 122606687453222) (lf 1925283) (lf 1925283)) (node (lf 2105593) (lf 747687701318516772) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 155655) (lf 3522833) (lf 801730900873592868) (lf 155655)) (node (lf 15100813465) (lf 1080958479508570156) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821735768159698950) (lf 123156845821996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 122608834625584) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 3359035) (lf 9002839863767970807850) (lf 10403029131)) (node (lf 90068884478223274941366282) (lf 981897981551394894) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 16107044936) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 1098987168514957382) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981046450943836164) (lf 3178857) (lf 9002893911361545863218) (lf 10182981046450943836164)) (node (lf 62125695688745) (lf 13825064976) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 1080981565829988436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 747674511205515276) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477269) (lf 123156241842192) (lf 1044942872938086468) (lf 33537319477269)) (node (lf 103916399648923) (lf 6346436651858344083484) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520860) (lf 945837291984273428) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 9002776801278559600660) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335443) (lf 3473693) (lf 9002893903664964468772) (lf 1335443)) (node (lf 95119098552453) (lf 1080971124630487086) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 8043708252224643252268) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1004418177570586674) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049483) (lf 3227975) (lf 1098976173398310960) (lf 95118293049483)) (node (lf 26941055131661) (lf 1008926169741606947) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 138552827412566) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 1004423677142073424) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893331) (lf 3178869) (lf 7674728341350577111096) (lf 10268893331)) (node (lf 837769598262853778) (lf 123151745351696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644751512) (lf 9298167939321234718810) (lf 16644751512) (lf 16644751512)) (node (lf 13872528070710259417144) (lf 1098955282677366796) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 88521223348365) (lf 10940022812) (lf 8560226109981379395658) (lf 88521223348365)) (node (lf 1423205656064000028) (lf 10469670940) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 106390194929471084095471648) (lf 891802892548751396) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007711) (lf 828743702544842772) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 882796790993518630) (lf 13221601413)) (node (lf 100616656707719) (lf 16107724912) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436432397) (lf 117659421818926) (lf 5436432397) (lf 5436432397)) (node (lf 136905372803301) (lf 1004411581171810364) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892706439) (lf 3440975) (lf 107759387836464) (lf 13892706439)) (node (lf 59926403915789) (lf 10200743952) (lf 59926403915789) (lf 59926403915789)) (node (lf 131956429430990) (lf 9150666026733141884986) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679251) (lf 120953527591004) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893333) (lf 3441021) (lf 9003002001051137835064) (lf 10268893333)) (node (lf 135801968320663) (lf 1080987063388209168) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 1004403881369075724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 7453367388276404027404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270363) (lf 1008895937198424092) (lf 1044949470007853136) (lf 270363)) (node (lf 12617973920) (lf 8264916056523206393896) (lf 12617973920) (lf 12617973920)) (node (lf 106994141370981130044981282) (lf 1004410480183771174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 936830093601931284) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 8560199068592405823526) (lf 13355901063)) (node (lf 57728185999397) (lf 981891933633462330) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628045) (lf 131953610063926) (lf 7315628045) (lf 7315628045)) (node (lf 16846250187) (lf 1044957722250641476) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403094675) (lf 3473755) (lf 115455969345584) (lf 10403094675)) (node (lf 61026184060967) (lf 783720896249823248) (lf 61026184060967) (lf 61026184060967)) (node (lf 981902380672499858) (lf 1135030259721961544) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867093) (lf 9002677717688710758412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959660571) (lf 107213926793232) (lf 7748542345840383574084) (lf 3959660571)) (node (lf 12416639129) (lf 8043555118842196099096) (lf 12416639129) (lf 12416639129)) (node (lf 53332555767837) (lf 1044957718492545036) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298289549712696230074) (lf 8117504218126684389388) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826971) (lf 13087637548) (lf 1826971) (lf 1826971)) (node (lf 6778691653) (lf 9298239969427482083368) (lf 6778691653) (lf 6778691653)) (node (lf 8929278100447367282850) (lf 882798991828877354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 8560118002699601379364) (lf 1106053)) (node (lf 352291) (lf 1135014320024813612) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 819749695013699628) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 122609640030256) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3178813) (lf 8560199070791429079082) (lf 13624270987)) (node (lf 129204361732267) (lf 1080977173353726030) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 119860592590926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 945866978798223434) (lf 16040943823) (lf 16040943823))) (node (node (lf 702645114753925252) (lf 3342697) (lf 9002920932959310135346) (lf 702645114753925252)) (node (lf 62125695672337) (lf 15033171984) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134423) (lf 1080987063388209236) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 7231889365801174908940) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 138549404860432) (lf 8560199086184591867974) (lf 51131384569869)) (node (lf 102816351084699) (lf 94568469331996) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1044916484390510612) (lf 794719) (lf 794719)) (node (lf 1153060609606975708) (lf 945837291111579668) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 8560199067492894195748) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 12483584058) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 58829979639883) (lf 9298140892434703007788) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273269289) (lf 1099000916571226162) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 94568470126730) (lf 3375433) (lf 990893079265738800) (lf 94568470126730)) (node (lf 59926403964965) (lf 1080983770423492698) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096337) (lf 138553095848026) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991998988336) (lf 1098992666073096272) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282159251) (lf 3375481) (lf 9002893914660080746552) (lf 12282159251)) (node (lf 8929061901273685835922) (lf 963883575726948368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 9298240000213807661152) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 6936804511016068513804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506840682637) (lf 878301993364799516) (lf 8560235117180634153034) (lf 121506840682637)) (node (lf 103916399599773) (lf 131951865233436) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101304993) (lf 936838888822538276) (lf 15101304993) (lf 15101304993)) (node (lf 2105595) (lf 7674728321559367811092) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1105927) (lf 3424553) (lf 1098969576328527910) (lf 1105927)) (node (lf 8486285992611741450374) (lf 16913031292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315628107) (lf 138550143057966) (lf 7315628107) (lf 7315628107)) (node (lf 1117024664621465828) (lf 1004423675799896124) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 44533509398541) (lf 3162451) (lf 108858899480624) (lf 44533509398541)) (node (lf 103915460059277) (lf 774704900767711248) (lf 103915460059277) (lf 103915460059277)) (node (lf 63227757764691) (lf 117653516222536) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846332147) (lf 127550597431391) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805780629) (lf 3359103) (lf 7453367414664683094076) (lf 10805780629)) (node (lf 1107986675685179542) (lf 1135039055815114768) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 1004410478438940684) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 882782500026875916) (lf 8389615707) (lf 8389615707))) (node (node (lf 221207) (lf 1135014318951071772) (lf 9003002015344788996178) (lf 221207)) (node (lf 17181376672) (lf 95668786282536) (lf 17181376672) (lf 17181376672)) (node (lf 1876163) (lf 1004413778718703654) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 9002956945263654748180) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 92369178378372) (lf 3277107) (lf 1044926380263669798) (lf 92369178378372)) (node (lf 11342766245) (lf 1135009371618508858) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139655) (lf 113262180548666) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930661) (lf 1099000917779185732) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161207443) (lf 3375457) (lf 127550597431344) (lf 14161207443)) (node (lf 91277957943849737030778894) (lf 94562832187408) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 1008919572671791182) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250566740) (lf 6789140486433576091660) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537361555) (lf 548880) (lf 9002920942854914785348) (lf 10537361555)) (node (lf 16711622825) (lf 102264782405656) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 1099000914021089292) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 8117513225325939146764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 999887088542466190) (lf 878304193461829676) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13222035588) (lf 783720898799976492) (lf 13222035588) (lf 13222035588)) (node (lf 7047258181) (lf 909820589593149482) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 6789167521225479897124) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 7453331372673524531236) (lf 1597573)) (node (lf 1400995) (lf 13087653934) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 9297978762848117375020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 14966161456) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3547567) (lf 1044928579286925354) (lf 1155085)) (node (lf 6862972516324592599178) (lf 123151745450019) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223439) (lf 138552290541646) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 1044957722653294666) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771907383428) (lf 3285391) (lf 9002956961756329164850) (lf 85771907383428)) (node (lf 1466419) (lf 102259413696528) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8265123247394833252438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 828739301008605196) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 13087473688) (lf 936857581392625734) (lf 85837127663781805736280076)) (node (lf 1126003273486385306) (lf 8855211860285916020764) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1843423) (lf 1098959680724262932) (lf 1843423) (lf 1843423)) (node (lf 1139548161054572732) (lf 7231925398996240449556) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 8560280132286187012132) (lf 4630683653)) (node (lf 30239724216359) (lf 1597524) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212802) (lf 9150666019036560490540) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500509225) (lf 1004411580903374904) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140973575) (lf 3162443) (lf 936852081955274800) (lf 1140973575)) (node (lf 33538393350181) (lf 1080987068958376032) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750363153) (lf 136355548954736) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419314385) (lf 1044950569250971730) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429905047) (lf 3473785) (lf 7674755362948341383224) (lf 14429905047)) (node (lf 65424767508519) (lf 123151745450000) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 738667311078342668) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 8117396131735627300876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730837) (lf 107212853280796) (lf 990902975944425546) (lf 121508719730837)) (node (lf 16980091053) (lf 1008892084880998428) (lf 16980091053) (lf 16980091053)) (node (lf 15101206689) (lf 1044925280483532836) (lf 15101206689) (lf 15101206689)) (node (lf 2056439) (lf 9002893894868871446548) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4765048839) (lf 3260715) (lf 7231952430489609371686) (lf 4765048839)) (node (lf 26940786663461) (lf 1008913531129298998) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529797) (lf 8855419035764380090414) (lf 7315529797) (lf 7315529797)) (node (lf 1117024664621465768) (lf 1004413780731969604) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10035389090458612408334) (lf 3342675) (lf 990902974870536240) (lf 10035389090458612408334)) (node (lf 95119165653132) (lf 963856087935844368) (lf 95119165653132) (lf 95119165653132)) (node (lf 102157552558725185994768402) (lf 138546787287112) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 134148204101727) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393365) (lf 3506559) (lf 8560226102284798001212) (lf 12416393365)) (node (lf 66524279136297) (lf 6346436649659320827928) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 1004413776973873164) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 891789699281633292) (lf 8255135803) (lf 8255135803))) (node (node (lf 778263) (lf 11275624488) (lf 1098999263142969436) (lf 778263)) (node (lf 614467) (lf 11274879016) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 990883183862710310) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 1044916484659019796) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11275534470) (lf 3408183) (lf 936842186350526506) (lf 11275534470)) (node (lf 15637749927) (lf 10939433032) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967755) (lf 123157785346106) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389500973) (lf 1004417079401119814) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 3490145) (lf 9002839868166017318962) (lf 1220629)) (node (lf 130853629149350) (lf 1080958476085461008) (lf 130853629149350) (lf 130853629149350)) (node (lf 46734814781461) (lf 9150548944137946316878) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 7674584201973245181964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550627475) (lf 102265520603152) (lf 936856481880997956) (lf 12550627475)) (node (lf 1531963) (lf 117657945423896) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983196) (lf 882786897200971796) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792889672658419772) (lf 1044912086612508684) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509830173) (lf 94568939421740) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 9297942734051098345516) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 93465736896554) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 765702103854563364) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3440913) (lf 1044925280483147812) (lf 155653)) (node (lf 1319069) (lf 981891932693938220) (lf 1319069) (lf 1319069)) (node (lf 98530627489893313900199942) (lf 11543412780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 107758515421232) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033385995) (lf 3211577) (lf 8560090984400371990570) (lf 5033385995)) (node (lf 1044936279962468516) (lf 138551552344136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131405532717255) (lf 688200) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 1044943972181205062) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980732527781374738436) (lf 3260771) (lf 7748515314347014651954) (lf 83418980732527781374738436)) (node (lf 26941189365777) (lf 12214255632) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 9150593980134220103758) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 6789149493632830849036) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 117660831105040) (lf 8560280149878373056580) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 963853888912949272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553499295962) (lf 1004413777510744084) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067245789) (lf 9002749779680795328532) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1204363) (lf 3375389) (lf 7674728330355460833316) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 963877534318641198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532530700077023300) (lf 1080958476085690412) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577781959) (lf 1004411580500721714) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020038157) (lf 3342661) (lf 936846584397054000) (lf 3020038157)) (node (lf 1417261) (lf 1008923977362178134) (lf 1417261) (lf 1417261)) (node (lf 44535523123217) (lf 119861129461846) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695761) (lf 945870277333106768) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691192343) (lf 3482023) (lf 846777892263657528) (lf 3691192343)) (node (lf 102816619585683) (lf 5637734416) (lf 102816619585683) (lf 102816619585683)) (node (lf 16644833494) (lf 9298167937122211463254) (lf 16644833494) (lf 16644833494)) (node (lf 113643749955258445950943288) (lf 990868890009862156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230805) (lf 783715955829489692) (lf 1098987168515063878) (lf 121506572230805)) (node (lf 68723570860061) (lf 102265050841116) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695248) (lf 1004406082002976804) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056863) (lf 7453313349478921994260) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1613957) (lf 3309861) (lf 6936741474914936373286) (lf 1613957)) (node (lf 100617059377319) (lf 15033720928) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436432453) (lf 11677532206) (lf 5436432453) (lf 5436432453)) (node (lf 136905372803303) (lf 122607895412792) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745222795) (lf 3490125) (lf 945863679390810160) (lf 11745222795)) (node (lf 59926672416781) (lf 702645106632753168) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034097870) (lf 1080966172667084858) (lf 15034097870) (lf 15034097870)) (node (lf 1153054011731804368) (lf 1099000918718709842) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10330428900450345598996) (lf 3375485) (lf 936849884811231288) (lf 10330428900450345598996)) (node (lf 135802102669479) (lf 1135024762163740688) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1004396184787566604) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018089) (lf 8560136003903971360780) (lf 17249018089) (lf 17249018089))) (node (node (lf 8117414157133615939724) (lf 963877533110681628) (lf 945870278205522000) (lf 8117414157133615939724)) (node (lf 516143) (lf 6715389554328785485864) (lf 516143) (lf 516143)) (node (lf 876647) (lf 1004400584578973734) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 8560199058696801173524) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 7674728331454972461094) (lf 11208351879)) (node (lf 57728185999399) (lf 927848738104918074) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628101) (lf 12214501430) (lf 7315628101) (lf 7315628101)) (node (lf 7181262891) (lf 990899676537126980) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422773267) (lf 3424599) (lf 114356457701424) (lf 3422773267)) (node (lf 26941189349415) (lf 92363808899088) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953375891) (lf 1008926169741606984) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 92369915805712) (lf 8117459212916736180292) (lf 1269787)) (node (lf 11511308765289750265880) (lf 774702703623634968) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718605853) (lf 990868890211549196) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 909804097791148044) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826977) (lf 783720904101576748) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 138549740404776) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1098969576328912934) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 6789149506826970382372) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 286727) (lf 3178773) (lf 9002812838871671652388) (lf 286727)) (node (lf 1843361) (lf 1116987276527599660) (lf 1843361) (lf 1843361)) (node (lf 127008023109831) (lf 131952938975276) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 122609103093808) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3391803) (lf 846770195682263082) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 1008919577168183374) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 16643981384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 1099000917913403462) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046451145187332) (lf 3211625) (lf 7674737345251296985138) (lf 10182981046451145187332)) (node (lf 62125695688721) (lf 688144) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104422856248573974) (lf 1008926169741606996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 765688905688498188) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 123158389325840) (lf 9003056050843736145988) (lf 33537050976269)) (node (lf 138001394393267) (lf 6420223628153316507676) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297944732) (lf 1004418175557320724) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719037) (lf 828743699055116308) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597587) (lf 3490077) (lf 7674737337554715590692) (lf 1597587)) (node (lf 125905692598437) (lf 1135014320159031342) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107553867) (lf 1008900880974118956) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 1004423675128807474) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 3260743) (lf 882806686598234160) (lf 774704907278172292)) (node (lf 59926672416811) (lf 1008926174237950042) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223433) (lf 123159932829786) (lf 6510223433) (lf 6510223433)) (node (lf 62129454063665) (lf 1044949469739343952) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 3277173) (lf 8117450199120411656248) (lf 10268893319)) (node (lf 1089973376620322978) (lf 131948912115728) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136354475983000) (lf 9150666044325327929434) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872528070710125199416) (lf 7674647252368028483596) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 103914654638229) (lf 10469531676) (lf 936859780415881290) (lf 103914654638229)) (node (lf 12685107373) (lf 117658213859356) (lf 12685107373) (lf 12685107373)) (node (lf 12987084341976450596896) (lf 1004411579561197604) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974959) (lf 9002839851673342902292) (lf 974959) (lf 974959)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 936839987327270950) (lf 11074183301)) (node (lf 100617059360903) (lf 16643981347) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738821) (lf 123156980039726) (lf 6241738821) (lf 6241738821)) (node (lf 132506789388457) (lf 909830485197799484) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892968591) (lf 3457359) (lf 1098986069003108400) (lf 13892968591)) (node (lf 59927477723149) (lf 963853888912556048) (lf 59927477723149) (lf 59927477723149)) (node (lf 16107962577) (lf 113255335444552) (lf 16107962577) (lf 16107962577)) (node (lf 7852679219) (lf 122610311331932) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416393367) (lf 3473789) (lf 1044936275868319800) (lf 12416393367)) (node (lf 828762948696850582) (lf 1117015860944044048) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675162) (lf 846753702135431180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 7674728317161321299980) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 1008913529384468508) (lf 9003056057440805912656) (lf 270359)) (node (lf 17181409464) (lf 8855211866882985787432) (lf 17181409464) (lf 17181409464)) (node (lf 1892581) (lf 891803992060379174) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 9002947938064399990804) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 8560226090190170095654) (lf 13356032135)) (node (lf 57728186064937) (lf 1008908582051905594) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249124504285802479628) (lf 136351656640566) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16846250155) (lf 107759388057668) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 3178845) (lf 1098993765584617520) (lf 12013707411)) (node (lf 91276186993368266130636814) (lf 11543085072) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1089988771729391762) (lf 1135039055815114824) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936103172250681428) (lf 6125057699778824273932) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6107144219) (lf 107214061027344) (lf 8117477227315245695044) (lf 6107144219)) (node (lf 16711622839) (lf 9297933715856727310360) (lf 16711622839) (lf 16711622839)) (node (lf 8389402717) (lf 76973062479884) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 8560226075896518934540) (lf 2072701) (lf 2072701))) (node (node (lf 1237135) (lf 819749701120606252) (lf 1237135) (lf 1237135)) (node (lf 5704818693) (lf 95669054717996) (lf 5704818693) (lf 5704818693)) (node (lf 1876069) (lf 1004410480452206634) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 747687705345048612) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 828752498637864996) (lf 1138821)) (node (lf 417827) (lf 11677319203) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 7600878308063751618604) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 122610311200816) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3277117) (lf 8560226092389193351210) (lf 11476885643)) (node (lf 102815948431499) (lf 1135020366734786638) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 123159127523406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 990902975072010314) (lf 16040943791) (lf 16040943791))) (node (node (lf 702645114753925252) (lf 3178861) (lf 8560226096787239862322) (lf 702645114753925252)) (node (lf 62125695639569) (lf 16107044880) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577650887) (lf 1117015860944044116) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 7674611223571009454092) (lf 16577880247) (lf 16577880247))) (node (node (lf 85835946946058649289785356) (lf 774708756306296856) (lf 7748569368537659473990) (lf 85835946946058649289785356)) (node (lf 846779546229620890) (lf 6715389547731715719196) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 778331) (lf 81371108990996) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 1044916484390125588) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 909817291930681380) (lf 2483134469)) (node (lf 1026913085091496068) (lf 13087752250) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291233317385788735498) (lf 8855446056262632734764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 882806688410271800) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774704907278172292) (lf 3424585) (lf 1044936275599491120) (lf 774704907278172292)) (node (lf 33538124898317) (lf 1135026963804553306) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223377) (lf 131956428636256) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991730552880) (lf 1099000918584492112) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429642899) (lf 3408249) (lf 7674737348549831868472) (lf 14429642899)) (node (lf 1499191) (lf 1008919572671741968) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 122610311200831) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130793) (lf 7231952416195958210572) (lf 16712130793) (lf 16712130793))) (node (node (lf 121508719763613) (lf 837759151358033948) (lf 945866979670638666) (lf 121508719763613)) (node (lf 139100906021037) (lf 136349911810076) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474257) (lf 1004418176631062564) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105591) (lf 7748515297854340235284) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 7231925408891845099558) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 837769597188259894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241738765) (lf 1008901980485648430) (lf 6241738765) (lf 6241738765)) (node (lf 9150666052579048063144) (lf 891820484734795844) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10035389081661512728588) (lf 3195219) (lf 1098987168514752560) (lf 10035389081661512728588)) (node (lf 103915460010125) (lf 783712100156669968) (lf 103915460010125) (lf 103915460010125)) (node (lf 63228026200147) (lf 119852807913544) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 127558314983528) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805780629) (lf 3383707) (lf 7674728343549600366652) (lf 10805780629)) (node (lf 1107986125593821334) (lf 85772107743256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817045) (lf 891789698409218060) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 9002893890470824935436) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 774711505823563816) (lf 9003056058540317540434) (lf 221199)) (node (lf 1597507) (lf 783718698971414568) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 936839988334166054) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 8560280123490093989908) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10201645188) (lf 3309875) (lf 9003056034351061729318) (lf 10201645188)) (node (lf 128104447402149) (lf 1135014320964337722) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465358) (lf 12482936890) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 909835982755938374) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 3408225) (lf 1099005860212703280) (lf 12013756563)) (node (lf 96218744414351) (lf 927836086473162768) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 8043744299713359953998) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 6936714439023520940044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 1597456) (lf 7748569367438147846212) (lf 10537361547)) (node (lf 16711622809) (lf 10201137176) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 747678908379611156) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 8560280119092047478796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1318945) (lf 94568939323436) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 8264925065921484406828) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258149) (lf 936842187357421610) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 6936741473815424745508) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 7674692301558441803812) (lf 1138823)) (node (lf 1466531) (lf 878301994572759086) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 8855274919476792344620) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 134148203733040) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 3178821) (lf 9003056036550084984874) (lf 15944059559947)) (node (lf 8633913991695816810658) (lf 123156241842260) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965263) (lf 15033172052) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 111057922941002) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85772108734596) (lf 3375473) (lf 9003001997752602951730) (lf 85772108734596)) (node (lf 63225878470707) (lf 102260219002896) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711950551) (lf 8855419057754612645974) (lf 16711950551) (lf 16711950551)) (node (lf 9150697582724241866934) (lf 846753699786522636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663780156267462668) (lf 927848735823216664) (lf 9002947965552190685254) (lf 85837127663780156267462668)) (node (lf 1126002723126591642) (lf 9297933718055750565916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035)) (node (lf 1153060609204125884) (lf 7748434233061047418900) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 1044925280752042020) (lf 4630814725)) (node (lf 56628540203047) (lf 14362894422) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 9298239971626505338924) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751488355205487820872) (lf 936849883938816056) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3154255887) (lf 3195211) (lf 103361341259824) (lf 3154255887)) (node (lf 26941055082509) (lf 1117015865977405536) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 138554572243056) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153054011731804368) (lf 1044957723190165586) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1253401) (lf 3506553) (lf 8117477220718175928376) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 131948912214032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 1004392886252634124) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018101) (lf 8560117989505461846028) (lf 17249018101) (lf 17249018101))) (node (node (lf 121508719730829) (lf 927831143905607708) (lf 9003002010946742485066) (lf 121508719730829)) (node (lf 16980091037) (lf 8043708243428550230044) (lf 16980091037) (lf 16980091037)) (node (lf 9445746397716005126304) (lf 90167202013220) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2056431) (lf 7674737328758622568468) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1171591) (lf 3309867) (lf 7674674288259443916838) (lf 1171591)) (node (lf 31338833174565) (lf 1080963977066709046) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436383245) (lf 8855446057362144362542) (lf 5436383245) (lf 5436383245)) (node (lf 1117024664621449384) (lf 936856481008582724) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10035389090458612408332) (lf 3391829) (lf 111057922768944) (lf 10035389090458612408332)) (node (lf 103365704237196) (lf 1008892084880637968) (lf 103365704237196) (lf 103365704237196)) (node (lf 102158438002440724053245970) (lf 981902372551442504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 134155384815724) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416458905) (lf 3539327) (lf 8560280145480326545468) (lf 12416458905)) (node (lf 66524279136281) (lf 92369177608216) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869909) (lf 936825693676232716) (lf 6241869909) (lf 6241869909)) (node (lf 16980599027) (lf 7674755338759085572108) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572614215221262) (lf 13087604776) (lf 1099005860212736104) (lf 86441664369572614215221262)) (node (lf 680003) (lf 11274977320) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1004423674323501094) (lf 1892515) (lf 1892515)) (node (lf 2105597) (lf 9003056024455457079316) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11275534468) (lf 3424567) (lf 1044928579018031146) (lf 11275534468)) (node (lf 12416524453) (lf 13086916680) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 131953878499386) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 945864779774967878) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 15944596496403) (lf 3514795) (lf 9002857882564526833714) (lf 15944596496403)) (node (lf 130853629149326) (lf 1116987273641295888) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327135158293) (lf 9298122896727891165262) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105330) (lf 8560027917512914272268) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14698111123) (lf 107214866432016) (lf 9002947964452679057476) (lf 14698111123)) (node (lf 33539064487979) (lf 123155503644696) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 1004410478975811604) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 9003056020057410568204) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214797329) (lf 107213927120940) (lf 2214797329) (lf 2214797329)) (node (lf 47834058006599) (lf 100067101294636) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 122606955888682) (lf 7852564549) (lf 7852564549)) (node (lf 3383707) (lf 9002776810074652622884) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3457297) (lf 90167201628196) (lf 286725)) (node (lf 15100813469) (lf 1008900885470511148) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 117659287601196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 122608700391472) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033517067) (lf 3277113) (lf 9002812842170206535722) (lf 5033517067)) (node (lf 1400875) (lf 113262784577614) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 14630469704) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 108858899685446) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981046451145187346) (lf 3309923) (lf 8117450195821876772914) (lf 10182981046451145187346)) (node (lf 62125695688749) (lf 12482723856) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262509879316) (lf 9298167932724164952142) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147479) (lf 7674593209172499939340) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 119857706909712) (lf 990899677409542212) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 8043708241229526974488) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135155868) (lf 936830092729516052) (lf 123160135155868) (lf 123160135155868)) (node (lf 139105067245757) (lf 747678905225494548) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335435) (lf 3391773) (lf 8560172045895129923620) (lf 1335435)) (node (lf 10773348921001831055364) (lf 981891932828155950) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477237857751474246) (lf 1116987273641525292) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16577781927) (lf 936846585403932722) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020136461) (lf 3162439) (lf 1044932977064558640) (lf 3020136461)) (node (lf 26941055131685) (lf 1080981571400237142) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 123159664394326) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 1004418179583852624) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838675991) (lf 3506545) (lf 7305793459875714990136) (lf 5838675991)) (node (lf 133603213631667) (lf 117653516124176) (lf 133603213631667) (lf 133603213631667)) (node (lf 15034138776) (lf 9150666042126304673878) (lf 15034138776) (lf 15034138776)) (node (lf 13872528070710259515448) (lf 1044912086343614476) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186381) (lf 878297595318222876) (lf 7748569370736682729546) (lf 103914386186381)) (node (lf 68723570745373) (lf 10469572636) (lf 68723570745373) (lf 68723570745373)) (node (lf 12986944728738600452128) (lf 882795693293994020) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007735) (lf 7674674278363839266836) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 801731996492890150) (lf 10000375941)) (node (lf 96218610196615) (lf 15033983072) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241787979) (lf 113261375242286) (lf 6241787979) (lf 6241787979)) (node (lf 132506789404841) (lf 1098979471933562936) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892706443) (lf 3359055) (lf 990899676335603760) (lf 13892706443)) (node (lf 33538124849165) (lf 756688302966505488) (lf 33538124849165) (lf 33538124849165)) (node (lf 16107839694) (lf 8265069188806141919290) (lf 16107839694) (lf 16107839694)) (node (lf 140753663492304) (lf 1044956066809110620) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1261038684137005078) (lf 3391869) (lf 8560280143281303289912) (lf 1261038684137005078)) (node (lf 100617327796375) (lf 1008926169741606928) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 122604942131212) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185273) (lf 846753703007846412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414155484147122316) (lf 981874339434151964) (lf 8560280156475442823248) (lf 8117414155484147122316)) (node (lf 12685090977) (lf 774711499716657192) (lf 12685090977) (lf 12685090977)) (node (lf 942183) (lf 1004403883113906214) (lf 942183) (lf 942183)) (node (lf 1153058960071049438) (lf 9002920916466635718676) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 8117450189224807006246) (lf 13355835527)) (node (lf 31339370061861) (lf 963872585778118714) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241689613) (lf 119858981978166) (lf 6241689613) (lf 6241689613)) (node (lf 16040943819) (lf 1004423676336767044) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570453523) (lf 3359067) (lf 1098992666072973360) (lf 5570453523)) (node (lf 26941189349391) (lf 1008898681950502928) (lf 26941189349391) (lf 26941189349391)) (node (lf 133605092909203) (lf 1080983764853276744) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306159701) (lf 8559955859918876213260) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1946378259) (lf 107213658325008) (lf 9002902928456405270596) (lf 1946378259)) (node (lf 1405189058262794264) (lf 7600833261072361553944) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6510321749) (lf 1004423672578670604) (lf 6510321749) (lf 6510321749)) (node (lf 16846250203) (lf 9002920912068589207564) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269911) (lf 878297596391964716) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 1008898681950765096) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1099000915765919782) (lf 1990819) (lf 1990819)) (node (lf 2105585) (lf 6936723459416915230756) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 7231952429390097743908) (lf 155659)) (node (lf 303139) (lf 1116999921515298860) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 136350985551916) (lf 118211393151111) (lf 118211393151111)) (node (lf 1099005867796758692) (lf 114354578513968) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13624254603) (lf 3506491) (lf 7674728333653995716650) (lf 13624254603)) (node (lf 102816082665643) (lf 1008919579315667022) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 16912449608) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 936859779543466058) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321931657363) (lf 3260777) (lf 9002902918560800620594) (lf 86321931657363)) (node (lf 26941055115281) (lf 14362001424) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134471) (lf 1080983764853276756) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 6789167508031340363788) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237020685) (lf 131952334995472) (lf 1098986069003436100) (lf 51129237020685)) (node (lf 103916399583387) (lf 92369446043676) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295900) (lf 990873288258060308) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224522429) (lf 882786895388868628) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 8560181053094384680996) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 12215148598) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7181295691) (lf 1135001672419541036) (lf 7181295691) (lf 7181295691)) (node (lf 66527500755017) (lf 97863783407666) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 85771370446980) (lf 3293511) (lf 891813885987192880) (lf 85771370446980)) (node (lf 33538124898341) (lf 1008926176385433690) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965257) (lf 131956025983066) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991999184976) (lf 114356457824336) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12282175639) (lf 3309941) (lf 8560172056890246201400) (lf 12282175639)) (node (lf 1089971177395601554) (lf 136347495497744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16644833432) (lf 9298239996915272777818) (lf 16644833432) (lf 16644833432)) (node (lf 136905775554793) (lf 8560090967907697573900) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506840682645) (lf 13087506460) (lf 9002947967751213940810) (lf 121506840682645)) (node (lf 12685107357) (lf 119857237147676) (lf 12685107357) (lf 12685107357)) (node (lf 15101305041) (lf 909817291058266148) (lf 15101305041) (lf 15101305041)) (node (lf 974943) (lf 7305793440084505690132) (lf 974943) (lf 974943)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 1044926379994775590) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 16643981379) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315480645) (lf 131953073193006) (lf 7315480645) (lf 7315480645)) (node (lf 136904835899561) (lf 936852082962071612) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927837190347636870) (lf 3490127) (lf 936857579513495600) (lf 927837190347636870)) (node (lf 103915460059301) (lf 981868287690473488) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 963883575726948424) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1098999263142862940) (lf 7718199347) (lf 7718199347))) (node (node (lf 1253527) (lf 3506557) (lf 9003056044246666379320) (lf 1253527)) (node (lf 1107986675685277862) (lf 1135030259721961488) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029609626) (lf 1004406080392364044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 8117450174931155845132) (lf 8389615731) (lf 8389615731))) (node (node (lf 270351) (lf 1080971123422527516) (lf 1098992666073202768) (lf 270351)) (node (lf 140750106329248) (lf 9150359772062875484200) (lf 140750106329248) (lf 140750106329248)) (node (lf 1925349) (lf 1004411579695415334) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 8117513229723985657876) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11342651527) (lf 3162419) (lf 936839989206581286) (lf 11342651527)) (node (lf 10920940896786848227366) (lf 1008913531397734458) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12249124504285802430476) (lf 138550679928886) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 15772246187) (lf 122608700719172) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 3342685) (lf 120953527566384) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 819749693805658128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089990970752647314) (lf 963883575726997582) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724918087124272316500) (lf 6272631652368769122316) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107389979) (lf 286736) (lf 8560199085085080240196) (lf 6107389979)) (node (lf 136901614297241) (lf 95667712540696) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321693) (lf 122604942622732) (lf 6510321693) (lf 6510321693)) (node (lf 68727732084845) (lf 936825695555420172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826967) (lf 878301994438541356) (lf 1826967) (lf 1826967)) (node (lf 97926681115941660810297348) (lf 6715398563727063498796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 891806191083634730) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 9002758795676143108132) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 9002839860469435924516) (lf 1204357)) (node (lf 1351843) (lf 11678277678) (lf 1351843) (lf 1351843)) (node (lf 1035941177349128326) (lf 819749695819005996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 127550328922160) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3326269) (lf 936842188229836842) (lf 13624369291)) (node (lf 129205167038635) (lf 1135020368882270286) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 131955220676686) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 1004423676739420234) (lf 16040911055) (lf 16040911055))) (node (node (lf 85772108734610) (lf 3244397) (lf 9002947954557074407474) (lf 85772108734610)) (node (lf 11216124826914795126824) (lf 16643981328) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430036119) (lf 1135030259721961556) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 765688909715030028) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127537679366701088780) (lf 878296495538143256) (lf 8117504250012521594950) (lf 85837127537679366701088780)) (node (lf 1126003273486450858) (lf 774704902646890524) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778327) (lf 122605479493652) (lf 778327) (lf 778327)) (node (lf 9445872513900345000124) (lf 81371108605972) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 8560226089090658467876) (lf 4630618117)) (node (lf 1026915284114751620) (lf 13826023502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314800843) (lf 9150593961442522431532) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 1004410481391730744) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 94568470126724) (lf 3457353) (lf 101162317971504) (lf 94568470126724)) (node (lf 59927477723179) (lf 1135026965952036954) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965201) (lf 136354475212896) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 990907373118521426) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12282159239) (lf 3424633) (lf 8560181064089500958776) (lf 12282159239)) (node (lf 31339772796967) (lf 117653516222480) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 666609717040283660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 7453313345080875483148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386137229) (lf 878304192388087836) (lf 9002956974950468698186) (lf 103914386137229)) (node (lf 139100906021021) (lf 138548935098396) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890896033) (lf 990882084351082532) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105583) (lf 8117450179329202356244) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617434119) (lf 3195179) (lf 8560090982201348735014) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 878304194132918326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480589) (lf 1080959575597318190) (lf 7315480589) (lf 7315480589)) (node (lf 1080992019110461608) (lf 1004411581708681284) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10035389090457605750796) (lf 3277139) (lf 936859778536783920) (lf 10035389090457605750796)) (node (lf 846771849111306380) (lf 10469212176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 63228026216531) (lf 123151745450056) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 1099005860212703327) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393365) (lf 3408255) (lf 8560172059089269456956) (lf 12416393365)) (node (lf 1515577) (lf 702645109585575960) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 1004411577950584844) (lf 6510321755) (lf 6510321755)) (node (lf 8255332411) (lf 7674737324360576057356) (lf 8255332411) (lf 8255332411))) (node (node (lf 778267) (lf 878296496611885096) (lf 1098993765584830546) (lf 778267)) (node (lf 565315) (lf 8855220874082240544808) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1004417077253636134) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 990873289130475540) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11275387012) (lf 3326259) (lf 1098969576329019430) (lf 11275387012)) (node (lf 12416524455) (lf 113260637044808) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929432590) (lf 117660227125306) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 1004413780866187334) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161240211) (lf 3440993) (lf 134148204101680) (lf 14161240211)) (node (lf 131403384971431) (lf 94563637493776) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 8265105228598277226574) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 7231862344203410636812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550643867) (lf 100066497314832) (lf 8117504248913009967172) (lf 12550643867)) (node (lf 136901614182553) (lf 113259898847256) (lf 136901614182553) (lf 136901614182553)) (node (lf 68725718556701) (lf 1004393986301149204) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 990868891083964428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830105) (lf 107213927022636) (lf 2214830105) (lf 2214830105)) (node (lf 125357547602052) (lf 8855220876281263800364) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852630117) (lf 1004423674591936554) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 7674611236765148987428) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8560136017098110894116) (lf 1204359)) (node (lf 1351717) (lf 878304193596047406) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 9150422824656682041388) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 134148203995184) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559941) (lf 3195205) (lf 1098971775352274986) (lf 15944059559941)) (node (lf 8633859947400709554314) (lf 123158389325908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465169) (lf 16107044948) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 122609103372362) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3408241) (lf 1044932977333436466) (lf 1237015)) (node (lf 11289668611578869858322) (lf 1080966172666970128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101255833) (lf 9150566962934502342742) (lf 15101255833) (lf 15101255833)) (node (lf 2039929) (lf 882782497342357516) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 1135014318682636312) (lf 9003002008747719229510) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 95667980976156) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1004393987374891044) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 8560090972305744085012) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1155205) (lf 3195173) (lf 9003056033251550101540) (lf 1155205)) (node (lf 88859811120685952419553314) (lf 14630469667) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053955576127045770) (lf 9298276000423524368428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751488355205487820840) (lf 1004417078461595704) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301739535) (lf 3244363) (lf 891820483057057840) (lf 5301739535)) (node (lf 59926672416805) (lf 1135030262339436640) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192721) (lf 138555109113976) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 115455969452114) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 31337759301653) (lf 3539321) (lf 909828287046959160) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 981902372551442448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 747674510333100044) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 828739304498331660) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6936696433977169445004) (lf 927848736091652124) (lf 1044946171472969802) (lf 6936696433977169445004)) (node (lf 1135011022429847708) (lf 1008892084881096732) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 843877) (lf 122606553235492) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 8560181044298291658772) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1237127) (lf 3326251) (lf 8560118003799113007142) (lf 1237127)) (node (lf 57727112241189) (lf 1135014320695902262) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315628113) (lf 102266795671606) (lf 7315628113) (lf 7315628113)) (node (lf 1925227) (lf 1004417079266902084) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3424597) (lf 945870276460675120) (lf 1204243)) (node (lf 846771849111306380) (lf 1116978477548142608) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102158438020455122562727954) (lf 1008923970718318664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 6051198665889813790732) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319065) (lf 89620398407696) (lf 1044938474891575356) (lf 1319065)) (node (lf 66524279021593) (lf 6420241640352802766872) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605909) (lf 936825694683004940) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 7748542315054057996300) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 878304193193394216) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 123156577386536) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1044926379995160614) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 1098959680724369428) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1138699) (lf 3506487) (lf 93465736511530) (lf 1138699)) (node (lf 128105521160357) (lf 119859854393416) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967751) (lf 136351925076026) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1004418178912763974) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 3539297) (lf 7305793456577180106802) (lf 15944596496389)) (node (lf 130853629116558) (lf 1135001672419213328) (lf 130853629116558) (lf 130853629116558)) (node (lf 64327672045637) (lf 9150566958536455831630) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498596) (lf 738667311950757900) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12550627467) (lf 10939334672) (lf 8117513256112264724548) (lf 12550627467)) (node (lf 32439015923739) (lf 131951596797976) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 891794096455729172) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672121417788) (lf 1098955282677858316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830169) (lf 963864889196724268) (lf 6509830169) (lf 6509830169)) (node (lf 47834057990151) (lf 102266124582956) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1098971775352168490) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 828752495148138532) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p33392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c1295325825e0d42276c3e509d94c8e0b58198a64313f48bf531f8a0a13f48c048e38fa6165c29b84d111ce23a44aa894911e6238c2d481cd0a154c763e9856b26164c6e0fd88ff033220be44d882e8a6f05bc3ad84d10a6d4c663b183968b5b164c2d653178b3e166c29253158c3e1962989c68d0d1617aa988c12f06994c3e2c987d30b521c8c986c8f7126f24e449b530b8b2607ec2b585a8a61301840208072a60f113c2348f66a60b3f648c484fb23a54c0e1eb803b02124aa41f744ed8dc213b2980c7d90f2936766ce8ec509f639ca876d0cd1f3213ec87644ed81f213b297fc7d924be4ba42f552fd87c619bc2f552fb8bb6008c12a52f980864bde0308072a5eb198c04085cb0516242442fc89910bd4bce07784eea5e3006c0118072a5df167c2cd8528a5db018412a52eb8b3a167c27452e98c4e188c3e34321842a0c82778c2c3059a3bc2973c7630731497e3ec925ea5cb1f741e752e387ca13b2970c04102b201e296fc3e10c3a105a96ed16722e611cc8be42f1817a0bc296dc76307354b660bb81c4a5af19bc04c82a0a5ab08141e54237842e182c11b52d1a5a24b4c78882ad1e8d4b4e8ef82a91e2d4b467868f1d056e3ca28f6c2c123d94b3e2f98642a59b0bec965c6990d2a17aa964c21301020a32963c7e907a54a7e65d8cb1253e32fa7b0cf61258e3d3c2278f76a58f3d84963844d1ea54b1e2298f619eca3d842328f4aa58b118422e844b22d94b0e0268112a5831f343be52bf8da61b5c1ce52bd88aa11448c352bb8426021c14652b9842e0b5495648a391e2228a95bc60d00a208d295ac0e3007213f491892b3a4520422409c8f110254ac6024822e91af17fc10788d711a6246c4a088431256089c957c35f0ddd4ab60248236a5571e4437e52a9914a205644c88148ed7175c2ec876aa3ef18a48fb52a78fd208341e752a58fba1e62951c7e9041a0f42950c685078a0c3405e82eea53f1f343a986750ac21dfc359929d928e252448f529b877a1f741e852998d0a19dc35952978b261f5425f85aa901b21bc4065295a4f21f5c3e3529387c216842cf841a8e6f1cdc3a387c6a523021c145528f85220a4c220486f928221ba946c217009a08d2815d02b0bfe17ec8c7502ba05217dc815528ba51645ec2fe91cea51717dc2fc917ca51303e4278433d87860cf2943c607016d4a161f08067019a106a194c02f02660ca41a85283811e10f2940c17902ea10f293fc59f027200bc0b981f290c32554430527d8b2616ac0cb927b91ea209e4a48826a4f31d7c3ae85ea8467199c34e40b7842e08ca059c0b3002a02da129c21904a549de047843ea3ef08648fb5275a1ca113c86b52738fc60db41e95271a4de45ec9359168a4df49bc228844f1edd49be8d684691eb949b60ea80d8a4d7115c2278f4ca4d31a1418586b4892316840668490a4cf023c2205265a4ca45ec2338f6ea4cb11942358f4c9ed73dac8e4846922ed23ee47e88faa4c70eec3ca52618eb605bc1c2525f8d161f1a92ec20d07a5496e37080f9065d072636885eb0e1a1bfa0e3c1c703be072292cc50501c2042a92bc5f5044d495630b805b0811494e34886c2a4a3083c927c2c904514936107883d044d492e0de80b4a4931f643c952478fda2272922c5d30b9a105a921c20f006a0b2c1145241871e07ca48bc931122d48fe0d880aca47b1dd4378523b8e3604ec1a843f5805200541fa523982a648de0a481f2a46b1b7c3b48330a46713f4071810aa46317fc114522f83f607742d4883112aa23ca916c3dd0d96038c26f522b821648a642188119236204239dc72f0e761f1a913c1270e0e051c912c72b2447207c47e893ca4431a3c361521f83c6078417f87c106a5487634882fea4371d842a6411d8c0e08c208bc11d002e045a03ec08d015901ee03e801300f5486639a87458e8a1f1a363c3e324311b0636087b70d8d48663378099087d03a607580e903e5485e10b8271045d485643789411255124634d8490a4271a6c17f479d8b421a6c24a479b8f361ecc3ce51eb843a47aa428c5a109211fe63fc8850a423213c457c8f1115d22ee3d886b512a6255448e48a7928222ea3f6c7ed114d001e00380010c2a09021fbc3df07ed21564a08854917b22a445e520f88a6431a906c13103e51fd63fa88d6921b190c3f8c7f1121921ce3fa887291531fc445443f387be0fca905c3df0c1a0fd2425c94310950fde30483f6a4130f7c30283f4a40f212c4a18856a3ff47fc77b86051df921264a0884890e30f7c1fa485990e224c442c5205842e08da901c6150c854806077811aa3ff181c3068f50a3fb07fc2c984b50b5603748fdc8f9100f24944034139826a04e40174133826e04cc017412d825a04ac01751f98ec205e42a651f780da09528fac3af23e708141e847fd911625544a247fb8d0a12cc3ea8595017a08042d588f311f21ff43fd88e7100e248c29c80d908ae1aca381c0ed065d1bf638185d10df947c68f78f0d059641fa8f7c2bf057a0a9c78b4ff19de2401c15c8ff0a3db0b14155908ca3d703b436b832ea3d305d40bc8440a3cf479c89f84692251479e22b8451226108961078224a3cb478c59a8ce9096a2cb259ac4ad0962126459a51e3895e12cc24e8cd080d31ee4032c06500d207ca1fcc04b07f14786023811aa3bf0b3416182b71e19) (ReplayFast.packedGroup 6 0x1aca48ec75512b61a14144891d10c2222c9c182ee918b04040cc46b7918a1adc1de8bb48f470e1c14382fc8d6f2f8c65d938b191a18e425783bb181e19e405386b1124e202458b81f901b91ac635b87a30d6123165f18cbb191a18e4257839f197e1f3433a93a10d6e249c48f88c5125a4e8c5da8ca1196e15b43bf8755075e31fa650cc8d17c632ec2578639197e4e8433a87cd0d6e249c462891f125a4e8c5da839f19421dfc3d4939f253d32862b98ca0a74732ec65f86750f9a12bc1cf85790efe1d5463f83ad181e029c23783e919414e8618a8b16a73f15fc877539d808608d29cdd297273349ec0cd53978c0619629cac16b03354e4e22d8f1ea723066c93d85aaa71f1a0c1fe8476a71b010c9ad538b86220eec6075389904e20629c3d3790b594e160a781f2a70707541c35381a6aa01da9bfc16307a54df624b9372a6f701ec9b79352a6f323ec4935377a5ea036a9bac69b05f94dce05180dca6e30a1c04d82daa6df058c03d536d85aa4ac29b5c60507e120ae403882aa6d31fd4450529da53a1dfa9b3c92d120d4d969a793638efe4d8649688f4a6bf4a5c9aed1fb01b54d6e3038234a6b342dc85684691e354d5e3fb88f2a6ab017402f81f2906f004441b535384120f4a9a8c1dd12094bfe06c86b325eb202c49452d3803a01ca95ec5fd26694ad648d85caa5331a3c3625291808608ba947c7cf24fb15c49a74f8f89f23e3a83ecf2721e60ae483e526b896a16aa932c9230d65497e34882fa9123224447f525981f21b8419852579036051a926c77d0bee1dfa91fc21925fd48c62fe924ca45f084c97a4f6b8b2648ba3fdc5570ff5238e38388e29de307ec93e495d85824b4a2d4c7d30b51256e3e6929892b349947b545378b2a14da4abc457257925563af925e92a70b2477842f1878a0bc24a4c20f2569251e332929092871f9c361494187c64a3a49cc7e524b924c601c9230924b083c92b48fd889249aa478c03f247d233e01d9258913700fc03b431f842a0c7a110c20f04410bbe1e282ee851b084c146428b84260a2a21ac3db086916ae2c985aa88070f64201440987b2102219fc3c3067d090e1088242847f084411f424184220902176c3c505d90bce1e282f2844f083c1134223841e088a114c20f04510c8e10a832289bb0f7426e440587b21012203c3d9080d102e1ec840a89b30f7426c44e187ba138226dc3dd09b514e62ca853888eb166423a4831913620c2448c89b1121220644d88809043226c410480b9136202a0eec8fd03b920b647e882c918b23f446248b991fa233a404c8fd1011226647e88b8903f23f440f4171913205c244bc899112d211e44c884690ef226443b401191e200423ffc8f10ffd236647888d89247249449148cd924a233245bc925116d2196492886491bf24e446f48e59272239245ac939116924b64a4894691d3252447448dd92922372461c949118522364a4888c9207255448147f792aa1fda473c95511cd231e4aa88c691172554445487992aa21e248dc91b1259225648d8894910f246c44348bf926222fa436c93110d922164a1888490d7250c435483b928220ea3f5c9410fd5234e4a088d28f6325643d8490992ba1ec2483c9570f6124164ad87b09207254c3d845cb920a172a480c9030b9520ee48085ca907324242e54837920e172a0eec83903b920d641b81dc906320ec0ee4823906a07723fbc83103b905c6411817080231fdc00847f38fe600423f7c7ef00211fae3f58010a49f083c2fb924e809f013c438438387820e0a1c2c3c107090e1e1e083868a17165c285450d8b2e143223bc59908ed137e1ee84dea69f164c2d445a58b2616922d3c5930b4d486e2ce921aa69b09cc97c52c7841a4b1a976c21925d94bf610d92fca5e70f9497952ad842e4ab2958c21725614a5e1009296a577199495d528187c64a02941c3e325054a263709288a4cf0f8c93352438bf6490a922c063248948d610e9234a4c30f04930411d842e047293bc3e324ed49561ec9254a697012c43851f98b0247e290bc04d242d4cae02783f2846b085c11a422f842e08ba118c217046112562d084948537086c14d429f84360a7a14ec21b05390fe61f183f88a9316742a443f187be0fc2221c3e3088510f61f1843c88770f8c21d4703843a1c0a247c5a1091d12362d0848c8927168424944e987ca13a212ac21904a9094610c825084af086412b42a184360a82195c21d06550cbe10e832e89e30f9427844eb87ca13aa127c219049d10661f084188a37167c28d4333843a0cca196c21d06590cc610e83308547086c151441b87c2106a20bc3e1082d104e1f08412882b0f8420a443f87c610fa220c3e3088113be1f284ee8aa316742a8454d8b3a15322a5c59d0a95153e2ce854ea3d30f8c8f445bd8b3616f297dc3e126554bae1f292eaa5af086c96b45e98bd24bea95bc217256d4a6e102929aa4b7087492d5209809648229a4c04f07ed4d1e0808ca0a68b05149a1c8f7103724e440d53418d220bf299fc2f9019201ca419c83303b94cf601d83eea677042c954d2a907dd4ce62ec86fa90a724e4429487d927221f299bc6910d7d4cd6377933387de228c497533181c24c0a997c20907a14cb6409892e8c4f189c30f874aa65701b4314841aa6530324062802e87df0f5c1f740b78036174c05b53278bb6)) (q (ReplayFast.packedGroup 6 0x5a49518cb70b260f040b583a50fee32fc9f887dd17020f34092836918d932369f7828f079a0b5c13882f88fe72ed40b492a3196e1f549d887f3013615bc94b88f9100e03640ea80bf1de232649368cbf27e24d1c5c047f384de2ed40518f22832705a49518cb7276209bc05e830d0326026c06c880711f24a5c9f98cbf0fba4fb20c9c30d21763c8c6468193252d048e192802e8243048c090832110e61fca9f2c16b27c905ce0b98175005d501e13b82fea7cb0e949f25405824a051a0e2c1790389232647488c8a5b705dc96d426f82d24a8c13754039e4a3c7c2268f2084df09bc0b493fd0999500621693ff8d1211d236dc6db0f8d4ff610293fb8fce0f429fcc68905dd4fde10292d8a7eb190c9f4c7f1107d4efe3db82fea76305a410092a3196d4bfe0318074a3fb47f42338455218147f6863845121b53236479886125420a1c16e4941817a1a1497f426f84de05a4951426fa3fa4fa45f18bb5196e15bc58b80a303f205a43f383d1079a078c0f2820906ae0de49fa8c510d22487417e8239068a1f1c137830f181e4efc63f8805197e1d844a093370c5a323426284950b4e0fec429c8f7116a109a402c1f927e61ade1d293b084df037440288530d6e09ba9fac30901ba201c47c85a6a3fb4fa45f18bb5196e15bc58b80a302d232ec26483150faa49b48fe8cbf27e22e029f4ccb7099a2ed458b81690fce0f441e681e327d2314490e8279266d4fa63f393cf170205a41e6836918da04941e1835707a2077c2b780bd27d232fc9fa816d02d632c463f876125ce4b6c980925b0dae154437f86c708f6193435f53f58b2607e43fb88f30b4d4fa663681250f9e4f2a936c56f252e23e4491880711ea209c479888b10c21f54051867524da0c4c1868c0f18a2033434d93bf18fe0e949f4526d83f249b406c86b3074e0e9405c80bd0cfe303c63f93bf18a14fce2b887cf0b554fc63ee932ea7df0a3c3d987b7073607a49df53ed82d2154c2ad87990ec232c29f5d3bf0f7a0e6a9f4c57102d6328404d81691052303c16e8287254231441478c7f27cf05ac9f2c755070d4f8e2a8925b073141ee3f285bc9e2b3fdc83d82bd1e2948362cf920ca7831d540ff93a882d32c5c9d98168a53f1f9c3624169962e05a494f46b78c5a4cda0b4c169040e495c3f283bd077232fc60786b70b7a06f433d80a51edd1ade35b92570fca4f3c5c0893906d231b409281fd02d20ee46078357014a4f0294fcb17253e32da088c8b711f1043e088810f005d4f3606684c4a7570a241c3529f840205a41cf83bd07720ebc9d58cbea4af32ec94f92568a1b23942865257962e32ec0b493e302d24f3410386b70fd20ee460780a5279e0f4c5c0835706d207f4636812524ae03729f1c3130772303a9efc7e9279d1e8e05c81d50f454f3665d8169196e4f341de8cbf196e32ec33a856d0faa05a41cf83af18fe1d543bf894f11f616929e5c201279316b49a18146a6c71f549b19296a6fb10ac23a525381424f2a526c2f905fe1a541504169962e4ecc0b493df196e1f6c5da8a4d181e2c5c05086b726fa32ec9f1830518a24f2492953e3a6fa32ec0b493df196e1f6c5da8a4d181e2c5c05086b701663c8c9e4d3cf258e2e041ab836927920494636537d82d24f7c65b8bb5149a303c58b80a10d6e0c4c0598f230fb607e49e792c717020d5c1b48c6d024a495c9be53e1903620129efcb17096a05a458b8bb5149a303c05081f9073e15bc1d88c7f27bb05ac0cd93db904e23d42d353d9844e4f5e42388a4a7ab03749e9d1fb0b594f2e18980bd0512036495093bd90c220029cdc75b085a14e2935c13306a5293e0618476949b0eec0b448298ae24ef20b4ccbf176a20a465b926b181e4f2c65d87e72736303c2b887cf03f60e7c5278a4d0b5623d441388c3125a029c33d846f033e1e0c01d85fd02d14f463b48550a79f08241b883d2a79b12e464653cb873e15c458b93bd83f612fc18980a1252e328447c81d5100e0362935cbb5197e20a465b8b170ae21f3c0fd839f075a31fc93593b182d615c40fd88f5104e028c0cd4829a76232fc5da86b7277a20a460780a70cf624e41ab837106d22e046368125162e02cc7b793c983ee4f069e09257a4ae20129e3c2830d8120a69de8bb5197e15e441453c5808e02ba9e1c43f24e120a635b839f12720eb41ab837106d231fc5c08c6d02d607dc0928b170146066c92b8828a783130464c80bf01a94ef63f493bca77f0a3c17e53bd997e32ec33a93bd176a303c0538b1701660c4c79453bd997e2ed433a87cd0af21adc1cf820d07a60eb41ab837106d231fc5c08c6d0eaa07dc092877f24ae252a9ddc8292773206c0a253b78efe4ed64178950a76712c464653b18d6e4a7c65d87e5092e24e4646849919321a3c14186c48e9f0b2c78a446d85460b6a200c12f06a505a63e781fb0ae216ac47a892d1186209c47988c7014e19ec9d4846f0336067c23687830f521d443a9874f03aa059c0b485050dde24ac453883b0fd610d42008476a75f018412953ad853e0e729d5cc0f18fe1d549d4c7cf0ada19ec9d3d3630b5549b6936819a8d6f1adc9bdc7e726f54e9601f83f2a747187c12953a1840e160c2de539fa4a631429cdc497191a12649108c98a71705e42a753878d0611d29c1c62908314a7e2578c8c994307ec9cd491fa70e) (ReplayFast.packedGroup 6 0x1caaa85c025016154262ff86cd044e0c84437883caa0f1d0c955550581ce1b3c26f5503a9562412a80c00f064553fe191887710712036070803b0212203419054fd8ff22292a7dc61d293553e601d810aa9ef212412054a7807e529aa7ac017004a02baa79c4fd247b1b2c91e54f185ca0c5aa77c7210ddd53b60ac807aa9d7058c03a54e9908e2492a73c2cb0449538e30994e2a9cb1fb420354e3884253863568640a9bf184c32054dd80c2533aa6dc6d525c553660718108a9af1b0c32954d58bbe0a8aa69c7410ca553462d784c8a99f01040ac8074a99b049ca1994cba4460512a64c53b09d14cc62829330a98f00f4a5e8226a98b1d2ca61c72102d153062ef86faa97f4fa431f54bd907e1fc4a4049419282089aa5dc1bd05b152e62d784cca96f1c7c37f54b58cde026415154b38d4e1902a58c66310754a36138928ca95f005c43854ad8bae10fa3fdc16f0eb61feaa55c59901860772a43c0e1290d2cd646c884496472c8c59a8cd1093e2caaa54c62900da095aa53c075294b007405754a38eda163aa50c4790d8d527e3098402a93b14ec933549b8a1e52660318418a92f1a9c33e54958b5e149aa49d2b304515246304934aa91f1b5437c520b80a2482a957c6cd01c2523c190887510de204c49592af0211523e1ac835b291b042499686eea9171b5c1965477a8ee089aa44c6030dfd47860dc91e0a90f04249148924a90b00e4a41c1092452089aa40c41f0c264b3aa3fc6cf01ce1372a3ec0ef023151ee30483f0a8f308a4a3bc6ef1236210aa3ac5d1002e08d2a39c6cd0ddd51c636a92f2a8df010c3058234a8db018412754178d0a505aa35c3c10eaa240a9ebd3d7044951a610d821905f5139e273851aa8cf1f9c9e746df8fbe194435f46db8dbe1b6a3bfc7550efd51962d784c4844300e411047fb861a1feaa31c0a303f2066a9ffc0c327fd51863da87c10d7d504610080bf282216b2a2fc209079551760c187690a99502e3e7940aa8b705ac3aa8384a76708349d9545987720f425dac20109522ed2a2bc201097616b2a26c37328994f9e1d3828927cd51561d383a51839514e2b8819aa6eb15e49ba5451908e20e2a27c60107dd51363f183d2a6eb0e949ba544b8b5a511c44088fea89307ec0b6855b27334e649a7543186ba50c2a23c35d024a1c2419f5445a88a0b2c1629004a88b3c9c15f8efca887510c78d82bf1de5510e16582c51ffd510679f82bd202950fe81e90f3057a3deaa1ed2d70436154404a817d05421784017543b87821d543418902a87304ec28d54378ea64e9aa1ac1ff028d50ce3838726a8630494a1551bb9ec2255c8b68469237503ce07b80f303e550be31c842696b315b42b78b58a85b15b42b7856717814b4e00a92d2a8571f4c9e4c1ff279150a61b48938a84f05dc0f954258afe16f2a11c1770735508634d80cd0925507e8008f1d056241e29f5c12927d54b6e1db92da9647126c25a84ad164550760bb92e68cbb1b5c37f43878eb60e1a137c1f90f9a028c137465b8cb6173432e53d3814607e425a93f3277747ec06c53b984024f4c06d5357807e02b2411c593024e4d5c2d6419582d60f040fc93bb032a03449dc8822a7df1a6c9f7541b8cda0a82a0cc4c70b79505e18686b2a46b1eec91a8350a6c315a49b05415808201d2a09d35500e9504623a940f919a23e2a06c5690eaa4d869609361252d502e9a793610ef94e9e3e793a6849b0bfc123824d06f1502699482fea80f0f941f1854a8f4719fc3d153ef819a0bfa1c3c28925424e7c1c353ed83b2036a9f5c70b06794ede00f8112a6c74d8c0a35389824a051c0b5936291974e240ca450d8a1a232a468c83111a14ed60be81f2a7671fa42de53b18f661edc2a793a183d2214265fc36907a61ed43db8cbea73f2234431537582d61d549db819aa6c7206c411526582b6045a3d4c677062612fc3e7929726c623e43d49264a6e74ed43be5347808e02b2936c3c111161fdc1c2811f06360d4283dc1e90a9d32fe12282ff03da0d4a65dc81310b932de1d69346851f0a3c658c0cd26e92c5e008885c82d305a458b4ca1840e41ea64cc04126aa00ba039d35500e532369b0934e87e701141f94169a76605a263fc183073131b693a90c298a3173c2ef86fe82470a540914c0f8202065a5f1c8e911e92ed605f80d89703182c37f4941a7ae0fba137c6751281064e3ed93a082d32c5c0c98169040a0f443e493fd19764b541ab92a3196e09bc18a8be306d20dc46368b81024a4f2a137c16927fa32ec94d8cbf04de1fce33a90e483272c5c5da819302d232ec3f383d104122e040f281df079a4a8c65b8593276209bc3f988f711e621f4607939f118e0d5c3f38169078a02f41848be306d231b409287f702da05ac6588c7f0ed20e6418d925b067a154438287ad08561f1c23a868f1931303e9d88169254632dc3f387f311f2201c9b947f3a7e632fc9f685a683272ed458b826f0326303c050831301663c8a0c9c169254632dc3ea8bb52762064c62887f3062a2f8c646809b268e31fc0b5856f252e3284479926d074a076465f93f10fba2e041e6835727954d1e9f7828f07a2077c0f193ea991b0c545f1819318a205a49518cb72762323463f816b014615bc6509297074a23cc65f926d0fba02e405f83cd19321a6ca034c8da7de32340f183d0a4db))) (q (q (ReplayFast.packedGroup 6 0x18546bb86110b3e16843178d47082618ce6e7816304fa4be2317c5bf0b8e18ba318c6130c2a35dc2df85c70c5a079462d8d472aaa324c01e8dfd1d1a13e4317c62f266a0fbc31893d88c5f16fc2e3862f0c6651da73fcdcf04ee0184a934e3b80720422718c1b90b0d381e71292fb1b8937f62cf85a11bb24bec73f4d779aee3af26c2c26b044d35de6c2956b0c2655fc73f95951aee381c6fe80e30b7e166c2d0862d027a042440888a11c1a567c1f784c52b4938363dc87c328f63b22703c6130c2a13ec27e959f28f63a326fecdfd0072351a6fec6150c2618b40f280330076355cacf8d978c1a4d2a6c2c6150c2618440f787c306a256546bb8d971b9e361401c8d471bd309cc9764d978c224a4a6c2d5951d7a35dc0f787c306a2184c30a86110f7218b409e957f1b9e3894976825904e6351ca4393170e96554ca3d8e7f09f6567a6c0c59f0b4238ec97d8dc69aaf167c2d08d569afb09dc9764d739226211c1114d4f807a25026a3c59f0b42568a6a2c21305520b944a34c938e86056c9774c5b98b6365a218c59d0b4210c42178c929a7317d413494e098b7055c69c859d0b42316c2248ed51b1134be2ce85a1011e110a62dd2831b0907966978c5b0c161ee40f292b907a1316e6978ed918b534be0ab95951a71317610985ef2961316e3df87b91afa316cab4879898b735f40ab8d2f2ace316caab87c50f7e07c43dc81eb05aa06dc95c936d242e0bfc1df85cf0ba24f3c1b492c30e0600949d64c5b9ad61f140f887b90b3616746b38d6f0ee61ddc6b98d4f0c165594167928d05fa351435f8d471a820b943538c5b0ab23172697cd7d02ae35ac3e287b903ca1afc6f48e071a5e36046fe8d669a5f1ee40f2859d1a5e1a9c6b78dfd85aa0f426c0ce071bfa1a9c6b795892aaa36026fec59b1bf9381e2ce85a11a8e386c70a8453250638326f4cde92acd37f62ab8d329bd3013413e822e9b033a7c2998ec09afb36446cb81571a7216742d0928308a636120abcd8102ae5654ab884691af935e641789088fff1c7c0ac92ee82af56546cb40a98d961bba027cd811ad637a40278d9702ae02a4abe8ec082af167c2d086150c2656a2054c1572af61ffc2fa820f0b3a1684054865f0875055eabd87ff006a17d441e822504b209ac12f8e451bc6055c98440a987ba215441d92c90d9e1b2c1bd8e312b223b72027c0a91af23604054859d0b4210ec2e78469009e381a6f4cd812af602a46f447ff85960ac46fe40a99b0202a4ab887ff1d9a119c73747ff88d211ac73340a98f8a1ee435f8d6b2b66210448b88450ffe0af401a85f50b3616742d0843d0b0e161421d807f030a1db432f80a901a61324a4b8eb09b0356546c055b3806a17d415e8269044956c62618e5eab5f11ccac255ad8376161aad5c5f5044956a674492fb1bc5569e0dd859b0b3a55caad2c41f084655fc73d55a38c2a184c6cf92fb1b5936066c08d84ab43166c2cf958782c614b26c0ced51b0106fe2cd859d2b0e06fa6c0c44b1b1135de2cf85a10c2a184c6bb92fb1b0123464688474ab3f167c2d086150c26372c97d8e56ab3b09a4703559b8082055c97bc27725ed3a362cf85a11bce4bec74655598b3e1674aac5599aaaa3ae2acbc0530b3e168420a55958b36167cac9c1590a4d4de69bc86b2ab231b5cac7c0ed0661563613e939caa331804a8c558b80864812ac4c59d0b424a0a0dfd4910b3607940f5859d269206faac3c7910b09561602d8617080d560e365932d24653b563e287b90b36168435f84c29d7b166c2cf85269d374c343954e6b8d9a1bc26b5cd6b1d363b5475e844f1cd5560616a92aca527018c9494ebd8f7e1ee42cd859d28f63af42c28587077a1e5276cc7bf0f72166c2ce85850b0e06f43ca4ec98e964c5a75ed4af1d7a51ec76c8ed51ad63a6c3df87b90b3a3b243c984f51a2314cc3b98d10a95f16742cf84eb25d61744a57557f8b3e1684aa6557d8b3e16742d0843d08760094abac5df09e135ae2ce85a12aea4a0c6b5557b8b3a1684abcc0990cde110aabbc6d7066155d676a84692ae239aaab9c7910b1555c62ce85a12adf10f421d80150b9e21c2ab6c9370e554ab630592acaad7167c2ce954eaad31efc3dc879307765592996d32d0de1559e3dc81e507a54fe606193f8aacb013411b5563aaba16aaab0c7c50f721afaaafc7d5097e4a5caaed3790d69556e1728240aab303bc27855578f7207941e855558b3e1674aa855538daa4baa0dfc1bf0b0d554607784eaaa9f0f949444d579aae4bec6a0554d80c61052a01c76903060e6a8fed1fd2805552e104837507a5552610c821705094e0e0369382aa8f164c2b486eb0b524c3439355458b76132aaa1c37b0541550602d8240aa770b1ca9d48d991b221d2a9fc7610a9154f641e8224aa7706349158228aa73175c12955378cde1102a9ad3e9044954ce297952b0fbe1f1a0b0c16102a207caa98c58502f2163aa97c5850b1e54b60bc8550aa5714bc3878526aa530cd4197552786820952a92c7630f291fbe42587eeaa471424295552191b6205408452b3a566490aa8fc09701320e6aa1cc71b287154762e785cd08f2105ca8dc01d087d546601e8228aa2f00e41be80e1051a216c42a8873107a0c8c2e18228aa2b096c1125513909620faa88c53b25e5543e19188cf074a1bc2a86c9031266) (ReplayFast.packedGroup 6 0x9ac299440984e200343ff84091b7d1ffe027841f0be600ec21883ef114a211c1138dbe8a6717cc2cd859f0c5a316c6df84d7a98e1c7c0ac8528881309a470d42719d8207c2006c1f1001a1024305804904e208d2204c62d001a324c62d803b009e107c2f9843107de227c3f888a5108e205407187430136555c1cf862d0f8a1ee435f859b0b3a042c20492570c6e32bc65a84d38fa65122204c62f081100360f8800d09ae09ac13684d289af07c4700826909ab3b046d144d39d823682006c1f1001a11ce024843380c209cc03b400d809e107c2f9862f0c5a0034aca8c5b00760fbc452889f108e1fc4204c6410d4e089c6d0400d809e18b421884f318b6003401e8db906b305640dc8116801b13cc20f85f307b218bc2ce835908661fb4239883b001a10242688a3e88e7167c2ce84d309aa3292219c59b0b3a20f41138e311b710d662f9865f0cc234bc6d887ff298d07c602783d90c5e07bc3e1862d03e2055c0f28c5b1a82367caaa820f0bea37641ac84731926371c1a9826b23d6371436784d71b9614cc1138de3107a10cc41d44d78c5a07c462d81571a8255546ec835928f611ce6f384f51db237721acc62d03e2316c0ab8d4106b2379caaa8dd90f7e1ee42ce95891db2374c6ee8de30f2634421acc62d03e2316c0f28d9f0bea013c6498dc704d651ec6e5841f0a6625020f8c04f086232a40f88dcb0be6107c98184731bce10c402781f11b96107c31685330be60fbc44f87f103de1f0c09e92ef0e3e1d0ca408dc706a60d6463244738862013c0f88dcb083e18b429985f307de228448d8d771bb232a436593030dde04f426b41f18862013c2d081f11bae1084ab88dd308e633326bbc431009e18b4a578dcb0be614cc20f94af1b96167c2cd85252aa64bac38f8de70d924cd2654c59f0b3a038c0708dd92a9e3712318c27d00f114ce01d803d03ca367a218c4312aa618c42fa804f0b36167c29984fb1aae39041358ca88a6710c431880390bea0fcc027859b0b3e355c71b826b044e14cc41f87f10bea18bc2cd85a10c8618fc210869f2b61355e2cd859f0e86561a218c63100720fcc2cf859d0862372c73984fd1cc60f9494484eb25d6388c06f85d91aae35f419a959d2a11355e73987b90f8618b43a594c31c6d10c631885f5041e0fcc07d804f07b218bc2cd859f0b3a16842828d9d1bce0f9494484eb25d638cc06f8025003e176436485df08863a8c2188321066a095412c8ca98a66531a218c8730862172a318c3f30c6232a46ab8da90a0a370a6abc0fb0b3e16746ab8dad0a0a36746bb8de69b5b167c2ce8dcb1cc635de13884eb28ea4baa6abc1ef0b3e1f0c2ce8d771b96355c7314d7781f607bc2cf87c30b3a14146ce8de71aaf0f9494492eb06a217646f44ca98c62554c6da8ec11bb118c61f984fb09fa36a46e58ec11ce514ce38f852489af1c7c97744338cbe19846978dd287b703b408d404faafe013c73d81f18c5a3b52027d57f0a66392c70586ad0f72125c31687c50d8a373c31881f10bae18bc7608dad0bea013c13482bb1aae34bc73b83db1aee316a1edc3db041e167c2ce85a12aaa37f464b8ca9195e088c21984d728a114ceabf8e0b0d5a1ee424b862d0f8a1b1431881f10bae16746f8815718b6355caaa95a71a5e37f47418e770a6632ba6f8d57f0c62373c7608dad0f72125c31687c50d8a382c6bbc0390d5a18bc2cd85a1192e32d42509216809f55fc31881f10bb218b42fa804f1be200e4163818d2a7608a44229553102637f408184fb027a395c6bb8e0c9be3167c2ce80df01c613c46fe4d81836e4d1a318c1f10bb63a346c0957f0c6136062cf859d0d961b346fe92891c0d18c673f8dad041e373c0308e8d0be207c42ee85db0bb2175c317862d1d1218c40ab8c5b251a355c02095591a5e37f473b83dd107619946f8808d005e037c0768e0b1c4a381a318ce8d0f721f0c3168631298a3602318ce7f1b5a3a3401c8dcf0be2382c13482271086246c31895a11cae1c7c28286ee9d13373c2f8883d113a24ac7448039044e09ac6c086311cae14141f7863b0ddd3a2641e85f103e217343168c5b251a0104113803d10e2395a73fcdcf03e21734139939c83e307c47038e7f252618b47448e0d1cad3a269498ec91aae11a47444ec9a526166c2ce85a1250639dc22284c51cf5351e01f808d015d18ce27e86ee83e34a4c6e780610c5e1f140f881ef0f86085418d863306a2095412b825904e636b417e85f52af639dc1ed8d471d1a3b2401c8227107a554c6fe86cf086220ea712d57b1cee0f6c10a808d1c4a0b4c437821510760c8c32f95429d93373c1398dad0bea382c12c82150c5e18b40ab8c5b1aae55540468dfd0d9e38940db82d326ad3896abd8e7707b6392c15d8223107a20ec3308e889a8f36043dc87c30c5a1b94a624633a526373c6be8d470c6636b26a3cec901c20cd46e785f50072382c13482272a1220f4746886f1c4a1b3c6a3528d84d2382a90bc5f504d234e49f482269d93373c316959b18b539fe9498e7e9d8309cca374e078b3e16847034d778b36167c3a185288c5f184c30a86111aee18bcacf92931b9e18c60b1804525ed18be30986150c6218bc28284fb1d1a351eaa98dfc8c5f35dc30986150c5e3a343a18d469c4b0cd41a08e2501c20c826a3d5a11aed18be318803b0c26)) (q (ReplayFast.packedGroup 6 0xdcc0b486351801406e0de80b29f030c5431b8afc8c1f1edc307901b1f020f3274dce9b0b59407612283529f034074301860b203e0b0c606901d0c16180c80f82c30f6e4b241b891f301663bf408b8f81031a2e4a977c47b0d8d4b2680e86030c16407c16187b707a247cc10480b3022e3bf47c0818d17160c54569501d8f7a1edc3ca9245203a0b0c96492ef25f230f2977c7bd0f6e1e54922901d25920b0c1ab86ab0d520dcc95183d106d207d497c8c3f1872306c97785aca5f31dd4141903ea5ef1c2439552ef91ee1c24ab652c98f6e0f4495cc20900f54076922901d245e1edc8f980b2a527018c96f501d981a1aac80e92a309994a3698685aca48b09f4948501b8f6e406c1e649218fa2248281ac7092a19406e307901b04fa0a0c81e49218e121abc39589371241406e307929115e240f260fc8f912461aba578c7490cb5183e3db83cd0c1e4a3416182ad15e248bc9598ff495e309f45784beb88b6118c77b460f97d6183c30592b92041183e5f58af10c5a09f4810922f0c1e0aa40258fe71ff52fae57885cf04fa406c304902917d6491481c9293206a4b2401f8c1ea48b1ab49224beb84fa1ef43db8c0d0d5a40e45f594b90f314b262288efea0372bc413e862d07e6183a80cc01d00e92fae5f590209fdb463c8e184511efd307e3de8c1f1fcf02340584c1f8736508c0bf80b497d730445ff83a523e62e4a578d29115e21a9c5f58263181a0b0c1568fe7183e3fd25f5c5cf0f7a1edc5f58bcd0f2a48bc16182ad0c1240647fa844f08b6329480d929320392bc694892c920421ef43db82631fda307c7fd82a915e14b26948902117864ae691782a91ff64ace0468e00a5271ef423d951f087d2fae5e6867b17d54a363538c0ca50f11ec93b52458846309260ec063082d2bc65788c1d0dee1e52917d22f05860b0477f522f9dea0b14810500b88fe491260fc5cf0b9a4a1a60ec5cf0b9a01849d7952705ee48bc8058ffb06fa307431b8c1e95e3173c2e687b700c2549c9178af0a513038426b528785ee094c92bc01d053d48be3de839707320bdc915c095053d2e6e17b829c95e347cc5cd831515a62bc41d28afe97372e6ca2a8c3ca3f313f4ac1519d806a4aca411c1ff10450936064824ca05b07f49ea5023857248ba194c5e506513f562f894ee9db300d4a9d4ec98f96551a751c559286d3a3625494109d1317cca634e7fa88a50fa73dc1fb28a539de0fe940484df12dc137491d87462472739c4bb279525964ea89649ac703d46b14d1184023442299c55b0a65392e01a94e69c8b00e411344d58be61352720c3c5295538ce06194009c6305bc9cd4829874e20a2712c4a3271d16a62c985a892b70c1c4ad4dfd857237f26f1c27b1bc5092e3f383d2826f04dc12544e78e26139a70dc3a528b5384e1039424928f07ec9f942138426251a498c20f1261371e0218dc69c1b16748fc4e0b8842108c81149d586120c144ea496592ca0c0c4b44e078032006c9894e01807e02c26fec0810cc60a2a6f8c53b088137a6026811b8376046a6f3c04102b204626f1c6030e824c526eec6190c361f1a6ecc20528b10cf6384833c9ba7023404482fc9b9f16aca0784769b97009400b81b3015d371e14092869b8b176c2e986529b87079c0f081c09b7f0a0c03d4db58c42105a6d8c06703e536b625684b1095e2d2a125c24b06a5369627f85051fa9368e13e807a9b43107c211902c9b3f367c20f841d2399367e8d184232339367630a82409afb2bb460184a9181535de140938c9ac707ac6a5c6db0661348e2c985971a45350633780990b02110269ec6930bd534be2de81df03c6153c3de88509a230c3405e84bf27764a5a359c6770f9a1aca654c0970a821102652c08d0541324e2ce93b4947f1f8caa54941840a0f3a299c16d0a6522860fd81988a6707ec0cd44d78d9a0c8226ac41f2679102649b872684e30c5406d41f18dae1bea0c7c0392456089a027c59b0b421312006c00d28f6013c1388da90bea135c21880392aa6398c071859b0b3e520c09e8526809f07c4760800d28f656746d4400d809e18b42f9841f001a102426a818f0a6609ac1388da51a7a055c019818d0862038c99d453383e23b040c78409001a135c027841f0be610c401d80e307de229440a8847044e36942998d3c89af18b4450418f8c5a228413884d708120034027841f0be610c401d80e307de229440a8847044e063a450c59b0b3e564c62d44d783e23b0426a826b08120034027841f0be618b469e8157006610c407183ef114a20540c7c10b0b3616740c29573031d13566ab84d4831f34f40c78db889ab07c426a84d704d238023ffc38906a1135e006804f083e17cc31684d7007a1ffc6a5815708620fbc45288472b6638023ffc4d7007a013c20f85f30c5a324c62d84311281135e00681f109ae3b0469e44d783e2135c26a4533831a042a26bc04f083e18bc2f9862d02ae00cc21883ef113e1fc4321871f2b411026006804f083e17ccaa981f10c5a358c0ab803308620fbc4528847081256cc70944099d8236d2006c04f2aa6003420484310076135c709841f0be60fbc44f87f10c5e166c2d0826d0c82538c34f84c31d4d135e00695531aae3902204c5f30b36167c31681e518b655546498db51c8209ac26b400d809e18b400682710812316c6498dbf1c8a) (q (ReplayFast.packedGroup 6 0x392c41e88551092402c263869b08f6115c14f90931bfa0b948358277212b4b1c266500b8d4e1aac80c85cf20161a6c14f90951bfa0b94836846900c252bc8bc500b8b9e173434e8c1d05c646646fe909505ee53848364f598d4e1aac7b6943f20163d643db93cf04b2173c2f685cd0f8a1a7426582e325464b1c10682771e122f5c02d861726aa090403a8849006254f280fc7b7279e406412c85cf0bda173480f8f7b006a089441e88551092489c25791cb23421a6c23d829f237e514c84d8045042601d4172806120e5468680591a104b2173c2e6869d09960b8c963827729c241ca913c7b7279e09645798b65262a034c34d91cb183a132c8d092c706ae09dc1b9816920e61f44913501f8f6e4f3c10f93cb2786407c31a9413099a4b1c1b98168a8271ab42e6950d28263074242845123594f0e9e595b3107a212435687b7279e406412c8af3262a0c3434d93c3008a01d402980611b3a55029e1c6ad098e173c9e153cb8d5a1edc9e7821f2796549c80fc04500ea018480f8284a7971ab49e58f6eaa8700f41135541898e41baa7bd4f7107954ee00f8074aa4f3dbc805951f9ef63d4c20f8f5aa82754348e5841f23354d5e5fb87b7279e1edca09901923e64d5a610cb5f28622fd257acaf5184212ac579550da2f61ab48c554fd840216b48fdd1fb01a953be82e913529c3185caa054c5865e0e6257ac4bd09462bd2a43c031044d0cfe43c833ea8a711448c54b0381ea514a0cfcb030a9d06760ce81cb033d520e01c8224978f2f1c5e2419983a60662a00c8df0a36133c28352b985760afc15e8f4697ef2f145e38bc506222f3e18a8aec978b2f145f04bcd8ae2251c93d819e978f30341878b14978b2f0c1898ae297372f1c1898ae495c32b84a008bcd15f60c245fb47ff882e032417c460fa92e01b434d8db4878f1edc3e0860f178a0f1c95c83d3279e0784a418bcf15e2521c3ff828506a6193ca6347ff8b9e17343e0806105ee2e6c3ff8256a9071edc1e981e1279e4b1c2e787c10c16181c139874b06a62f3ca639483298a4064a7084caa98b520c2e794c529cf40648f294e18d360a7aa63d4b10626516aa62cf39058a451295cc3c725713fae13682611fd552c60b48acb06ba2c12a41d4831e7e0aac8445487a8864052a41c2c5055a3c3a5e7c7b7179e0f4aa2dc16918d60d745bf54118a0a0cdc366880c95e3516ca4143c795e20f1a9ddc05b1b390f1e9b7860f178a0f1c92285cf0f6e50449e7901927760a7ca439240a8ef1f1434d8bd72a8a4d52a08c7c5007e504c0ae814d098e120c0f98b2d811650421e3d36f0c1e0f1c5e24ae9811e02c21e3d24517de09dc2e787b7078e4f3ca3b94131cfe52c4596842108462ba40318075008a40c68189028a963504c3e28bd717d64d54a57c04500e9504e80c803f282240643e2803f11e2504aa1bcae91cfe107ca1b9031858a3bda574cef9058a40c2570cae906260c1c1888ae0a8ef5164a3b94ab011a0ebc9ab4beb97d640a422e8efea95740e41628efaa92f01b412952258e12489473b54879cfe1a9ca41cffb05563bfaa3bd03928b20b146528efaa8eb129464b545b858a0ab47775459a0720ab47fb54558d362c029c7c7091d912f5e0f4938f05f12c0e0c18179077d2ba65eb8ae906062c0a5ebc305061e2f5a62bc06b0a2e1062596cb2d060a315aa29c38b06614a165f4830f1659490658a8305189d2936526869b0f8a106c942801d24815146353917aa89319fc5828b0902d22c2c38487d10c6a128c395893b124619e43574a4d8d361f1428b8db5003a03245265445960a2b2c5848b1302d21c240ff87d50c6a3a6a9d6cfb91b4a3f729a8c709024a4d425e2cbc518193fe63e981ff0b592f165e287b70f823fe49d692c707a60784104807b0c9e09ec1a98f81202a1aac80884cb287f1a6c97c53ad97de1edc95c82852016018496383d3279e4eb4102901900ea1a6c23d9357008a4c54a1b86a72066115c77e5437a07a40c420f9028a5731edc95c83d2a84b53f426a5411834e02b27fccff915e30a0c5785405824a4f22a00cbc306162fb29eccac915f207fc74d524180d62936526924105f13fe65e28bef26de09641b8827727b2402c353902f1fd6185c02d85cf0b9a40649dd869d053e11ec7fc903305ca084c903d2070481489e30b805b061a07f4120922727e7213c4579254a7b32f145f7936f06e640f49e593d58c6a05a29e5d31527771a6c2634befa7761aac5f753bba07a1ab481c53ada3ca132c9d68bef8d4e40da577cbef061a2bba80cc01520314ed61728b5ea75b47942659038a62b4c54579539b978e0c545794111822216b29c7c38f012a2932964c38f05412f166068bc52592181c30587b70f8249143a592c707a6078410492910d561f0497c869b271e40747c0538f8996450a5adcac9062a2d6a9c6c67518214d1e0dd8116a67707ec74d533587620cc2964cbc5181a4914303860b0f821edc3a59291229a0f4c9e781e11f020d4c12292f89f0305a45b0835d17f92f3e10280b2979703a40894bc5981a4b24303860b0f821edc3a586ad178a4b1c1e993cf03c209cc1a981690c6a304c611943116c92f163e087b70e963e043568bcf258e0f4c5e581e104122d6c9a6943106a62f1298ac30d17e14c2657e92fb861a2fe297ccbed061a2bb2964d291203f) (ReplayFast.packedGroup 6 0x283e5068a0f0bd528265038a090bd527ee4fd89fd0bd501e601f80788a171c2c09487bd0f82239443e850aa68b07fc080934526151cb6348872c894b129405f850ca793049ca154bcfaa262d823d0c3572791142e28593eb099e0c6c371472d979e3032394c72d0f421ca2a2cc96b12d217aa84bd09728b155a60bc84eea6771f3c99d555582f207029bfd3e10d814cee2b685a481a7034c5e8c7b7179308249bf4b918fa64cea5c5cb9117152bde57b830917912d6e5ad8bd0a7b712840fd856b27b5551e048829e919338c44648e32a9ff15440f3851aa12f0afc84b53c182022e7a450c82711411436094850ca12f425c1539038992312646485309988a126462352b98dd62f72646cc8d0efd14361fe870b0a1947bea028bfca2cf1d4411e94fea26b450c89a841f2255402e071818e9b3f367c8c6842122cd2f365e6900aa0db1bac602500ba06e096c8364bcd84d2098c7f44af18f961bac80548d1a3de2bc240ec5812715034e069868f103a2344585849916112346aa380d32aaa05a4ac19569078a2074aa380d30d1e1ef43db867f179a50a4951839f16162c142cc870911a247d494d8b0716321d543e5867b12061ec44a288cd0efe4ffc71985530856067c58848d1903a551c0698bcd159650a458281252ad21a3c58580c30b324a8cac183c50c9a1a442e7867f01662b5c0fb80a725722c641d886c1053a2c1c8f7816b15e2234430685af08563d8295cc0a70cf615e436085af1eed2f36ac1881d01a61edc5e693fd23ea4a6c1cf8b0716322b2c9e08b12979b560c40e80b315962b5c58987bd0f6e2f340ff9401014e15bc58c88f5104e4c2458383b125721e54305922e979b2c4c56b81ff014e0e9c5e6959382022c32a65d4cb0e4d560e40e8aecaafb05ac3aa926caaab19343479554aae70da4ab8d431160955b6384946aaad32074069869116014f8634784c4903b207418280d30d1e1a449f0849f188d55561b992c72aa94f8640e830501a61a449f08b6e881310244a553e1aad207f440e83052a8e034c3478691188e313405f94291272029406a8c4106ae4f8473b556981a6551c326868f0b46555626286c0aa9f0354415819ca8031f4c2d64b9781462e5a40ec0d30d1e207424f8c02903b2d84aaa80bd2a8e034c34787b70cfe07f4a008c0318161664a14893917fa0d5c1b981690e1239dc40b881d100e03540518b9323ea4a6c5ff8c110f9651aaa7ec8171ced5006aaa80bd2a8e034c3db9401040a0f4ca2683691f0205a2a00c64d0d1e2e4ca0081690fa6028ca7e54019726168c2e687c128925134aa786e503c2149c6088c052a26251c2b88c1d280223daab2c025003e033aaacc3570799555e9a285a6aaab034c3488becaa9f1bdca245547aa8e034c3489544aa9704ec1aa554781a61a44aa053dba7b62282aa2d545061e0c0c580554595c60c145e9554195da2f0c1848bec97232b4c1848b9096b72bfc1848bfa958f2d6c1888313158d54f6094850a979f2f3c5e255279766040464f551397260404602531ba63616aaa86d2f929df0c1c1898b00a9d70db43a554e796960c3c61a54e3a4f64d3aa57cba302023192a43cf6d0e423dc2a3bd4771de60a9c7875477857a0aac7f95455996a514ea188c6a924318d4490539ba7360c445cd54498f6e1f041b9874aa87f10748134c1f8972307a9f9d3f329c1207e09287d1286250d4356881f127a4bdaa09c31316114f663e78569269d4f2e40380d48a1b143423b53c39b4240da9ddc1630e954ed61f485751e9d4e566cf917c9b4336848124ef183a63bc29abc12506794c5618d833ca61307ec1d09394a56b1f4c913c1ff2895488e3ea85aca3cf1f542d248cb83ee232c0a251a187d215d40808fb6a3334ad4378509b8afa153a60fc635183d0f1e1e394dea0d70e4c0f9501f8e120d743954c1f8faa307c2d6500b8ae61e0a7c0d43117f93cde8f38f3f1e6a113c79b4f598c2e102a577c18302f613ba575c14724461c9a1e3c90b10925382069c3c717ee4d5c0698aef0d3649045754aef878e2fdc9ab80d3043e173c2e6869d15de0afc8f782bd25720bdc7ac8f81098e3dba7c0d1e51eb70a0c9634f599e16173c2e6869d05c609642f68e7f050a30747ad93bb1092242ca6f94e32a3e3dbc022947729d5308609d835297af5384a89822295eb29341124aef878e2fdc9ab8aeb81a63032526c84110da0c5a069c0d306260c1ca2a80d3057a0afc52692c723ca132c7b74a4d949a193c069831306ae0da4a244a4d81a60c1c95c82bd23de0afc3db93cf043e173c73f8aeb149a1a6c80c829e949b1edc9e782590b9e17b42e687c50d3a132c17b820d1e162f5c52693551eb601d49dd9513290d2bae7bd86ad1edd1aa694d86fc81a71edc9e782590f823d64316864f01a61aac354828304f64b1c1e981e106a62bac34d930915de1c24610830d15920d749ec4aeb8f821edc1e981e106a64b1c2e785ed0b9a1a7460e84cb05c62bac725883d10923e04a774aeb9f023ce2069cf590c9e1edc9e7828304f642543e087b707a607841a992c72032173c5758af50d364c54984829f15de402c06984b915f1402e8a2906f212e0d749da4af58f821edc1e981e106a62bd47c0914495d73c2c7b78af529ce1a6c78b931505ca12f45754f598f6e4f3c12c85cf0bda406480f86a71eb2))))) (q (q (q (ReplayFast.packedGroup 6 0xda419383d303c20d42285c19f189a142c94d819f0d2a2e7a4d2c35d18811a564d2868f033e24842858695188e310424d9430934b067c4908c4e934715bc9c84695989e1a34347868b0fa6034c3db87c113460da409b83d3079a07841d883510d2a2c046238c43095202fc1e0816b27b6208c625450b9242067c285835706ba1edc1e683d3040a07840a280d3248231043e0890706a2286c6be83be8a1724840cf8145134a142c9208c4d18a62c043e985930d1e1edc33f8b9f23ea31043848c4718860cf4a3588f28a1726940a280d30a1649024fdc57129c639ea285cc4d2a8a09645808c530fa61a3c0fb867f0ae2310450b8a1b188e4d3c0929313095202fc47b8e730a16489c9f98dce934b1edc56489fb028a1edc4d2820507a6284e1b49544934b051406987b70f82269c4d28a1326260da41e983cd03c2305c1df4ac9958e06140a280d30f6e1f04aa2836907a60f3448381e1077e0d441c483271c0e4c4c9028029015a51da563d2410289284e56a830f171927ee5d08ae1040a0da41e949a3aa8a05120cbc7d3032d24860cf950c8a1b3104acf8c44853b19a414e419783fe15ac2a7810126164d1416088f503a6209c0cb419f833e1a445bf819f028a0c4c5654231a86e0af4a8f419f82d208c428689fb13464a6c3db91f30d2232f48fa8c7d0eaa0f043e5869b192e16643de867f12422c5463581fd017e1c240928905117207740b78caf0afe384c0cf849726f927ee28689fb0d222ecc34d8c971916034c08b8c9f07e21b8a4fdc50d0462268e3488cb4905f1f2c4174921997e2f1a470c2bf057a3ba2465cf85057e3f7a417c1f702021bac417450d828a0c4c34d87b70cfe1434102929b07a60d5c4708cbf13f51436118850d13464b1c1ab92a3073e0514189869b0cfe284c1d88b0516122c2c56b8b07024a128c490816b058a564c4654a13846214344d192c706ae0514189869b0cfe27ee5828b0916162c642518677124114360a28691197e14324eac10117b9268e0a28313162508c6348823116fe168c11887b72b3a2b1a118c23102d123a6092931484631a6c348823111c232fc2d191e528a52386348850d028908c634d86910b46132c8f281ff01a64d0c0a28313046232fc2d194b1288908c60a2831101a619fc5cd8c1f057e08c45f748dd855a3fd2450d1ed25a12066a2194408a9f4d140e98101263914365e28311178d05160a28a3f028a30245f9850d01a6153a371c4992b4d153e328868d0d1e1a2c1b987b7079a0e7caa4944d040a07840ef9449041a149c37189fb0a9e2822371c7c10dea1b541df851b257e495c20b454fab0651642a785eb0dc6268a2a7c9f713ea17aa250c4a107fa153c2d646e38ad604040fe84bb0b4e2d9c47a81d31141153ea078a4e828b1edc5e4814486ab367c9ca433d840212a42d6414596c205a40a2929b18222b240a28c09253641b4951839f0f6e47d4347850d0cfe2fcca148c050ae61f2c5f68c0317fe2ff41e285990eaa1c249b3877c82cf1c9c2f8816683331664718875b11d1059e3848125078a1f2c0fb88790fee240ca23833d02ce459a0a2cb9315924b1c5f9836925460514a898c0907621a3c1cf835718062ff45ff8aed0b3204940ca414595924a8c1df906d0dfa544c08b8c09258e0d5c28680d303320da40a28ad3173a2e540fe88e0828b36646cd868b0f7a1f040fb835513aa2bfc5fd8c2f183602f40928145102e206443c87f711ba0cf40b2816d06360e7461986e3053e02642a784cf0aa6141a4eac1f70f9620bc5fe43558d1a1a2c509835511c31f2c417c1250e12532a0cccac925460efc83686fd2a2630241cf92c706ae14343de87c106f22e2c57b8b5b03ee1f2c2bb94cd1402275419386e3099e141c470882f104206624eac68d0d161434069945913aa4c4a500c3e507c250e450041e78f7a1f143e09313247e086c10e81e69afb0c9c9894c15864e0e5c915839886ab27bc4f6931283cf079c1aa4a139422284c2f54c09982a3032564c16918162d845769541182a1edc1e683d303ea303434781e103be034c7c0868d0d1e1a2c1cf87c106a20c6c34a8ac90fa61ef433f8c031afa2ffc7469401085623cc2a8888b24c230227c0cd7d1f012b261938ac8aa8314345b0954106ae1f4c1b48bfd15da04947398c0097e71434aa049e583be0f424eac9d513c92bde57b8bf2ab534f3c5b055a782020fa48d085af1f65079e0f3839cab4707fc76455a18202532aacfc4af124141b68368c10920f086410e834e833306640a248e991d2241a9edc41728714d0e30c86529a7b1a5c69e4c17864e0d4260ac50d2a192dae3e586eb0e4d1436348850d18192da61ab92c696cf15ac08085a72686050a5b1c01b005202d2396c7c517951436396850d16c60836106944c96c73004286872d0f6e4f3c65f81690c6a1f445b092c706ae2bb49128bfc8a1724dc28586e528652b264f589e90bd51a6602381148d2b08741f286e10bd514366058c010e5a32fc3db93cf0d2a1a6434d80d30cfe12e4acf944d03c2307460a8b6716c6560c56480bf16d614345b44b6b8faa19fc3e0851b09c62dac2168e8c982b51340fa87d5097216b447b881b0f6e0dcc1e6839f040a544c0a181d3024a30545ca93db182d567e39687b72b3b4f3c2974cbf86d232fc90fc245243d560e4ca89970bd5) (ReplayFast.packedGroup 6 0x240c39387f70c2a1b3407287530ea21ba40428171107112860ff940111e6231c44587d30f6e059c286868f0f7a19fc3e084a106ae0d741e683d3075a077c0f08f59078a02f48cc8e8d08ee10ac1fd88e912e60d42474c6b718bd12860ff940111e6231c44587d30f6e059c28687bd0cfe1f0425080bf1d1a11dc21583fb286223a41b483cd07a60eb40ef81e11eb20d441e289738636496470d94390aa231dc588882291d319fc3e98e8d08561ef435b842d18be319c1d6818327c5128647b887d0f6e1a3c3de86b718e60eb41e683d106d2077c63188e907310c0e17984b5176e05a417981670a1a07fca0088f3118e1f4c3db868f0cfe1f044b98c9b18a60fec05f83c506060d5c1ae83cd07a631bc1d681e119020d440b59259104650e4655430383fe028c79e42f382d22c6456b850d0d3e09640b382a5063221a43f6885503fe164c3db868f0f82207c47982f306ae52c41e68b0116160e7c1d680c32afa2c1a179c68f16022c2c24d80c303fe1f4c40f88f3118e21842b88593054a19fc3e08c4b08ea0c0c9e4925528960bcc58292bb06d20e94abe430387f61f4c0ff87b70cfe1f04ab984a1079a0f4ca188b0f075a07841818b049b374964a1c4cc180b6090a286c1670f6e37640b387b70f8214341b483cd07a64b1c1d683bb03ea07841a8831b1b3633045cf830d176533060b48cc1197a32d463e86b7103d33061868c531b3e33046214d9b95ae05a45838b191626330670d8891103d23162bb88c4903f1f2c93e450d82ce207c1cf83ad07763ba40b48d9b0a1a31ac1868c408a1b14345d98c4f18fa32f40b58879104a3302286c35d061a19fc2864ee995962c147748b14a0db19d43bf4ee982d252c456b87d116322c04583887912664bdc31a8b0890f321e4445944705ca4f9240fd2a30f6e55647748d9f1dd2366c40f8ee996263ba483652578afe4e2a62cc0bf017a316291fc03f015d06662ae8198a4571ab435591dca3f745f42d79188a3db473c2d791daa3331adc6395167974655b45d2506d82d255c45654f81840250027accb9f100a310a283c5670a0d3cf63e985ad285623e40ec93ca903f05a425a9453061a207c6204ee989662c5273dc92d0ef139068fd85aa9c0f059c3db93cf1bb2529a6cfcc4d061a32d26cdcb6f061a2dfa6ccd4f50d3135f607c84ee8edf240c3b78722998315e4a314caf80b63d62646c2e527e531e601f807498971f3c6e74c4787764a92617c201185d30ce47d833c985f1f4c25d8e9a983f077c2de482f960a2b5c586882f163120b63de87b724c50676416819c982f006401380ae982b0f4c604c1e106a52fee00994a494f353d41984a139426126c2568a7897e71ef43e094fe97df107ca6f4bd18ae232325d0cbb1189a32e464a8c69174231ea5e3d14d1e7a11a48974bc584fa09cc1a94b5b812a2d6a5d0c1f7078a05ac3aa87090b32540a088c111084d1436286867518a51a762ee85e30d392e760778114973719d48ed4b958f7a1edc37f8794971b19d49d34b8b8dae0cba5b3c7070e1233025adc66905452c460b6816b18f12bde301934295ab00941984ad38c42104a194c13706512b2610d821705b52b1e16e83990545293e375918894374e3c5d14a13951e1264541497398a6293c64d450b8f7a1f143db850a92df199c21f4921811602240f9416797a2059a3acd39b25091d5e94d80b2871703d41c5832a80cf019c20b46e382c64b1a34ac669053d142e9748256864f009408a419f8dd62eaa0b3c167028a067c1828aca833f067c0b38b6e83cf1ef43db83b10f2a4fec36b81df25cd059e0b381e702d1059e0b38168860748ec92c851a847b15acaab4167a53624840cf814501a6059c920868f022e0fc411e830526122e7c62495a7188908f656b8b0d16161b8c58441e782ce4b1c1ab8921033e05143db867f03ce0c1450992410d1e2c645858b050f9616643848b0d105e2dac56b893323ea51ac58341e782ce4b1c1ab8921033e05143db867f1426313c34781e723ea310c5808c531882311c3e587090b3251aca7e41e7833e059c963814514260d5c0cbcc5318822e7c4178c4882cf0514285830516261a54347816725361db40a2850b060a067c33f859303fe1f4c0f3830307622b5ca58819704790c0e94d8145060a2b5c3db83cd06ae079c3e981ff0b261a3c3b68145060a19fc0cb8303047b25bc4b98b0b160e2c14144816b024a08f2181c7b707a2077c347868b078a1ef41cd92e716162c1414f809924b6030c0928551064e2c420f3c68f25360514182830301a61edc33f87c103ce284c1e983cd03c20e7c1a8835316162b5c583831b0472030c144816b05e64e7c1c141e78d161ef43db83b1079a30541b4896703cd1a56490819f158d08f638483c501863904433893d120a0bcc97b87270eae1d6411e85f12331059e2858167028a0c14589416782ce142c0cf8145060a1edc34a8a1b06ae55141b48b1903fe0c14582938f1619286e1e983cd040a0efa34ac3050f6e47d456b416782ce142a193c55b02da3daa0b3c185028a0c14490819f01a61edc3e0924102ce0d5ca5883cd120e55144ba83bf064e4c4a0b3c68f0fa607fc2c98145060a034c33f8b192a8a25c44ba8b0b12de25cc2b8931301864d3c36488f711e624dc44593e7160e0c9c582870902ce4bda193c7b70f82)) (q (ReplayFast.packedGroup 6 0x1b4c36887c6a63b058c98ac27700f54c2e0fc83a70142066a984c60b0e014c0e41787ad0e554afe1cf92a286df0dbc20052a589821a3c943c7e50d894a16963852c828f07f40a352718faa49c293ec7d1097e49c447b88f9126e248c39187ad0d6949c610084bf0b59498e2fe88cf0d9a4cb27f0c3e100c601c493f46239fc2188c13582651fc52b4e2098ad324c318943e352299bba194a913c7e91bb147c60ad92c6a3bf51a4017932900c20bfa8eac63517c1417e12d826720bd0c0610c8300a33312f42558c82905f1f444174fbd9f7a3f228b8c039044e459e9148102a26f430c87085011f2144d636894889c0f176432949f79c0e46324fac9f513ee00ba85ac5d900cd3ffe03b805d00c6124a7f0d0b51fc23ffa252c683094943b60318076a1a319ac21d50bf8f7a1ecc35f50af832612cc5a3464b8c96191493c509ba7f24ffc45c8866a113191c3269278801b00346b5410d8fbe1b12083c60109f6038ca424005821a0014083507f8496078c90e50798faa07ecab1504f81c6038488250498c32534a7decfb3083e3ef248fd135123e44bc20e9136a07b17dca79426f861a09ba48ec3071239238e2aa88e29e2b234478a4c638c02318a5cec1b91739405e3b0909aa02b0d749ab4e4b8bf6392a40ec7611039308638d8c20a00b18a4a4b4ff78cce4a1a273c13509cd3fce1db941c824304940904ff1a16a42b420f90ae8c47413c12e90048c1f188c3074fe184be41227e7d2711eb33d6422d846308923d2a7dbcfb71f9e116c2318f349f9f3ce4234912a9f6f4514898845d1e7d3e4e1658ff29e7b1a6c1f18f3d12dd3e3e22491289ecb418c12f901691d3326c4744f6188b2111c8604f159fe232ac8f882b11e511d3e3a78f151ede0ac481c4eef954e2acc2688aa099373bbc64d4f599eb2112c22e91709eb33d4c2228f649e7b009c9654eef859a0adc1648eee9937326c77a82b31e21326e1658c9a9b9f2fa42598be6979b2f346e74db580c636d2781c4af095a12646814eed8c42121460e4ee99dda0ad47f04e07a3aa13ec7ee4c4b8bfa00ec28293330de51d46625875121d9373e80190e304be413223bc7d508ed35f630c86070cad1d3e6be82b30e9d35f677d82b91fed35e680a8f3f05624222655cff1056647c211ec1fb020208f264dc2b9059a3fd263fc2c7055e3c0a63bc0e309f64c0a639c5f523b9318e2fc85f3207931662fa85fb0c02462a41bc05b0422021c41b4b9d808e2e72625d0ed09fa14148624c0f8d961bc25d4c52f0a4a04c428d4ba1895a12bc55c4233890a08ca5cac03b0a0a4af25bdc6e11af92dde2fd822696b717e48154b11a9560afc7b782bd29552c3e80182cb1e4526b646881449353112422d90c08a1b26a428690c9083a43424d4d0c3219e107c87149a3a0f20ae485e4973856a477c83f495785123c4a49cc1fb27b9247e89a84230842449a474cf47211a0ac481048918f8a21e607984ea9073006401380b4905f18d435a48179f9e13e47db47519f1e3e4a286c421084642fa250c7d5123d11de9bc85a6870b07dc60743039132223a179c94711224f9216bc66708f610ea042c7b7279e02120f3c7c50cd20a8c5ad809103e5065e10082d6810b059c3db8dd9010905c67b091bb12ae11ac2339170810b143404281671c0e0eec16e92a30f7a311c34786c702e2065c2c341718f6e0eec1e881df079a0da495181e702e24b9c016832e85af028c4d1417195921a3434587bd076a0b5c98081710bd5065e0b38e070f7a0b5c98082dd172a2d6c36a855082e31edc3de87990dae31fc2c34085832e1434042817128524a8c1cf8167075a2dbc5aa868f078a2e0c0b4867f0f962ddc5b88b730b3215e4384875502d635e4a3142d7845a0b820cbcacb02e30214286816728524a8c49c83ad06ae05c40cb816905ae1a3c33f87cb17522e8c2cc8e7722ce205a16bcbb7032f14343478167010a05c40b482d712724a8c1d6839f285207f41ab868f032e0f1405e82f306064f1c24b80a30af2553a181c5990f9607f433f810118ea05ac3aa9351295d0bce6398c6310f253f216bc93906ae4a8c1d6942903fa314c64d8c8118de0f1405e8599271105c62868085285205a449c8357105d039610d821705ad02160428b7d010a143434780e502e2127c64a4171810a2ec4286808501ca1a3c62c8cb902d207f43db81670cfe1f040b8835706ba0f341e98c95189a31a41cf83ad03c216641e282f282e3143404280e519721a3c62c816903fa059c64a85990f961edc33f87c1189a0f140b88369079a0f4c1cf83ad03c20bce63d835102d61d5418d9259070a223c45c81dd08ee049c1fd9439194d05c662683c50b321ef43db867f18d204945d083ad07a2077c1cc831b24b64d5c43f88b903ba11d40b6842b0aa232b2072cb13010b14340b3808515962e0c25a868f16aa251c47b887d0ae21f3c10087b70f7a19fc3e08b770d6e02fc6e78b7307f60eb41e683d106ae0da40ef81e116e20e6418d925b27d6146c5bd408585e605a418184b502ce143434784a103fe500447988c70fa6164c33f8b9f17520f1405e8e8d08ee0fec0728ba306ba0212072c7b70cfe1f041b483cd07a60eb40f08ba506a251ac92c870728722eb2042c9ad135207fca0088f7126e21f447987d30b262e8c8b38709024a489c9ab92f706f6) (q (ReplayFast.packedGroup 6 0x1174a528d689a0750a4373853b1a0613e422d8ebe9a071b9c22d853b1d7e1b9ca14845d08b6512446d88151ada340c2c781850372365401d92329a07117422d8d6d0a763834a524cf39a2612bc66b47458c7a1b9c93b845b08ba35b2373c53f0a7618f41f1810d0bda50a42c886e707e239a473084fd1af61d142d8851f0a3a15fc9148327087e1a3c3e3871319a300640158114864f0054193474599a233cc66894290bda043429d86e707e2398427e8d7b1cd214fc31e85910b2610e45d080410e892e865d08a808e8b0f8c38981390a36187424287450ca533ce2cc859323c6340a668c6e70a7e14ec31e85ed28520fc473084fd1af633442c8868f02b254ca668d27729991c4e30d87130bd51b9e373859319ae12c459d46e78a7e18f408685ed0b2216c428e83f11cd248a424b8e6d08c6354491092768c7b04342f684970bae19ac333863d0a7610dc373845b19a242bc2cc859319e533462eb86e708b604342f685990b22164c24b92f31a0a148466895331e053416a1485990b2634143758d070b32164c24b8cd11e061f6436152f38bae42be2d8851d07e2535c73446e7821a17b4a1485990b2e3b4c75f83f11cda17f427c944911aa22a437393690002101460e8e868dcf10749498e868c7b199c31e85ed021a3b4c1f88e6d0bae50a424b86e70b2a164c686858708ba14146b681b91b2918f62eb85ed0c7a0fc434f810d0bda42bc28e8653083542be2ca84970b0a161c25b90ae8c7b16542c992370c7a199c2eb85ed092e1b9e2d8851d29ad18f6333866b021a17b4a1485950b22125c31e85b10d7a1f1c68785111d760fc427c8e688c7b199c2ca8593092e34a435e87d90b09106e22d8e68821b50a42ca85910b26125c31692f30d4a116c31e86e729b211242318e591aa2043428a841b0cd6199c3e385b1164610dc91bcce5120312c45a3441b8a2e164493b9267090e15040f981b32949043672c808f1202398420d927724ce12142cb8593246e3424690810d0d7a1bac3ec8d24a46f165c2d985b10afe48dc35e8d7b09fa342a20dc5990b2e164c2eb8667293e10dc20d8cf70afe2feaa4fc5950b2e164c68d95371a392406287853b1be2177c27448ad81be5212373d2f30bda197c979845b2a3d18f6979845b0c7a547c31e92f30bda197e22f846310e2012c6b2463da5e6116c2f6863d0842197a31ed2f308b617b431e865f87e2395231ed2f30d4a1124a14845b0be217b41ec8613288a22b43f688a912361fd4485863d08c6197c1f88e611cb23544047949e8cbf17c41f88e591aa214eca4e8b7b29e6197c71086e7042a2402a2cc04b28b14bcea6c92f2a9fb11846b654d98bda0fc2979ce6d08ba544c73694290c5a125c97984f91c321b043568cd8a5e74bcc2228e9ca5e711642158ebf1d96536429d85df25e653f46ca55158b32165404386650869544e2f6842307e239b2691c6cb2892234c4958fd48c63010c31845ed87e617b2086c5990b2e164c67b8d230d1e0432a4bc0ed023117b62e794290bda544c73684630892354472c808f293a3984a4b88d312565502a4fd49f289202bc27e9514aa83173c047949d1cc2527c91f55378b621af2a8fc45f1cc954560238d7aaa2717b4732950388be39b22f6c5ed2a05542e22d8ecaaa07116c68ac4591d9517b622e94291a2a17b4a81950b26d200ec22d84451b2a3a74a86c1b92949542e2a985cf08b61114a6c550388b635b291bc0470b2202bca7a8089011648dc08a54ff8a0a0012a7ec50529e7165466a54e389f251229b4c4f907de4da4a2454d99d9635b474e949d1d7d51262ca85970d96136268ac5cd28923454211841d1d0a018ca4c850f1d76538c2cb86cb0b2a13e426c88db102a04f40ac8d9300765362a71cc7908ba35a268ad4491cd2108472a8d15299b35442318e6c9a2b1734a4c850f1cc23454a55c06318f134562c9815902c6148428f8d7b1c6a13f43908d14a94b00fca2cc08f015d51262e794491cda118c22f84491aa2399472c808f293a3984a4b88d312565164a4fc1b9037a35ec81e8e48a8b3023c2e7949d1cc2525c46d8847102a39b43038da7293e516449881171af5527e09e80af0062011c6bd84fd29b1525e36585950b2e13840718d7b28f3011c0dc80aea8ef023c0175459857e3812a24c41d2891514e0778de6a89705645ce54498baa174c2e785cd08ba116c2228d6d1d0e3a7493b8487007e018c62b9267011e00bc649815f00e950a6a2494291ce1512676d8463274a35c2a22c5990b2e527aa21c26b1c8951062ca859701c6136aa1bc0ef005d50a622d8edaa83b1b3c190541b8fba0f32306c6012a290146028860d2409503e3ea85aaa8031dd42fb867ca75f4e742e693aea7ff0eec99a81670db54fce0218432a7d715f49d953e78dea1bdc69e53e38e221f1a9d3c0992a6d01b603693a6a7bb1c3c3a553db802e542a9e5c019004e02c2032c06504ad4f269e38aed014e2b5a9e3c0a3014a2e4a5cbc0a5172d4e9e3148416a73f0e44a0d53678d2248749b382faa737175c2e78658a72b1b6c1965391991e4df4642538b8bfe51e29c4ca5314764df637581688db31b7436c87c6a6f31f9c99b4a4d857a56cc1348a4ca6cf0314150427f82c636fa08ec27f02394d5e3e5875527ca1ff63fe877ca68b1f9c99b9333a58e0a0c9b792c6a65b) (ReplayFast.packedGroup 6 0x1f1c29f8cfc8e271bf4086440f892e2bac389840f10a2123c349868f07c2165460f8b29095e2ac42f54c1f8b2a321a207c3e30e26125c086859528f6103c277850f0056124c69e8603159e321a207c10d28f616542078c869693180c37c4aeb8d2e1034249440f95d6103c5a1c10d0d1e121457b8acf99a6108c2108e54881f2b3c28f871315d604342c884970926103ca448e6916863aea207c497092614542c887c70cd6103c567851f084639845a48d0719e12d262d98e6500ea13dc0208d7a968713ec2798d931d8e01042d98cf101d22cfe0d28114959f2bac2ca859319ca14bc08687130b26165455684970262340c249840d0a2a0f8c2c887c70cd617ac3018ace95d716542c98aea959f1af468247138b2a164c567871315d7147465647138b2a043464385910e264cb42ca868f095e34b2389c10d0daa164438981311a064cb2389c595021a321c36b87130b2a2bac1ab835d2476319a575c10d0dca1ebc0e881db0f4a2baa567c595092e21443478c87167e2b3c2e883f0967f04342e89049168617441f88b3e9687108ca3d8e6c96732ccc68a8e6c9667116c3528e68965304343048ad3959e3a742228e6c959f112422d8e5882fb05f40174acd83d2121c2a847e186ba4892389c4b1159d18f632587c68837165420d84af096e2ca220dc59519ce12c45a4410d883616542c9810d246d17b6246848f0f82138e0f6851a821b2ce431e841b021a138c34783e50bda164c3898ba11599138e2cb8593092e12342878ad2821b138c59c841b0c7a17b42c984971666260c1f0810d10a229f40f48abf0e5b1d842a8410d967218f420d84e31666125c4c187e1021a17b4a1487bd0d1e122ca96855103be0fc459f93430a421cb2599c4970b2e164c6928cdf0ec215440f484af10a21a3c69044e38836165c2c98ca70c7a138c24b85ed08362ce42c9898307c22ccc20d8b39092e18f45a184e30f7a54b4a5144e3892e17b431e841b1672164c1f28b450a1e138c246868f173b2e8469e4b458b2e164c6534b438b2e164c5a18b450a1e329a5a2c48d091e1ef483d4b438a92152c3de93a09683060c9e84b3988362b6e2c9859919291f8620d85950b2632b420d85990b26325424b85ed0c7a106c3f0859315b612341f08b3394fa2a0654084b113152b6e347841b0b2633ca566c4e31a791f862cb859315a6106e2cb841b0fc22cda53dc4971682165c67184b116891f8653d85230836165c3f08b8509622b323f0c49714f61f8420d8b331c262ce42cb8bb909622b6a59cc5ed14f62ccc1f894290fc2125c70985230c7a040408b8b391af52cce20d8b3296831f6c5ce4b3f9d3211147344a7b8836165c53d8b330afa2cdc5a094290dd62cfa5a0c59719c212c45a14b3fa852165c67184b116812cce2ca859719ba165c2ca8b3e94f7106c2ca859718ae18f424b8a7b276234ba53dcb330837106c28f85ed07e229ea5cec57d183e405a53dc63d285229ec59cc45909f2117422285051d2a35646c18b9d1d2529ee31e8a7a94fb1234428850f081a07a43b2855094f739642248e6c93072fcc246441b8a3a18f42f685990b2a164424b8cf90b62260c6668cd514f629f41f8841b091a14542068cfa930733e42d8863d0a3a32442f683f1092e12c420d85950b2212341f08515081a2ce44c18cfb8f8e1d963b287670bd5106e08685ed0b221ef4347922908363b4a31ec63d021a342c7638cfb08b239a267dcd0b021a17b467d863d021a342c2308ec69a17342c22c845f08c235b49048e6c9a1718f468592091aca118c7654d0b8c7a33f6a858e6499f74d2c6b44cf9892e4eca593c5950b2e125c677852b0fc216f41038cf919ba2c9c5dc8439014615d46b293c51b1d33e62cb84b107d22b6c2ba8e6499df125c10585230b7a33843f284af1a4d2cce2cc8597199e165c2cc84b11665334e742841d1cd11b9e2fe93688c7b18f42ca85970e261b9c62bccdd167f12c459f47138b2e164c56946e78a8214ec373863d0bda50a42cc85910b2e16cc2be83f10e26315c6778ccf19fa12bc1f486eb19f2398467d84fd0ca235ec9aa92e098af18f4373853b0bda0fc438994290a7e16c42be857f0b66165c62b868f09124d0c291872d19a612bc685472d9a52116c2318e611aa213f46bd80470e5934a673684f91d7d315e2c885970f8e1cd459b8b410962338c3758ce096832d143758b42966f334c2588b368e270434a1485971d763a1473484f9083a334a373c63d0b2e164c373871315a7337c2588b408e27150429f863d0b2216cc2d88713090e12145698c5703e52b4e2c892608e27164456946e78c7a16642ca85970b26125c67a8d1b19ba12142d884af0d86347231ec5ed0c7a1b9c38992670882005443894cc9a0b12bc69447138dce18f468287131a0f025c2204d058b261b9c2d985951959340e3e084850a351c4e38985130c7a16440f980931be11c4e373863d285216542c8926708761c4c27c845d19aa10746aa8cf18a2e121c0f94cd1850219623a2c5990b2a33c2389c45d1ac11b9e31e810d0a7614fc37387451a0616c428f851d0afe34141f185ed0b22341c668871324521a3c3e34d07a85217f41f185ed0b22116c7818d070a0a00ec1f784b124521a3c3e389830e253c0e44e88d31e06538c6c54f03913a234c28294491d7d341e22d8d949a0b)))) (q (q (ReplayFast.packedGroup 6 0xc34342881f8faa49c425f955c8fdf07e492947afa5722f923b2c7651efe3d5422d8f7088c3118422f8f528f57039ca0e47a58bea088a3b2c76508ba11a48e74765a31e118c8be47458e8a117423491ca8e8b462c23191788e2f192432785ea8cab1eec28d462f9dfe0abc78b418788b6061a2c8c6010bea44ba218c45d08d240e21ffc5dd0baa19521ebc5d70b9e194a180c21b06010cfe98986be84833f3c2d7817083cb1fbc12041cd88f24a4a0c3c3e712b2117422c8f7682171d049cb407f8fa618ec1ad823b25ee3a6c49981cd067d016651f83d30fce196a02ac0591cce16446b5810b0862016473380551b7216440f2803b1ad618bc2f983d707de227403f800d1da21d140c38e972af637dc62e8ecc80ff0164733859d0b421c5c03f843d07fd10c602a8db90b22079402c8e670f5e13ec2188ed08e2f016473380551b7216440f2803b0e2e0f5c10887eb2b2e016c741459180aa35dc6dc4431aaa63ae202cc055241636e202ac05900aa562474b859b0b423b3422484c31d550166ab080591cce482402a43ff9d2e061e2278ecc8217107cabf8e8280b3166c2d084c50b4201542ce805925063a5a02cc4451d5501566b380550f56399a02ac05526d61d9202ac59d0b42231473380552ade3a5a02ac8c51cce01542ff947b1da101566b38083118a399cabf8e8307b200d43d2820f044a211402c87170022016c085947b00aa3b42085c43126d635aa02cd36b02ad01563a287a5006a0894421891b108a204c41e88d310aa020c1ec820f1a6a166c2c885a10e2e004476c948502161bc49c5805b00b2015472981f7030e1fdc41981dd11e6223443f881f288e54247168e1b2ad64aec75c8df709ba0e241ff8cc6918b1eac6b347af8a0a13e4acc8d908f5711a476647a59d9a0afc70a471781c6038438b47659ad609a470a47458d9a1b2c38bce2d2ad63ae2389c0e309fa137e36584de8c1318247d084f91f39182628284fb223517062629345098d16fe30485c10b7e197e903828a8c1308942d9883d0b8a215414545b3a9ee08922afc7e70d7d14de80280cd00d914661dd86fc890b15c40fd940a87f305e4103857f0385076e2af853683a307841e9418183f64e62086c4970b2e1e940ed81d103ae16542cc87ab0f5e043437283f9090a060467a87450a3e14745c38cff0a322ef4ad083572766231495387911a0114662cc818107f21654242859719ea1474086849703261bf20c0c181092e4ecc2424181890a0fe408685990b2e51ec0c0851d0e82333caa68ace830312142be871282fb06040be448b807e51da242c3f915b5106e1dc93fa881f1f7c3ec86f887f30434207873d0b661c5c28c8591092e0fe43c595310df22ca429d85250f6e1ed420d848a87f312142078717092e4ec4086860907f2197c55847178b2a164c2d98ce50b66103c2ca85930fce34122d9c7e9081d146620787e90b2614642ca92368a33043428c947b09091466207810d0f16165c2c985190b661d943ef86fc8b6716c42074519881e043436a87b70f661ed42c8849709162b34428854108371e2c39e85b10836163a245c4e30925106e67882030a5d103e086848b0836103c2c985190d1e33ca245c5b30836103c2c9849715a6260c54e8b331a7a29f421b85eb0e2e122c5754b338b26106c207810d092e180c94c8cf293070f941f183e113052b4e20d840f0b2a164c686490186da25022d9cb450837165c2078b3719f204342d9851d25560f42207c41b092e103c480871f15a616f4105852a95a72b4c480840f0b2a165c24b857d244234742578cdc964f252c49b8b6a918b040446294cb15ef0e7c1ab92a695a7106c38f87128ecb1d946904ab1a9fa3b2a540c1830ed20e6253dc37504120f3a480c40f16891d962578cde8d7b3afc27d8e6c8837103c20d8b448a331644996441b881e04342c88597092e106c70985190d7a1d942958cef095e349c3479299265a180c2be86f88ecb103c0868597092e148c3a084af25322e2235ec40f021a51ec2c8813d0a561cc43a08acf293217342ec869715621c0228cc10d28f61b943d581d703a21e942cb8ce11772148c3a18b850202146453d8ce30afa2c9a28cc8c5073e4a9a244c61d2931106e20785950b2e347c66e8595081e165c24b810d0e824a642578d1c881f164c2ca8489081e3394244840f0b2a164c480440f881e078c28f841b1b7e0f4a20dc49709124a6420d4489881e078c0868497091214742de857d0df912262448497081e122c28c848d086e0f8c38b8591021a4cb40868593092e51ec54085eb0c062b3c35e8b2b096e33a228cc7bb0a322b32245c1ed0b22125c3e3848b07c21034243859315022ca43b2448b8a36150c2464489881e07b408687c10916122428d83e50daa2bdc28e8ad295ef1f0420781ed0916146c08686d507ca12240f48ad3202e2ca437c4ad38d1e164c5948b9c95631d843e34485983e33f2207cc57081e0434a3d8ad315ee1cc43a08ab108720f8c086947b0b261a3c2428ba1159e33a460f8b3318cd2bde086947b15a6315c20785930a5e04c4643868f16862bdc6818ce90a762ce2643c40f15a6125c24985151563307c5584c679d9614ec68181391d7e39b427d845d1b2a011c6b64c578a3a043462b86fc918b15dc9b988c498af103c24b93ea983f1164a814ab18b22) (ReplayFast.packedGroup 6 0x462a62bc7dd2a49307e3c8930897c70b3c92242ad855a0b943318d9d00120a2a5dec27d28dd2ee61dd93f08e8b1d147bd874517723db25cec45b17392ee63a2845b1ea12e76224916e8527177c1494b9797123f941319012971309a482f40ab81560c9a5c2c69101092dae170808d05b125ce1be9501051925763008d4e92a7496c85248d780ea010c14248538972214c91148af897250ba435d2a90009215e1cf92d112ba25ca425c39f10960aec917484b92a6401c1638f288e8f051435f47378e36552a31ec53b16f516fe87b8f2b05724202149c2932599094e079853b10f22ce428985df04a509565cb8af280cf0fcc23484572202019c04980971c46093c0f9814f2031093e0af901880cf0fcc23490a3049e415422b910108d6441c1a2806708c6440c2df95b320121814841866f0d8e32a423e82548c0b098c35382c515a6215c43594f08b7f019c13186a70c2a17bc234846307e6440c711846b220e115c880883d107e21543f687f115a618fc841871f0cde1b1ca508ca908e211f487f805b081614242d7852d02be4e1212ad213296a0a7c1678398849f019c2f7845708d20fcc8808463220611ac88390a3058a1a9c12a824f27e64022127d0a32b6609a412745b788820d2ca9c424f89be43fc309883f0fe218fc2d7931d049e13c623e84c4849f1c7c03085250a5e48ec0af824f241a15041a5425580c2428c26f90ff0c26086431683e3013609641399009170a56cc41f87f10c7e1c7c2d7852f029e01c40af84cd28ca00bc35f87d908fa324c2c24253995207ca033c3f308d2115c88084632206019c82a846b220e4424278861f0136428c162827b04aa007404c825305fa1ae46be8b8484ab11a41f9806720aa018412a43458cd614fc220425588d20fcc884806720aa115c880827b0c3e094c12a83450695137e23c806c86974e9c658843c868b11a41f98457220211ac88384632206442431e806720aa13c430f8f9b0066388c298853b0a7e413c882834b08f616bc26686bb0f8e0d149f190f90cb2181c302900909fa1b2c26f88d723390d2e2a0853f0c3e1b1c4b784c7098a0bf435d85b700ca1f1c1a581f289e311f4a32406787e611a431e8f9b0066118c881846b220e115c880821109e2024c23e872f087e1b1c29d85d72106413c882806701020f7487f805b002221745c444f188d20fcc11c85bf09e2420c22b910108d6441c3378099274e14fc6549213296a0a7c1d6839889e311a423183f32206115c88085bf08f611c45b590ff00b6185c1ec82110c7a3e6c01991091c4611ac883808109e21aec8518ad310ba22bc008840b01be413c284853b0e6d13c6040846908c60fcc8818457220216fc23d847116d643fc02d861707b2084431e8f9b00664424711846b220e428c56982e510ba215c45780111096102c06f904f29c2142429d825904c213c432d90f90e8e1b6239bc6d909e116fe234846307e6440c5b590ff173a115c88086c72106020415c805b07b2084431e8f9b00664424711846b220e428c56982e50b7e217442b865b0022212c82794e10a76098416b90d10e6e43e25cec3f308d2115c88086c72106020402d83d9042218f47cd80332212118c8818e2308d6441c35c90a315a60b9442e88570022212c82794e10a760964130843b21a243e439b939a96d70fcc234910908c6440c711846b220e115c880847925be0074035843d0a8207cc2db8b9c8c7b11a41f9910916d618f2397c09308fa10f231ec72f0c792e2656990a28e5f0fcc2348463220611ac2d791068c7b0fcc23484632206388c235910708ae440431e853f1712486423483f308d6441c22b910120aa18f429d853f170e118c8818e230e5e2e74238847908fa10dc21c90ff0c2e016c5dc840b1162217c4238bbd0cb648a412c86071c9640225dec3f308d24154235910708ae440490e90a315a6420ca5a829f07320ecc1da858e977314242924b9d88d2118c1f984c522052e2635c847b09851cbe3da86bb173a130a31ec46908c60fcc881846b220e115c880863d0e5e1ed435d84c308f22e248829511174317642e886529713133c5d4472f8c7a0fcc2348457220211ac883858703761614231910305ae388c5c4872f0f8e43445cec47917511cbe3dd91350f2918f6235846907e6441c2c381bb0b0a1f5c31e87bb0e5e1e5231ec46907e6115c880846b220e388c231910305ae16143eb83e30f8e19ac22080270c7a13325c4c6d92a212dae23483f316d644225c3c541034a161a5c2c14525de0b6a5b5c27b00c24b822dfc08104b209ec14090552012016c17280350b7d2d16a8e847910e2004c00a94ad082d2d0e36a8b398a7613ba302c6030c0a442a1b7c71106dd2cde1b8945e966712cc83c4b2982d60e940cd4a7b8fc629ea575cd9b247518f63eb86b90c792b6e2e785df0e0111b600a803f008611b2569c2e51bf92b3e29d947091d70eec1e848cd8bb2174432c453987764fea23ac6db0665073e216875b02de38c429c88eb039e233423a441b840a106a566c6cb01c6523206ec041286d035e06b81cf01b91ba61e18125106119ce6798673097612e459e4673964a12fc66c45ab8dd219cc3bc45398b562f8c29c4ab1889e483a54ec305017a036253ec7e70799260e2548946832f12d40cb49018776506a462c7cd20d921fe3f189009067)) (q (ReplayFast.packedGroup 6 0x4e1c523857f166120964ba8a4b040a154c2f285d32536513452986fb02d21c2441289eb062619dc9c490f6904b1f3458f8a370d06166465b9227146a291ca3588f3252d14ce26480b10a6517a619a89af0fce1784102841b23ea092c9b38bb50bd109c60fe8270824f047c0938ac28a670f7c1f18fce824f049c4d7853314620dac4cd4533990e174c00d92050bca00b401485e125aa06f41d782a106623c544f781dd132d0e0e1048382861f0814a264127827a28c465f92f0823f2b0c4ba8b2f061e32dc08f8533146217940168331163e0f841f29439197e12e40fc8a37146a28f44ee81690b3202fc1e0816b024e0d7c9b1468781362ca2299c11f061e32dc4ba8b1f14a628d409283c303f2154c0b583a5146e166405f87f7104a518a08fc975163e047c05f8a36823f0c3c65b89750aa6047c4cd85e5005a0cc451881dd84120dac0978cdd06a104a61b5812f2469047e58f8129196e047c0b58a348253164c2cb8599151e267428f8a88823f32dc0fc8b1f13be23fc4cd8a3f03ba047c09486870a66278a343c9e1146e260c52341dd87861fdc0ee8825111e28d4529895107862c7c17183d50eaa0e9459493e51c360c7451b81690f961c243bf924d12121a1c81149df878607e4418811f0252277c4f1c023003601da4f0c1290a3e28f2299c3e107ca267c5548533279d277e4cd83e107ca4f3c3da851b14790c3e18789ea8a671ed428d430f92ea2c7c649934514fe291c0c28029003602b42a98a37014207e41ef83e3095214cc1878f211e3e113c794453387c60f944f183a7128e23d44138b290a66277c5a089e094ff324ca3388ae94c30f8c1f28a61168229fa649c975030a00a400d80ad0142292c1898f290cee294a597c1850052006c64980ad198a27ac66592f106d602dc2f2802d005217841978b2e9997179401685d30052178400d8cbf065e4814597cb2f05423c52662c1850052006c0568cc4905720ac2994cc58fba174c01485e100360f341d882a1240a3c544f54c938fba06142e9802900360eec48083d103c6331490e933704f208d46494cc5830a00a400d80af1989296e52d9439154933165f48b1f07be0f8c2648fce97d30614014801b16a702bc4c24b4f87764a8a4c2c3df07c609024bcc97928722612561c97516a62d3a55ecbe9157a1f545614be98fa21f4c55d4bd5840a0ef49724b5396a62e5a5dad33704f24d9a5cbc029003602c431c4b53a5360ee451d92a308361ff458f83df07c6132459e8645239245dc5a8c44f23512d3e014801b169b02bc31c49b3936650e44e24b4b87c60f94a9f4b3d896a127c54744d3935e291c5218169278e134a598c42d14852cbe3ee83b113ca4b9a592c57f0ff91dfe1d2877e9643080406d880711f249c258fc69b07c20f8c0668494963b0f841f1868f09292c6e1ef83e509a20fa48bf48b78d1e1232459c7bb17510ff651d8023003619cc1fe89c50a3e01d21fec9bb0fca00a41ef801b07c20f8c457820b0b7a130405789bf07d20ff47a4916508aa4582457c023003601d23fec179280d19ce10393fa8c8b15cc2ae8ab68c730f7c1f181708c1f2ed49de93f88b6f03343ce4537aaee496407a921a8a330db41e644b986da1c441a881e124e511b62e685d90c8a0cfa088c203284d016602c91f7022201ec10487e707070dac1e943418406555202cc05902220c6c67393ef00f61f9c361851f09890c6e9c193ef2a99044608883118cb604ee51f807a82230164181813b07f60c449f7807b147e2f243f491e502210c46181813b062104460888bde8623018c03b8045007e005403d938300da183c29b851f099a21442db83111b5a373a188c4cd041248342a0895882232b8c5f08bdb02d208040884303808643b209dc07b00b211b40368cb1050e4e0c8fb813b0c4a14dc10c957f00c60fec1f092e102c6057c287932503e633540b280f5012a00bc022831b0a3e14840b18bc928be0d043e4839f06060c4425c83831a62539c6748d330dd6146431d89f68707080431c8383111e23ec9ec945719d918e61008ccb198a12ec5cb44b996962d4458f8b5307061d5437585690ff90c4618d8311062a12e457c8b2b169a2d3c28c86390dd627da25cc39f09722bcc5978b1b16620ee4375856926ae2b6225cc4b9115e22cc45b888b11f20e0c8f3856916410c0e339831516762c7459288af06060e0a339c6731a262cf468c8cd904022e5a236ccef00f50166236806300ee010c03d900519de01ec13f820900b111b603d8a3f02d201ec2368ae10e371f9c5e446e38db213ba236c07b08da1b8c5ef446d95c6018c03b846d07f62fa438d84bb17a92fa6673855e88db00fc9cd846c97ab080438d811117c11c6e5f4830d17a911b602182e1075a11b2312c6250e365262679c36b262101fe384807e99e305ac2b783a1014e0602088c7d50c6a0442677c16317112e5e31d811097132e247f58b9699cf1a3c6da4ce3824a0d74a1a4c678c02319a1a0c7dd06824ffc1e64ce197ba0c545864cdd8f6a0f4a66ac34720d5334ea938b7e992b4fbc4b78c94999f173ca604ccd83c61edc17e4cc7889e44ea64ac6c705f5324e05782e098c71b542774c5998b2318c81485ef204d324637a86f70bd5321e1dc92d498cf00f46334c5d996a12d458a46ad98ba1ab4a284c67a7ae0fba62ed1790d56) (q (ReplayFast.packedGroup 6 0x1bac5cd41298bca174c37c81690fa228ec03f83df07c629bc53a856d0dd619d48e1918f23b604a42c2874d19f9134e1f58985147601fc0b4802900361fa495192c7073e0d5c2698a7523ea0eb405a44d38cea2c9c57843eb80fe0f5408f8a1f25460c1c1dd89f287ab4a8c0edc3df07c60ed41db8cc080ff01fc51d419d87c6470a094c56d088a113c649933a80ff1d6c2f285d300fe1be41bd8169005a008c01485e107aa0f7c2ed83e107c60f94375857302520ccc08f82a304ae0fac0ce807f0b0a33f43d9858f0eb605a437585e50ba61be41ef83e303b60fb67f6930722e6115c7aa419d82d201fc0ce875b025226bc1bd802d0bca0ccc2b986eb0ba61be401180290bc20f541ef85db07c20f8c1f2811f0546095c26983eba37a474c8c4919f223a426483886cf01ce0fac1f686170cca20da269c7e907be0f8c2d78fcf03b706f48f941298eb615cc0b486eb033a17942e9807f0df20f7c0ed81290ffa134c8c441298252076c1f083e528721d6c2b981690dd61f2c3aa819d0bca174c03f86f907821fec59289c50b2e1954481867f07be0f841f185af091a26fc26992dc8ff70f841f28529a8721492094c1db07c20f94a1c8169033a00b41f189b3164a54b409485288ef3113c22291ec83b70f841f294390eb605a437587cb0bca174c03f86f9147a076c52146558dd61f2c3aa8933128a50cc57b877c83b715cc3aa83df07c60f9426881db230646dc473844f128a1de231cc35d2b4517b62a987fd0c8914e665d8108833b14e41d2875500fe061432a858d0fc217942e986f902d200a400d819d16a614e41d281690f9605ac54f81fb13f6026c2f6419d8f960f7c1f183e50dd646f48e991890efa114427d819d129d14e603f81850caa16343f086391546061401683df003614e408a899f23422a1229ccaa3156e147c29c8a848fc315e42ba8aa28eb701fc52946558caa00a400d818516991956014801b030a02bc32a83df07c616bc7e7465580fe0f841f288b28c7300a400d8185015e17b603f81850b1e18e203fc07f0e5a077c35983e107ca14bc5d4816319b9126e3e887e080ff01fc5f48a430936157451d449b8936125c521875b0b2a01fc1e08169023e4a6c4d989a7119226fc4128963139e26ec3e8830d0c6a1a1445d453982d20f7c1f283e919b245fc2688a89104a3bbc6e286352309134e1f489ba893701fc0c983df07c606647e741cf9e9a33e47b441998052006c057407f86f605a40cc807f155e073c50284778052178408f82a308ed073e4c480b7893a047c513407f839e05a40cc87d3023e126c471802906f617841518477003602c426985ed016e14e403f45ed8fb217942e983e107ca4ff4a33858707a21bfc0f087970caa14a2269c39f077a134c4ba407f805a008c014801b13ce25ac50089d7096a27bc03f89f48a734c9c014837b0bc20a8c29c8a1d12da27643848c2f144114e6144849d12ce25e411d904518fe3ba224ec4b504023e0405288f9100e2a7224dc02906f61784151847713fa33c494d89c088ef00a400d85390776081405782dc839f066454f855d023e28a40e7888f151e232459e898c839f047c514802906f61784151855d0bca174c1ef85db0036125c4648a8f163a26340f18a830a720fa450480b1014a255a0ccc16907c20f8c1f281991446073c5508abb1566238c55384cd0bd9073e0cc8a23163e2af41e08169039e16543ad847714b628a4597898d0f620c3425b8923105e2a0a23bc75b0b2a2c7c55e83c102d20f841f185570966169447d8477120a19fc266848c88ef1c1c3848a1d0ff625e20e7ca99155e289c4c485670966169405e830d04024d720cccabd07be11c4264811f039e1a0c24e819915322abc51389890ace0c341008e8d1a2211dc04d88fc839f2aec5598a2b093622da0ccc1990aae126c0e74199878205a452d8199153d288e55e83c102d22a1c5478a931516164c47184b30aaa1d6c51285a50e1223ec4828685023e288a459c8b319f933fe37f930099fb0f8c1f285512a62152267dc5051ebe06e47e14cf989f23dc267ad1d1230e13e48ed4ced82b2045266cc3df07c6157421683e922d930be31d835b185d335634786be999708243ee83bb079d260e1f083e50e0e260a4f0c3af13c133161af8168967b125c4478b3c94b70f841f287070e12296a3f0c6350fc133065b1824094b30e949914a2587c20f9452c9439151125e61f083e512f1260e3848982943b0f841f28a1d287228924d9c3e107ca1c1c38489b2992739ec47a48eb8fba23aa42cc6cf10b12ed63aa875314d52cc617082db075a0a8a597c6830d0a2a3c58f8a289587028c4c64aa98146344253fc1eb0f8d297ea1c8a3c948f1804aa149e38e220d3a42cc0e706fa0c8c42c92ba93c305dc1ca49df8b2e1654270411b805a006c08d49dd8fc60f324cec6010449266e30b8cc0932f1d2c3dd87949307297ca1c8aa88c472e24311495187860f1450e48b78aae2322396c3e307ca1cb2447c3e107c622da412c3e107c61a3c260848c8d6715f45a545e98a4e54ac28d45338bca00b4093c32f1fe5047e58f8ac30aa625d408f81270bd226bc51b8a4b0d0612ac41289dd062a223c4938533244e376452387e32abe18dc0b44533949628dc3418029003627ac3598a530b0614ca447c4ab017e154c47d88b9252e) (ReplayFast.packedGroup 6 0x435c870844d21850bae4d58a450ab62902174c21d04361da41ce42a383f615bc25a80a31c81076e60b80e4833b15442a587610b1d066e2fe83ee83330dcc480419386e61944142412985a64e7a093c523099901fe365803d00fd006e00d8a3f115d047e9ee8526823702fc254935d067902e68018e89218502de05082891e1902d6442883e80ff13e49c5402d8f9e4d3a014c3af1281008e3848638803701fc1f183e5023e008c24b888f003614c45a08a650932298200dca3b023e008c2f285d3016e1be40ed80b50036125c447816907c60f942c680290172117408d91b7005a3d9a08dc3e307ca13e467d40b987be0f8c8b986eb152e12645424029816e28ec08f80230bca174c37c8497111e05a41ef8445089204a4375918e8037125c01483df00360f8c962819b194211140578f4e816f047c0118497111e284c011849703260f7c1f181991eb102d6011811f092e223c5094023947602dc05c80b7016a28ec03f81690bca174c1ef83e307ca008c37c819b0b0a163c5a08a750dd606748db9173260e00b627d81b91f8d008e05a811f147601fc2f2802d0ba60f7c1f183e50dfe066c011916b22e613f47d88a3523c2046c24e8f4b22a60a8c4f540238ba6179437f811f0046127423b4023947602d42e985e50dfe066c09383e900450a8e1ef83e305824302093c2a507c60f9415191b70a0a3f0c0938f5f08d246d2151c2a507be0f8c27c84fb1f8e049c1f6419b87be0f8c1f2916d236213e48de4023805a008c014801b13e9049e0dc8b62816f02d451d85e50ba6049c0cd86ff016d066e1ef83e307ca066c2d7916d09f246c20cdc3df07c60f948b484f9234d02de1f191af0b5e46f205aca3b00fe05a42f285d30052006c1f183e5016e049c05a8b410d662c9437c8a750dd602bc0cd40b5816e049c08f8825147605a42f285d307be02d437c81290dd647b422791fa83370f7c26885af07d60f52094cab7085a2a5a05ac07f023e02dc412819b025226142c1811f0bca174c014801b016a1bfc24e419b94d610b45324129823e049c01483df00360f8c32283b70ce5049e08f8a3b00fe154c2ae857503b60ff45a58a6b076e272205bca3b016e02e62a9867f1696076a05bca3b00fe0f8c1f280b70a622d0453780b9024e0fa4530412787ca0f8c5a0807f1c1a26dc0fd872d02ca1d840b487d30b4a23d44618827024e174c2f2811f054a199467f412787ca0f8c5a089b700460f7c00d89f3287a2d8c0538f1308de0adc0cd40b987ca02dc1f088b2816f28ec03f81690bca174c1ef80b701722abc530812707d21be42c28a4f156d02e608f8a3b00fe17942e980b914de2a0c1f481290ec60a8c2c383b719fd0a8e54183e100520f7c00d83e516362a94a1c8533139a02bc56193b4825328ec0b485e50ba60f7c37c8585149e2b0205cc595023e02dc58e81e901720f8458f8a3b00fe05a42f280230ba600a42f085db00360f943e985a511e623e440381270df216145d485250e0a1eeca1c825712a22e5c094809b015e0bac53a8bb512fa0a8c50f86eb1206080406c82e921310bae2f2802d07665312094c595163e0f7c1f181290a6a240c8fe84d10dd613e451682eb20cd13468c484511ef1049e08f8b1d03d20f8458f85e5005a00a42f083e50eb6049c3b1849d053e0e74294832e893b1d8c1da9300824f047c58f807f02d225f450f849d08ee27ca05bc4d1146e14bc21687fb016e01fc53585e5005a049c2c340b782d2262405b8a0500fe29ac08f802907be006c1f185ed0c8b02bc8dd45ed84060ecc9fd44d1955e10b45474127824e161208fc11f14950fae228917c87ab0f7c1f281ce83b71f842b985ed13a504a61ef83e307ca46c48bf84511ee5047e51d807f0bca174c08f81db02520f545a58a6b0aba1bfc32a412983b6047c51d807f02d217942e986f9025229d21eac11f14760f7c1f283d50ea24a6c016801b19d90f563c5879107aa279439643d5a5361c1a0edc11f0ba60f8c1f28b4107d6076c26883d50e0e19747f943d589a2076c19a83e507c62d0451d85e507be1d441ea85870e063fca268c1db07ca0f8c5a08a3b0bca174c1ef86f90b0a16343a881b91309076e1f283e3168228ec2f285d303b61be4322865483b728ec2f285d30dfe1d8c1f283e31682195433f87db03b61e5a1f5c11f09a20faa32ac3df07ca43c487484f9218d13461f283e3168228ec32a84d114851d6e2f285d30dfd1c1e1ef83e30b0e1c1c86090dd08b616bc93a470787be1c1c86584450b5e4392383c3df07c626a422785af218519561ef83e307ca431486c844f21d5134e8778ab121b50fae51883e507c2297a094c6eb0cea43da08fca3b00fe05a42f285d307be0f8c1f2811f0e0e1c240948b4107d6191437c89830dd619d432a91c3231e1de42c243eb823e0f9438283e107d62ea2094c3e107ca29a4a1c8a56823f05a43e88a3b00fe0f8c1f284d302521d6c259811f0ffa159c2d28531168223dc4f98937106e01fc0b487d10e5618d4530483786ae2402332c07f0cc91ff609484d307be0f8c94d81990b0e05c208fc3070626047c4b6475b823e28a4186898c8cff159c2ae8aae8ccb28d41da89ea8253134c0b487d1147617942e983e307ca1be40948b410c8a161432a8ac10966169447b89370cca1a9c9c487228ccb0f7c1f28cf48cab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbac30742e981ca060c1d88ab483b727c40c18a02839727a410080e5073e0c04050882b1539064e1d680e4816f030c12089ab148a25c405b8529100a294205bc0c31492090410b80270436006405680b70e9a064c468896883270c041e2821d042e086405e8305134227e450381f902d616640c99467141a26543e98ff91046076a05bc0b701860904072839f060225844c0898b12d207ec0b5828927f2219c43188fb111a4eac3cf85ac816f030c1208301016e2a3450389cb051207e405093f9277a2a7205bc02701860064056837b060202dc4d582eb13d2028430740b78602086c4de80b713f1030e12080e50602030c1dc83af077a072c4c98a1114e62a5455f8289014a183a0e5c0e5075e0ee406182410396291407283af077228cc10080e5073e1d5417493a913f10ba618083ff10ce0ba49fc43ff8f9e30ca0e5c0e5073e0c044c0898b12d225ec3e7875505124fe4433886311f622349d581cb0b59030e524824101ca0c0410b8219040a0ee41d783bd0fce1d349e783d303260da44f483051302264c4c5895f132225dc06186890f9e07fc1ff424192c6175401385e3003214d4056843f0481258e07283b9004e178c4abc43f2796175400c824190e209024a8c91d12f5253e48e8a6c80d701ac6d8494582e60702484c0990cde0a7a065c0cb005d23f6031839c91cf12fc100935e91c70004005810891bb1d843ca40698f721edc0f98069025e04b46e9825691931f043db874a918717ac4aa8652917707f49bb882e916f188493048b38c2e016c172840b2422538200dc01b192111b600d846c915f006ca04429380360a4a06ec01b01b91c5e00d87168917006c245433f80360cfa0bec01b02f9223e00d91de82e7006c0b9488580364222325c01b0c95220600d926a9073006c9f341238036048a41bc01b1a79043e00d810e904b006c96547fd803632623fdc01b26251f8600d92cc8f63006c94a4797803649fa0e4c01b03911e0e00d92788267006c099412d803604b209cc01b027100be00d802e8bd7006c2f542f785ee0b6c4d64781857a0afc7a947798072524a10ac1fb0429061e24b81868ed317d46c2460d807a18323b1c60320910ca62f383288eb700f44ce45198fc614623acc5f528851d4613993ae8e9b25941804129811a04a2086c10d1b0d1cde0868e108e5b043472e470d821a3ab2383c10d1d511ace0868dd48cff04347134673821a38f2332c10d1be919560868db28c8b04346af4639821a3aba315c10d1d1d17b60868ea48bcb043475945d3821a39e22c6c01b05c60c04994455987864d422a7c1fb263508563e78bd08243085409044ab807a48c2194c71506510e9e152875887471f4c2a743a19c163682157c2af2a2d0e1e25d902c86ff0d7473b434d87720392175c30114660ba614489e882df05bc1c341db93fe23fc39b86e913d90396072929b03b50aae10585bc83b70ba44f4821d0436039498c83a110720aaa0ebc1db0ae2075a0edc9c70ab2272a0ebc565155905960868e4e81cb0c0410e821b0ba60d3452880e502ca29740eb89e114aa0ba44f6867707460a2484641d794a203942e9834d042e086c16c89b1042e009c10d8019015a27b41d388e882cb0d349fe81db136216344f640e58ba6039453e8a5114921f341808685254e25c452280bd040212fc1e687e302d2059459b899882cb05941ff40e594a2174c18083c506e20dcc2f286850f9a25c40b48999017a1c240fe80e502ca28cc3aa82eb03ae1ec4484886511024a841bf901485d70c0434280bd03fa0c341e28e0326a1059618083c5043a086c0c18397072a059452040e592e2294418084ab13560e9c1d289e91466060c07292a305d6026c6888a448957087410b821b13c20b6425545e594924ff40ed89ab13d216361d3858c869b087410c8369069e0d343da81e1079d05963a681650b2a4d422f0c37313b9071610281c48bb7087410c8cf28ba70064010807683b71f9c6ec81da8b1b0a94013801927fa02b4155458384124b9208dc7d502350e864f48a33074226aa255c9e914660e8c52844a985f21edc0f183d287ff3fe447b887d11fe23cc2c983c30e1240543748a330702240a180c3ff142e0c042c184a909910ffe1ff89db142e51a43db93cf093912a610c821b24bd0ffe50b82190436497c50b830107fe1634255898f09522a422c6c5d50bba096410b82190cae2f321ffca1704b2160c10b82190436006455c84ab179a4cfc51f83fe8957160c50b8301095616344c544ab8b06285c18084bf09562a322c6c4a713010c06066869b0601160e00c85d510e2285c10c93ef0436497ca3482f903c6179c79e8583182e3f3c50b821927de086c92f94690f6e0be40f185af2831160e3db84c7042e175410d80190b7a21c47e794bb279515d610b821b27963c522aec21704363c522adc8dd20410aae10b821b0ab6157477a82ab1fe9157615382bd1e21156e10b821b283d14d660b8ac88a67145420c452987760ba20e8c34f069a1ed40e842e9842e086c16c418383060ba2268c7830f3e1e0224ec019004201d223bc37506e601ea237c69b12dd10b630f827b25d90ff6287938287d700ec2fe92ae87cb1cc439e87c687c7023c9e243e1a7060f7e312840087ab24c401c916687671c34315439d808a01da19ec33d1ec2436c22290c6867b) (ReplayFast.packedGroup 6 0x36006806a80e70034039459f801a22da2cec00d11850f9600683e48b3700349ca4589801a1b8a088c00d022115d6006921882c300340b04475801a11d2129c00d04a5158600688788abb00346a54535801a48a2294c00d1241147600686d889bb00349964065801a0192261c00d2701128600693e2885b003491c43f5801a3772183c00d2a650bae00686da81e7003407942e9801a1ff2144c00d26a907ce006895483df003497441eb801a1ec20dfc00d0e7503a600680e882af00343e34055801a07ca027c00d03422f2a006c00d009e116c22e8d6f088a562474f404f809e003402a8d6b1daa5692027c04f001a56546c483f505d63ad428285fd007638fc0f7859b0b3e1f0c2939317027a1c7c5668ea72ad638a41a882e9101a10b419b8dd680ab166c2cf85251d7a04f4006815702b201540f58c770bf217f476e40559d7a055c0ac813d0e3e167c2ce805509d21b240df81eb809e36220dfc00d172a013c75a4055801a0a2402a859b0b3a3b146c685fd189600ec282876d098621aa0abcebd027a00343a08d6b0be6056462d8ed50941020e030827b27450036041800d0f72166c2cf87c30a4a149c9b593ba81071f143dc859b0b42020c6448c83009e397c25386c31915020eabf8e57010635ac210804f1cbd020e1fa9566802317642e88656801b06fc0068d532b12396c737804f0892397a006c1bf00220bac0ab8033001900460418081060d0036aa981bf1cc6038cabf8e5705d6003402d8d571c6e35ac132821104720f743f58011107a213c3ac899b1b520cdc3058e230dae07ac37f44c3830a1622250cc771d4e554cab58eb5093238a224ec83f0fe2537a24cc5fd266111563668337251248547ea43b38bb21bfa1cdd425133506fe14481bf00a90d4e00993b6852f06ec93241eb8512015430587c303de0d4c10b87c50f7e07ac36b9309065e0cb43c880170736481414b801b2afe0eca223c3370f5510ee020811287ff55d422143f582c6166c2cf87490a590d362ff8e6a860f396cabd8dec85d71d0498b42e98d921b2c36692eb1c5500ae47c880700550ac600e807685130ac42ce85a1051210ea158c2b10b36168426182ea85631f143dc86bf069a16842ce82e908760ac490483071d3d0d362d0859d05d210ec229844d2ac20ac49048e6e85d31ee414482b105d20c1c74f844d1cdd0c1e23284531cb50bae175845f08a63a42175ce9f088e3ac2174c5cf0bc6177c904833e85630ac46b784551d3d0ac623584531ab50a262e7859d0b424a0c21e83f5051239bc2358d52851311942338d6e84771f0436f42198f9e39ca0edc70b2a79075e0b18ff083273dfc158909e80fb0b4c0d8807c8307235c03d40b78d9a17dc3ba86630de224ac42a886f12e502b607184fb09b9009e2b68561195900862bc8bb08033086c10c8217060200644b8830903ae27a40108a2f0476410c7f182b320a100862ed849c803325c401080e5004e086c00c8183016e27a452883b1077a0bac4d580ad01423c3205bc021016d060e180830513d202de2948a508043276c010830112e20c340ed8a48804325c44ed81830326008405b82418fce488205bd3cb042e086c05b84b70e9e27a20c9c19303b7519c24e419394920d340c9418383064f2c10b821b1e2a27a20c1c021092e25c40c184c1060202f40728a4527a60ee44d5418394920c040eb81831356076c4f4891d1465076e1d780e483af0d3429a4193860209bc4d5416f88d6432a06cc2b92081030e1b88074816f15d4505402b84020362010c0210056127c2588a7680572604010849912fd008605b802b02de064c0618020839715bc554419381ca0c0454a83bb077a0ec44fc89bd0fde298a0b7c02b016e008407283011302264c1de83bb076225844b4897b03f60c1c14493f910ce23ec911402b92e202dc01083010d0a0c3410084a100560c042b8811b817a0c34473402b8cee00ac061c301061a080408d402b81ca26f41dc89f8804300ac01080b7018603941808abf13960ee41d7894f140d030e010802701ca178c06183b912ad030e29a8217004e086c00c80ad1e2a2682015c301005602f405b830d00420b8c34f869d01ca0e7c1de83bb07621f744e589bd134226d42cd816f0512271c84d92a10ec215f421588670f8e152445c8511138638944dc402b804202dc072896100560ef44c9402b81ca0c041dc83af12a225a2010c971016e030c0c98027030a00640568021005627e450380a303f20c0405e830d0d0a179c2ea85e30bba03644008809118e249c712882f13fe1474507402b83f20c0405e830d0d0a02843f78a9d14da298c4008809118e249c712882f14ce147453840218056008401380190aba27d20c9c0e5077602dc528818384de0c02061c0e5075a030c0728183076228420c1c0c3032607e4180818301422a7440088c703962a547198ab483970ec4072419381ca0ec44c940c3816e060c180819304de1f34072839f0602261c4b487530aca19dc94e895a816f02dc06180e5075a28ca061c971016e030c12080e50602072c5038a6d139602840c183b103f22a745568abf100605b40eb88272615072e01380c3003202b41808971016e03941cf8217043608040e589a1136a0c140c183b1138e27446558ea28397080418081cb03b60c140508a9d100e23e44a382e914c6)) (q (ReplayFast.packedGroup 6 0x7ce32895490fb2518423682c303e6006a3a4d431182508561d2821486271ee43cf83128e6b1ef43cc46f982fa152a34dc7cf26c918be26e86f88c474b8c2a845bf84ba41d229ac1630c450c4e801904d04ba42c2182c50110110b1e2248f62856b23a431782b5058e3fea17ac5cd26710ba604b817d08850af68cd917b083e472a15cc43f1f9d0a9e006882f00a90a6e6bc829b05723e4a14dcef305663c3a0f5c85700d2268c968416780d21f12094c0691096400478e82cb217904763a9845d088a3c82069c0690b7d03160fe8adc80d301a4062811d0f620a9c069811d147e01a406282a502ce1f9c361939b04120f4c0949345279904a60b09341012a4b2208ec0c500f5034eaa280c580d203143a48069018a193c32482e90536006415382a5060a04744688735258e0c3c45b869b0aea07ac069411d818a0c3c46140c590324f7c40c806905d20a9c1528129023a23440b392c704f20bfc062829b07ae0a841d782f4823b0a940348819023a4b1a094c8190fd201a417482a7054a059c963827905f604a46e9829b117236041eb8535194a180c1d783b1057a0c4c46548b984ea012446b481985d20a6c034830510320a940b382e900d209ec45c48d79fce0bea40cc27b27de22da182c2a51b8e01a2174c2e9053701a414d827b050641fa14dc2a500d2235c6e3828311a22064034828304f6194415382a528ce406414d838903a20c12125c20504950c16a5883050fd5235e15282a7074e053c46181b1118f00fc40648c3854a02ca395c7d10e5522863e987cb1a6521ae62493c116dd1e3e2fe860116b641023c4c08f092908de10484c280d308dc03482a515c201ec3f38a3f02ce1afa11bc2a7054a08dc1d3803f165a208c04480b0874f00fc3c4438fa2561c848be42378f1e01a415382a5046e23442af868b053a1a54aa3838f100508de3c782a504fa010c11b82c3074d1e3e03482e88c4f189c3a5871104ad1e26596901918f223c414443a187424f0ca1f902e8bc71f6435f4231846212821d3c1670abd0c0628e92e285d353bc92042c58fc6178a14cc789053108c63dd838d06a101a615282c5147e059c00e855f00d2016403b83a7073a00fc0218230803b00743c742c580d201ea15fc00d082908c611882c5057e0c0477b40e981d20ba2404c8a123b51efe280860e8f3b183c28293048f1f004c435478196fa0d7463442a398de0d745c141d583aa0a8a1c8c16305090c0677c841f1df9047e08f852e80d34de403442c182d2319495a8c9c81a70e441df4069854a01a4160804304e60bec0699204858301a415382a500a21e04963878f27de010c16092050602078c06485cd0c160ec4a2684170996202418983548f1f09cc0344781854e2f8c03447198bae1c7238ac0491fcd0c061718301240a173c06987bf05410b0602182730582481236ccf550e423d422e0c0f325c50a663c78156849b09342808503226509368968505229509262cf8416819b1c6438a85ea80d30b8c18082a7054a093414292c70492091c0668069053228fc18782f485334b1c45b881911a232fc1718301054e0a94a6393cf041201c43ee8299077e4b5c36c831b0f390a66171830105320e3c096805480d300fc63c8b2d279e0824034424d854a0dcc1b88167049a09dc9f788c300ea01143c08e7f1012108c2e08b1091870a940b388b9a5660bea45bc4cb23ca2c4239fc78702ad0bd615e81170e7d033606682f50996479484b466b8cd6055a3c0c78120611c762ef871c8e7f238476f82c51f051cce399873f02ad22862828503230d0c4e4508b0d0626327a450d37d197a0c4c58c4809a826322a15ec7ef0626334a153c2a7054a0af494842c181a60bfa15ec2a5057a202445082a7008648142e7829f166e406215ec8b714fa22dc43188b710120af41228b3705820f32404c809116f09f415340a5814e029456c488fa90e3ce2431c3cb079a078c9df46df8d8e3f3a161c8c90dbd0b063f194c6857b0af416182c11e7d0af679982c5224906760ce8586854f0af443182a690f30a94700486b803e223a2adc7bb0f661d2a154c1b303520152153c2a70552156a15ec2a7245d0aee3f3932e854f0aec15f82a7211a0af47a38863854a4aca427c20324190aa615482c31ff520be28b8414905705740a685289047053c0af8054902f07bc12b480d8a5202c2404c2a525aa02ca401c24f2032053c02a417382e601523fec0ed005d1fbe5868acb02022b5a3f5c169134a2dba3e3cb11161e439209cc1390a351f168018f23058e42ea3e1c335133503c607880548f7f009445747b9a02242c412d905c8f6328fc32d479f84c2099c7f4454785d60cba0bfc54714fd05ee1fa8658829305fc0bd802e821f011c0a481530a52043c05781a105111d4e78f90c3089643023a7cdb50a191d3663689a921ba1114865473b8d0a0c3441746e3825e015236dc7df0ca24cda36cc203241a01c40b9410f803214a4023810f015d1a4e0f4928123d21a4c24946d385a24ab2368c6cb01591a762f892028d13244401e88a3289d19de2fe933c8caf068402a460f8c1e195c7e984ff1f69195e27984f51f75183e40b8fd88bcf025402a45e38e2253aa2edc63706be1ca2242c755074a12122eac43f087a19ac2a645a186e629f2035c6f900d61b4436986b90d76055a035ce070df1) (q (ReplayFast.packedGroup 6 0x2e687180b9219d279605981b31019091612293ee93c32bf403492fb187526a69ed89d88c471614a98952f0a1e188a2eac5d50a95009e01389a88f73164c2cb859919ed123e4f087b9091d2786871900304d642c20eac1d5032d276e5ac8b7c93b3011c08c455783fa0352013c0270aae32ca010c56d0041275e4eb8c9d0ae632e24ebc5670ada328a4bfc5f51ae6190a156c26305591a76132869c92a31b1c4bf476b8bea1daa075c0eb167d025604a8950816f0adc05b49d3875e4fda45dc3b118ad18c60b186308527006414947fd843a1ff23b7c7cb0edd01ae301806a809f077c02744bd897a22ea4e8c3cd199a0f2a4e7cc11172615c460549cd80d24be460649818fd6516c18694b0896b07fc4c044b3939a12cc25a8afa939b2be425b8c348223563c381812f02211a76390869c89931b74264438f871e45e2357c7d10d5d272e078832a93932ee41bc49c78aae15bc5d7439d80c20e72483c90721c1128e251919928e9128e58584a31629271658489c399160c3462241ada19a435420f90f4834706b40d182888e67108c39949c1802e54ea0bfc5130a2205fa4dfc0cb092526f6148858c9377058c63c49b9861a126c62049b796fe2b2c1868b6e936b1664a1d49ad85fe078c47547ff996226b403685cd0ffd26ce1868c4c86eb0dd41b8865a93632c4c58c8ad7042a2c1a0f3d4b503cd1f865d18b55256a2ec2273c7e109ce16362c682f88b4b32245ba8169256a3182160c2c116f100ae01585a48e4f1f4c393446d8b5e11b2490c5b1124126be0d28352935b32c403687e1216a0be24c6c15b292d032e06380ca8e172d9c661870b1a4d1b76654898c834b06bc0d280548b7b18542d94397840e16f20e3c203038d0e56a018b7b072e0e5436e8aee935718dc93449a9804e32e20e3c1c725b2563a06bc0a301ad269e01b8efa934b2ecc65e83a518f925664ac8c5c9347114423491be934327dc98f8fd109f23ee23d7c7af02d100a60148460933f14440ab499d95f2028c5cc49998d1e1afc3ec858e8e471f4c94687d30e45265633d86f08f071e0c3ca45e78122179a2aecbc302d20d6c5fe441381da157212ac413082a175ca8d40a5814a09524c9c45b13233da427d8ee4931f4dfc35f42498a4e092428d498d88fa01523c3c78707c900b63e78c930059199e33392668f1302243c44955813225524c5c6c113134f842af4987812611024c2c4b1095a2b9a4bdc97b130a119c2349148930b3cfc2328f3a92ff508ca0190d08f3b26144bf84650f3926168989149089a44fa4c1c1f915a1260610081fb158925fe8968453225125f629480ae92f744c4896846b1e6913a628e84e88f3f01249ad43678f3e44c47c7912a816b0d9c05a822692f3113486e43cf84121f9c1e746b78d6e22e24bbc0bd26b905fe0bf80548de70fd42f546ed95ca12d45f340cd819a0d3a06ccf0101b23ff22e1c6f30b861bb24bac565168d25ce5e18cc516c125c63f1894092b312dc2598b128b3f4434881841f222911862cf8418830f25640c38461230e118c7a7476b84be088a15acc9b056910c65f584308b3f1dac2cf41b18362069c02a47bf815e321c05847b18f62183e3da83cc88db11b430785030f7d25b6363817092d7323c63882f3174d25a6ad982692979259e2fa93f504490b0e1dd82e082ff05fc161439396060cc41c982dc92cb16bc0b740f181ea03c231dc1690c762f6c31b8c8a8c7718ec8ea495f8cce11020b7c95f1e3e05bc863495f92be11942338f2892bf43bc2348f24886340942188efa91c34eb44af88e08cd724241d694b48ccf199c33549638bae2cc24b0cce1193d1ee61368267206d1cce20e8fbe8cdb17d4a9a448f8f724042185c7e31bb10c261848be115c60c345e9430986160c2418a8c4e86172c541858b0083cf123c246942103c607b40f3436d8fc61c441b646698cda19a4399491992322422225c96112c6112c794496388c6112479049619e46435c22b90e48897112c86e495fa75a369428091d892b711e4a568c1c92af508436f4955992a23c2490c34502ad0fae49090c921ea3e541f590a692a30e4ca6a8332929f48ec31e943892430994823904b1f0e0fac8294919a8421b1a318c0630c61241e7c8850321cd23a647494b491e34e9c54094b4912f225c48c48e9950255e2470d18d0a064612440c5f504d222021b6c36d182923665c98c11074a2ffa46bc159022d19e633c938c91a301a4a7848cb80d241f239dc4bd0e750fae28283ea915f51a4457474780d21d1a149c5cf0525230e28292628fc300643f0431980d20c6218bc069062d22863e888a08e2b0b4438a48b983f64a3a306c0690c190e261c485d1059e173c56a82a08423080c7f041e58422079245bc4fd159922060348af490af33145f045ab8fa216aa3a9c56f1665048e10e8122828b01a40a2411d823a1d4c86b84511e451e7e3cf845b198d1e7e89f844522891e663cf879890971f9c9a9482f807e02bc158c0150561206623290e09013541446c87aa82670d4448381328f7f13dc3df91828f8b1f1479493931e451f163e290c308d243923e2c46308ba432a3cfc79f08b2117c89847b984d2450a3d8c90711011e7e8a2912b08ca45023cec44f22791e668a4912d08b645023a5c7df0e9516263cd88dd0b0d11b6982879d2642183a161c0f30b11) (ReplayFast.packedGroup 6 0x1204294879712f91eee15d8f851f760bac7ee869f1f321e7e01e85f500d209a4ad593e917dd1ce60478019007e5294336812d0551132624b82eb0d810aee1758fdd1f320aec26493f30e723eec20f8fc10c620164031946703051b16031818289931b14264822d05760bac7ee879f08460fc47dd479f8d8a09f484a8fcc8e731324362822d07e11b1615d8f9905d63f7402c86c489931ce47cc80690992303239cc2bb05d63f749f9929104fa1ce40c180630d8b3f0420f86c48e73519c94846f1803a01da15dcf990576051403482eb0992157c61244c99f320bac7ee86a71fbd0aee7cc82bb04b209cc7c48fdf05d63f7430a85ef0d4e1904485885510920ab47c582d109910aee7ef82bb05aa132677584690d890aee7ef807b28be4e7410482bb2546053495b85cf1f76116c22784651f9a3f1c2648fd88d8b482c7dd42eba6d63eec1758fcd0d73116c7ef46a9807e3baa175c2eb26d63eea175cfdf05d61936a5c84651fb10bae7ef936b05d6236477584691f750bae35d86b91f323f7c9b58fbb0d523f047c4937b0c2e016c034825905020a0c323864d1f0a3eb43ad844f107a3f1c424899b2ab60cdc7c5800105d64bf2354cfdf039a113c7e346a5807e2ba234cc4651fbd0c1e347830689c72fcca9684950f76138a33bc457235519b663c94a700ba017c15446338d8a1a3c3a7415b82b61aa408b46258ae225d2307c46512f1127e24f92b10c1e06dc13e92d48c1f127c059460986d2183c09944df9b3e2c4a24fc49f05aa178459b89f8894b1d0437e4379a5aa0c2c1bc449f80f6056c4f8432986520cc20e4c7b50f761f040e44459811e256a222cc7900c2283a103c159138231e4297869900be01741038656880f30046018aed17fa30342528c06872305dc1d781c286a30ebc53d42558bfa1bc2108c43104d61d120aac9d5171d052e39c852a81d31b2c319404582aa052c4be40318a0a19da003c60329a500061a884df0422448412a91170002108c210910b221e011447e839125fd00068918351201a111401a8f3100723e8401e910b000200c400c84df20b20844890861504be17d412a91170d4a190448587ed1092001c171845925fe443cad78407222611c40479459019e1a4c0d580e888b311141a8900d006a3cc401c810f1f41111626f90590422448430a8351201a097c12a8445222d0d3e312834e888b42ac034866d1a710846449821104aa445c22c844508ba4474889950d1e61084612a911709be41641a8900d1f4208449b5910b0c02182413f94fb21f6443c12e8e450c2e016c20e8b09107a127ca724211a1561e7c12a911726d6442c222845d22263cc4031848925260164243808f294a31e400c82108f3f0d448068255222e137c82c910f215601a412d8893083a319a270c25d1c89095685584df20b20d44806806904b6448c2fd8255107a1834a418a1f2215095651091130f3e0d4480691230bf6137c82c825b00d2215442488d329c2443c5a294a108f2442c843803d0cc637f41458f310012003c94185b30a6209542e3850909c2143c88d4a21a246113c1f9910a943f4cac7d0479fa2461e7c26f905905ca421c1718a1f222625541698908943f448c22793a5221526be02e805f135d2876020920089bf287489090ab143e448c1f98351201a42ac50e912104d217d4034910b0eb620fc3f8844f17de444c887845b09be445a50ed36b2216236479884692245236613d849d80c2226a1ccc5f5093a520a1a8c3510732448c16a879f80ce3cc21cccdc7224242ac8918069028a1a9c2af8c0c86a30d444a290fd215601a41e583cd25aa506c0ef87b3073223621a8c94521f6287479882d12156421c1a891210f3e09d482c82e513ba517c4e881d10fd50d464a290fb2156448c3538a7d079627741e6945f03c21ed41a8945a943f1a9c8914a1d80ce448a50bc53b274d284e41592d2928b09f49b74893a6d6442a027c35300ba004c02781ab0511025e04b88028de7180c3a086f3169107260ab83e518a207223c9c4dd17011e0e13982e08ebf2154449464f81ca1f5c324864f0f051bce3c5878509ba1bca3aec6030766196238bc019002e007c9ed89448ab71e4c2ad875f0eba1c5a508c5c100a9283e142807a8ab7156c3c94a0d84b201ea505c16916c230346008bed097a2bb2504c635193d221612583be8c5f180c0ab88850c5d281e021828121d902e624780b8940b09ec9f742198f9e0864501c1d92771247609e807a83e70dcc0f944bd817a1a1418684bc851b198c146470f923a328a09cc70f0271197e30b865e940345ec8b4845322ed27fe2328b508e6b1edc39a49fd806a0892035c74100d527ee00b801f00ed033e02e80ce8c43126c60d42338c4208ca4fcd2a30a5d170628985c08cbf0b9402d865e83cb0f64172805b03c9090e30a824293ef327c33a8ca293eb058c64346a98e861aa23cac7db0f2927ce986872a93e30b54a2f49ef8c6a1ca24f6d37d182127ae3c5878514fd1e3e3c7902a938f548491643b38b9a0eca4d1cc350c6a30da2a4c6351721008601085488ecf268c38cc45722dd0ffe07b80970a8a0ffa256cc01095a302a2a4cbb70ade32e2150c9c70e3103c6a2e92d705421d9c2a4409580aa03c404a47199762158c656417582ea47a438c895e930707dc4c149e985663c624f3c4592195)))) (q (q (ReplayFast.packedGroup 6 0x23d441388f31116126459445d1926618d480f4173840605ca29ac02513790c961b489008267005c192813289334dc49f243eba536161a173c25900f614d411bd20b04b24a4412c807b02b219dc34c82d50932010c12c807b07d608d42e882e7046d126612c946e87d7098c12c807b027a0fac85c90ad1f1a428424c90ed03ad098e12c807b02c6098a34bc33524b50c2638d830884c72e24905869704c61aa45e3826304c241a42348f088d53453413090728d2f2e2412c86a884c7096403d816304b201ec677869704c609b478286a980f64db4a2f469984b201ec33b945e8d2f096403d8cef04c609b433b9061241611a482d467784b24dba32bc21b005e0a5490246418c8246b422691c8838f0f6c0e39496855b215442482ac8c47208c03a414980de01c40a445c196d648fc170453da1c642c4a6190e68a4f438c30990ce894f4f8426644498e121c9a207c33718810fc60378071005d0f562828454824f16bca32847f07aa149429387410e7a1afc09343d5a8ca11fc2d783d50a5e1d041f290bf09990f562d784170a1e519423f8515068e0674240884e868f27aca9843338b5e14942939465024e1a3c1f241ef8f0a1e2c0f742c78a1e536a15bcb850abd0abe1e19034851b142436780ac85171a9c87841198a0a0462127c0e3138d074e374893f203d04662fe80e10d9a543a088c1630cd9043e0e988f5104e0e12082c4a71ff102de2d781bd0d3102ae2fd88db11a6211c49582b70451021e07683db0232563c0dd895101960442039c0b7089e115c02283f31ea1011601f80b7089e01cc9d28045231a04142fd82c707aa42440438661051a48fc059824f1f72043c055424f843e17ec16383d501660b648649091007208a441e885505160b8c17290690f2248fc044808b17f60abc1278054855f0784157946d04ae513417a42af83c21b8c336428da192424404385fb043e19840dc81bd1f72455c16c8039055e27949ed8229221220f436b8855051a35141bd9069068e0cca1eac019011a351ca3c8185035206cc7dc8289007200bc11480df108a204c081813d0cd90b1e03490c8808b02dc22793a50892041403980451f7245e400c866d027a053c0af946513ca25f4152818505520f5406f80ca808b011408242b78cf6303a082c0b708ae113c2299185274a3dd2027c10f009d01ce05b844f08a601cc8c2920b207501ce05b844f020a409c05b844f08ae3d4433b91570e2a424415b8073058e182c1f8876d081e442442c91810daa1c02207c60b0dae1c021f8c715212201241f8837b06fa4424abb80250f7d0fc695d875f07510b1e05b844f08ae3d4422491790cee43248ab87152122463433082c71a8a4fcc83442c78e2a424415b8855122a500434f94b880e7012413e8a13247e06a40d9816300e5041605b8457089e4e948ff83f0816f02dc7b183f30ecd02de34b813d274a45bc16391ab08ca46e41ac8fc5007616bc3548185037a456405b90330592546441e88450fda204ca7f8005020647041f484fb0016037c8d98c630daa536c40e853d0c4614248c9840508e2519205bc185003204f48b780490e2a424c05b91c10e2a424c32b86630b5e45bc1ac8fc5007617e4a3284cd0d3e1a3c20791b309f6038c082880f122e19f43b690bf2a5d103e30586d5081e1afa05bc1bd22b206141ac8fc5007617e42828775016e47e488891b328ca03e437080cb0b811aa69d2916f08ca46e416391ab0b5e51944cc84cc8d331e442c74697a74a45bc232866d23710a6608a858f0b0e14bca9587d70532237208ac58f0f161e14a958156808b06e402294f5022901160dc80470089013e0279414858f125c5ce93a5058d17060d985c105511a1e2fb86cb09fa1c4c46d88d3108e24ac4ca89308cef0b5480d4657854a0adc80d9158858f195c23182c68caf19dc7b6464d8be62fba320c45b13fd17360fd898289df0f9c3a644c98356195a124d52b04910e4e234899285cf03d41c9421582d61f341e282151ed61aac17382f28923251c17988f5050e209c34382da891b1f644c7429f8bce0a7a225c96b1911108e3478b228823145418d440d864e1ff21bbc377206e17cc81243778bea18048bc40c78d2e1234208861d0c52103406384c90d2e1234208844b18f200fc1bb8076818f1a5c24684110c3a18a4063840d8b9a108c1f88fce818f1a5c246840d018e561a211c03f050a01da063c69710a21244063842312c61a5c246861d082218a401f8077050a1a5c24684111375108e2e683f109de1a5c42880c71c0212442118f1489df132434b885103c607a4246849109de058c32084c3007e0472320c697091a18a430e828489df18749438a0a89931a5c246861d0922132494f830889931a5c42881e3091a103427784c9258d13be34b848d081a149434b885103c65132264d44d06e214aa211c6970bae2424aa388508833527429d85df0e5e13bc6e580f285770aec7e683f30d723eea15dc3f31f763f7c15d864c882f11e4a3242eb88f2553215dc3f31f761eec15d8fc104b243b420c86a885770bac7ee82bb1f0a17d41f387bb1f82018c20c8eeb007e31e434c8fd9082e108c7e6946502be053c24082a912f9105e20b8eeb083311a47ef441785763e1401e82eb1fba018c00c869f007e31e4492883f0fe219043088417083204c42648fcd02be) (ReplayFast.packedGroup 6 0x4be27c812e825700dc322812b025f4e94396412b81de025c31c80370c8a04ac32a81390bda04bc227862b293a177ca7a8b38827300f4055412f830a06e40de810d02ca1dd4461867f0c7a04e2095c0370c8a085c07780970c7204ac086812f0bda04d40c281b3035206f414481650eea230c33f80f9091604e6227862a826b113ca52862a825f0124a2488d3089e24ac315903d011e059416a924a825700dc24f864481df18e4383804d08ca1cb2026c037274a191201bc037009a18e2032c0ef1bd1013623483f30e5900de01b846907e604ac0268097006e17dc2ca85970b26396409781351cc20f74365944911b623543fa885f115204e426284791caa0afc6e48065274e2aac68d8deb2872198c6fe85cb05c61844309825104ea39a2032c12b1cb204e404b8037026a131423c847b08fa01342358e65025e164c2a080651c1a2efc0518b3a80cb11ac7328e61289223544548e55057e37243fa86cb07ba17dc2cb85930b1e2a6c6848d1728721dd4338867b1c92172c61682cf036a184417e8064827300dc23585af1cc904d601b813508d6399209ac12b1cb201342ca85930a7616bc686412f825639640268037012e369c2358e65025e398429d813516f6388209ac0971b4e00dc026812b1cb204bc730846b1cca490c421891b0a760b2c04d8595069a19d4687853b142e0b6c153412f806a02ae05594488257115c01b404d812e00dc1f9812b035e16bc26282e905d6398427e8d7b006e16bc26282eb0b26077420b847d08f62e1c21694950a5e54ac14c851b026a01346a08cb8809b06ec72482cd01ca50e40ee809b0b2a164c6f5812f1a5630e421c82df009a04e2097c5950b261f5c2c092db08ea04bc66442eb8b5e16542c981dd0a7618f450b847d0b0a161c0338ff31bd6094c66481b506fa3922174c469006d0afe2cc8597195d06be1f981af057e00da095c3f3035e00dc09582bf88d23992095c5af0eda165c2c994650b0a0afc29d847b0a7e10dc653876d0b5e163c2c29465025614bca9587e302ad0afe1f9803703bb115c2348e58835f025c27f84f50a0606bc730932b1b1506be1f994531af500de01b83f31cd900362878479082a1ee41ff85bb001900de01b8e8708a23a7420b80eb88ce3b2a01bc097006e3b4c13f8e4301d63afc27c845128923a7446d8093108e119c76585af068a133425385750d760fd470c806903ba36f43038cd081d7025c2338ecb0b5e0afc2828d9502b22874a67804101d606bc14442bf8b2a164c2288d0d0a763a7201bc037012e16542c9841f02ee114437384ff1d3a3afc76585af0a763392159cdeb2a2a3962153c5990b2a164c61584c11861066e2fe819b257a227c2e3890c83bb17fc13389fc82ef107c0cd8175a48e51120a8c4ff0a0a363a078c41f2889025e76d809702a23704503809702a237042f280f10092365c738806300ea057c0a78529089e256c75040f19ae23b5c04b81511b82085c2f2804300c601dc13e82731c3e37943028dff08ae3a8423c8417013219bcaa6844305d2143c2a680f10f66060c167932e812f05446e08e8b02ee025c76b841f02e9025e74581511b8216642cb8607012e35c470f8dc711b256341688de51c8e37fc13088b2812f4dac04b417783ba4dac738817708d235c20eec1511b8207743f6890b054e379430b8ed71c3e098e2f7826329650a9e0a893f31b81077602185990b2e101492a944500a6379476b827500ed05de0a88dc10b32165c24f82bb02ee22743f6840524aa51140298de51dae09d444d4177807617e42f283ef089e119427d8ea11d9e10647614175a41639c20a8c1511ae20fcc04bc4691ce1024e049809682a305441f98e7082a300fc2f28151089e3a8404784651d9e51e420c82bb1d86546427d883d11a651020a8c2a505663f9c6ff41318cf2303433d8cbc825f0df4033412b82f2080c098920d0dba1204271402987e6489c0bb82bf0982080c28f85b902a204ac2d78497005247c4291929b0dfa11b40ba812f072230140ee85b7054d077693385d705d504be09788c682eb47c40bb82030a3e16e40a885230b5e07044e9817105ae05d46b181dc85d7499c38e8666857f05dc38d84c6825715842748483098e1a44095415182ee16e42d791f10a3e080c0bc83f906820afc175815102c214a4230830107721c5a230c54b08fa1752175c177040616e41e942bf8f7a3fdc92b42a7989231d43878c9e82ef058c0bb8203029e00fc40683b9254d05de1f981870b622f22095c8912aca13aa02ac721297e1da2014c2030a3e015401485b1253615fc00691f508c10156014851f0afe4a6c2d88177103900a628f8203276600a40f48481057d00a628f93b305d616e494d8203109e0154153800d02c204ac23f83010a9600a2427d3b30b72147c94d817702f2207603184608d7f00e48b38228898700fc0d484c282e71f9435f4071803201c40378172901f0064240806302e51b0e5c286c2893315c424c47c186ae321a3ddc7cd26e9007600e80748f475534a4c85d7018e32a424388228f2f1e5c22e846920dd1e5e785845b1e0d1d9e784846920e508461088fb68ebf1b943cd46e38ae207ec4a3927b16511ae60348bf115e60c3461240db83fa036a355c9650f891aa6a9a863e86eb1c6c1ba4535802a14d22dec5f50b791a6644587a28933)) (q (ReplayFast.packedGroup 6 0x3c44588847001a182c0238065089e11940258e951b5e02dc72682c92a31012e00685cf0daa011c0328ff724ce49dc2a1854508fa0f9450885bb104614ba023c037001e019439685ed008e173c31c844f0c561194a4e8706808f003c2f680370e5a011c20f80e70e19011e02587ed1216019400785ed006e1cb4073870d0c260454967871f008d045612c849d05cd011e006948f0c72003436a8065089e011a073c00d00ca1d04a478639253604d2025c0370e5a003415f80f10229011e3158465011e1c1c29d812b2991003e032800f00960fdc006400f801e039c0238d7a81cf039c007944111b6235440a88a9057e37242cc8597025e39a40888613027a238c205412f9bc60032088c2bf1b9201949a6931d0889039e0078065008e044427b8e6501ce19b2093c12f0451039e007804702221cb403284f71cca039c71085af01c604f40938da7025e054401c82290d7e20f40c288a701de48fa0a8c5fb1cd904be006872d00ca02dc72482c91cd9049e00686d70b2e164c30586ff0a42329a073c00f001a1cb40328047022213dc73280b71c92038c36780e711b621dc423832306fa37ac73687151b4e00e42fd9250808f003c26783fb00ca0d6402380e711aa22a415f94dd1b91011e032804701f600342ca85970b2638848f580ed2b220f6ca1c812728ba00a468d412780ca2764088c065001a52446bd400f801e13cc27d8065001a025c0868d8f016e52e408883cf0cd9025e0ac89c11bcd003e2cc85950b2e025ca2084db09b2003c00580df0b92171c20588ab117e10d40328de7021a360c0558d9508ca363a04bc8d51152025c07882bf00ca003407587411bc6081c6ba40eb9b2653746ef4097812e235445482bf001a03ac08ac6b31bc61c32075c09711aa22a415f88db108e01940758ddf27e601846dd889b0c02096472240eb857e019446c8de1089e11946e880ab022901960a880650b5e03aa08ac00d057e378c6ed408789f65102032c087022a01942c980a316560fa459d4087822a021c2c98bbb07d22efa043c0eb024e04bc2c0808682cb107c7694087810e054408a83e700ca00342c9845108d23a746ca84790a763a1c35e8cd7083e01ac769412f822a16542c98ce507d23432093c4c502a1021e0438065022a11442348e9c810f03ac0a885af001a0544093847d170e10b49a3847908f62b3c043811500ca164c2348e871d7e38bc07388d511520afc6f0807b04e61e0c097812907d230b2093c151098a16bc0a840eb822a019423480ea810f00340a880870082564436b83db038e525c1db83510df9021e36b91eb043a2b3c0438015068a049ca1c833282a3019408a84690c710456006947b022904e627b9440822b019408a8e6d0e5a019409c81dd02a20ac40b2847b12dd059639682b1068a01ec006817502ca39a20bac6030d7606fc0bd415180ca05446d3813903ba0964725883d0fda1cb420b8e55057e372413d90bf1cd205942d7830728c90596396800d0c5a16bca3284a708fa51841a3882282a31cb4032813903ba00349f98dc902a239a470286051bd64bbc2af4151850251ba09cd4b90e590456732846b1cd9019600680651a6e04549a48d5081cf1b3c07389de825f00342ca859319ca14bc29f83e4822b00343228d6d08ca35942d7844f1ab2019469b815902b65194297934708f61cf44a0811480cb00340328d651ada11940974065801a0194097d47b1aa1019603284fb1ac219142d7800d0daa35b42278d59168614eca6480250b0a04ae288878b12bd019601b8d5100ca35b204bc41f02ea1352032c44f1ab2191400685950b2616bca328d0d08fa150429f88230a5e11ec1f2404d824e003201bd47b001b0fcc00c8065009a00dc04b85950b2600346a88e6d1cca1dcc09584531cb2023c352895b294a0a9472a8185025e15ec6bd88ed11de1fb442382bf126237249f98da6825f16542c98185034206ac2bd828911da229c46980ef28920374730412b801a019473280371aa2025c28184f51af604bc730400d80ca025c095800d09fe13e40a88eb7025f533c50e805f00ba1322006c12b00ca025c0068ecb025e363c2278e9507c606dc3cd8e510eea328a097c0651d96013404b803b089e3a5404786a512b60a9474081771d8e23646ed82bf1162211c4988d771b6d00360958139012e11940068ed311b2378401f85fd04fe390c0978e87057e22c442384e11aee36f2097c04d003201942ca8593039a53ec03184890df201d428f8d0c801b00fc04b803b08ca01340bb8e8700c601d40b18e431a463afc006812e827304ac232804f1b2904be2268e9c8257019401b8d6d08ca3592077c08f011a0aca032c065009a52e43368111109502ae33694a50e7200a42784065806e35440328d37006e35b404b8505089e356402685950b5e105c6aa80ab1ac21c4c46a8687115234ec15f93f31a7d02ae2ca85930a763432032c0371ada01340328d3b015635842d780ef089e3562077c53b2b5a04aa055c03d006e35b404b84f90155019601b80651ac200dc0778d4d0376235a077c09709f25124469892b006e35b42fb923c80cb00dc032812b01de3562095c0371a9a01342ca85930a76285c31e951105ae350c1ca8d490a3a0df42da8cc881df00dc2278d6c809b00dc04b864501de04ac09785ed009a1cb4282944b0219) (q (ReplayFast.packedGroup 6 0xc5458441bba1ee1c8487941b782e201ea0abc7850f16055a0dac1710d8106ce8658ab1218106c67b2914e835f13b4610925a835709947f741a982022dd20d1c101174d06860ac89ae832b099c110417f859e0be20b2cbfb00be05920aac15516b905ee02e849482ef05c43624175822207c20b8d4670ca23d6c29741138082533c0d1811282cb01740d841618c8228020aecc0115da515c60540e5807e03920a6d2c7098904e63a0875d2666129409c814c82a3012c91f414d8c8e00643a086030fb2167431786d519ce2ea209cc0190c06072209acaed18162fb410089771f0104be3a0876307ae2e84379412b862a12fc3e9835f140650aa067c837019d049e1b4807a8223049c088812b0f221e3436b83b1266a14dc012812f0686257c0b8412f826a04bc09592c7027230841b6852c827304ac1a484a700d504d6095878d070504be3c881270222061a095c3b12915049e36b83b10662005c1fb4111a53604441da80b282231b5c94d8a78821b00643fd40f9850a018440b400380060aba07bc00303a503c6001876e81df000c37440eb80061562073c00328d5031e0018194816f000c936408d800620d2045c0030fed02260018830810f000c48240798006240a035c78d0e7d01967cb850121dd013602690e513ce43ba026c04d2186117c863404d88b62062023c72f04a50116a6e8284806f080c0e08dc303d201c2006c7d70ab500263ea8ef1047900167b686a71edd000e001804d000a000c00686030c3a1d04329810b0e6e1b0c3ec86fc8007003400280030e8200246d582810eb900260018065000a174c9048e55001a1d0430180371d020d642d7806b0eba35fc297800904b204f40838e7c806f000c0028e8700ca48242328e54801f12040b04005801e01140238005001a01e404380370bda1d0c0b1850f0a55021e03c8065007e000c00685d31b5639f43a1867702c600f49b7931d00ea14bc2958dcd00a601742dd85b91c1205fc034808505c616f203cc00300ca003403c8dab02c64c74336815b1b9a3a046bf8e09011204e203cc065001a018c01b865502c601e40ad8277021a1cdc359808701132cd4306403780ca52ac0ae814d0a5200da002c00300ca001433980b71c710016032803f008e01140078003001a00142e9865500c6533c0868759107a234c04385ed2936143c163954d01ee031c2438622800b000c032804d000a013c6bf4005808e003c0018045009a36ac032804b0eb2211440980050a023a040558e75089e3a1a002c00f00ca00fc0578185000a04f4222404d816e0192023c045001e000c0328e850e1a36ec0268063007e18048768ec7299e01d400c804b04b2364c09e802f0a0222b2022c00f00060194006947b1caa369c03194ab008a533c0b188c11af638d442387591cd1003e006860b011a022c0238065001a56040448e490e5a003c0018e55009a39940c88e0500d2039c1688deb1cda198c2f786a70eee19f444b83aa81cf4b545c9408b800601940458e85016e1c32045c08b00ca11cc00180651b9a1acc6f08459089e3742072c04b0161022e006806501ca1b4c04540e58006019439b80b71c11022e0018065011619946f78dfb08b2113c6f9408b800601940458e870c7202de0258036811708e411b82ad011502365de800c811721a435388d081130034032804907ed003e006860b00ca003c9a58d7a808f01949a58e68806f0064a55803f006d01163968065003252ac01f80ef006f04b491f8029101e1312007c49f00c9000e023800300ca003401f804b011202ba004c00d0daa01942d780b728ca1e143c5852501ca022a001c009000600dc0464003801e00dc0228e691cb217bc00182bf022237240b18e3527e6039c6d34003916222ac42388bf0005039e13580650096006401f806129ba31e40178d7b027a037c8b8818529e901160328009001e107c022400f80ca011c0068009006e5294044800f011b0594736400f80ca011c0478e01054a003c00694a50112061401b85990b2e023473485ef022a38140738dc9192a0afc45988b11bd61fe4169899b11e20cd407c8b8a81cf019400c803f00c253749f98c79005e35ec6d3813d01be1afa046c065008e003400794a5011210ac004841f08ca0232007c047006e003c0328e611d7e113c0758e928013003c00480371cc2011c03280e71d263afc075c46501563ada073c00f001200dc730844f1d7d000e03285990b2a19842299515086a39946f580030e2a369c0a88126811720dc4cf40098012011c01b8065009600fc00686d5015e022c2dd802918f22704ab482888117022c032803f009602bc00c85950b2e164c66b8ceb19be131467285730a26139473280cb0551022e032803f00964a6c0574009801a011c032803f0096380405782a50012022694d806a8097022404588028013012c0238065022a039c6dd85990b2a165c3ad8c67107a1fb445382bf080a100c07580090b8a140421a808c81cf01942cb93f30e2a377c6fc8c8d1c2d012e07887ed1216184c316804b001a1b5402383fb00ca00fc08a80190c9a4b3c34f871f098e523c94d88370f1202ba046c065011a3a62025c04701ce03c445e804a81cf003430180651da60114232808d88323b1a025c00d0c1603c4458884701ce36f4046804b1d39023603295151bf6023443c951881cf) (ReplayFast.packedGroup 6 0x5ea02bc13502d1015604b805502c619dc13f807b21c609f480183f32186015c04687430d8225745048168811b430c8718f9121ce0234286895c80af0fcc861805502c6025c7c8850521ce1d0c29580550cee058c03d827d2006025c7c8803904fe438c1f990c3124a20f43f684fb21be4c7482685090a1e433c286925480ab0fcc85880971f22430c02a80c121c6010c05c90a500ae439c1ea84332099015e85880971f2202e402a90c30182182c02182351d82015a05cc0971f22015486180c10172439c067946e8173430c04b8f9100aa438c05c80c187ce005c06080cd03720132066c0c107ce005c0ac8d9881830f9c3e24017891e005c7c840b9a162530c067813a80af015c826408da63a430c282803b0c5a17f4173808d01720304318900281832494421891b28e603a406040b9811a18b417390c30a0a00ec03185fd0c62058c8018925017220f44228843217621bc409891b02324294066818d18f23c8a066d00b031e437c06f86e10a1e4b8a05cd0c3007a249442288130a0a17f405c900b119e03064a990de8173430c282895d0c6a18b40c28163079218cc669408d8c5a0b9c046801702c6049a046c62d05ce41348618505066a0e6c867863100c618b461083e103050156861803b04fe023486f80b921ce17f4060871f116e04f403d82590c920a0402a40c1811a437c05c90e7218613ec01d8251018201ec158813d02be093c2988441067a0474261882e8183430c87385fd21be13ec12c82812006402c0838185027a529c3e240b9803204e4097804c811b35dc13f808d04b20c4c24e87c4811b400c861827f216253ec8678a4700aa20f430f8849209a02344cd86972149015680190c3148e2114409883d11a642c400390e70a0a015486780b921be030409e8e3b01be038485286e1009a2ce427740c1a186400c858800721ce291c41e88d300aa433c05c90df10920afc03d89c1209a03044cd86e12a5102e652385051086246c41e88490c02402c0748107030a04f41ae94a7057e266c3cb4055891253ec28486d121bd005e00b90032186291c421891b00aa439c41e87ed01f602e489b84fb21be526c36a90cf0a1a149c3a687c5299214ec0478509087a11c420140b9a186291c41e88d30c022574286949b2932437c28480e32016136c0c285630a624384963858680ab438c85890c32006180439080e90172526c86f4017a1c642c480190c3148e210c48d86010076184400b90e70e42015428287f30b85005e80190c3019a018c3148285141e01dc09e8017020e0b1c86f40cd81721c7c1d940c1a00642941ab80fb2186096402b8a47209a211413d88a321c6030431480b9219e1c7c39084d521ce44dc0f782f48183438c80190c3148e20f4469806106ae033405c87210182439a066d49b27060a3486f40c1a1c6400c8618a47108a228c07d90cf09aa44dc27d90df0daa1d343e294c90a76023c4a7834b04ad015e852833704720d5c070825900ae0a1480180392a12439ca3d808d866e430c523883d109221bc4cd87ab219e53ec86f40578502438c316835704720a14852805721ce0f5490590c280af18b41ab8239050a015c852833704b251ec861839b219e0d3c63240578c160334139904d04fa42c41408259008651ec86184fb21be1b5460f94b72176430c01d90e30be6429419b86151c1e015c09e808d12160bac321408d9092090c029807480af0cdc070861506ca220c4448887109221bc409890f048608fc18f81030c7e015c060868502d60df40c5808d10ca0bba066d0a504e6413414090e304fa42c407d80f5019a51ec89b40cd84fa42c414090e304e6413485280f50c16438419b82172b16240406689e318c9033682690b1214a0cdc0708ccf0df6033436486d518de0c8486f947b10ea202486188130aca53e207ac0fb21ce241c22a40cf850209f413980cf0322044451f853c819f0a0413e82fd03360be436b860b04e60dbc197802501ea1c044118785019e0f920cdc71f04e60a04871827d21ce17c40d790df01c613f4074892f1026482c17c90c3027a00ec0844191850209cc13e82fd0336044636b90e126124a6c08890bb035e064486f84f717550be6140827d05f20bf629e860b0cb90be6140920b218609f413981af21be13ec10b819b0c161b5c380878507ca20e43a78c8483370a04871920b218600ec38f82590086439c282819b05d74bfc28640d78d624bd406b42e9979e045c08542d78dfa4df415d42cd93ba218c4c040cf8032209406742bf84f601ea159c1450ae909462eb85cf04a10826104944c855f01a44e681c7181a2d8465f849b17f90a9e05f808a85331c7ca91925485132edc0808b8284eb256426691c484a7261437642518cb205c432941e7a842079a11bc03f00860b82110c4991171087613485f50d51081e5bf86751705080e29092e2839b3b947d984691f95042e08583f31f45042e7d584691dc6042c7d381cd089e02ac7d241e9a9a2053c0af86dd0b6d07367d581e9039a3b8a0f4cfa9274a3e8c2328faa821707a47d18497021507a622d8faa83bb187400341d38a6a32520e6c46b1f51042e7d58fa708c64e947714007800e05c408541c9822e0aea0e3d37b17ed07060348c0c801304042b5800883532c1c56b8b1305e62c620bfc3d3079a078c0bf41a3834606a45ab41bd9916))))) (q (q (q (ReplayFast.packedGroup 6 0x26e458241af82c601ec13e85c0835b058c4e0801900f609f43f483c91b5a08dc17082d9137e032a0c7c163031d044e36f82da819719b43638160812b088415c408d85f201ea043c2411645014e38d81b6809f0bf4394401f81b20b2c4f4401d9382044a009c7e327b9000600e801f04fa4b1c000945f0bc214ba000c01d003e09f448092c7190e35dc9f9801305aa0b3c1d6804f00a600044ac807d0d4e0ad203eccb518fa2ecc58a880519790006009801d1aee4fcc00f827d05aa0b3c0278053075a24049638c8705ce010c00086a7011a01f4845400184fa4fcc021905321724b1c80c89c1010e0cac000833718de07145d1848518bd023633186a700ea40644e08063010e516c8318f41227202040d840878652074203ec52d1842516a029c2e721ea41d47be909d0102198c0d886c52345013e905801d003e0b5413e82930ec9007e6bb93f305ce010c03d92b700ee007c031936f28be0b3c2c68309035a2f6a023c6a70381007692292c7003a517c4ee852e803b49149638dc727e60b9c0218013008e013c0348145181a0074353907500a64274484807280a71a9c034866305ca2fc45af8bf503fe214c0d88081074e3df2027c047248a4b1c9f9804300ea40641d3825727de013c06984b3047d013e48486950119011e92292c727e6371c009814f02be28fc5e487c90f6a1f7420080471c3a43d485c905304ae4fbc02780e501a63034259805315e62fc46119271040225da029c6a1134618d45fc8c3f15fa306405e92710676239c47d8771010d013e14f85cf2b15011e9638069181a12cc35391cd09964fbc4e64013802641049f9804320ee011c8ee90f705ce01a4027815902c6057c15d915128be4b1c51f871b1792014c3da93ef080201f460681910c6a1ae203ec71b21ee085c16a82cf075a3dfc84f803305ca01f44e5840f000101f67bf80810196037c0f291a5090225648e74053899647948e7404fa1ee011c02781450abe01a4606922b239e004c820807b04fa4252027c013208201ec13e804727e60b9c87b90770086013c46485e1190e1f8c1b6807513820b5416783ad2586166c0318f7f213e0aec00091a5010200cc07081e4809f004c820807b04fa011c9f98043045a454487b9077258e0adc2968c21059a0b3c84f82e50fd61ffc2734047802635dc820401387e6463c0098f7f00a604f40ac815f057601f408391d7008e02548ee845d083e473c8d2850f2a9a11e402740479efe463c22e895d239e0fb40238304812b014c0ac82bb027a463c03e810723ae53ec8d2815f00263dfc20e91cf08ce0fb48ed80478a76011a03ec05302c6454413390f680a7004c3b28013231e096c8ed85af00f63dfc87b8053234a133434f81710f3e4772029c417009f11448e14013802631e4009889b04b200fc10f878f027a05640a7815f0032012c15d802f01be45c40c2897c8027087c009805300c6017c02e8061234a41dc30b804f057606bc12f827f22a209749b5878f1c8a20f4424899b066a0cdc000832300f605c487b955b012a427c03e82cc84bf06bc02782bb00c241dc03191a523ba0c8412f829902c643dc0349483108a228c33683f3231e0c1426a429980c241dc12f804f0576018c8d291510eb220f43f6832307e6463c20f82991d110c8e027806120ee018c8d2813d064506be027806120ee018c8d281af027a058c191c3f322a2097415d821f0f1e463c7228107107a475c424899b066a0cdc92d8000835f28340d783f3231d06be7bf804f0576018483b8063234a0f9c300825b06464544722883d108a2124451899b066e00040d784d508ba1d948ee91ed00f605c426641af857613ec0d791d68647013c15d825b1efe00e4030907700c6469430b827f23ba43dc20f8969242e1c7c8f6852e84b7119c7bf404f8342476c027932b231d013e233804f1efd025601c825b0c2e01a42d9948305c60b9441e909f10921f0c04a43218bf631ca18fc5f50ef10c4e9f6942a86034fcc173428d80aa0b6c0e341c58f0205a20e1c1f901460a320bcc20502f2071418081c2860f1d0400382f50c3618640354301860205644d4430182b2489c185852e85fb4c342d442f986120152016d37d0ad23b243d3802c848f037c4e0813d2909086e0178247115d006e10d801a832b1f444d5413380d20652012c02502650bae1dc8378843312ec10c41e58c2e07920d8c0690cbd06ae0d882eb04d606aa177c05900a90bae2df903e814f4f1c57e80a715bd08f62b68b8c821f15ac11e810f0b4d0afe1a9804108190ad6106823e855f4b1c4ac4293a58e1c6c266428d8cea1eea132d0651336458a077c0ef11fd095e26591e500a9090e4ac823f899a015211ac96d05b508863378fce83df0a4c9f784cb0571072630a821c83731f8c28c84b909420e34209419b95fe2db46148c3d0c4230fa0c8c06913c1063e08886b8831b31245868c9d1066327a0c5c171027500d60c5803d006a3d320c5c9a72049060e02294ec82f71f7c66a4135979e072208ec171056d04660e3806906e60dc4600811182d201a41578aec8207008c5b0401b8cd2006a07dc069180103d64a5894d126e248c39587ad0d5d03a63e584090ef9033e5d98c7d044232f2066c9ed18090306034805481730a9448c82b4812f184c4b3400b90de212419b826509ae002c121408d80c6) (ReplayFast.packedGroup 6 0x4094064808320ca0d5c9638091190e240412c8055075a06a400e8fb2835301a401c807d0b660c3417281a8836f0d5c048890104b2037402a806928be4f3c51f83ad0f6a04cc81281b701062e84064906508020cb41119103107a0cdc4248264836f0d5c0b486fd071d04ce04880550ea20a0416a82cf20ca45ec8bc8f4d0c0a423a089c32d2205037606e811304fa4dbc089c11301ba015402181b726b604ca0dbd12b00aa09849f9906482270374140811282a70b4416a89d08227458c17180dd006e45e4309825900aa09cc83294e11092242c131917a81bb458c81281b704b206fc03780dd006e044ca678fb2822745e402a80690d5a0e6206ec1b701ba0a0c89540dd836e06fc037811322c60d5c06e412d85c6024402a80690522023c0e240dda04a032412c82e30032024402a8069007e09ec83285350c2e016c09685b301ba00e40a98fb2837f06dc12c8113204a0b8c8b1805500d206fc22280c904f62f5c83241c5a11e084c8b441bf84b245ec2fd916300aa36fc98a9179006e1ab41e39064836f044c01f81b70d221bc20dbd02500aa4dbc895826717c201743564113a842044c04841338d82017a076c83f0fe21ab4a6f4097a2c645e401b8096812306dc02a81c704f60242064c5fb22f5024602a81c7028a06dc14081bf05f60bfc0f181ed0192024414180dda7de0b8c00c902520ca096402a912b2526458ca70884d109221cc41e81331f66010407680dd2206111c8ba41bf80aa071c0db8171139906de8bd805522f21b0402340d381a61c8446540ed81da1ff42f3858c836706cc5f04111822e04420d9cbd315c620cc5ef417582ea506c0f841b189520bea0b0c46f046504e63da8c0880930ee44b84007860e4a8c00381390999001e0d980070c3217743a082510bb21bcc30f81dd28f6180c09c895902c2061c05994f5036226fc02482d90cba25520d9c0070e824a6c17a41b1a3ca49dc0b041af8d0a1f4435a41ad84420b6a0d1c0190c9606fa050c1a1193a02840cbc5e10275028658681a3032e0eb46028c9f03462c341cf8a3f16f2065c1d883ad035a1f54034882901420e1c66d41ad97822e4ca1687a8832f2eac63a8c9f0faa0e7c0b581968347068c102944d17b9068e51f8a0c834311dc963402b8ade00aa0c7c70906ba1c9a0a5c515029501de01f816500ed05760d19391057504d65898b05162a2c2456b87090a9104be24d8168822b4a6c93241118f5e055415d40f18eda0b5a062c5cd096a0312065c7d70c9e265a058c03b24ee05ba04ac0cd026901ae0b8805c807700ec269405da66601744ac84cd00aa01ac03d81c713ea20ba035c03f0506032a02ec959099a0c44140827b0506015402e936b030e3f3c4ee8a3f203232541a2866b05b60aca02ec4cd12b20c4402a828304f64dac7e78fb700ba406464a852d1842260202ec4cd26d63f3c049831104a204f49b58281099a10c40c38fcf12b20154034825900320fc46f88159025e073494587651292091c8ba839304e900ee30781b2806f025448f81a1006e01ec01d818f28bd00ee01b807b027a025448f81a101620e841bb8035007602d428686c100ba017e3568be080bb0e840588095123e068401a8037057a00ec5bb883f0fe201ec0ac805f027a27ec083846500ba18d4390864d06aa465c8ca86d51672113c8c8405d81621d1201dc0950162084201bc037147e1b0401b87e30e3e096404a891f0342143418789dd00d2045446b805f031e00ec1d08377050a08a40308843110e0d8c19a806b0c4e004ca10805c80d700dc38f8259012a247c0d089dd061e235c02f818f07420ddc2868069022a00ec1148843110e0d8c19a828500c251340f1901901621cc4078806b0926044202ec05d080d044656d82b881e30bdc285403783621f743e48095258e14340d680b1035e321c96a83af073e01a46068169022227345768c0b182205745ff863502b200dca108cbf040223dc47983c10eaa154c6018bfd126e1a6c341870901e106be0d887c90a1a01a404a92c7035a06bc59b805d073e2e4c57681d5181506c65e4850d035a06be02e8110835b1f9c361850c812b4dbc1b9809483430d5c0d092c708464a7a0d0c357055d025604a850c80bf3ef4399805e8163012c01f80b100ba14320c7c50d031e039616a80e4831f017436082bd008e1d1208ac1511e9a01749e4405f9f7a3ebc2108fb880bb017c4a2805c819f0684a67405d80ba247c7e7809300be4fcc3608043019e1ec4a2f82cc819f01743a286c1258e321c48083ad12b20af4353807c80bf01747e782db012619bc4ab8b3080bb017c067805d08ee0252067c945007e032e02587be80bf00fc02580af13ea31e202ec03f009602bc02e805f0552018408a8a0f050a208c014869304a6058204ac0cf2842058c03d827d2032063c0a280cb012a0b6a065c163263a033ca1086c1031e051406587b70cda0e5c0a840cba03227048f281ef007e032c2c6418f82c640644e080cf2842006403d931d04360bec01f8094819f058c03d80851286058c03d827d031e270400c808506ae0da40d685471bb206bc1dd83ad019e4ecca8383550362128c0f389bf007e0b6a0d8c163138210ec33b807b04fa316403483a10446210c48d82bd0b3e3ef43668cd30d5a141433a8254819f26dc0b48dad1142137c25a80cf280a)) (q (ReplayFast.packedGroup 6 0xf608283e71f9e3dbc7b680ed008d001601e8d7700aa01a43608005181900f60828d771eda03ac1f3803700d609f401e827307be3c1c79c822d015a530c7b881690c6a05d47968337036a31aa056c06b020a35dc07583e704fa28fc01e406b80aa01b46bb810507ce0c0c01b403180d6247413e891d0062001c035813d020a0f9c0a9403180d600c413e8281111d01ae48e806b020a3bec30083e7006a00c40568f3906be089c420886d107a234c09e8d5d000e3db4089805500c201b44e094cf0c6a00dc1638ee50632220409193831ed204fc0a080bd01aa1424071900b1002136c0b6808a822701ac00380ad027a283a035c031015a01ac44740ad923a3dbc08283e7050609dc7b680550d823f3c02382db035a02640e98b30806300c40898031000e04f408283e7015a054e01e80ea815b030479c8031000e3db477d826b020a0f9c01a85f3027a089441f87f129023d5c09c8ee51e723bec08280071eda09ac2f983e7006a089441f87f129023d5c41e88d300aa283c1fe93831ed2142405685c7000a087209cc063299d04b60828f39000e3db477d826b107e1fc4a408f570247018c0828a0f07fa533c4c84031827a00c4054c06b00f500c609e80311b4601ec08283e7006a3bec7b6827700aa1f1c7838005039100c67b681051ee217f409e83e71e72002c77d804327e63c1c01e869d1222243c451891b00623b94a3e80a8807b4fcc3628036801704147b885fd007a1da41358e89107a210c7ab891b01520ff42878f07001613b479640a99ee204141f38f69039e02a2089c74302d104161f98f4c81f70f9c0c340f98dfa0572077c681204503ae036805481bb434cac2905080f300dc036c07900da4dea062c5af046902fe3aa823c80f301b40de8bda80db01e405f80dd289a07841b9820d02e207cc3f394670db605ec062806d02ed03160b8823b0e9642fc07c80c526110376a2681e106e608340f985a10fce519c0b884b90e2204dc06e83ad24b242fc0bd824881bb05141188884817f047403cc0eb00f2037409c80be81d701e465f8369258e044a06ec06901ba4a8c1d68c0081bb01a40898cb7184502fe03c8c8901ba01e407d8069190630045848c8b18e205a40968c61017e2d3c0fe86830fa22e9c647816b0eaa03aa06ec0dd16e901e609180ef01f603744e28b75196e07fc0a983c3024a320c5848c8b18e205a405f81050d061f5438488f711e621f403c808b070240520a9ccbf18c1048e07780fb0b46479406e80690d722d946138cbf0e9103be0348c0101ba2dd41b989dd289a07d418780fb0b4647944e28199075a320c5848c71174e32fc64780bf02d63184077894681f701a4600812301f604e61068c8881f7048c4e28cb1050e4fbc11c828f048a03740968c8918c22dd46388169174e2d3ca238c8f01f621ea096d2271911048e4e28cb1050e4fbc11c828f048a03742d189590b4a0c2c0cc896a81f722349f240dd80d2300406e93cf0fba2cdc9ef8371190e0eb44e28cb1050e256422540dda79e4f7c59b8a3f01f603744e2411399d22cac1868c5481bb47941b88c870fba0eb40b487c9197e2e9c6448c8f03f631842d688f30e12320c64589b518e1032603d89fb0405031636a85e881874f545ed4097a28e42cc35391488123015436082e1008d0236002805481074cac00e408182b2525a03ec01d241600749b58677091d017e0408b171bf9007600e805500b201f400e805f140a4a4a03ec01d00aa016409180dd0122030c1ab92c7190e240402f862d003a0fec02a8171010602341d68097027a031403e88531365025e04880550186017c0b88083011a0eb41ab801d012e12246109065204a099c03480c90446210c44389b706c228fc19b8ba10225048e06e809101860d5c9638c871202017c316801d07f62c6456b8b13128e23dc45a842481bb2c2400e805500b2017c02a81711385030e02f912b0506037204bc01d140e017a046c3570119017e36080550d5a025c02f80c31f9e024406e80ed84ee074a061c05f003a45e404b8f4d0ffe037417180550186293481240c381220b3c8958cbf13ba2cdca2d4097803a025c06e8063007e030a06ec2ef0039025e048805f02a601548bc912b04da017c35682e3204a025c7d98759108221b418b40978082409402a9179225609b402f80690f4a20f442a812d0f7d017e04b80550d5a017c00e809101ba09dca548901190e4b1c07682db05b2026c1d68c7d176632f43718cb481db007403180910266455411b8b6b0c12048c4d240dd812e017c02a86ad22f609648bc809120ca0a1406e8371211e03b4099c66b05a63f3a076c01d00c6024411b8074812f017c13e809681bb23441568868812f44ac02a87510266023659b85e1079a0f2c09c898080bf007402a900505ce017a00ec01d01ba023202dc30900f500760da825922c60154034801d225609f414182770d5a40948bc803706ee4194a6f8913108e1daa00ec1b704b203748b1809100aa01a400e9179006e184c02d83ad0266409404b89810e3e25fa04bc35700aa01a457580ed0e3e0b1425c80972b2200e47d940ed86ae4a1202dd163003a45e401b81b706ae096406e805500d217841e683cb13021ed40f08bc5204a0ddc0768222803b06dc1ab80dd22c6015404190650c2e016c00e83cd079604e4166401d8502) (q (ReplayFast.packedGroup 6 0x6637a86f7021a068c00c4085810a016a067c0010f4503260fd810e818327d417540bf8002111205ac0c317c102c60e38371038e082438d809100d230345768c11258e517c605839f040212fc05883af017e2ffa058c16900d2071c0588cbf17fa1c246068aed258e302c25f820128be0e7c6088b93139e251c47a892d019a1c8c35384d08163071ca3389cc815f07ec0fc8af8814b029400240ab897e2c82048c7dd26a50236000828481134a8c4c5405380a6178a03bc00b00b901d6a2a8b7e80df0f1405e808880cf14eca8895510bbe144c6548df1130e0694216832680c718dc39540618776300202bcc0b1a222fb2007c00f00ae0ee402cc1c706e6047408c400f80c201dc13f806107e6015c0d380590d820d5c01481d7001e00c2030c057048600a402cc16518f1015e5fd923f105631e2025c4b1095e2c5200cc0190095003600c800c80a3006441b402f803200ba025c7df067d010e0008182807f000401f804b015e11141258029048500060008da3008e010c12180011b464b1a021c043000201d4031807b050201b4028920b006d01460008da3008e4252000c08d279e1f740af944d0dfa0234a338001011a2cdc0b180e5012202349f98163166e018402882cf279e1ed4200925b28ce4f7c0af944d1aee056490581690e42058c0d889a1031901460b193f3011a519c9ef895902be51340b48043166e03946bb805100b206c44e6935901a6015a030c06f24160234a3393df12b2057ca26816902c62cdc0728d7702b204f49f980ab0e4201847e48ee71fb6132c23e84571f89018639080b100c23cbc033911e81630e3c36c918b099611f438c40ab811a058c59b80e50123482c1498fb680df058c04693df28ce01bc4ac829300a901be0af80ab01e6037c046946702c6053c0388b37279e1f7400c882302920efc00082cf27e61ed4200838b008601bc0be87b705fe03943e4839f27be51346bb8159027a137c0b480b10e4202447979057223e3e7c88c9085006613f429c8ad2812302d45d98091162902d605a8b19160a2c1c56b862516020ce410a40b5906607545cf40b1811a519c9ef93f302c635dc59b93cf0f6a1004411815f029e01c43ee801902922564a2681690f6e0bfc26f806d01ca482c09a80ad0c6a2f1a056c091176502ae0468b37279e208c0a780710fba00640a483bf045a010c438808d166e00640b183f1012603941498fce812331f435b8cbc811b058c02193f313f608bc38d92c7011a2f84a2f82cf147e16345ed93d5036502366bb8300803712249c18284802b00544808091011a00640039379002a106c1dd93fb169e077c85f85e305860b74623868f0d1a1a2c305801b0bd6197436a88e9033900560558091000e1f643a39379011a178c05680510c16481400a869503d61e440b740ad9e2a04a41d8829c8157024400387d90e8e1c6c046929b022e2f3c9e48ee0803f036400f81928123014c2f1868f217e4924a3286c0811b1d5c046827f12010236360848d011a4a94a32408d811a1e6c39a80070bc5023694d83bb016501de38d807700f501fe7fc88f9100e0c4a03bc1710d82157c347868b07e601b4a3280b080e70734282876480d7457c03583f300ed01ae7a2807307e601ac8ab407788d2455a039c3f322be456c22d915680d7457c039846501564572030d4110ecd01661c49204808f01ec01ed2c700621a3c01ac1710abd00c659184c50015004602c807880171b04005827f14f9002e00581b500ed002e360817101d601ec09e818b04a20ac4005936b006a0074003800508d249bc1f481870eca10fc6f884410d1e3ffc8e285310082093c0e6400b9aee1b02002c0051ee2004400386c0800b1b940088105000a3bec30083e7006a00f40058171031653b44fd88cd1dca03ec018881110861f1c1144031800a3bec08283e70a0a00c471d80e31ed22ce47e7403d802209fc3604011800a04141f380111ede00f47b680550122011c7e7866b05b500f601e8f390506018201ec105000a3bec30083e7006a018412c803d06ae00c405a805d111d018601e8f71002204140028efb07ce00d47b780610592493c3ba8843112a113c7ae83a906f652d414640618022001408283e71e863c8c0e381330519002e79c80051df63db4447800a807b00f41528011000a3bec018810507ce01747b68f6f24de061c030879105be285c6a088f11ed201ac772839301c60c7a035c04107b5018608283e7030e00f400280611e72541c1704061820a0f9c0c3926f00ba3db40028efb006209ac0678ee5020e3da436a8b39299214ec4e0851f0b0900f60608c0d00ba0232008c06105de018401e871f000a3bec08283e700aa01e403480071ee2004403f80c91ed1018617180611eae096408280051df618041f3803500aa01a4035406184b200f438f8105000a3bec30083e7006a00c402a8069044a0c6c287852116f2073c3a1812c807b01541718105000a3bec30083e7006a01a401e8f5700c20964035c225107a2124a708f0700da04141f3827b006d018608283e700da196c01b403d80b201a408280051df618041f3803500620964112883d11a610443ff831b0a12145c2878f69007a4074035828500c2533c0838ee480d73da408283e7000e2e847b881cf0da251fc77287031e5900f608283e71f9e026401e82791929) (ReplayFast.packedGroup 6 0x8ac32b403b806a037406581691772240409380748073131403b401b8402022403f401186ae160a006c1170035001e047800706ae00344808cb8801b00345d8804d162609bc0e18c4d196e31ea006c7c1000f001c006867717bd00366448007001a01345898039197e0dc41b98c69025e2df2006cc89000e01340398b1306e20dcc5be808b02d1001e64e800d00220f9c644804d00e62c4c0b4852f0c6a0564085850513de24f449d88991246109c39d83fb189a00ec128800700ee0314126403b807a450a006c00d009a01cc01d803d2289023e01a8c0a80e712dc0258b08808b01145c1406d81ca00c2022c04500c319d40184045822e00de00a81a1006e1fbc0788b18806f00540d0801b258e4a8c0348095075a0e7c0b48357062a04441b4803726fa2e0c5db8c8118de049408080c6806f005400d87d1073e0d5c15d8037008a1c243928933126a24b40368061051101b65b98101174901863aa80e70d461dea022d4af16e100de00a801b0c6a03e200ac0150b5e4a8c01b931d034200dc0078015008a018408a929b077609fc01a93ef179e037403c8aed01b601b49e386351dcd018601b83bb001e02c403c40378fb6497200ec0730039005694d808f0416053c00a8529247d00563ed808f07e6007c155851f019e00dc000857d02c6148c7e787450032024c9d38345002a01843ca408fa5361f6c9d9857d07e64b1c80c94a7003e023c7e7806d12be052c01b40a7807a4722052c6fd26fa476a04cc7dd17aa4a9c2c4403580d200c401a82a5018500d61f9803500d24a6c15280b302dd00d601a929b00d20a94059808f87e61f1200bc017009902163168239011901e61f9816e80874a6c0219227018600c2021c029253601a49639227038e0dcc1b480d88037034c07880468033010c01a80070036524400c80790131006600d8019011e0ecc075808502ad02660438054810b4a6c5fd85328037001c05680190f161e4494d8043006a154c3728099010a006c05c81570e0a021c0b38005014a03745c980a7133a18d4057930e817303ac0a280b9095a015200dd20b003603ac01b80870149021600c87910f161e1401a8043015a4a6c04c8c510a820b84305801b0dfe1b5c04240998872026459182dd27920012042c46f010a23c4563805503d612b2056c04307d5005e00b80ac8097005c0254075802e01d2076c017191503ae00b816081cb005c10340e3802e327a06fc0170381037600b8c0c81b7005c0c840d9802e066a069c01719a5031600b81e88187005c09840bf802e27da05dc017136d02d600b870a8153005c31d40a1802e2582044c01710ad020e00b865a8103005c5d9407d802e31aa038c01718f9019e00b8c4e80cb005c64b405d802e2c52029c01716fd013600b8cb4808f005c65e4045802e131a021c7912545010600b80a0807f000416c403d802e133201dc017197219d465a4039802e137a01ac017297100c601890f7006a001c000815900f6056c0224031802e00c400090070bfe1b9401a813921a60f640ac807b04b2083c020862d0c2600e40dd90b72b36263485486cd2656432c20f84ab12ba1fb441d84f909fe037487590ef00ce10bc86e4039806a056403d82590272434c0009007007243ac99590cb083e520427c86888073514c01ac01700ba00d403d82591f2e43cc0009007007200eca7488a48077005c01a901921e63e5c01e83f32196090c2d78065007613544ad90d2807b0fcc01a87c50cda013201ac01707e6058c02e8243007e1aaa018c05d21e5007e00b805c803713743c980512611005e9bd803d002e003c0b88088802f005c0b89378802f00d4347803102e205cc34580170036482c38d90191661006e00b8171036a4a9400080c4802f05c40da92a50fca02ec1f9946502dd005614d94c3003d004600880a910960172008c3f3000242b40088367225e403c13491310d4e00443608be1003a01b401b8eed0036024c28a8dad12421e62008d00f225e44c43538011029a1644034912f04d2010c0859483107e1fc423c847b08fa449c309863f0e3e00544bd85af099a092c02380530b161504411401584d202fc0a8814f049601c405a40118f3a3cdca5c824b02a1002e963800b099a1c6c023400b82764b1c043800b002a020432d80010022005a00ad2c70106021c03e80150fba0eec66580510cb6034a043c497010e256203ed36b258e01f44c484cc80fb51ec06c800b07ce01f45f092c7058a030c2c78021238d0366643808281a751ec08f408380f61c6c0e392c704850206963808101a613344ac8243010604ec036805b07ce196c18d803681a7034c6438081258e1c6c15f84b90a59034e04092c7038e090c38d80310a5a1a3c0dc40818082020491d40ab817a02aa04ec637103e488c3d689f2811718d43e8808b125224fc981408b9016208406d81d9028d01be006816880bf15c494b88f5125a209c479888b11fe12fc3e783c10efe386c0b58b290eaa0bcc04e877d0d9a0484037805f011502ee0e381710e8d017e05d805e801b003403480d281ab4f2449c40d3802a090a006c00d0275032e1dd8050801b066494d8c0b172601441cf8019002a0ec41b98c0d17fe00343ea816b0aa64f240c0405188ee04ec065801980321e1c3a189dc8033006437b86f500a21d0c06992c704ad034e09d81990289)))) (q (q (ReplayFast.packedGroup 6 0x4a5c47a88270402017c07f8a588047005c03980090e3e0b0200fc011196e001c00b929711ea24b441388f305c608044fa8bb904122cdc0b4839f0e12222c0048007002e1f540398ca314722eac63a8b290eaa386c3bf80e705e616ac96086cd01dd006e008801700e608e49f7801b0fc60dcc0bf80390509006e11c8007002e05a400c801b06e2007c046401b80122de200cd29711ee206c67140139c3629640708b290066017a008c009006a3012005c0310cea005a004c035002600645e181c7000e2bb41008017003600240b4812b0c6e49f40058b6100220332004c01b001200d40098b93000e005c3ea807314f625c443f8b6106ae47ba00dc0350026001c01d801715da4a5c47a892d00122e4c1cf929b075e30444628bfe803300d40098aed00122e4c00b800700320e7c1de830f075e3044066940d17fd006601a801900262fb40048b93000e0c3c94d8cbf02d2304459b810317f9004e00c8009002e001c0168ad7173e080465b8ba5002628fc5dc8169176e067c3aa9361073e517c1ab836b1435004e0118169027600b40048019173e32dc5d28035004605a400d8bb70eaa001c5aa803b002e2b5c94b88f711ca22d440d820100e6178465f8373073e2e8c9b081250dca2e9c0a184fd0a0a076c2148bad0c5a004a011c007001200b45aa803b002e2b5c94b88f7126e00645cf807302562e3c65f8ba30fc2008c1ae844904722edc372882d135900b694d89f50076005c039800700920c2c643816906ae479c47b881b009a08040168b8302562f9465f837f18dd00b633a802c809b001c00b803b00e627d418591e711ee24dc0b48b19159601349be85da809327d41dc803b0032005c0038b0118a62dbc100929711f2201c0248bd30bc2321c0b4835706d24e3c6204049800e005c3ea8073025609c40b481d90f42012201dc567000d00660048035000e00642a985550076013c94d8b92809f311c3b0929b175d00ee4eb80198012001c00b87d500e600d48f388f9124600645c98aed282e4a6c0614019802e001c004801902362b5a00cc01700e600ec0b4800723ce23e4491819511e621841dc804d00324a82026c20513ea2b8c5658c8711d607fc1ab836916324e3c582403b801200d401d8aed06162b5a01dc0170236001a00dc05101960ef45c94009802e00d400381850ad600240b4801b05c600ec0658aed2792015a01dc0070ad6006c00b811b0076001c2b5800902d207ec00b8073281e23d4413818516322c1c52c8a3f0fdd00ee0048169006a00ec57683ad032d00ee003856b0036046c00b401b801205a451f80070ad6061400b81170076163c00d886b18a619d47eb403b801201ba00dc01b030a001c0fd801700e615aca0788f5104e00d42c780a3007630445c18cb7070a05ac640403b8cea029a00dc00902d2061400b803515da032c65b8b190cea26c200cc287007d002e0e380188013002c00d80070e3e15ac0c2800906ae1f7400b8035120202441e98aed27922ff44b9921f00ad006600b8073006a001c576809d17850026005801b000e07ec00b80730ad6503c47b893711be061401a8009007600649e48bc3016618dc02681c71e3501360c280b3009a016479340198b0e1d843ee83bb17720f442c481df0dca00642a8804f099e18dc0aa850680771c7c00b81850076014c5dc807a80a702cc02c8078809b1f7438f81850c5a1d7439585890f5a0eec02c87528077020c04b40098fba061401a93cf00120da448082e88013005c039800716e22c1405180088017001c38f856b030a005c2c7802b030a001c01d858f003615ac00b8073163231bc0e580a318a6032465f8b8306d6002a01dc357030a163c00d80070e3e15ac00b800b0056096400b8007163200ec0e58cbf18a5002e026800b18dd013638f8017005719d4052401b800e1c7c00b856b030a013400d86fd0b1e00ac390828b23b500ae0c2801b0b1e01343168017000e07ec039856b281e23dc49b802b271e2f9458c80a301922e0c1b880968037001c0fd801700e615aca0788f7126e014c22486e5030a1f742c4839f07760e8c00d4053800e07ec00b8073281e23dc49b835706ba1f74480801b806a56a400d404d802e001c0fd80730ad6503c47b893700561c2419a81850faa00d497b872306ae1b94375803b013222ec1cf83bb01aa2ffa01dc01700e600d40038c1117ca0a8c58c80a3166e0e7c1d68939190100ae384835b00c5006e38483350e3e005c01a855d00c62f0a00bc087006a03740038017077601340234017802e001c02e803501ba065c0b487d300362cdc01f8053050e3fe4479803b047200ac0408c8725360d5c023821901d900ae02e82010056019c65b8cbf27de01c403e8065078205ac09282a6805700ac02e403b9ff223cc430805d256a01f465f8067017a0bb200dc007032e05a43e98017006a037402e801b00a627d4040803b00ce00ae05e80a3005500ee4fa808100ba32dc5dc8071100a011a00bc03501ba001c01d804700ee01342f0801702d1013602e83ad077201c44028080802f001c01a80dd0076011c03b805d166e014c7fc88f9100e01fc00b804d00e901fe003803501ba00ec0238077166e321c1b4807480ef017402d8cb700e2201404089f500f5013601f805d196e019c02d80bd06d2155c1e6809b0f6a0b8409b8025045a) (ReplayFast.packedGroup 5 0x15dc28f836b0eaa02d40744005800e068400a93b30dfa002495192c7052e003c00283f300390016001800900aa001c95192c7001e001405180691756489c602400980e6012c0764003800e06840018007002a2c64004857915ad002600392270011000e00392a302d201740018ae30c6e005c0038073002a2c6400f8357006a2bb41d68b070cea03d44624003802e004400387e902d2017400a8b190f9a006400d8b0500422c0492e93cf006a0d5c5658aed00160eb456b8b070eaa05ac5848635203e000c07b8699126500860b4801b160a1c2400c805d000e005458c87cd0d0a007c1b8803515962bb41d68b0701ce1744584401fa58e001a00dc00706d24b1a00cd2a3000d005e95f80068023001c95f800702d20174004800b15ae07dc56593df15c618dc0418010802716bc8ec401180d607dc565805d000e005458c91f10cea3f6c0c48f7b001e4b1a005d227000d002601a8aec800f002458680230016006c008801700e6001c62980cb077605a40098b6f02563fe45e988f7064a24dc6208019031e154c3af40138022006c0058bb918a5002e00b801b0016016c030400b8036004400380170faa01cc0058169147e0c2c2f0839f075a004c50a8a1916de2e7c621857102d600b407e854e8027002c0b4837300220c2c00380170faa01cc010830d0d0a219c49382f1010a1ad2005c011002e01cc00589f5166e0dc49e7839f075a1ed4009801f0d0a0084433892705e202140d74021802e001c47d8021252d007e00d80070402004400b8073173e310c2b880010921004e00d80070402002400b8073061a2e7c6218571128e1d5400f816b0dc623cc62080d1016d002e008801b000e080400b8073004e321c0188ff9286223cc47a888b104e002c1868a15143231045cf8571004a310c1d28012804b00441d6803f079a0a543da8137004a08dc01740318022009c643876d0036005c0038b6f13b6046a013c76d00360da401380bb00d9009e00380230ada0062011c0170046001a00cc01b002e001c00c8c4080470c34055401b803600442a9802107724a6c0bc80268043154c008802105421d84623401b8046006c00480a1017e00c2011c01b0022002400b800717ba032c5dc816902562de200dccbf00123194008801b004600cc06589c9120100ce00b807317ca0c5401940238022006c06080170072008c5c740398036004465b8007002e0b8c0048073003e2f64011c31500c1007e94b88f5125a209c479888b04021f543aa8b290efe29641798e1b074a4934960809f01c237f418e885d10b6204c48d810900321bba00dc0090036007c011804102d100ce01e8054805b)) (q (ReplayFast.packedGroup 3 0xdd405490f48003000400381a102d2002c31a937d001a005437e8005171e020c2bb80128003001c0d08169001618d49be80150dfa001412c80830b5e00049b7807b02b223841ce81aa801f00340058009000e068400a8005092e05a4001813d022e03e45b4808a801b001c00481a1002a1bf401a9227019a030c87b400b800e002c01a922701b9002e0408007002a011c0d0937d00121bf400192a3258e003c0518f2a8013001c96381a1002a1bf40018009062a002c0218be524ca0dc401b400b8ae6001c0d08009000a16bc00a802a8013001c963835725460e7c0d08169002a011c06f937d07720eb4040800d00e2) (q (ReplayFast.packedGroup 2 0x6840b48003190a00140048b79097a126c6248cbf18c9002600293df000d001600381a102d200046428635000a125c0018015014201ec0148bab017e035a000c00d0016001c0d080150dfa003c00093df008900060038009001e1fa400a800117922e0a004c007258e003c00481a1002a1bf49c88b7527be) (ReplayFast.packedGroup 0 0x40718001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33392 : (runProg 6 (evenMask 217) (s33392,get4 s33392 0) p33392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h72 h88 h90 h96 h100 h102 h106 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R Z7204 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),Z4292,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1784,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1784,Z1784⟩,⟨(R u49 Z2551 49),(R Z6356 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3579,(R Z7410 u88 88),(R u1 Z200 1)⟩,⟨(R u68 Z1012 68),(R Z4574 u100 100),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,(R (R Z5531 u26 26) u90 90),Z2010,Z2010⟩,⟨(R u63 Z2811 63),Z6587,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z472,Z3765,Z7589,Z472⟩,⟨(R Z1181 u95 95),(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2154,Z5831,Z2154,Z2154⟩,⟨(R (R Z3016 u90 90) u106 106),Z6916,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4018 u72 72),Z7756,(R u79 Z659 79)⟩,⟨Z1466,(R (R Z4977 u26 26) u90 90),Z1466,Z1466⟩,⟨Z2384,Z6136,Z2384,Z2384⟩,⟨Z3202,Z7050,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3439,(R Z7246 u118 118),(R u65 Z26 65)⟩,⟨(R Z885 u26 26),(R Z4332 u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1824,(R Z5374 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2632 113),Z6411,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z261,Z3637,(R Z7489 u88 88),Z261⟩,⟨Z1074,(R Z4664 u106 106),Z1074,Z1074⟩,⟨Z2035,(R (R (R Z5570 u26 26) u90 90) u106 106),Z2035,Z2035⟩,⟨Z2860,Z6627,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z513 15),Z3828,Z7631,(R u15 Z513 15)⟩,⟨(R Z1259 u26 26),(R Z4848 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2278 108),Z5857,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3086,(R Z6951 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z702,Z4126,(R Z7794 u118 118),Z702⟩,⟨Z1508,Z5099,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6180 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z7106,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3491,(R Z7292 u118 118),(R u68 (R u65 Z63 65) 68)⟩,⟨Z940,(R (R Z4402 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1922 u102 102),(R (R Z5418 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2670,Z6472,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z317 15),Z3670,(R Z7523 u88 88),(R u15 Z317 15)⟩,⟨Z1090,Z4720,Z1090,Z1090⟩,⟨Z2064,Z5640,Z2064,Z2064⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6668 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z577,Z3866,Z7669,Z577⟩,⟨Z1369,(R Z4890 u72 72),Z1369,Z1369⟩,⟨Z2330,Z6040,Z2330,Z2330⟩,⟨(R u108 Z3111 108),Z6981,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z719,(R Z4164 u106 106),Z7816,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z6231,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7144,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3536,(R Z7341 u118 118),(R u68 (R u65 Z117 65) 68)⟩,⟨Z975,(R Z4476 u100 100),Z975,Z975⟩,⟨(R u38 Z1939 38),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2706 49),Z6547,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3715,(R Z7548 u88 88),(R u1 Z414 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4769 u72 72),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2109,(R Z5777 u100 100),Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R Z6887 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z610 108),(R Z3978 u72 72),Z7733,(R u108 Z610 108)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z4938 u26 26) u90 90),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u38 Z2356 38),Z6079,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3153 127),Z7012,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4236,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5232 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6287 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),Z7173,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3397,Z7217,(R u1 Z8 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4300,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1789,(R (R Z5335 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R Z6367 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3586,(R Z7432 u118 118),(R u65 Z221 65)⟩,⟨Z1025,Z4628,Z1025,Z1025⟩,⟨Z2019,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2019,Z2019⟩,⟨(R u63 Z2826 63),(R Z6596 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z483 u26 26),Z3774,Z7594,(R Z483 u26 26)⟩,⟨Z1188,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z1188,Z1188⟩,⟨Z2189,(R Z5839 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6929,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z682,(R Z4032 u72 72),Z7765,Z682⟩,⟨Z1478,Z5044,Z1478,Z1478⟩,⟨(R Z2397 u106 106),Z6144,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3213,Z7067,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R Z7255 u118 118),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),Z4356,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5381 u100 100),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2636 113),Z6424,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z268,Z3644,(R (R Z7499 u88 88) u118 118),Z268⟩,⟨Z1078,Z4692,Z1078,Z1078⟩,⟨Z2039,(R (R Z5574 u26 26) u90 90),Z2039,Z2039⟩,⟨Z2874,Z6639,Z2874,Z2874⟩⟩,⟨⟨(R u15 Z531 15),Z3832,Z7644,(R u15 Z531 15)⟩,⟨Z1277,(R (R Z4863 u72 72) u100 100),Z1277,Z1277⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5863,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3095 u44 44),(R (R Z6957 u88 88) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z706,(R (R Z4133 u26 26) u90 90),Z7799,Z706⟩,⟨(R (R Z1522 u26 26) u32 32),(R (R Z5107 u26 26) u90 90),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R Z2477 u44 44),Z6196,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3238 63),Z7114,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R Z7308 u88 88),(R u65 Z67 65)⟩,⟨Z950,(R (R Z4410 u26 26) u90 90),Z950,Z950⟩,⟨(R u38 Z1927 38),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2682,Z6495,Z2682,Z2682⟩⟩,⟨⟨(R u79 Z343 79),Z3682,(R Z7528 u88 88),(R u79 Z343 79)⟩,⟨Z1094,(R Z4735 u72 72),Z1094,Z1094⟩,⟨(R (R Z2080 u72 72) u102 102),Z5698,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2912,Z6692,Z2912,Z2912⟩⟩,⟨⟨(R u68 Z593 68),Z3875,(R Z7683 u118 118),(R u68 Z593 68)⟩,⟨Z1382,(R Z4895 u72 72),Z1382,Z1382⟩,⟨Z2342,Z6051,Z2342,Z2342⟩,⟨(R u108 Z3117 108),Z6992,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z723,Z4172,(R Z7828 u118 118),Z723⟩,⟨(R u96 Z1645 96),(R Z5201 u106 106),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2518 49),Z6255,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z7155,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3545,Z7359,(R u65 Z128 65)⟩,⟨Z983,Z4492,Z983,Z983⟩,⟨(R u38 Z1943 38),(R (R Z5517 u26 26) u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2739 113),Z6559,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R Z7553 u88 88),(R u65 Z434 65)⟩,⟨Z1133,(R Z4781 u72 72),Z1133,Z1133⟩,⟨(R Z2130 u106 106),(R Z5783 u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2976,(R Z6899 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z620 15),(R Z3986 u72 72),Z7741,(R u15 Z620 15)⟩,⟨(R u96 Z1425 96),Z4946,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2360,Z6091,Z2360,Z2360⟩,⟨(R u127 Z3166 127),Z7016,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4258 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1723 38),(R Z5274 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2539 113),(R Z6296 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7181,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7231,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4310,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,(R (R Z5339 u26 26) u90 90),Z1810,Z1810⟩,⟨Z2594,(R Z6375 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z232 65),Z3596,Z7450,(R u65 Z232 65)⟩,⟨Z1052,Z4638,Z1052,Z1052⟩,⟨Z2027,(R (R (R Z5559 u26 26) u90 90) u106 106),Z2027,Z2027⟩,⟨(R u127 Z2841 127),Z6604,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z496,Z3799,Z7609,Z496⟩,⟨Z1195,(R (R (R Z4821 u26 26) u72 72) u90 90),Z1195,Z1195⟩,⟨(R u108 Z2218 108),(R Z5846 u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3051 127),Z6935,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z690,(R Z4042 u72 72),Z7769,Z690⟩,⟨Z1482,Z5073,Z1482,Z1482⟩,⟨Z2401,Z6156,Z2401,Z2401⟩,⟨Z3222,(R Z7088 u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R Z7263 u118 118),Z35⟩,⟨(R Z912 u90 90),(R (R Z4372 u26 26) u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1879 38),Z5408,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2656,(R Z6444 u118 118),Z2656,Z2656⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3651,(R Z7505 u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨Z1082,Z4698,Z1082,Z1082⟩,⟨(R u38 Z2043 38),(R (R Z5579 u26 26) u90 90),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2882,(R Z6648 u118 118),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z545 79),Z3854,(R Z7650 u118 118),(R u79 Z545 79)⟩,⟨(R Z1286 u90 90),(R (R Z4867 u72 72) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,Z5869,Z2295,Z2295⟩,⟨(R u108 Z3100 108),Z6970,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z711,Z4138,Z7804,Z711⟩,⟨(R u96 Z1530 96),(R (R Z5111 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u108 Z2492 108),Z6204,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3247 63),Z7129,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R (R Z7318 u88 88) u118 118),(R u65 Z71 65)⟩,⟨Z965,(R (R Z4418 u26 26) u90 90),Z965,Z965⟩,⟨(R u38 Z1931 38),(R (R Z5429 u26 26) u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2691,Z6519,Z2691,Z2691⟩⟩,⟨⟨Z356,Z3688,(R Z7536 u88 88),Z356⟩,⟨Z1108,(R Z4747 u72 72),Z1108,Z1108⟩,⟨Z2084,(R Z5764 u100 100),Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6700,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u108 Z601 108),Z3879,(R Z7687 u118 118),(R u108 Z601 108)⟩,⟨(R Z1390 u95 95),(R Z4901 u72 72),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2347,Z6063,Z2347,Z2347⟩,⟨(R u63 Z3126 63),Z6998,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4186,(R Z7838 u118 118),(R u15 Z730 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5207,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2527 113),Z6263,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7160,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3557,Z7394,(R u68 Z181 68)⟩,⟨Z998,Z4506,Z998,Z998⟩,⟨Z1977,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1977,Z1977⟩,⟨(R u38 Z2761 38),Z6567,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R Z7563 u88 88),(R u65 Z446 65)⟩,⟨Z1154,(R Z4787 u72 72),Z1154,Z1154⟩,⟨Z2135,(R Z5818 u106 106),Z2135,Z2135⟩,⟨(R Z2990 u26 26),(R Z6903 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z643,(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7746 u118 118),Z643⟩,⟨(R u96 Z1437 96),(R (R Z4966 u26 26) u90 90),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2364,Z6099,Z2364,Z2364⟩,⟨Z3185,Z7021,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z755 79),Z4266,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5317 u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2543 49),Z6316,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z7188 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z7238,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4315 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),Z5350,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,Z7485,(R u65 Z239 65)⟩,⟨Z1063,(R Z4656 u106 106),Z1063,Z1063⟩,⟨(R u38 Z2031 38),(R (R Z5564 u26 26) u90 90),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2850 127),Z6619,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3817,Z7620,(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1208 u32 32),(R (R (R Z4825 u26 26) u72 72) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2229,(R Z5850 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z6945,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,(R (R Z4066 u26 26) u90 90),Z7779,Z694⟩,⟨(R Z1496 u95 95),Z5084,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6165,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3227 u118 118),(R Z7094 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z7276 u118 118),(R u1 Z43 1)⟩,⟨Z917,(R (R (R Z4395 u26 26) u90 90) u106 106),Z917,Z917⟩,⟨Z1912,Z5414,Z1912,Z1912⟩,⟨Z2666,Z6459,Z2666,Z2666⟩⟩,⟨⟨Z300,Z3658,(R Z7511 u88 88),Z300⟩,⟨Z1086,Z4710,Z1086,Z1086⟩,⟨Z2047,(R (R Z5583 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2891,Z6660,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z556 79),Z3861,Z7659,(R u79 Z556 79)⟩,⟨Z1344,(R (R Z4884 u72 72) u106 106),Z1344,Z1344⟩,⟨Z2319,Z6032,Z2319,Z2319⟩,⟨(R u108 Z3107 108),Z6975,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z715,(R Z4150 u100 100),Z7812,Z715⟩,⟨(R u96 Z1540 96),(R Z5151 u100 100),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u108 Z2497 108),Z6220,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3251 127),Z7134,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,Z7331,(R u1 Z103 1)⟩,⟨Z970,Z4440,Z970,Z970⟩,⟨(R u38 Z1935 38),Z5484,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2697 u100 100),Z6539,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z377,Z3704,(R Z7540 u88 88),Z377⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4758 u72 72) u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2104,(R (R Z5771 u100 100) u106 106),Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6708,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3884,Z7709,(R u108 (R u68 Z606 68) 108)⟩,⟨Z1402,Z4920,Z1402,Z1402⟩,⟨Z2351,Z6071,Z2351,Z2351⟩,⟨(R u63 Z3139 63),Z7006,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4196,Z7850,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5223 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6272,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7169,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3572,(R Z7400 u88 88),(R (R u68 Z191 68) u100 100)⟩,⟨Z1005,(R Z4560 u100 100),Z1005,Z1005⟩,⟨Z2004,(R (R Z5527 u26 26) u90 90),Z2004,Z2004⟩,⟨(R u38 Z2769 38),Z6575,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z452 65),Z3761,Z7568,(R u65 Z452 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4795 u72 72),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2144,Z5825,Z2144,Z2144⟩,⟨(R Z3012 u106 106),Z6908,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4000 u72 72),Z7751,(R u79 Z648 79)⟩,⟨(R Z1444 u90 90),(R (R (R Z4972 u26 26) u90 90) u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u38 Z2368 38),(R Z6116 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3198,Z7033,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z760 15),Z4282,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5325,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2547 49),Z6339,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7199,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,(R Z7208 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z4294,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1786,(R (R Z5332 u26 26) u90 90),Z1786,Z1786⟩,⟨(R u113 Z2569 113),(R Z6359 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3581,Z7413,(R u1 Z201 1)⟩,⟨(R u68 Z1016 68),(R Z4576 u100 100),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,(R (R (R Z5543 u26 26) u90 90) u100 100),Z2013,Z2013⟩,⟨(R u63 Z2814 63),Z6588,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3767,Z7590,(R Z480 u26 26)⟩,⟨Z1183,(R Z4810 u72 72),Z1183,Z1183⟩,⟨Z2155,Z5832,Z2155,Z2155⟩,⟨(R (R Z3017 u90 90) u106 106),Z6917,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4022 u72 72) u106 106),Z7758,(R u79 Z660 79)⟩,⟨Z1468,(R (R Z4978 u26 26) u90 90),Z1468,Z1468⟩,⟨Z2390,Z6139,Z2390,Z2390⟩,⟨Z3203,(R Z7051 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3449,Z7248,(R u65 Z27 65)⟩,⟨(R Z886 u26 26),Z4340,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1830,(R Z5378 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2633 113),Z6412,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3639,(R Z7491 u88 88),(R u38 Z262 38)⟩,⟨Z1075,(R Z4672 u106 106),Z1075,Z1075⟩,⟨Z2036,(R (R (R Z5571 u26 26) u90 90) u106 106),Z2036,Z2036⟩,⟨Z2863,Z6628,Z2863,Z2863⟩⟩,⟨⟨(R u15 Z517 15),Z3829,(R Z7632 u118 118),(R u15 Z517 15)⟩,⟨(R Z1260 u26 26),(R (R Z4860 u72 72) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2287 108),Z5858,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3092 u44 44),(R Z6952 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z703,Z4128,Z7795,Z703⟩,⟨Z1509,(R (R Z5102 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2454,Z6188,Z2454,Z2454⟩,⟨(R u63 Z3234 63),Z7108,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3493,(R Z7293 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨Z941,(R (R Z4404 u26 26) u90 90),Z941,Z941⟩,⟨Z1923,(R (R Z5419 u26 26) u90 90),Z1923,Z1923⟩,⟨Z2671,(R Z6487 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z320 15),Z3672,(R Z7524 u88 88),(R u15 Z320 15)⟩,⟨Z1091,Z4724,Z1091,Z1091⟩,⟨(R (R Z2077 u100 100) u102 102),Z5650,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6671,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3868,Z7670,(R (R Z587 u4 4) u44 44)⟩,⟨Z1371,(R Z4892 u72 72),Z1371,Z1371⟩,⟨Z2338,Z6043,Z2338,Z2338⟩,⟨(R u108 Z3113 108),Z6985,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z720,Z4166,(R Z7817 u118 118),Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5194 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),Z6232,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),Z7146,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3538,Z7342,(R u68 (R u65 Z118 65) 68)⟩,⟨Z977,Z4482,Z977,Z977⟩,⟨(R u38 Z1940 38),(R (R Z5513 u26 26) u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2707 49),Z6548,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3718,(R Z7549 u88 88),(R u1 Z415 1)⟩,⟨Z1129,(R (R (R Z4770 u26 26) u72 72) u90 90),Z1129,Z1129⟩,⟨Z2121,(R Z5778 u100 100),Z2121,Z2121⟩,⟨Z2961,Z6889,Z2961,Z2961⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R Z3980 u72 72),Z7734,(R u108 (R u68 Z611 68) 108)⟩,⟨(R (R Z1416 u26 26) u32 32),Z4939,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u38 Z2357 38),Z6080,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3154 127),Z7013,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4252,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5233 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6288 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7174 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R Z7225 u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z791 79),Z4302,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1791,(R (R Z5336 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2576 113),(R Z6368 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3589,Z7433,(R u65 Z225 65)⟩,⟨Z1046,Z4632,Z1046,Z1046⟩,⟨Z2022,(R (R (R Z5548 u26 26) u90 90) u100 100),Z2022,Z2022⟩,⟨(R u127 Z2834 127),Z6599,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3793,Z7596,(R Z484 u26 26)⟩,⟨Z1189,(R (R (R Z4818 u26 26) u72 72) u90 90),Z1189,Z1189⟩,⟨(R Z2212 u44 44),(R Z5840 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6930 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z683,(R Z4034 u72 72),(R Z7766 u118 118),Z683⟩,⟨Z1479,Z5057,Z1479,Z1479⟩,⟨(R Z2398 u102 102),Z6147,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3215,Z7081,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,Z7256,(R u65 Z31 65)⟩,⟨Z902,Z4360,Z902,Z902⟩,⟨Z1871,Z5392,Z1871,Z1871⟩,⟨Z2645,Z6428,Z2645,Z2645⟩⟩,⟨⟨Z281,Z3645,(R Z7500 u88 88),Z281⟩,⟨Z1079,Z4693,Z1079,Z1079⟩,⟨Z2040,(R (R Z5576 u26 26) u90 90),Z2040,Z2040⟩,⟨Z2875,Z6640,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z539 79),Z3842,Z7645,(R u79 Z539 79)⟩,⟨(R Z1282 u90 90),(R (R Z4864 u72 72) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z5865,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R Z3096 u44 44),(R Z6958 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z708,(R (R Z4134 u26 26) u90 90),Z7800,Z708⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R (R Z5108 u26 26) u90 90) u106 106),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2478,Z6199,Z2478,Z2478⟩,⟨(R u63 Z3239 63),(R Z7116 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R Z7310 u88 88),(R u65 Z68 65)⟩,⟨Z951,(R (R Z4412 u26 26) u90 90),Z951,Z951⟩,⟨(R u38 Z1928 38),(R (R Z5425 u26 26) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2684,Z6500,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z344 79),Z3683,(R (R Z7529 u88 88) u118 118),(R u79 Z344 79)⟩,⟨Z1095,(R (R (R Z4737 u26 26) u72 72) u90 90),Z1095,Z1095⟩,⟨(R (R Z2081 u72 72) u100 100),Z5705,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u49 Z2920 49),(R Z6695 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u108 Z595 108),Z3876,Z7684,(R u108 Z595 108)⟩,⟨Z1387,(R Z4898 u72 72),Z1387,Z1387⟩,⟨Z2343,Z6056,Z2343,Z2343⟩,⟨Z3119,Z6993,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z726 15),Z4174,(R Z7830 u118 118),(R u15 Z726 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5204,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z7156 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,Z7374,(R u65 Z129 65)⟩,⟨Z985,Z4496,Z985,Z985⟩,⟨(R u38 Z1944 38),(R (R Z5518 u26 26) u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2743 113),Z6560,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3738,(R (R Z7555 u88 88) u118 118),(R u65 Z437 65)⟩,⟨Z1136,(R Z4784 u72 72),Z1136,Z1136⟩,⟨(R Z2131 u106 106),(R Z5785 u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2977,Z6900,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z621 15),(R Z3988 u72 72),Z7742,(R u15 Z621 15)⟩,⟨(R u96 Z1426 96),Z4947,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2361,Z6092,Z2361,Z2361⟩,⟨Z3175,Z7018,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4260 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1729 38),Z5311,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2540 113),Z6311,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z7185,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z7235,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4312,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5342 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6380 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3598,Z7465,(R u65 Z233 65)⟩,⟨Z1053,Z4640,Z1053,Z1053⟩,⟨Z2028,(R (R Z5561 u26 26) u90 90),Z2028,Z2028⟩,⟨(R u127 Z2846 127),Z6607,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z506 u90 90),Z3800,Z7611,(R Z506 u90 90)⟩,⟨Z1198,(R (R (R Z4822 u26 26) u72 72) u90 90),Z1198,Z1198⟩,⟨(R u108 Z2219 108),(R Z5847 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),Z6936,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,(R Z4046 u72 72),Z7773,Z691⟩,⟨Z1490,(R (R Z5074 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6159,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3224 u118 118),(R Z7089 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z7269,(R u1 Z40 1)⟩,⟨Z913,(R (R Z4374 u26 26) u90 90),Z913,Z913⟩,⟨Z1885,Z5411,Z1885,Z1885⟩,⟨Z2657,Z6448,Z2657,Z2657⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3652,(R Z7508 u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨Z1083,Z4700,Z1083,Z1083⟩,⟨(R u38 Z2044 38),(R (R Z5580 u26 26) u90 90),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2883,Z6651,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z550 79),Z3858,Z7651,(R u79 Z550 79)⟩,⟨Z1287,(R Z4877 u72 72),Z1287,Z1287⟩,⟨Z2300,Z5870,Z2300,Z2300⟩,⟨Z3101,Z6971,Z3101,Z3101⟩⟩,⟨⟨Z712,Z4140,Z7805,Z712⟩,⟨Z1534,(R (R Z5112 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u108 Z2493 108),Z6207,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3248 127),Z7130,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z88,Z3510,(R Z7319 u88 88),Z88⟩,⟨Z966,(R (R Z4420 u26 26) u90 90),Z966,Z966⟩,⟨(R u38 Z1932 38),(R (R Z5430 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2694 u100 100),Z6520,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z369,Z3697,(R (R Z7537 u88 88) u118 118),Z369⟩,⟨Z1110,(R Z4752 u72 72),Z1110,Z1110⟩,⟨Z2086,(R (R Z5768 u100 100) u106 106),Z2086,Z2086⟩,⟨(R u113 Z2943 113),(R Z6703 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u68 Z602 68),Z3880,Z7689,(R u68 Z602 68)⟩,⟨(R Z1392 u95 95),(R Z4902 u72 72),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,Z6064,Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R Z6999 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4188,Z7839,(R u15 Z731 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5208 u26 26) u90 90),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2528 113),Z6264,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z7162,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3559,(R Z7395 u118 118),(R (R u68 Z188 68) u72 72)⟩,⟨(R u68 Z999 68),Z4510,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1978,(R (R Z5524 u26 26) u90 90),Z1978,Z1978⟩,⟨Z2764,Z6568,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3758,(R (R Z7564 u88 88) u118 118),(R u65 Z447 65)⟩,⟨Z1155,(R (R Z4789 u72 72) u100 100),Z1155,Z1155⟩,⟨Z2141,(R Z5819 u106 106),Z2141,Z2141⟩,⟨(R Z2991 u26 26),Z6905,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z3995 u26 26) u72 72) u90 90),Z7747,(R u79 Z645 79)⟩,⟨(R u96 Z1438 96),(R (R Z4967 u26 26) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u38 Z2365 38),Z6100,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3194,Z7023,Z3194,Z3194⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4268,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5320 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2544 49),Z6319,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,Z7190,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z7240,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4316 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z5351,Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R (R Z6396 u88 88) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z247,Z3620,(R Z7486 u118 118),Z247⟩,⟨Z1070,(R Z4657 u106 106),Z1070,Z1070⟩,⟨(R u38 Z2032 38),(R (R Z5565 u26 26) u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2852 127),Z6620,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3823,Z7622,(R (R Z510 u90 90) u106 106)⟩,⟨Z1235,(R (R Z4839 u72 72) u100 100),Z1235,Z1235⟩,⟨Z2241,Z5853,Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z6947 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,(R (R Z4068 u26 26) u90 90),(R Z7780 u118 118),Z695⟩,⟨(R Z1497 u95 95),Z5085,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6167,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3228 u118 118),Z7097,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z7287,(R u1 Z44 1)⟩,⟨Z922,(R (R (R Z4396 u26 26) u90 90) u106 106),Z922,Z922⟩,⟨(R Z1918 u102 102),Z5415,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2667,Z6460,Z2667,Z2667⟩⟩,⟨⟨(R u15 Z305 15),Z3661,(R Z7515 u88 88),(R u15 Z305 15)⟩,⟨Z1087,Z4712,Z1087,Z1087⟩,⟨Z2048,(R (R Z5584 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2902,Z6663,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z557 79),Z3862,Z7660,(R u79 Z557 79)⟩,⟨Z1350,(R (R Z4885 u72 72) u106 106),Z1350,Z1350⟩,⟨Z2326,Z6035,Z2326,Z2326⟩,⟨Z3108,Z6978,Z3108,Z3108⟩⟩,⟨⟨Z716,(R Z4152 u100 100),(R Z7813 u118 118),Z716⟩,⟨(R u96 Z1541 96),(R Z5153 u100 100),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u108 Z2498 108),Z6223,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3253 127),Z7136,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,Z7333,(R u1 Z104 1)⟩,⟨Z971,Z4456,Z971,Z971⟩,⟨(R u38 Z1936 38),Z5500,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2698 u100 100),Z6540,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z378 u4 4),Z3706,(R Z7542 u88 88),(R Z378 u4 4)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4762 u72 72),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2105,(R (R Z5773 u100 100) u106 106),Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R Z6711 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z607 108),Z3885,Z7715,(R u108 Z607 108)⟩,⟨Z1403,Z4921,Z1403,Z1403⟩,⟨Z2352,Z6072,Z2352,Z2352⟩,⟨(R u63 Z3140 63),(R Z7007 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4198 u26 26) u90 90),(R Z7851 u118 118),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6279,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R Z7170 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),Z3574,(R Z7404 u88 88),(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨(R u68 Z1006 68),(R (R Z4562 u100 100) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2006,(R (R Z5528 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u38 Z2773 38),Z6576,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z459,Z3762,Z7577,Z459⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4796 u72 72),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2145,Z5826,Z2145,Z2145⟩,⟨(R Z3013 u90 90),Z6910,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4002 u72 72),(R Z7752 u118 118),(R u79 Z656 79)⟩,⟨Z1447,(R (R Z4973 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2371,Z6131,Z2371,Z2371⟩,⟨Z3199,(R Z7034 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z762 15),(R Z4286 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,Z5326,Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z6343 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3335,(R Z7200 u118 118),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3394,(R Z7212 u88 88),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4296,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1787,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2570 113),(R Z6363 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3582,Z7420,(R u1 Z212 1)⟩,⟨(R Z1018 u88 88),(R Z4588 u100 100),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2015,(R (R (R (R Z5544 u26 26) u90 90) u100 100) u106 106),Z2015,Z2015⟩,⟨(R u63 Z2815 63),Z6591,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z481,Z3771,Z7591,Z481⟩,⟨Z1185,(R (R (R Z4813 u26 26) u72 72) u90 90),Z1185,Z1185⟩,⟨Z2156,Z5833,Z2156,Z2156⟩,⟨Z3018,Z6920,Z3018,Z3018⟩⟩,⟨⟨Z671,(R Z4028 u72 72),Z7763,Z671⟩,⟨Z1470,(R Z5015 u100 100),Z1470,Z1470⟩,⟨(R (R Z2395 u102 102) u106 106),Z6140,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3209,Z7052,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,Z7250,(R u65 Z28 65)⟩,⟨Z887,Z4348,Z887,Z887⟩,⟨(R Z1839 u44 44),(R Z5379 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2634 113),Z6416,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3641,(R Z7494 u88 88),(R u38 Z263 38)⟩,⟨Z1076,Z4680,Z1076,Z1076⟩,⟨Z2037,(R (R Z5572 u26 26) u90 90),Z2037,Z2037⟩,⟨Z2871,Z6631,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z518 15),Z3830,(R Z7641 u118 118),(R u15 Z518 15)⟩,⟨Z1273,(R (R (R Z4861 u72 72) u100 100) u106 106),Z1273,Z1273⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z5859,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3093,(R Z6955 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z704,Z4130,(R Z7796 u118 118),Z704⟩,⟨Z1510,(R (R Z5103 u26 26) u90 90),Z1510,Z1510⟩,⟨(R Z2475 u44 44),Z6192,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3235 63),Z7110,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3495,Z7296,(R u68 (R u65 Z65 65) 68)⟩,⟨Z948,(R (R Z4406 u26 26) u90 90),Z948,Z948⟩,⟨(R u38 Z1925 38),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2678,(R Z6488 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z340 79),Z3677,(R Z7525 u88 88),(R u79 Z340 79)⟩,⟨Z1092,(R Z4733 u72 72),Z1092,Z1092⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5669 u100 100),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R Z2910 u88 88),Z6672,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z588 u44 44),Z3873,(R Z7671 u118 118),(R Z588 u44 44)⟩,⟨Z1376,(R Z4893 u72 72),Z1376,Z1376⟩,⟨Z2339,Z6044,Z2339,Z2339⟩,⟨(R u108 Z3114 108),Z6989,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z721,Z4168,(R Z7821 u118 118),Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5195,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),Z6244,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7149,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z7355,(R u65 Z126 65)⟩,⟨Z979,Z4484,Z979,Z979⟩,⟨(R u38 Z1941 38),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2719 49),Z6555,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3719,(R (R Z7550 u88 88) u118 118),(R u1 Z423 1)⟩,⟨Z1130,(R (R Z4774 u72 72) u100 100),Z1130,Z1130⟩,⟨Z2122,(R Z5779 u100 100),Z2122,Z2122⟩,⟨Z2965,Z6894,Z2965,Z2965⟩⟩,⟨⟨Z618,(R Z3982 u72 72),Z7737,Z618⟩,⟨(R Z1418 u26 26),(R Z4942 u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2358,Z6087,Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z7014 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4254,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5234 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6291,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),Z7176,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3412,Z7226,(R u1 Z10 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4306,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1808,(R (R Z5337 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2577 113),(R Z6372 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,(R Z7442 u118 118),(R u65 Z226 65)⟩,⟨Z1048,Z4634,Z1048,Z1048⟩,⟨Z2024,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2837 127),Z6600,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3794,Z7598,(R Z485 u26 26)⟩,⟨Z1192,(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),Z1192,Z1192⟩,⟨(R Z2214 u44 44),(R Z5843 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6932 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z688,(R Z4036 u72 72),Z7767,Z688⟩,⟨Z1480,Z5058,Z1480,Z1480⟩,⟨(R (R Z2399 u102 102) u106 106),Z6148,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3216,(R Z7083 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7258,(R u65 Z32 65)⟩,⟨Z903,Z4368,Z903,Z903⟩,⟨(R u38 Z1873 38),(R Z5399 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2647,Z6436,Z2647,Z2647⟩⟩,⟨⟨(R Z294 u72 72),Z3647,(R Z7502 u88 88),(R Z294 u72 72)⟩,⟨Z1080,Z4694,Z1080,Z1080⟩,⟨(R u38 Z2041 38),(R (R Z5577 u26 26) u90 90),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2878,Z6643,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z543 79),Z3847,Z7648,(R u79 Z543 79)⟩,⟨(R Z1283 u90 90),(R (R Z4865 u72 72) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5866,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3097 u44 44),Z6964,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z709,(R (R Z4135 u26 26) u90 90),(R Z7801 u118 118),Z709⟩,⟨(R u96 Z1528 96),(R (R Z5109 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2479 u44 44),Z6200,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3241 63),Z7117,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,(R Z7313 u88 88),(R u65 Z69 65)⟩,⟨Z960,(R (R Z4413 u26 26) u90 90),Z960,Z960⟩,⟨(R u38 Z1929 38),(R (R Z5427 u26 26) u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2686,Z6503,Z2686,Z2686⟩⟩,⟨⟨(R u79 Z346 79),Z3684,(R Z7530 u88 88),(R u79 Z346 79)⟩,⟨Z1096,(R Z4745 u72 72),Z1096,Z1096⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z5761 u100 100) u106 106),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2921 49),(R Z6696 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u68 Z599 68),Z3877,(R Z7685 u118 118),(R u68 Z599 68)⟩,⟨(R Z1388 u95 95),(R Z4899 u72 72),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2344,Z6059,Z2344,Z2344⟩,⟨Z3124,Z6994,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),Z4176,Z7831,(R u15 Z727 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5205,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2525 113),Z6259,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7157,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,Z7380,(R u65 Z130 65)⟩,⟨Z988,Z4498,Z988,Z988⟩,⟨(R u38 Z1948 38),(R (R Z5519 u26 26) u90 90),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2744 113),(R Z6563 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3742,(R Z7556 u88 88),(R u65 Z440 65)⟩,⟨Z1150,(R (R (R Z4785 u26 26) u72 72) u90 90),Z1150,Z1150⟩,⟨(R Z2133 u106 106),(R Z5787 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2988 u26 26),Z6901,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),(R Z3992 u72 72),Z7744,(R u15 Z622 15)⟩,⟨(R u96 Z1427 96),Z4951,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u38 Z2362 38),(R Z6095 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,Z7019,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z751 79),Z4262,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1730 38),(R (R Z5313 u26 26) u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2541,Z6312,Z2541,Z2541⟩,⟨Z3318,(R Z7186 u118 118),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,(R Z7236 u118 118),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4313 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),Z5344,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6388 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3602,Z7471,(R u65 Z237 65)⟩,⟨Z1057,Z4646,Z1057,Z1057⟩,⟨Z2029,(R (R Z5562 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6615,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z507 u106 106),Z3810,Z7615,(R Z507 u106 106)⟩,⟨Z1201,(R (R (R Z4823 u26 26) u72 72) u90 90),Z1201,Z1201⟩,⟨(R u108 Z2223 108),(R Z5848 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),Z6939,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z692,Z4058,Z7776,Z692⟩,⟨(R Z1494 u95 95),Z5075,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3225 u118 118),(R Z7092 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z7270 u118 118),(R u1 Z41 1)⟩,⟨(R Z914 u90 90),(R (R Z4376 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1897,Z5412,Z1897,Z1897⟩,⟨Z2664,Z6455,Z2664,Z2664⟩⟩,⟨⟨(R Z298 u102 102),Z3654,(R Z7509 u88 88),(R Z298 u102 102)⟩,⟨Z1084,Z4706,Z1084,Z1084⟩,⟨(R u38 Z2045 38),(R (R Z5581 u26 26) u90 90),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2884,Z6652,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z551 79),Z3859,Z7653,(R u79 Z551 79)⟩,⟨Z1341,(R Z4879 u72 72),Z1341,Z1341⟩,⟨Z2312,Z5938,Z2312,Z2312⟩,⟨(R u108 Z3105 108),Z6972,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z713,Z4142,(R Z7806 u118 118),Z713⟩,⟨Z1535,(R (R Z5113 u26 26) u90 90),Z1535,Z1535⟩,⟨Z2494,Z6212,Z2494,Z2494⟩,⟨(R u127 Z3249 127),Z7131,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,Z7322,(R u1 Z101 1)⟩,⟨Z967,Z4422,Z967,Z967⟩,⟨(R u38 Z1933 38),(R Z5469 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2695,Z6535,Z2695,Z2695⟩⟩,⟨⟨(R Z375 u4 4),Z3699,(R Z7538 u88 88),(R Z375 u4 4)⟩,⟨Z1119,(R Z4753 u72 72),Z1119,Z1119⟩,⟨Z2089,(R (R Z5769 u100 100) u106 106),Z2089,Z2089⟩,⟨(R u113 Z2946 113),(R Z6704 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 Z604 108),Z3881,Z7690,(R u108 Z604 108)⟩,⟨(R Z1393 u95 95),(R (R Z4907 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2349,Z6067,Z2349,Z2349⟩,⟨(R u63 Z3128 63),Z7000,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4190,Z7841,(R u15 Z732 15)⟩,⟨Z1659,(R Z5212 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2529 113),Z6267,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),Z7167,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3560,Z7396,(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨Z1000,Z4512,Z1000,Z1000⟩,⟨Z2001,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2001,Z2001⟩,⟨(R u38 Z2767 38),Z6571,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z449 65),Z3759,(R Z7565 u88 88),(R u65 Z449 65)⟩,⟨Z1167,(R Z4791 u72 72),Z1167,Z1167⟩,⟨Z2142,Z5823,Z2142,Z2142⟩,⟨Z2992,Z6906,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z3996 u26 26) u72 72) u90 90),Z7748,(R u79 Z646 79)⟩,⟨(R u96 Z1439 96),(R (R (R Z4969 u26 26) u90 90) u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u38 Z2366 38),Z6107,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3195,Z7031,Z3195,Z3195⟩⟩,⟨⟨Z758,(R Z4274 u100 100),Z758,Z758⟩,⟨(R (R Z1761 u100 100) u102 102),Z5323,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2545 49),Z6323,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,Z7191,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,Z7241,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4320,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1819,Z5360,Z1819,Z1819⟩,⟨(R u113 Z2623 113),(R Z6397 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z249,Z3632,Z7487,Z249⟩,⟨Z1071,(R Z4658 u106 106),Z1071,Z1071⟩,⟨(R u38 Z2033 38),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2855,(R Z6623 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3826,Z7629,(R (R Z511 u90 90) u106 106)⟩,⟨Z1248,(R (R Z4842 u72 72) u106 106),Z1248,Z1248⟩,⟨(R u108 Z2274 108),Z5854,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3068,(R Z6948 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z696,Z4092,Z7781,Z696⟩,⟨(R Z1499 u95 95),Z5087,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3229 u118 118),Z7101,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z7290 u118 118),(R u1 Z45 1)⟩,⟨Z935,(R (R Z4400 u26 26) u90 90),Z935,Z935⟩,⟨(R Z1919 u102 102),Z5416,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2668,Z6467,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z308 15),Z3663,(R (R Z7520 u88 88) u118 118),(R u15 Z308 15)⟩,⟨Z1088,Z4716,Z1088,Z1088⟩,⟨Z2049,(R (R Z5585 u26 26) u90 90),Z2049,Z2049⟩,⟨(R Z2906 u118 118),Z6664,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z565,Z3863,Z7663,Z565⟩,⟨Z1364,(R (R Z4886 u72 72) u106 106),Z1364,Z1364⟩,⟨Z2327,Z6036,Z2327,Z2327⟩,⟨(R u108 Z3109 108),Z6979,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z717,Z4158,Z7814,Z717⟩,⟨(R u96 Z1542 96),Z5167,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2504,(R Z6227 u118 118),Z2504,Z2504⟩,⟨(R u127 Z3254 127),Z7138,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3524,Z7336,(R u68 (R u65 Z115 65) 68)⟩,⟨Z972,Z4458,Z972,Z972⟩,⟨(R u38 Z1937 38),Z5503,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2699 u100 100),Z6543,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z379 u4 4),Z3708,(R (R Z7544 u88 88) u118 118),(R Z379 u4 4)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4764 u72 72),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2107,(R Z5774 u100 100),Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R Z6712 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u68 Z608 68),Z3886,Z7727,(R u68 Z608 68)⟩,⟨Z1404,(R (R Z4923 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u38 Z2353 38),Z6073,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3151 127),Z7009,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4200 u26 26) u90 90),(R Z7852 u118 118),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5228 u26 26) u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6280,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7171,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),Z3575,(R Z7408 u88 88),(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨(R u68 Z1010 68),(R (R Z4564 u100 100) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,(R (R Z5529 u26 26) u90 90),Z2007,Z2007⟩,⟨Z2775,Z6579,Z2775,Z2775⟩⟩,⟨⟨Z460,Z3763,Z7587,Z460⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4797 u72 72),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2146,Z5827,Z2146,Z2146⟩,⟨(R (R Z3014 u90 90) u106 106),Z6914,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4004 u72 72),Z7753,(R u79 Z657 79)⟩,⟨Z1452,(R (R Z4975 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2377,Z6132,Z2377,Z2377⟩,⟨Z3200,Z7035,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z763 15),(R Z4288 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1770,(R (R Z5327 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R Z6344 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3341,Z7201,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3395,(R (R Z7213 u88 88) u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z788 79),Z4298,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1788,(R (R Z5334 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u113 Z2571 113),(R Z6364 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3585,Z7422,(R u1 Z213 1)⟩,⟨Z1023,(R Z4624 u106 106),Z1023,Z1023⟩,⟨Z2016,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2016,Z2016⟩,⟨(R u63 Z2823 63),(R Z6595 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3773,Z7593,(R Z482 u26 26)⟩,⟨Z1186,(R (R (R Z4814 u26 26) u72 72) u90 90),Z1186,Z1186⟩,⟨(R Z2159 u44 44),Z5834,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3024 63),Z6925,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z676,(R Z4030 u72 72),(R Z7764 u118 118),Z676⟩,⟨Z1471,Z5031,Z1471,Z1471⟩,⟨(R (R Z2396 u102 102) u106 106),Z6143,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3210,(R Z7054 u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,Z7254,(R u65 Z29 65)⟩,⟨(R Z888 u26 26),Z4352,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5380 u100 100),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2635 113),Z6423,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3642,(R Z7498 u88 88),(R u38 Z267 38)⟩,⟨Z1077,Z4684,Z1077,Z1077⟩,⟨Z2038,(R (R Z5573 u26 26) u90 90),Z2038,Z2038⟩,⟨Z2872,Z6632,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z519 15),Z3831,Z7643,(R u15 Z519 15)⟩,⟨Z1274,(R (R Z4862 u72 72) u100 100),Z1274,Z1274⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),Z5860,(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6956 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z705,Z4132,Z7797,Z705⟩,⟨Z1520,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1520,Z1520⟩,⟨(R Z2476 u44 44),Z6195,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3237 63),Z7111,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R Z7307 u88 88),(R u65 Z66 65)⟩,⟨Z949,(R (R Z4408 u26 26) u90 90),Z949,Z949⟩,⟨(R u38 Z1926 38),(R (R Z5423 u26 26) u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2680,Z6491,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z341 79),Z3680,(R Z7527 u88 88),(R u79 Z341 79)⟩,⟨Z1093,(R Z4734 u72 72),Z1093,Z1093⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5683,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6691,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3874,Z7682,(R (R Z590 u4 4) u44 44)⟩,⟨Z1381,(R Z4894 u72 72),Z1381,Z1381⟩,⟨Z2340,(R Z6048 u88 88),Z2340,Z2340⟩,⟨Z3115,(R Z6990 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z722,Z4170,Z7827,Z722⟩,⟨(R u96 Z1644 96),(R Z5198 u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2515 49),Z6248,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7151,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7358,(R u65 Z127 65)⟩,⟨Z981,Z4490,Z981,Z981⟩,⟨(R u38 Z1942 38),(R (R Z5516 u26 26) u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2738 113),Z6556,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3733,(R Z7551 u88 88),(R u1 Z426 1)⟩,⟨Z1132,(R Z4780 u72 72),Z1132,Z1132⟩,⟨Z2125,(R Z5780 u100 100),Z2125,Z2125⟩,⟨Z2968,Z6898,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z619 15),(R Z3984 u72 72),Z7740,(R u15 Z619 15)⟩,⟨(R (R Z1420 u26 26) u32 32),Z4944,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u38 Z2359 38),Z6088,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3164 127),Z7015,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4256,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z5273 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z6292,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7177,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,Z7228,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4308,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R (R Z5338 u26 26) u90 90),Z1809,Z1809⟩,⟨(R Z2593 u118 118),(R Z6373 u88 88),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,Z7446,(R u65 Z227 65)⟩,⟨Z1051,Z4636,Z1051,Z1051⟩,⟨Z2025,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2025,Z2025⟩,⟨(R u127 Z2840 127),Z6603,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z486,Z3797,Z7604,Z486⟩,⟨Z1194,(R (R (R Z4820 u26 26) u72 72) u90 90),Z1194,Z1194⟩,⟨(R u108 Z2217 108),(R Z5844 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),Z6934,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z689,(R Z4038 u72 72),(R Z7768 u118 118),Z689⟩,⟨Z1481,(R (R Z5059 u26 26) u90 90),Z1481,Z1481⟩,⟨(R (R Z2400 u102 102) u106 106),Z6155,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3219,(R Z7085 u88 88),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z7262,(R u65 Z34 65)⟩,⟨(R Z911 u90 90),(R (R Z4370 u26 26) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1874 38),(R Z5402 u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2655,(R Z6443 u118 118),Z2655,Z2655⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3649,(R Z7503 u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨Z1081,Z4696,Z1081,Z1081⟩,⟨(R u38 Z2042 38),(R (R Z5578 u26 26) u90 90),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2880,(R Z6647 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z544 79),Z3848,Z7649,(R u79 Z544 79)⟩,⟨(R Z1285 u90 90),(R (R Z4866 u72 72) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),Z5867,(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,⟨Z3099,Z6968,Z3099,Z3099⟩⟩,⟨⟨Z710,(R (R Z4136 u26 26) u90 90),Z7802,Z710⟩,⟨(R u96 Z1529 96),(R (R Z5110 u26 26) u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u108 Z2491 108),Z6203,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3242 63),Z7128,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R Z7317 u88 88),(R u65 Z70 65)⟩,⟨Z964,(R (R Z4415 u26 26) u90 90),Z964,Z964⟩,⟨(R u38 Z1930 38),(R (R Z5428 u26 26) u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2688,Z6507,Z2688,Z2688⟩⟩,⟨⟨(R Z349 u72 72),Z3686,(R Z7532 u88 88),(R Z349 u72 72)⟩,⟨Z1107,(R Z4746 u72 72),Z1107,Z1107⟩,⟨Z2083,(R Z5762 u100 100),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6699,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3878,Z7686,(R u108 (R u68 Z600 68) 108)⟩,⟨(R Z1389 u95 95),(R Z4900 u72 72),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2345,Z6060,Z2345,Z2345⟩,⟨(R u63 Z3125 63),Z6997,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4180,(R Z7832 u118 118),(R u15 Z728 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5206,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2526 113),Z6260,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z7159,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3553,(R Z7381 u118 118),(R u68 Z175 68)⟩,⟨(R Z995 u4 4),Z4500,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u38 Z1950 38),(R (R Z5520 u26 26) u90 90),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2745 113),(R Z6564 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3749,(R (R Z7562 u88 88) u118 118),(R u65 Z441 65)⟩,⟨Z1153,(R Z4786 u72 72),Z1153,Z1153⟩,⟨(R Z2134 u106 106),(R Z5817 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2989 u26 26),Z6902,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z3993 u26 26) u72 72) u90 90),Z7745,(R u15 Z634 15)⟩,⟨Z1430,(R (R Z4952 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u38 Z2363 38),(R Z6096 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3182,(R Z7020 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z753 79),Z4264,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1736,Z5314,Z1736,Z1736⟩,⟨(R u49 Z2542 49),Z6315,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,Z7187,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,Z7237,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4314 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5345 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6391 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3604,(R Z7472 u118 118),(R u65 Z238 65)⟩,⟨Z1058,Z4648,Z1058,Z1058⟩,⟨Z2030,(R (R Z5563 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z6616,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3813,Z7617,(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1204 u32 32),(R (R (R Z4824 u26 26) u72 72) u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2224 108),(R Z5849 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),(R Z6944 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z693,Z4060,Z7778,Z693⟩,⟨(R Z1495 u95 95),(R Z5078 u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3226,(R (R Z7093 u88 88) u118 118),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z7275,(R u1 Z42 1)⟩,⟨(R Z915 u90 90),(R (R Z4392 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1911,Z5413,Z1911,Z1911⟩,⟨Z2665,Z6456,Z2665,Z2665⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3656,(R (R Z7510 u88 88) u118 118),(R (R Z299 u72 72) u102 102)⟩,⟨Z1085,Z4708,Z1085,Z1085⟩,⟨(R u38 Z2046 38),(R (R Z5582 u26 26) u90 90),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2885,Z6659,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z555 79),Z3860,Z7657,(R u79 Z555 79)⟩,⟨Z1343,(R (R Z4883 u72 72) u106 106),Z1343,Z1343⟩,⟨Z2318,Z6031,Z2318,Z2318⟩,⟨Z3106,Z6974,Z3106,Z3106⟩⟩,⟨⟨Z714,Z4144,Z7807,Z714⟩,⟨Z1536,(R (R Z5114 u26 26) u90 90),Z1536,Z1536⟩,⟨Z2495,Z6219,Z2495,Z2495⟩,⟨(R u127 Z3250 127),Z7133,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3519,Z7329,(R u1 Z102 1)⟩,⟨Z969,Z4424,Z969,Z969⟩,⟨(R u38 Z1934 38),(R Z5470 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2696 u100 100),Z6536,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z376 u4 4),Z3703,(R Z7539 u88 88),(R Z376 u4 4)⟩,⟨(R Z1123 u88 88),(R (R (R Z4754 u26 26) u72 72) u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2095,(R (R Z5770 u100 100) u106 106),Z2095,Z2095⟩,⟨(R u113 Z2947 113),Z6707,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u68 Z605 68),Z3882,Z7694,(R u68 Z605 68)⟩,⟨Z1394,(R Z4911 u100 100),Z1394,Z1394⟩,⟨(R u38 Z2350 38),Z6068,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3137 63),Z7002,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4192,(R Z7842 u118 118),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5219,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6268,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7168 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3561,(R Z7397 u118 118),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R u68 Z1004 68),(R Z4558 u100 100),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2002,(R (R Z5526 u26 26) u90 90),Z2002,Z2002⟩,⟨Z2768,Z6572,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z450 65),Z3760,(R (R Z7566 u88 88) u118 118),(R u65 Z450 65)⟩,⟨Z1168,(R (R Z4792 u72 72) u106 106),Z1168,Z1168⟩,⟨Z2143,Z5824,Z2143,Z2143⟩,⟨Z3002,Z6907,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z647 79),(R Z3998 u72 72),Z7750,(R u79 Z647 79)⟩,⟨Z1440,(R (R Z4971 u26 26) u90 90),Z1440,Z1440⟩,⟨Z2367,Z6108,Z2367,Z2367⟩,⟨Z3197,(R Z7032 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z759 15),(R Z4276 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5324,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2546 49),Z6336,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z7195,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7245,(R u65 Z25 65)⟩,⟨Z864,Z4324,Z864,Z864⟩,⟨Z1821,Z5361,Z1821,Z1821⟩,⟨(R u113 Z2624 113),(R Z6399 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z258,Z3633,(R Z7488 u118 118),Z258⟩,⟨Z1072,(R Z4660 u106 106),Z1072,Z1072⟩,⟨(R u38 Z2034 38),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2859,(R Z6624 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z512,Z3827,(R Z7630 u118 118),Z512⟩,⟨(R Z1256 u26 26),(R Z4846 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2275 108),Z5855,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3071,(R Z6949 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z697,Z4120,Z7793,Z697⟩,⟨Z1500,(R (R Z5088 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6172,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),Z7104,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3489,Z7291,(R u68 (R u65 Z62 65) 68)⟩,⟨Z939,(R (R Z4401 u26 26) u90 90),Z939,Z939⟩,⟨(R Z1920 u102 102),Z5417,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2669,Z6468,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z309 15),Z3665,(R Z7522 u88 88),(R u15 Z309 15)⟩,⟨Z1089,Z4718,Z1089,Z1089⟩,⟨Z2050,(R (R Z5586 u26 26) u90 90),Z2050,Z2050⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6667 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z568,Z3864,(R Z7665 u118 118),Z568⟩,⟨Z1366,(R Z4889 u72 72),Z1366,Z1366⟩,⟨Z2329,Z6039,Z2329,Z2329⟩,⟨Z3110,(R Z6980 u118 118),Z3110,Z3110⟩⟩,⟨⟨Z718,Z4160,(R Z7815 u118 118),Z718⟩,⟨(R Z1551 u90 90),(R Z5174 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2509 49),(R Z6228 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z7142,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3525,Z7340,(R u68 (R u65 Z116 65) 68)⟩,⟨Z974,Z4468,Z974,Z974⟩,⟨(R u38 Z1938 38),(R (R Z5509 u26 26) u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2700,Z6544,Z2700,Z2700⟩⟩,⟨⟨Z406,Z3710,(R Z7546 u88 88),Z406⟩,⟨(R Z1127 u118 118),(R Z4766 u72 72),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2108,(R Z5775 u100 100),Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z6884,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R Z3974 u72 72),(R Z7730 u118 118),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1414,Z4937,Z1414,Z1414⟩,⟨Z2354,Z6075,Z2354,Z2354⟩,⟨(R u127 Z3152 127),Z7010,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4208,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5231 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6283,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z7172 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z194,Z3578,(R (R Z7409 u88 88) u118 118),Z194⟩,⟨Z1011,(R Z4572 u100 100),Z1011,Z1011⟩,⟨Z2009,(R (R Z5530 u26 26) u90 90),Z2009,Z2009⟩,⟨Z2806,Z6580,Z2806,Z2806⟩⟩,⟨⟨Z470,Z3764,Z7588,Z470⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4798 u72 72),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2153,Z5830,Z2153,Z2153⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6915 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4010 u72 72) u100 100),Z7755,(R u79 Z658 79)⟩,⟨Z1464,(R (R Z4976 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2378,Z6135,Z2378,Z2378⟩,⟨Z3201,(R Z7036 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z765 15),Z4290,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1783,(R (R Z5328 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u49 Z2550 49),Z6347,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z7203 u88 88),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33392 ok33392)
