import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s35972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 846758097833033748) (lf 57349)) (node (lf 1826971) (lf 117660831105108) (lf 1826971) (lf 1826971)) (node (lf 97926681115941660810297348) (lf 131954281152576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 945860936517435434) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1188989885118226436) (lf 3490135) (lf 1044943972181000228) (lf 1188989885118226436)) (node (lf 1400875) (lf 138548129792016) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 105015306608690) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175145169) (lf 1004411581171810364) (lf 16175145169) (lf 16175145169))) (node (node (lf 114908697059469) (lf 1008895936393117712) (lf 7748479288848530505784) (lf 114908697059469)) (node (lf 12685090965) (lf 1135002774884286510) (lf 12685090965) (lf 12685090965)) (node (lf 16577650887) (lf 882782499154460684) (lf 16577650887) (lf 16577650887)) (node (lf 17249018089) (lf 1098992671106433104) (lf 17249018089) (lf 17249018089))) (node (node (lf 12416458889) (lf 864793393975787578) (lf 9003002008747719229510) (lf 12416458889)) (node (lf 9224227824150620029082) (lf 102266258800686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600452128) (lf 105015306240036) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958079) (lf 7231970428395444469768) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3391803) (lf 7231970434992514236436) (lf 1204363)) (node (lf 15100813469) (lf 1117024662070427760) (lf 15100813469) (lf 15100813469)) (node (lf 127007486173319) (lf 16107044936) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465768) (lf 122609103093808) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624254603) (lf 3162467) (lf 936842186350526506) (lf 13624254603)) (node (lf 1548429) (lf 963862689703706652) (lf 1548429) (lf 1548429)) (node (lf 101553901350691461298454544) (lf 122604673597448) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16846315699) (lf 936856487451033668) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 1080971123422527516) (lf 9002947957855609290808) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 1116994973444538426) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 1098955282677751820) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 1098999263142862940) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 13087801408) (lf 14698111115) (lf 14698111115)) (node (lf 12685107357) (lf 117659421818926) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 114355585286180) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 9002902895471056437256) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 9002902902068126203924) (lf 4630814725)) (node (lf 1315106069256880132) (lf 1116985076229275664) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101532530700077023240) (lf 14630469716) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2072811) (lf 882803389875388466) (lf 2072811) (lf 2072811))) (node (node (lf 9731940485) (lf 3342709) (lf 945857082320945200) (lf 9731940485)) (node (lf 1071961176664227982) (lf 7084387479601361141788) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 909801897895477256) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 936857580520210502) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1243039678521843730) (lf 11275624532) (lf 8117504244514963456060) (lf 1243039678521843730)) (node (lf 12953526455) (lf 136350717116488) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 860290892853379092) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 6936642379230459625480) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186381) (lf 113262784528456) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 8855301946572114755638) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 860285396503117862) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 76969035464716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 114354578391076) (lf 10134560903)) (node (lf 127005875298439) (lf 102264245534736) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 891817741928415288) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3383707) (lf 990900775847247920) (lf 13892968591)) (node (lf 12550856883) (lf 7896134290838605381660) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045651) (lf 860268902083624972) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122665) (lf 1004418179181199434) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1761431) (lf 107214061338670) (lf 8117513256112264724548) (lf 1761431)) (node (lf 16711688377) (lf 136350717116500) (lf 16711688377) (lf 16711688377)) (node (lf 123160135155868) (lf 990896931314827284) (lf 123160135155868) (lf 123160135155868)) (node (lf 974959) (lf 828737101985349640) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615890572) (lf 14631067738) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 119859250413626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443547845) (lf 990896932522786854) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 8117450174931155845132) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 936830091722620948) (lf 155655)) (node (lf 1564815) (lf 1008923975214694486) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 1080969471202066496) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196222757368004680) (lf 1044928579018416170) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9731907717) (lf 3539291) (lf 1099005860212703268) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 8855401004873196158992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412361) (lf 115461539487826) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 990896933999181884) (lf 1990771) (lf 1990771))) (node (node (lf 114909770817677) (lf 1116999919636250640) (lf 7674728341350577111096) (lf 114909770817677)) (node (lf 103366442500244) (lf 12215189558) (lf 103366442500244) (lf 103366442500244)) (node (lf 9076798001593970114710) (lf 1004411577950584844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 1004423677276291154) (lf 2056315) (lf 2056315))) (node (node (lf 828750302433935496) (lf 12483584058) (lf 8117513262709334491216) (lf 828750302433935496)) (node (lf 35738222026781) (lf 864786790799114286) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305041) (lf 105015977410596) (lf 15101305041) (lf 15101305041)) (node (lf 8658067553) (lf 8560136001704948105224) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3277117) (lf 7748479269057321205780) (lf 1597587)) (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 1035945575395639430) (lf 963883575726948424) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960491) (lf 115455096930352) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624369291) (lf 3309929) (lf 8560172049193664806954) (lf 13624369291)) (node (lf 26941189349391) (lf 6715398554930970476572) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353681) (lf 105012487651336) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727597867093) (lf 945863680263340100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 100066833752118) (lf 8560280143281303289912) (lf 10403094675)) (node (lf 100617327796375) (lf 927847087629516864) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 122605478903828) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227619420) (lf 1099005867393450088) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944730714125) (lf 963875884313002048) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 138550143057966) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 122609640030244) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 9002956938666584981512) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 8117513229723985657876) (lf 10000375941)) (node (lf 56628540203047) (lf 7084333429808762830864) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 16912449620) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2072805) (lf 1004417078058942514) (lf 2072805) (lf 2072805))) (node (node (lf 1171471) (lf 3449251) (lf 936852081955274800) (lf 1171471)) (node (lf 62125695688721) (lf 864776895999770652) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020455122562727954) (lf 1004417075240370184) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 945864779774967878) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 123156577935456) (lf 8560280145480326545468) (lf 10537312403)) (node (lf 12953526455) (lf 14362673238) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 1004410478975811604) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549853) (lf 8559955857719852957704) (lf 16980549853) (lf 16980549853))) (node (node (lf 103914654638221) (lf 119859854393416) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 117659958689846) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 860290894061338662) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 891789696731316236) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 134148203610148) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 8265006115321614434320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 981897974504915022) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 945860937456959544) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854093) (lf 734172510832263184) (lf 990906273405468720) (lf 26939175854093)) (node (lf 16308986035) (lf 8265105201110486532124) (lf 16308986035) (lf 16308986035)) (node (lf 64327135158293) (lf 76972189581324) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 1044946171204460618) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 1080971124630487086) (lf 9003002007648207601732) (lf 14429642887)) (node (lf 32439015923739) (lf 1117015864165466208) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553499295900) (lf 1044916484390510612) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105591) (lf 936823494652854280) (lf 2105591) (lf 2105591))) (node (node (lf 221199) (lf 16107462768) (lf 221199) (lf 221199)) (node (lf 565315) (lf 138550948364346) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1044926379995160614) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 8560226075896518934540) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 1098959680723877908) (lf 1138821)) (node (lf 4362346525) (lf 1008926176385433690) (lf 4362346525) (lf 4362346525)) (node (lf 47834057990151) (lf 8855446067257749012544) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803301) (lf 107764957872176) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3318163) (lf 891803990382477350) (lf 1138699)) (node (lf 15772016811) (lf 783718704608559132) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412305) (lf 860264503768612872) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 1098983325056270396) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155233932) (lf 864780749122306076) (lf 9002893914660080746552) (lf 936836693155233932)) (node (lf 134153036513428) (lf 1080963977402253366) (lf 134153036513428) (lf 134153036513428)) (node (lf 2040033) (lf 1004418175020449804) (lf 2040033) (lf 2040033)) (node (lf 16980599027) (lf 1098993770618060882) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 1008908582051905594) (lf 9003002014245277368400) (lf 6107389979)) (node (lf 1423172670715281436) (lf 8265006131814288850990) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 17248821457) (lf 122608700391460) (lf 17248821457) (lf 17248821457)) (node (lf 8658034753) (lf 8117450172732132589576) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 319523) (lf 819747500822282256) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 13825114190) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925323) (lf 122610311200816) (lf 1925323) (lf 1925323))) (node (node (lf 9887580933094851559428) (lf 3441009) (lf 882803388063301680) (lf 9887580933094851559428)) (node (lf 91276186993368266130636814) (lf 95667980976156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1080987069898670224) (lf 1004403881100640264) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724936103172250566740) (lf 1004423676336767044) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161207443) (lf 105564391891008) (lf 7748515319844572790844) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1116998271979421760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 860280997248581652) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020088513050675216444) (lf 6936606350433440595976) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 8855446057362144362542) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 127556167467044) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 666609713080860684) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3342663) (lf 9003056024455457079316) (lf 1105927)) (node (lf 10847144912192639614982) (lf 8264925050528321617936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 136353804124246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 1004423675128807474) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3219847) (lf 909834881834975280) (lf 9731956875)) (node (lf 1369155862660497424) (lf 113260167282716) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 133605092909203) (lf 990896930509520904) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 1004423676470984774) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286293) (lf 136352529449080) (lf 8117459212916736180292) (lf 1286293)) (node (lf 12953526441) (lf 16644374648) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 909808494965243924) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 882780298319003656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572181645) (lf 138551552344136) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222010417) (lf 8043744286519220420662) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564549) (lf 1004410480183771174) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 6936804511016068513804) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3227987) (lf 990893079265738788) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1080943082922901520) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967751) (lf 9150566962934502342742) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488242360368) (lf 1044940129259290680) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44531361882121) (lf 878307490117713936) (lf 1044950569250865200) (lf 44531361882121)) (node (lf 133602945163411) (lf 864786797241565230) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 860280996711710732) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 945870277333106768) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416376969) (lf 878304194132918326) (lf 7748569368537659473990) (lf 12416376969)) (node (lf 94905178124558541550600218) (lf 6863008546213539004462) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 1099000914557960212) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 7231925392399170682888) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 16913031292) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 1008911876090298432) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 93464864096298) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 846758097832935444) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 7748461254658811691028) (lf 1138823)) (node (lf 6510092321) (lf 1080987068958376032) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821732469624815622) (lf 688200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465828) (lf 108858027065392) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033517067) (lf 3473761) (lf 8117504232420335550502) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 92369446305820) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843385361) (lf 666607518017028104) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 1004411581708681284) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 10940022812) (lf 9002902921859335503928) (lf 1543675923)) (node (lf 65424767508531) (lf 102265856262202) (lf 65424767508531) (lf 65424767508531)) (node (lf 67626206978123) (lf 1044940126306500620) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 1044956066809110620) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 9003056058540317540434) (lf 14698127515)) (node (lf 12953559227) (lf 1008901980485648430) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 111063492804644) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 7674737322161552801800) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 9002893894868871446548) (lf 2483134469)) (node (lf 1400995) (lf 11275468816) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 131955220676686) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250187) (lf 134148203995184) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206980094371930116) (lf 3539313) (lf 846777889042399280) (lf 1206980094371930116)) (node (lf 131403384971431) (lf 9297942725255005323292) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 1004410478170505224) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 1098986074036666436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 1376419) (lf 7674737350748855124028) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 117659019165768) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 801722103908155412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 8117197971152999383048) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 102266795671606) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 134148203995172) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3244363) (lf 103358119936036) (lf 2617434119)) (node (lf 100616656707719) (lf 100065222246416) (lf 100616656707719) (lf 100616656707719)) (node (lf 981897982089117834) (lf 138553095848026) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 1099000916571226162) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3441021) (lf 1044942872669356080) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 123155772080156) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1089988771729391762) (lf 1044909887320743944) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 1098987173548294214) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 107214061240366) (lf 9002920942854914785348) (lf 5838921751)) (node (lf 16711622825) (lf 117659019165780) (lf 16711622825) (lf 16711622825)) (node (lf 123709890977949) (lf 1004417076045676564) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 7674593206973476683784) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 1335380) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288176160) (lf 8855301948771138011194) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16443580645) (lf 936853736994242598) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 8560117989505461846028) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 936856480001851428) (lf 9740205138888510980100)) (node (lf 127554691580040) (lf 119856431841296) (lf 127554691580040) (lf 127554691580040)) (node (lf 113813078204559) (lf 122605479125012) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194345) (lf 882810542942093372) (lf 16175194345) (lf 16175194345))) (node (node (lf 82209907356971112272592904) (lf 927831143100301328) (lf 7305793456577180106802) (lf 82209907356971112272592904)) (node (lf 16443187379) (lf 95668786593838) (lf 16443187379) (lf 16443187379)) (node (lf 12618104422856248573974) (lf 860288693293219852) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 1004423677142073424) (lf 17249018101) (lf 17249018101))) (node (node (lf 1319061) (lf 1008906383028650038) (lf 8117513257211776352326) (lf 1319061)) (node (lf 138001260109979) (lf 819750795330633774) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 105014769303588) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 7748461248061741924360) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 1008919579315667022) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 12885590080) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 882798991828877354) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 1098959680723779604) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 882786895388868628) (lf 90117)) (node (lf 1237135) (lf 123158389325908) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 136352327729216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642313) (lf 990896932791222314) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731907719) (lf 3359067) (lf 990906273405468708) (lf 9731907719)) (node (lf 32438747488267) (lf 8265069165716397735952) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125265038) (lf 105015709261880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248952529) (lf 909832140706365500) (lf 17248952529) (lf 17248952529))) (node (node (lf 114908697059465) (lf 1008913528579162128) (lf 8117414170323392626744) (lf 114908697059465)) (node (lf 16443220153) (lf 837769597523804214) (lf 16443220153) (lf 16443220153)) (node (lf 14430036119) (lf 1004410478438940684) (lf 14430036119) (lf 14430036119)) (node (lf 17249018041) (lf 1099000918584492112) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319049) (lf 878307492936286266) (lf 9003056051943247773766) (lf 1319049)) (node (lf 9224227824150619963546) (lf 837765193840148526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 122607492284452) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 7305757404690416893960) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3440955) (lf 7305757411287486660628) (lf 1335435)) (node (lf 1319057) (lf 1135039060579942512) (lf 1319057) (lf 1319057)) (node (lf 1035945575865442498) (lf 16643981384) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621449384) (lf 114362027737136) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11476787339) (lf 3342691) (lf 6936777505910978658346) (lf 11476787339)) (node (lf 12617859212) (lf 1080956280015552540) (lf 12617859212) (lf 12617859212)) (node (lf 132506252353743) (lf 860278797419986952) (lf 132506252353743) (lf 132506252353743)) (node (lf 16309182643) (lf 936856481008582724) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 1134996726765027356) (lf 8117513249515194957880) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 1135009371954053178) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 1099000914021089292) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 1099000919389798492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 927847087293972544) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 123156980039726) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 122609505796132) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 8117504215927661133832) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9002920916466635718676) (lf 9463472261)) (node (lf 1315106069256880132) (lf 1134999474738790416) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101532530700077006856) (lf 15033172052) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16980517093) (lf 1004411580500721714) (lf 16980517093) (lf 16980517093))) (node (node (lf 10537279629) (lf 3252619) (lf 1044936275599491120) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 102265050841116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 1004413776705437704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 1004417079401119814) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 13087604820) (lf 8560226102284798001212) (lf 1243039678052057092)) (node (lf 12416639145) (lf 138549740404808) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 846758100181942292) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 7231790284410349322248) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230797) (lf 10939433032) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 9298023804341949300790) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1004400584578973734) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 828739301008605196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 115454224236580) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 8855274904083629555728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523139655) (lf 138554572243056) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 1004411580903374904) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 1044943972181000240) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 981870486714220572) (lf 12282388627) (lf 12282388627)) (node (lf 51132995624981) (lf 666609717040283660) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 990902975072010314) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 963877534318641198) (lf 8560235113882099269700) (lf 12282159251)) (node (lf 16711622825) (lf 138549740404820) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 990873288258060308) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 846751500763267080) (lf 974943) (lf 974943))) (node (node (lf 270359) (lf 14631329882) (lf 270359) (lf 270359)) (node (lf 1153027620231151776) (lf 123157785346106) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 990883183862710310) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8560172032700990390284) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 945837291111579668) (lf 155659)) (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 125357547602052) (lf 8043744292016778559552) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803303) (lf 105015306240048) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11342520453) (lf 3178845) (lf 828753594659766310) (lf 11342520453)) (node (lf 10994736881380117200906) (lf 8855446040869469945872) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434569) (lf 120959097626716) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679251) (lf 990895278490615868) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 1135014318145765392) (lf 7748515317645549535288) (lf 720655664502898824)) (node (lf 134153036562610) (lf 100066833104950) (lf 134153036562610) (lf 134153036562610)) (node (lf 16711950551) (lf 909832137485139980) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 1044950575089516626) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 13087752250) (lf 8560235120479169036368) (lf 1269787)) (node (lf 68723839311931) (lf 105564793733166) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821469) (lf 122608163455012) (lf 17248821469) (lf 17248821469)) (node (lf 8658067521) (lf 7305793433487435923464) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3326269) (lf 8117414150532183326740) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 85771570872336) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 117653516222536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 122609640030256) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3342697) (lf 8560181056392919564330) (lf 13624500363)) (node (lf 61026184060967) (lf 6862972507520915324956) (lf 61026184060967) (lf 61026184060967)) (node (lf 131956429430990) (lf 74773166424072) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724936103172250681444) (lf 1004418178778546244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013707411) (lf 107214598897718) (lf 9003002001051137835064) (lf 12013707411)) (node (lf 135801968418983) (lf 105564391243840) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 860278798225293332) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619388) (lf 5460866824533992112136) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 33537051025429) (lf 963877535526600768) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581245) (lf 1080959575597416494) (lf 1581245) (lf 1581245)) (node (lf 1925349) (lf 120959097602084) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 8560280116893024223240) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 9002956945263654748180) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 783705504831881232) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500754599946) (lf 119861129461846) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 138554573144292) (lf 945860937054306354) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 3154255887) (lf 3473785) (lf 945859281344233520) (lf 3154255887)) (node (lf 62126769446929) (lf 8265006121918684200988) (lf 62126769446929) (lf 62126769446929)) (node (lf 102158438020456222074355730) (lf 945860934235734024) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 1004418178912763974) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220755) (lf 123158389915744) (lf 7453376426261984362564) (lf 1220755)) (node (lf 12416639145) (lf 14631108698) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057749) (lf 891817739512496148) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549821) (lf 9002677715489687502856) (lf 16980549821) (lf 16980549821))) (node (node (lf 121506840682637) (lf 123156241842248) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 123157516910646) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1004406082137194534) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 936825693676109836) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 882806686598234148) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 9150449830861283524624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300615) (lf 8265105228598277226574) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 1004418177973239864) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854089) (lf 107213659176976) (lf 1044949469739221040) (lf 26939175854089)) (node (lf 16308920467) (lf 8855446047466539712540) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045637) (lf 122604942032908) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872496543863466164280) (lf 1044957722653294666) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 1116988376039227438) (lf 9003056050843736145988) (lf 14429905047)) (node (lf 67623924949035) (lf 1117024660258488432) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 1044957719029415956) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 945830694041813000) (lf 2105583) (lf 2105583))) (node (node (lf 778267) (lf 16107724912) (lf 778267) (lf 778267)) (node (lf 581699) (lf 8043744288718243676218) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1098983323579875366) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 8560280119092047478796) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 6936804515414115024916) (lf 1204357)) (node (lf 6509830173) (lf 1080983770423492698) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848834) (lf 9150666030031676768320) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132506789388457) (lf 107758515421232) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885787659) (lf 3375457) (lf 936839987327270950) (lf 2885787659)) (node (lf 12550758539) (lf 819747501627588636) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 630578720997998600) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 1098981670956818492) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155233928) (lf 878307490923020316) (lf 7674737348549831868472) (lf 936836693155233928)) (node (lf 134153036562580) (lf 1116992774421282870) (lf 134153036562580) (lf 134153036562580)) (node (lf 16644833494) (lf 990896930777956364) (lf 16644833494) (lf 16644833494)) (node (lf 16980599019) (lf 1098993765584724050) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 1008913531397734458) (lf 9003056057440805912656) (lf 10537361555)) (node (lf 1423205656265465914) (lf 9150449847353957941294) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101206689) (lf 108864469516324) (lf 15101206689) (lf 15101206689)) (node (lf 8657969249) (lf 8560172030501967134728) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 7748515297854340235284) (lf 2483101701)) (node (lf 352291) (lf 837761899331797008) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 117661569302606) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925291) (lf 127556167467056) (lf 1925291) (lf 1925291))) (node (node (lf 1206973497100812292) (lf 3457393) (lf 936846584397054000) (lf 1206973497100812292)) (node (lf 91277957943850287122169870) (lf 783712102706954268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080987069898670224) (lf 860290892048072712) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104933028083) (lf 1044942878508122180) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 107215269986368) (lf 8117450201319434911804) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1135012670488936512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 105013292957716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025498824769596) (lf 7231754255613330292744) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51131384569877) (lf 1080971125838446656) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 9150666020136072118318) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 127550328922148) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 666609713886167052) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 91262686642212) (lf 2617319431)) (node (lf 100617059377319) (lf 9150368766067990708240) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 138552827412566) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 1044940128856637490) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3375485) (lf 936856480001851440) (lf 9731956871)) (node (lf 1466419) (lf 10469670940) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 990866691188293640) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 1044943978019749958) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220741) (lf 138549740724348) (lf 8560181070686570725444) (lf 1220741)) (node (lf 1581241) (lf 16912810108) (lf 1581241) (lf 1581241)) (node (lf 12839366271999406669852) (lf 1004413777510744084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056891) (lf 891787497707962376) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 13825761358) (lf 121508719730837) (lf 121508719730837)) (node (lf 35737953509409) (lf 8265105215404137693238) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564517) (lf 891817740720455718) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 7231952416195958210572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3277139) (lf 936852081955274788) (lf 1122313)) (node (lf 128105521160329) (lf 113259361976336) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858267791) (lf 9298140915524447191126) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323012656) (lf 1044936275599810616) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 26940249612301) (lf 107212047974416) (lf 1098993765584617520) (lf 26940249612301)) (node (lf 8929061901273685835922) (lf 95668786495534) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 105012756086796) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 1004418179583852624) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237129) (lf 864791194952532022) (lf 8117504250012521594950) (lf 1237129)) (node (lf 138001394393267) (lf 7084369475098456277038) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 105014500835364) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 7231952413996934955016) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 113262784577614) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 1080969471201968192) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 860288695306485802) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 882786895388770324) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 8117396136133673811988) (lf 1204359)) (node (lf 1319069) (lf 1117015865977405536) (lf 1319069) (lf 1319069)) (node (lf 98531217821735768159698950) (lf 14362001480) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063144) (lf 122608834625584) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9597722763) (lf 3490145) (lf 828755793683021866) (lf 9597722763)) (node (lf 12684976269) (lf 11275567132) (lf 12684976269) (lf 12684976269)) (node (lf 62128917192721) (lf 1004384089891045384) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 909834889686761540) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 13087506460) (lf 7748569360841078079544) (lf 1812111379)) (node (lf 30239992635415) (lf 12483625018) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694859) (lf 1044912086343999500) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 1044957723861254236) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 9003056064037875679324) (lf 12550627475)) (node (lf 12953559227) (lf 1080959575597318190) (lf 12953559227) (lf 12953559227)) (node (lf 876645) (lf 111057050353700) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 7748524298456525225992) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 7748524305053594992660) (lf 4630618117)) (node (lf 1466531) (lf 92368641097744) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 136353267253326) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 860288695843356722) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3178869) (lf 882806686598234160) (lf 86321394720907)) (node (lf 855780147877691534) (lf 7084369465202851627036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63227757764691) (lf 891817738707189768) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980582645) (lf 1098986069003329604) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 1597608) (lf 8117459208518689669180) (lf 1220629)) (node (lf 1405189058732695606) (lf 119858042454088) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956382669815962) (lf 1004400583371014164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 8559919828922833928200) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663781805736280084) (lf 1135014321366990912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 837769591886659638) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 134155384815652) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 7674512144379207122956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3260747) (lf 107756703318052) (lf 4764917767)) (node (lf 127005875314855) (lf 819734302656217104) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053955576127045770) (lf 131956428636256) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 882810542673657912) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3506557) (lf 1098986069003108400) (lf 13892706443)) (node (lf 11289920815357227327522) (lf 131951865233436) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1089990970752647314) (lf 1098983321566609416) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 1098987168514957382) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237139) (lf 11678277678) (lf 8117504248913009967172) (lf 1237139)) (node (lf 2039993) (lf 119858042454100) (lf 2039993) (lf 2039993)) (node (lf 139103053766813) (lf 945860935041040404) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 7231889363602151653384) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939732) (lf 1597524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268019740704) (lf 12482838586) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638241477) (lf 1004417077253636134) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 7674692288364302270476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205138888510980100) (lf 3408215) (lf 945863679390810148) (lf 9740205138888510980100)) (node (lf 1044936279962468488) (lf 123154966773776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 105013293342740) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194321) (lf 882808887433527356) (lf 16175194321) (lf 16175194321))) (node (node (lf 82209907429036952849072140) (lf 927848735286345744) (lf 8560172053591711318066) (lf 82209907429036952849072140)) (node (lf 12685041813) (lf 1008901985317683246) (lf 12685041813) (lf 12685041813)) (node (lf 14430134471) (lf 1004403881369075724) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 1044949469739343952) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416360585) (lf 1008913531129298998) (lf 8560235114981610897478) (lf 12416360585)) (node (lf 138001260044443) (lf 8855256906177794457646) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827023) (lf 12818186276) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 8117396129536604045320) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 1080977171206242382) (lf 1269911) (lf 1269911)) (node (lf 11953940565910847266882) (lf 117660629778496) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15503777959) (lf 1004410480452206634) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 9002758786880050085908) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 891794094777827348) (lf 155653)) (node (lf 1564823) (lf 131954482479188) (lf 1564823) (lf 1564823)) (node (lf 15302435010) (lf 138551351017536) (lf 15302435010) (lf 15302435010)) (node (lf 13282196226605860044900) (lf 1004423674591936554) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 92918464454791) (lf 3391835) (lf 1044949469739221028) (lf 92918464454791)) (node (lf 10994520702000933650442) (lf 8855364976076177129488) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092016033906830) (lf 105015977697340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314385) (lf 936853738470637628) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520417976457) (lf 1080953530431176720) (lf 9002857885863061717048) (lf 88520417976457)) (node (lf 16443187349) (lf 864791195288076342) (lf 16443187349) (lf 16443187349)) (node (lf 135804116164807) (lf 891817738975625228) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712016057) (lf 990907379560972370) (lf 16712016057) (lf 16712016057))) (node (node (lf 1515681) (lf 102265520717882) (lf 9002947967751213940810) (lf 1515681)) (node (lf 9224227823600260169882) (lf 8855274920576303972398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 105015708942372) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 7674692286165279014920) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3506491) (lf 7453331363877431509012) (lf 1597579)) (node (lf 1581217) (lf 6420169578360718196752) (lf 1581217) (lf 1581217)) (node (lf 963883583311200390) (lf 16912449608) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 114355585286192) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3178857) (lf 7231952432688632627242) (lf 13624270987)) (node (lf 1433647) (lf 1116985077034582044) (lf 1433647) (lf 1433647)) (node (lf 123709085573265) (lf 1004393985495842824) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 1004417079266902084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 95668787241006) (lf 8560235107285029503032) (lf 5570453523)) (node (lf 93696104730988573316399126) (lf 105564391145536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139083) (lf 105013292859412) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 1099005865245966440) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 927848738507571264) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 131953073193006) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 115461539381284) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 8560226073697495678984) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8117504222524730900500) (lf 10000343173)) (node (lf 1368103) (lf 6715398548333900709904) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 16107044948) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 936853737799548978) (lf 1974501) (lf 1974501))) (node (node (lf 10537246853) (lf 3375481) (lf 1098979471933243440) (lf 10537246853)) (node (lf 35737416622097) (lf 864776895194464284) (lf 35737416622097) (lf 35737416622097)) (node (lf 102157552558725185994768402) (lf 936853734980976648) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 945864778902454335) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 117660831776854) (lf 9002947960054632546364) (lf 10182981046450943836164)) (node (lf 1515703) (lf 13825802318) (lf 1515703) (lf 1515703)) (node (lf 68725718605909) (lf 882810540257738772) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050845) (lf 7305577260705321746440) (lf 17249050845) (lf 17249050845))) (node (node (lf 121508719730843) (lf 13086916680) (lf 121508719730843) (lf 121508719730843)) (node (lf 516143) (lf 12214403126) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 860288695038050342) (lf 1597603) (lf 1597603)) (node (lf 3260685) (lf 846753699786522636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 120952453464100) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 105562780467216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 138555109113976) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 936853738202202168) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3506559) (lf 1044946171204288560) (lf 1187857)) (node (lf 16308953267) (lf 1116978477548601372) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 1004384090159480844) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515496) (lf 1004423676739420234) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 1008901984982138926) (lf 9002956971651933814852) (lf 14429642899)) (node (lf 1531963) (lf 1135024765116842070) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 1004423673115541524) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 882780298319101960) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778273) (lf 15033720928) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 131953878499386) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 1004423674323501094) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 8560181039900245147660) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 990873288056373268) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 1080981571400237142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 8855401031261475225664) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 105015708942384) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342585993) (lf 3277149) (lf 846767993437683750) (lf 11342585993)) (node (lf 12550791339) (lf 9150666003643397701648) (lf 12550791339) (lf 12550791339)) (node (lf 44535523123217) (lf 127556167467103) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 1004423675799896124) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674566190327676371080) (lf 92369916755996) (lf 8117450199120411656248) (lf 7674566190327676371080)) (node (lf 1098981675520901268) (lf 963870387090407478) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1843415) (lf 945860934504169484) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 1044950569250971730) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 927843788759089210) (lf 9002956978249003581520) (lf 3959660571)) (node (lf 68723570860061) (lf 864786791604420654) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 107764957872164) (lf 15101304993) (lf 15101304993)) (node (lf 8658034801) (lf 7674728314962298044424) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3350935) (lf 8560136008302017871892) (lf 1089541)) (node (lf 15101075617) (lf 8855139796094808195088) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453701) (lf 119852807913544) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958123) (lf 120959097602096) (lf 1958123) (lf 1958123))) (node (node (lf 1155085) (lf 3285391) (lf 8117504234619358806058) (lf 1155085)) (node (lf 25841409253391) (lf 7084333436405832597532) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159329751184) (lf 860285394489851912) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724918087124272316500) (lf 990899682979577924) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161191059) (lf 102265857007674) (lf 7305793462074738245692) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1008911880922333248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 747678908379611156) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 630578717038575624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537319477269) (lf 1008911880586788928) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953559197) (lf 1135002771931168814) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 120952655151140) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 9003001974662858768392) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 8560280123490093989908) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 95667175669776) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12175328513094792527882) (lf 123159664394326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 1004418177570586674) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3539321) (lf 1044938474622779440) (lf 5301739535)) (node (lf 1369129474381430800) (lf 8855301932278463594524) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 133605361377491) (lf 945830694914506760) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 990900782491205702) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 131952670957680) (lf 7674737355146901635140) (lf 10537312403)) (node (lf 136901614297257) (lf 15033761888) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555767837) (lf 891794096455729172) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 74770012209160) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719763613) (lf 123158389325896) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 131953610063926) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 882810541465698342) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 990868890009862156) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3342673) (lf 891813885987192868) (lf 13355901063)) (node (lf 101716168335497) (lf 9298023783451228373008) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967755) (lf 8855446074954330406990) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323209296) (lf 990896933730746424) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 18143082815497) (lf 878297594512916496) (lf 1098992666072973360) (lf 18143082815497)) (node (lf 102816619585683) (lf 819750800967778350) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 860278797688422412) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417144) (lf 1099000918181838922) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659209) (lf 1116999921649516590) (lf 7748542346939895201862) (lf 10134659209)) (node (lf 94905178124558541550665770) (lf 1135039058768003184) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 1098983322371915796) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 990866690986606600) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 16644595832) (lf 188431) (lf 188431)) (node (lf 614467) (lf 8265105217603160948794) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1099000915765919782) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 9003001976861882023948) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 7231952420594004721684) (lf 1335429)) (node (lf 4362346513) (lf 1135026965952036954) (lf 4362346513) (lf 4362346513)) (node (lf 98530627489893313900199942) (lf 9298239982621621616704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 122608700391472) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033271307) (lf 3408225) (lf 6936777503711955402790) (lf 5033271307)) (node (lf 15772115115) (lf 837761900137103388) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192777) (lf 1004379691844468744) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846332147) (lf 891820491177246788) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155217544) (lf 89620667236380) (lf 7748524324844804292664) (lf 936836693155217544)) (node (lf 1499191) (lf 1135007172930797622) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 990868890211549196) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1099000918718709842) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 1080966176089964602) (lf 8560280157574954451026) (lf 10537361547)) (node (lf 1423205656064114716) (lf 9298023799943902789678) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 17248821409) (lf 108858027065380) (lf 17248821409) (lf 17248821409)) (node (lf 8657969217) (lf 9002893888271801679880) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 8117450179329202356244) (lf 4630585349)) (node (lf 417827) (lf 864783497096069136) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 119860592590926) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 127550328922160) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206980094371930122) (lf 3482023) (lf 990889780730806320) (lf 1206980094371930122)) (node (lf 91277957943850287122137102) (lf 8264925057125391384604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131956429430928) (lf 882810539452432392) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712114419) (lf 1044942872669577284) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 11275624520) (lf 8560172059089269456956) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1376328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 81370236190740) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599029) (lf 7305541231908302716936) (lf 16980599029) (lf 16980599029))) (node (node (lf 51131384569869) (lf 1116998271643877440) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548445) (lf 9298239972726016966702) (lf 1548445) (lf 1548445)) (node (lf 1990887) (lf 127558314950692) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 6789068428839538032652) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 93461709930532) (lf 4764803079)) (node (lf 96218610196615) (lf 9297942718657935556624) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410416439435) (lf 123159932829786) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 1044932977064927282) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 3391869) (lf 945863679390810160) (lf 11745239183)) (node (lf 32439284424723) (lf 117658213859356) (lf 32439284424723) (lf 32439284424723)) (node (lf 1089990970954113218) (lf 1004423672310235144) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 1044943972181205062) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 138551552704636) (lf 9002902928456405270596) (lf 10537312389)) (node (lf 16711688377) (lf 113260972638286) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 936853735786283028) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056887) (lf 936823494652755976) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730829) (lf 13826023502) (lf 121508719730829) (lf 121508719730829)) (node (lf 70922862534705) (lf 105565599039546) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778560549) (lf 1004411579695415334) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 7674674273965792755724) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40133315338245) (lf 3293523) (lf 990895278289027108) (lf 40133315338245)) (node (lf 101166412513416) (lf 9664364560) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967695) (lf 8855446079352376918102) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991730552880) (lf 1098983324787834936) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44533509398541) (lf 10939924496) (lf 1044956066809086000) (lf 44533509398541)) (node (lf 12685090995) (lf 11678318638) (lf 12685090995) (lf 12685090995)) (node (lf 12618104422856248672326) (lf 76972189679628) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130793) (lf 990906280049344592) (lf 16712130793) (lf 16712130793))) (node (node (lf 1515671) (lf 12215148598) (lf 8560226107782356140102) (lf 1515671)) (node (lf 102816351084699) (lf 819750794525327406) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 91265840758820) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 7305739390291907379208) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 963883583041880142) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 1135012667535720512) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 860290894329774122) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 945837291111481364) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 8560117993903508357140) (lf 1335431)) (node (lf 10805813393) (lf 1135030262339436640) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 14630469704) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461608) (lf 111063492804656) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403029131) (lf 3514795) (lf 846770192460939306) (lf 10403029131)) (node (lf 1548459) (lf 927833892684677148) (lf 1548459) (lf 1548459)) (node (lf 12396716473473078771784) (lf 105012487553032) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577880243) (lf 909834883244310596) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 107212853379100) (lf 8117504242315940200504) (lf 3422724115)) (node (lf 65424633258023) (lf 102265856360506) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 1044957718492545036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 1098999263142838335) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 105564055601216) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 113261375242286) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 122609103093796) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 8117459179931387346952) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 8117459186528457113620) (lf 2483200005)) (node (lf 160531180961796) (lf 1008898685172187152) (lf 160531180961796) (lf 160531180961796)) (node (lf 57729259970569) (lf 138552290541646) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980517099) (lf 860290894866645042) (lf 16980517099) (lf 16980517099))) (node (node (lf 9731940491) (lf 3277173) (lf 891813885987192880) (lf 9731940491)) (node (lf 1071961176664260774) (lf 100066027552796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834460741651) (lf 891787499385962504) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114405) (lf 1004413780866187334) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190509587) (lf 113260973285454) (lf 8560181066288524214332) (lf 46731190509587)) (node (lf 171531867463734) (lf 123156577386568) (lf 171531867463734) (lf 171531867463734)) (node (lf 1810525) (lf 860288693830090772) (lf 1810525) (lf 1810525)) (node (lf 16980598973) (lf 666607514057605128) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127663781805736280076) (lf 1335368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 860280998456541222) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8559955859918876213260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 108856349163556) (lf 4765048839)) (node (lf 100617059360903) (lf 8855256889685120040976) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 136354475212896) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 882806688410271800) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3539325) (lf 936857579513495600) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 136349911810076) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8929206034056095482002) (lf 1098953083654496264) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1099000917913403462) (lf 2039929) (lf 2039929))) (node (node (lf 1237127) (lf 13087653934) (lf 8560226106682844512324) (lf 1237127)) (node (lf 12953526441) (lf 123156577386580) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 945837291984273428) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 7305676339897124077576) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939724) (lf 14362632278) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 12482936890) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2007269) (lf 945860936248999974) (lf 2007269) (lf 2007269)) (node (lf 3391773) (lf 7305793435686459179020) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989884648439812) (lf 3424599) (lf 990899676335603748) (lf 1188989884648439812)) (node (lf 1044936279962468488) (lf 131951059927056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125297862) (lf 12818571300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 1004410481660166204) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907429036952849072136) (lf 107212048072720) (lf 8117504239017405317170) (lf 82209907429036952849072136)) (node (lf 16443220147) (lf 1080959579355742254) (lf 16443220147) (lf 16443220147)) (node (lf 16577650899) (lf 860290892316508172) (lf 16577650899) (lf 16577650899)) (node (lf 136905641238713) (lf 1044957723055947856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1220745) (lf 1080971125167358006) (lf 9002956972751445442630) (lf 1220745)) (node (lf 7010609527555859234970) (lf 9297978763947629002798) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 6375735332) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 8560117987306438590472) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 1080977173353726030) (lf 1269903) (lf 1269903)) (node (lf 11953868501719538221060) (lf 119859653066816) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266164902) (lf 1004411579963850794) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 9002776801278559600660) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 909808493555744788) (lf 286725)) (node (lf 1826967) (lf 981902379597906006) (lf 1826967) (lf 1826967)) (node (lf 13222035588) (lf 9298086860234290741312) (lf 13222035588) (lf 13222035588)) (node (lf 13282160193960349040712) (lf 1044940128319766570) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11342520455) (lf 3490139) (lf 990907372917112868) (lf 11342520455)) (node (lf 10994736881380318601250) (lf 8265105194513416765456) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1712209) (lf 107764958093380) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 945860937725395004) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114908697043081) (lf 1080971122617221136) (lf 7305793459875714990136) (lf 114908697043081)) (node (lf 16443220117) (lf 100066833006646) (lf 16443220117) (lf 16443220117)) (node (lf 118211661586583) (lf 891789698409218060) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 990907373118521426) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1515657) (lf 107214866546746) (lf 9003002010946742485066) (lf 1515657)) (node (lf 1548349) (lf 9297996778346138517550) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450596896) (lf 122607894986788) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067569) (lf 8117414143935113560072) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335443) (lf 3522875) (lf 7674692292762348781588) (lf 1335443)) (node (lf 1843361) (lf 6862891436130552741904) (lf 1843361) (lf 1843361)) (node (lf 1035941177349128326) (lf 113255335444552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960523) (lf 115461539381296) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476885643) (lf 3211625) (lf 7305793452179133595690) (lf 11476885643)) (node (lf 26941189349415) (lf 1134999475544096796) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595473) (lf 860280996443275272) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 945863686705791044) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 107214062026798) (lf 9002956965054864048184) (lf 10134659219)) (node (lf 101717107957927) (lf 12886278208) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 81370236092436) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 1099005860212703327) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 107215269298240) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 136351119769646) (lf 16980091067) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 115455096930340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 8117513223126915891208) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 9002947938064399990804) (lf 13221568645)) (node (lf 30239724199943) (lf 6862972500923845558288) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 16643981396) (lf 58829979639883) (lf 58829979639883)) (node (lf 2072817) (lf 936846585403932722) (lf 2072817) (lf 2072817))) (node (node (lf 702640716170477700) (lf 3424633) (lf 882808885621522480) (lf 702640716170477700)) (node (lf 62126769446959) (lf 105563585773596) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438002440724053245970) (lf 936823495659749384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 945864786217418822) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678521843716) (lf 119859855032410) (lf 9002956967253887303740) (lf 1243039678521843716)) (node (lf 16711622839) (lf 1376340) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 882786897200971796) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050813) (lf 8117233999950018412552) (lf 17249050813) (lf 17249050813))) (node (node (lf 88521223348365) (lf 117660831105096) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 12214501430) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 1004403883113906214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 882782497342357516) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 127550328537124) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 7896071233846752313360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 963883575726997582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 1004417078461595704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 3539327) (lf 945870276460675120) (lf 9346855575561)) (node (lf 12550824083) (lf 8043744272225569259548) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 105012755988492) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943288) (lf 1044946177043005514) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 8560280149878373056580) (lf 12282159239)) (node (lf 33539064487979) (lf 1080987067146436704) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944732) (lf 1044940126843371540) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 891787497708060680) (lf 2105595) (lf 2105595))) (node (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 1044940128051331110) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 8117504218126684389388) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 1044916484390125588) (lf 1106053)) (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 9298122889031309770816) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915945) (lf 105015977410608) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 756683911430455428) (lf 3342685) (lf 882796790993518630) (lf 756683911430455428)) (node (lf 11745452171) (lf 9298239956233342550032) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192783) (lf 134153237332063) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896947) (lf 1044940129527726140) (lf 7986896947) (lf 7986896947))) (node (node (lf 936828446616682632) (lf 837759151358033948) (lf 8560172056890246201400) (lf 936828446616682632)) (node (lf 134152768077972) (lf 1008906383364194358) (lf 134152768077972) (lf 134152768077972)) (node (lf 2040023) (lf 945832893937762316) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 1044957723190165586) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 107214866645050) (lf 8560280156475442823248) (lf 6107144219)) (node (lf 68723839311901) (lf 7896071250339426730030) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345474257) (lf 107758515421220) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034785) (lf 7748515291257270468616) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3375425) (lf 9002857866071852417044) (lf 872488965)) (node (lf 303139) (lf 783718703803252752) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 1008923970718318664) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056427) (lf 120952655151152) (lf 2056427) (lf 2056427))) (node (node (lf 15944059559947) (lf 3375473) (lf 846774590507466800) (lf 15944059559947)) (node (lf 61026049810471) (lf 783712101901647900) (lf 61026049810471) (lf 61026049810471)) (node (lf 131955422773392) (lf 860288693024784392) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936101522781798484) (lf 990899676537126980) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 107214867333178) (lf 7674728343549600366652) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1080969474960392256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 1004393986301149204) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227422780) (lf 6789032397843495747592) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537050976269) (lf 1008913531800387648) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 8855401021365870575662) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 122610311200804) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 9003056017858387312648) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 3293511) (lf 9003001981259928535060) (lf 882786900221427845)) (node (lf 10847144907794593103878) (lf 7895990169053459496976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328519691862294538) (lf 131955757547606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 990896933328093234) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3187075) (lf 891820483057057840) (lf 5301985295)) (node (lf 1369155863667154990) (lf 10469572636) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 120410953375891) (lf 1004418174752014344) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 990900776048754758) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 131954482937968) (lf 7748524331441874059332) (lf 10537312389)) (node (lf 16711622839) (lf 16107503728) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 1004411578487455764) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980353213) (lf 828737101985251336) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914386137229) (lf 131954482479176) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 1135007169977679926) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 882796792805621798) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 1044912086343614476) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 936849882931986468) (lf 13356032135)) (node (lf 128105521160359) (lf 9664266256) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300559) (lf 1117015860944044116) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323209264) (lf 990893079467360312) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 26939175837705) (lf 878301992559493136) (lf 990907372917112880) (lf 26939175837705)) (node (lf 133603213631667) (lf 837765199477293102) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 1004393985764278284) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710125199416) (lf 945870283775557712) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1237141) (lf 1135014320159031342) (lf 9002920943954426413126) (lf 1237141)) (node (lf 94905178124558541550665754) (lf 1135043456814514296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1098959680724262932) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 1044909887320358920) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 16912769148) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 12885491776) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 105014769352746) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 81367081975828) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 7674674278363839266836) (lf 1597573)) (node (lf 6509830161) (lf 1080987066810892384) (lf 6509830161) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 13825065032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803241) (lf 108864469516336) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885902347) (lf 3440993) (lf 7231952430489609371686) (lf 2885902347)) (node (lf 102816082649227) (lf 864783497901375516) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750363153) (lf 860268901815189512) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 891820484734795844) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 107212853280796) (lf 8560181064089500958776) (lf 1204243)) (node (lf 31339772796967) (lf 864793394311331898) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 1004423672578670604) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 1044956072647655516) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 1080971125435793466) (lf 9003002015344788996178) (lf 12550643867)) (node (lf 1423205656265465884) (lf 11677532206) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 9445746397716005126304) (lf 122608834625572) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8657838145) (lf 7453376393276635529224) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 1368227) (lf 92368640999440) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 123159127523406) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 134153237332016) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206980094170578948) (lf 3506545) (lf 1044932977064558640) (lf 1206980094170578948)) (node (lf 96218744414351) (lf 8855220867485170778140) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 882780300131205128) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 1044957722250641476) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 13087604808) (lf 9002893916859104002108) (lf 14161436819)) (node (lf 1515577) (lf 11274977352) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 860285395295158292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 7674476113383164837896) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85835946946058649289785356) (lf 1116999922857476160) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2072765) (lf 7084387493895012302902) (lf 2072765) (lf 2072765)) (node (lf 1892547) (lf 134153237332004) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 6936642381429482881036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3195211) (lf 101158828245028) (lf 2617368583)) (node (lf 127005338443943) (lf 7084369458605781860368) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173398212802) (lf 131956025983066) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 1044957721042681906) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3416479) (lf 990899676335603760) (lf 13892722831)) (node (lf 63225878470707) (lf 119857237147676) (lf 63225878470707) (lf 63225878470707)) (node (lf 981902380672499858) (lf 1044940126038065160) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 1044957722384859206) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 878307492130979886) (lf 8560199085085080240196) (lf 1237015)) (node (lf 1515689) (lf 1135020367070330958) (lf 1515689) (lf 1515689)) (node (lf 139103322218715) (lf 936830092729516052) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 1044909887320260616) (lf 1056879) (lf 1056879))) (node (node (lf 6936696433977169445004) (lf 688163) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 864793388674187322) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908965) (lf 909832139229970470) (lf 1908965) (lf 1908965)) (node (lf 3277077) (lf 8117396131735627300876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188959098322862084) (lf 3342675) (lf 891820483057057828) (lf 1188959098322862084)) (node (lf 127555698237606) (lf 117657408552976) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 105012756471820) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161131920359472) (lf 1099000916973879352) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 44533509398537) (lf 13087408144) (lf 1098999263142838320) (lf 44533509398537)) (node (lf 12416606357) (lf 927837192024866862) (lf 12416606357) (lf 12416606357)) (node (lf 12618104422856248672278) (lf 860285394758287372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283625) (lf 990906273606893648) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805747849) (lf 13087719478) (lf 9002947965552190685254) (lf 10805747849)) (node (lf 138001260109995) (lf 100067235512366) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 122606686879780) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 7674674271766769500168) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 1008919577168183374) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 882810541734133802) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 990873288056274964) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 9002839851673342902292) (lf 1597575)) (node (lf 12953329821) (lf 1117024659922944112) (lf 12953329821) (lf 12953329821)) (node (lf 118211393151111) (lf 15033172040) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425576) (lf 111057050353712) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3539297) (lf 882798990016774186) (lf 11476770955)) (node (lf 1400973) (lf 92369446404124) (lf 1400973) (lf 1400973)) (node (lf 12396644407632502259728) (lf 74773166325768) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16846315731) (lf 1004413780731969604) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 1008895937198424092) (lf 8560226100085774745656) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 1080966176425508922) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 1098983321835044876) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 1098999268176199772) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 12886237248) (lf 12550627467) (lf 12550627467)) (node (lf 1548475) (lf 11677630510) (lf 1548475) (lf 1548475)) (node (lf 827459) (lf 114362027737124) (lf 827459) (lf 827459)) (node (lf 17249050817) (lf 8560181037701221892104) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 8560181044298291658772) (lf 4630683653)) (node (lf 160535408844834) (lf 1080956279210246160) (lf 160535408844834) (lf 160535408844834)) (node (lf 57729796874249) (lf 14362001492) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974507) (lf 882810542271004722) (lf 1974507) (lf 1974507))) (node (node (lf 10537246859) (lf 3309941) (lf 936849882931986480) (lf 10537246859)) (node (lf 1071961176664260750) (lf 819740899725983772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63228026216531) (lf 1004411577682149384) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 936857586962661446) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243008891726479364) (lf 113262785265742) (lf 7748569363040101335100) (lf 1243008891726479364)) (node (lf 171531867521081) (lf 131952670539848) (lf 171531867521081) (lf 171531867521081)) (node (lf 53332555817045) (lf 1004403881905946644) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050869) (lf 666607514862911496) (lf 17249050869) (lf 17249050869))) (node (node (lf 86322065875085) (lf 1597512) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 864791189650931766) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 105014500917286) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 9002677717688710758412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 111055640854564) (lf 9597689991)) (node (lf 127005875364007) (lf 7084387473004291375120) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 138553498501216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1004410481391730744) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3359103) (lf 945864778902454320) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 138548935098396) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995625029) (lf 1099000913752653832) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 936859779543466058) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1499287) (lf 927848737299611694) (lf 9002947964452679057476) (lf 1499287)) (node (lf 136902151184553) (lf 131952670539860) (lf 136902151184553) (lf 136902151184553)) (node (lf 138553499295962) (lf 1004418175557320724) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007711) (lf 8560054936911655288840) (lf 1007711) (lf 1007711))) (node (node (lf 8117414155484147122316) (lf 14362894422) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 117660227125306) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876165) (lf 1004418176765280294) (lf 1876165) (lf 1876165)) (node (lf 3473693) (lf 7674728317161321299980) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188989885118226438) (lf 3473751) (lf 1044942872669356068) (lf 1188989885118226438)) (node (lf 127555698237576) (lf 136349106503696) (lf 127555698237576) (lf 127555698237576)) (node (lf 8191291231262545068174) (lf 105014501302310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248952553) (lf 891817742196850748) (lf 17248952553) (lf 17248952553))) (node (node (lf 79724190736521) (lf 963877532305375248) (lf 7231970454783723536440) (lf 79724190736521)) (node (lf 16443138197) (lf 1116988376374771758) (lf 16443138197) (lf 16443138197)) (node (lf 14430134423) (lf 882810539720867852) (lf 14430134423) (lf 14430134423)) (node (lf 16712114361) (lf 1098992666072973375) (lf 16712114361) (lf 16712114361))) (node (node (lf 1515669) (lf 1135014320695902262) (lf 8560280150977884684358) (lf 1515669)) (node (lf 9224227824150620029098) (lf 7084387489496965791790) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695248) (lf 14965669924) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958111) (lf 9002839845076273135624) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 1135020368882270286) (lf 1564827) (lf 1564827)) (node (lf 11953940559313576148996) (lf 123158187999296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 936842187357421610) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 828743699055116308) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p35972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6a922c21f248947de1e591f6a5e7012c8e652f1809a473a977c65b0d0d4bb608992eb80ce099a15fc26304d217d415f52e9807e1002973d25908014b9608f91469103227444048179192205a971c06704194b86146837ca5bf088c08952dd8d5a4b6e20088bf908a22fa96cc11d228d4b5e11283e2a5ab1f6445f52d38c7a190c2e351e583424792968c06f0bf610aa967c0dd01b200aa200c3e908014b362db801f04cd4b2e1e586cf02be0cc2964c56d0f2e160a962c38925894b1e38a855b0ea113661fb84d8a58b153494f52c3879a03548f352c184220e240c681baa57f13a48b052bd83424aee068820ca5731e3c2b892b30972220c44288e111ae224c43d858303c613da95bc5d70c3d4ad63c7854d254a084c44f81bb0fc720ec3f1529f84324a7a959c1910e1e12e428e507b844606227fac71706fd3fce7fa907b1fe6138c83e45878ada161a205c04708154ac62bc85750a254abe2f8861ea55b195c32a85c6a5570f2c0af832ca553084c2a6856d0f1e160c953c6e5112e231e46488c6a54b15b4109854d0b053d1e06181de9e633cc47a381b3036a3caa7a3cf47035e3ce2798cf411e6206c47c352a3a09e45a42739196a28f0fa401f814324b2100226cc6a309b144de0ca80bf03ad40be817914709ce44da950d0db2022139c87944d9826e136294fc56d0f2e160c90983d8a53b0fd431d85c6a53716dc00f826887030f241c0529983e207ec0c4529783f2081c0c45295a50a4a4e10d81fb03b54a4609684daa51f4a24946c06304d14a2e2bb857909a94a262fc85f50f054a1e146837e85bb08d416e5285843606225c9c2c917254a0e1fb812d09b13fde38b83809feb4a0c7fa84df1fed4a0e27684e7210d2f9e6018add07122f9a1f0c79f07c14a061fb84d8a4ff179402a860900fa22a43ddc8910f7549f60af8332a4f70fcc2f78426a4f345548ac846322bd49de11b85f104c9475e1e38225075e0f82403d1d7100d49d606582b487070f241c1527387921c5c1c15271843a030c08842c1879a0b02937c3c7043e0f72936c5cd0c1149ae15e92698cc6197c2e343fd87d20ff21f2c7ab07c9499e21e85cd0801499640087bea4c7498c7b080f11f85498e07a80f71e5d49861e486950d320dfa92fc23301320a2a422c8911089497608f803d09d247b492dc7d702851f6644887d8a4b3211c3edc82d0fb53e9e7d38fad09ca3e4292bc5b30b6a1c8a92ac5ab0b5a1c8a8dcc5fb2371494e2eb85f10e2549461e387ab045a0f82927c49b0f261944926c899116a22cc339524b8f5608b41f152498ca20f1416480cb0565491e06a8110a48b0ecc921c79f07c549063c583d6a47f15b43c9849b0b0948f611483e2838f030c05f81c700ce00aa91dc0f114f548e60198240a46f1c4c3cc8782a46b0fcc2bd85790855202e04c8288822b233c405410f822a07d4087523381ae0432918c5c70d66192a917c13709b90c861e18320a45b00d41ff922b80f248a63dc883ea4230efc9085227806a0ffa178c02b23860bc4198522581421162911c82f24432384403521f8ada16140dc921d912a1f7646b87dc8e271c4c38885c684cf08dc133521b8142116a8dcc237237148661e383e4890315ec0708480a42f028422e52158ada08649088585242720dc44dc89d1135484610c83daa41f1c3c0c8836ea41b0f2438f86550f0510262bb83c90e421e0a0f0c04d0811077e0ef81f103c1482e278811d028948260cd802aa40f0904902c07b24071fc43dcc8d10f71480602a807ca3ff1c5c3c151fd8f5e20f28fdc5af0b52109a121c22f0072090a8fcc1a7028947de36c816b0661215642a88cf107947d60bb816d041947ce2e8803f09e2100a8f8c67f0cf21e0a8f7c4e9023e05128f6c5d3048547ae0a287d78fea1bde45687d68de31bc437b8782a3d31c9432086ab0d12171a8f3c65b0581479638a8536a3c718648f0c6f523bf1c043c1412987ea18ec055845a824f04a4093820c8903199424051dd879a0afa7d8c57b0cca12120e3c1bf038e02fc1068127046e031c01581bf038e3ec28edc15f068a0622427c57b09011ffe3ff8891109d47663b2867511be475e47088ae9093233c42a47af8f5e2122003c0070002179c12751d59092233c45251cf87e2473a400c8cf1001229e425885690e7058410647b58f6a21ca3d8c7b1114d203e3da880e90971ec4425440787e2101a8e9c859118621c23fec7fd11a220328e8c8d10ff9473e2f0840aa39b0fc42ed840885770f3415d51cb8ffa234440147fb919e1fea8e4c3f10811471e44c87cd916a1f328e2c16502d200aa8e1c16702c600aa8e0c15d02b600aa1f1c3c707c546fe38a81990a6d46f606582c501f946ee2eb8686a37301bc134439d873a087c1f151b7903e238446943d9877e0f628dac1f303f607728d9c195033211728d8c237003e16dc13551af83ea07f40ee51ad89d6137c8934241845e09028d5c9e30972277a4d9c76f0ece065c1c0495791da26cc47882c912ad23b64768969058a241a8d0d1a1134146a616382cb148d468e8d191a5234f307c24d8a6ea34b12542458c36a347316c53e8497184123b616382cb11d946864ae82c713d5467e0338fb180d6083279ec2c70596294a796cf2d1e7a00bc0198fb09e7b3cb479e80391e553cb60188037007a3cb28cec21907ad) (ReplayFast.packedGroup 6 0x49ca9c8c18d071206f29c7c38f0f160f62970c20f27160e34970538d81960b1407d538b8a9e1e242c25389851a1d9c3b5838303fa4d1a927c2c9249d4e1e9a3877307050dc63868370a70b1e9c2cb538384321e5c2c348738af221ca9bfc78b26fd4e063d48686a6ff0f64397937d917a20c29bdc14f029200aa9bcc87d09f119de3d5936483d303240f486768097012c20353778fba22542c0537584824dce3fc8846a6e3471c2c3536f811a088c9ab936d840606229b5d1c306654da60678468a6cf1c8429d5365844a4d8e1ae9218a6c30a84087535f8c8a171a9aec0c1017a00aa9adc40f26b31b240ac84f8a5c31c342a7878925c14d5e04693558446042a9a9c49b05964c729a8c15f06614d3e0668469086e19d29a6c049018d4d2e0698112a66319441639330a69303549a3c28d23b94cc699888b90ce54d1639788dd8fc623729a1c1910e1e0dc29a0c06304cd4cfe9708584a67b17c4133533b8bbe101299cc2210aba165a97fc65901ae1a1c8dd92ff09054cde0cc8538a66b17ec2145311a62219ca999c1a30e4214e233bc37105024772338c6770eae19c2998c21126554cbe992932d906e226c2c3532b8f2a0f62994c7cf106d4c9e06a91dca64b1e5c1ec53238362403a990d21d03794c7e06a9304a63b1e5c1ec931ba426161298cc5d90c3d4c5e4598674a62b1c5429c53138c9e103c23448b9907222e2988d30b0b0d11062078440a61f0184047530d831e1c2c25c851ca617226c45b53098fa203f2983c0d5051a4c1632d91dca60719948ee53018ca60ad297fc5ef0c3d4bf62ed8404a5f71ed442152f98b064b8639792dd917a22521f2c3c707c94af606d820ca573087c90c406180be0184106461b8bae186a959c22524314a3e09d8188a50f07bc450527f81f619cc3e8c7d1117149f632c8482a4eb174496e526b819a03f2933d05b0ba241a292ec4e52005494e32d82bca4830a041b851e98c9247a20e3c049038d0bc61e582f0a463177491842bf846e0afa916c6c52571489e1e5927ca43f0f349355215886e49fa905c237251d481e109921ea3db0fa491651bd8066481a8cec3bf2429239e1e492e091cb15dc95e48e38ade4aca470c03524cd237e1e2927491af0f3494348d5846e494a468c3bf2481233e117925c91930fa4913480b8c56202a461c03d23d922d62e98240913b00fc90548918b9e090216cc23505b108f6117823c87b70efc1ed42b3878a0aca143c233050d0a2e119828a851308cc144445187da1142443c215237916162b6858488270fac209441987d61062191c3c3064509461188250849b08c4126424f8462093a125c23104950ad61e282b485630f14158444d87da1132192c3c306490c7e1e1831e86db0f041b6423f845e08fa142c23305090b7e11a82de85b708d416d483b877e46721ebc3bf07ad0ffe1f483fe87f70fa41fd440387d2100a263c3ef098d10561f58414882f0fac20b441b87d6106a261c3ef0985132e1f784ca898b0fbc26244678ae6119a3f3c83b0fcd20e641d8838904f20ec41347d190761f420f7c89d03dd1f8644e87e090cb2274432482d913a221a3e7c89d0f9d20ae416882a8ff320b43fc47c9905a1f223dec82d0f79204e4168812801b224400647c791221f1a43ac89110e922ce45a88b290c722d4431487d919221f2429c8c910a522f646b88d4910b235c442482191ae20823f6c8e10fd91ede47087b691072384441487991c221e242fc8e110bd207e470881e902b238440a48ad915a22f2446c8ad111920a64568828903b22b440e486b918621aa42cc8c310b1202646188088f87230c3e1486991a221a240dc8d11035169e46785a68f5b233c3d6486f919e21ba3b2c8e70ec9228e4718764914323943b247ed91be1d922d3c8a10b4d1fae45185a683df1fac0f747e98fd207ba3f3c7ed03dd1f963f381ee8f6f1f940f7400d8f6e00323d9c7b300191eb63d6800c86df0f041b7437187820dc228ec56f0a3913d62b884f489ef15c427b44f98ae213e2234c57308d1112e1f6844a889f0fb4227444987da1122264c3ef0991160e2b685828aff15b42bf45818ada16028f2c57723c94b2610c92c89feb0f247fa440b87e2102a1f0c3c707c10f9611683e4a51b08dc946529d84724a727fbc3c91fed4a461fb9290a5ef0d4c8eb523f842e48fa908c7972421497e315925ea44b0fd4912522f8d4648ba90bc3f5242d47ce1f491f2a5eb01948fd520f8782483a90dc3f5243507861f881e0a3cf0f348f351bf809647222adc55b237d4b460268406857b0f3415e42c3879a0b0a242c57b090914ce2bb8532880b0fc4202445f87ea117a22cc3f508b1115e1fa845688ff15ec23f447d8af611f2241c57b09050cbe1e5832e86670f2c199433587960cd226ac3f709a90e161e4838486ff0f241bf437d87920df2134c23704d1099611b826484d708dc13544dd87ee137226bc3f709ad098e11b826288530fcc21445098af21422196c3cb06590cc61e58330873b0f241ce42f384760bca14cc239053110ae1f9842a884f0fcc213442387e6108a212c3f30849116e1fa845a88bb0fd422e44db87ee136a1efc3c707bd0f761e383dc8a7715dc29d45378aee14da29ac5770a6914e62bb8538a3670fd48d945978aea165a965c3f325a14a6e1a792caa5170fdc94545c58b8a)) (q (ReplayFast.packedGroup 6 0x35cc0168de70b9e51fc01e82410fea22b43fb87d90fde21bca4d813b18fe0f241de83cb079a0f1c353839106260c4419b82d3292237748f784e9098e06bc0d581ad0d5e33b41c68bb716fe0a7c1908dbd055236faa3fcd2b02fe51faa49c7f5115a1aaaa3fc3c9078e524c18382ff1b923704a4e8b1706ce05f46de829f28fd52760168276a92700b46f38dc50ede1df41e38deb0e0e1b8c13b8b30a8c708140fb8188805b35cc01685d51b9a1724202402d9ae600b401e82410fee1fd441494931bd65274a4b9463294a0e5c1db8dc8a94b1d2c6e481b30e923782a4bc7d9292d5276392949d28c700b4a4994631bd5528e2ec84e71bba528637d949f8d2e1b02a31c5d90df61b0434b8ddd09ce518aa4ecd73005a00f412087f70fb2526c0a143918d1a0e446e05497a92e526e08f811d1bba52446e054939ae600b401e82410fee1f64a498dc1023a525ca4cc4f125fa3732a4bcd73292b00f40a154939ae600b4a4888cf1bb952461e483cb291f04dc35182f297af18c4325439187920f2c344868b05e604dc6ee402d9a5600b41c883071bd635cc2e983011b8a09043fa881d17ae0cfaa3fcdbf04ea51fa5ebc391060e37ac5eb86a906020f1c1db946f16652f5e18083c728de2caa1c8cd7307920f2c6e483911b820bfc0958deb05e6174c344948f005a09043fa88ad29222f5c356402d9ae600b402091cd1b99523e1e483cb02560bcc3518ddd05fe523c6f54bd787920f1c3548bd7071a0544564549187920f2c09582f30d4637743448d7305fe37ac2e986af291f13946e6948b809a4732a43c17d19450e466e4839105a635cc1e483cd078e522c14f863319da0a6401c8091290e523c3fb87c702f60c2c05b81b5071a37843a48c04a91f08f46b9548d847a1f0c059548b9b9236f41b3948787920f1c5ea43919b7e328c10481f7078e0e44676810b01de521c51a43919ae6328c019823d0fea20a43f788011b9208240fb8049053e36f41b385d70722497c1c981a71bae1c9405086312436192c0639489894e044aa43c35704e952166e483d11b7d520e16e88110fb2050aa40c14325aa1ab2a3fcced041207dc1e38ca3021603bc51a547d812602daa3dc5890ad11f0e3e187f2a8f3050c3eb8890a8ef13cc27d8dd3086e179402a8418a8eb00f4a39c1430fae0902a38c42f0bca49b2a37c17d04e951b627d9282a8d713eca34c5ef0851519e2f0840aa8cb13c4a31c4051b99518612086ad115a1fd2a2fc68d0d5951762ed840aa8b70f2c1e6945980c6098a9f9c65127e5515e253927ca8ab0f0438687ec89a316d421384d0a8a708e411b82bc89a3134428454518f524d929cec6a12739513e386872ea89b162425642eb85d604e434b830ea7af00ac96793d6a89700f411e54498bc246faa23c7a7045612a42cb5445a3ba0b0414882570b8d510e36286e4a73f194424c82c90ce921fe319864a90c7033c9cf4757819a21fc43c8863112611a43ab942ca88308941ee543f8066174ca1ec07d24060902a1dc1a30e4214da9f6c78927d950e606880d3005550de0ca8193286b0224041802aa7c34ca41ed436f831a1c341b7422d845a4f82a19c6d7066950c63cb942ca85f0ec41f153b3842e12449d9542d842e125c2c3542b8d92056419141bd8a9e06f2a14d0e308624362a13c229283550962ea8400a8470d543d29218a68b0e349a2542187564eaaa0fc131005550768e1802b05c60cc2990d3210b05506e1d583dca833180c5b354178c062dbaa0ac16b0a11504e36286e8826304d4098820ca8230eac1f1540f86a21dac90c540d875e490aa05c353031150260cb83a103ad501e1e48197041950162ac8596a807065c1c154018cca03842414821904220c29e6d3cd07fd49ce1d49272a64b08649924623842a49243ca9221105e0f6a310c6210b52188a93fc793042e49fa190c1590d9207bc40c8320a7ff037412e82c08fd31fa407d5371842e4dc407e53e78cca4f9a9fec29d260612ba9fdc2bb27f3080c19a53f7853e4c0a9fac4af0b2d4fce1648672a7b34f640dd53f182c60cb29f7c86311314fb62c192dd0e594cfe3c4933ea7d74b3c16053e987ee0fd429a53e781c20b029bcc19703b521869bc886090cf1f9c43353e5833a08329f1c07301f94f863d58596a7bf1d9c3b5853927bb07f442753db91ba06f29ecc7e110494d160c6870d268a06f29ebc28f23b94f561e0881f0f6e0dbc0ab82d3066114760c7851ca7a707f429c538984060cca3e0c84b0f810e6e1cd9388a7a30a34981c0e126054f3e05987c9108d4f3630493cb8f6220fa9e4c65b053e4772178c2f104e94f1e1109384a78b0114030802aa7874b742c153c183fa044a9dfc047080d4c7610c931ca77b034408842f1822609fc069860d04d6171c36982f0a77721f444b53b9910a22529dbc3d9037a4ed63f08836a767033407d5373a6e6100293fc64f019a49fa99cc79d26714e269c4828d07c607c40fa9386a7631dcc9a353afa6b621e44498586a75b05240eb53ab8f5248f23d9c80f0f654ea61408371831a0dc29d3c193032a00aa9d2c24504f90dc61c68370a48708a492153a3833207723f4c7cd0fd149ce0cb9272a7431b443c1539f8ca6119a9cec69d0f054e6e10f87a907c50ace32982b2a73318249cbc7b10fe14e56065865124fd4e4e146934703fa) (q (ReplayFast.packedGroup 6 0x16ec32554e9a9323ae46a28305060e396ca748e78a9d705f465a54e9a9320f1c70894e387a22fbaa70c02d29321064a6bc0412971530e1e483cb28e304ac179521585924fcc40388de883337046c68db11b2610bc90a841910a21ebc3de883d29c234940be8c9d006a4802454c17f1b0910666c692151b6222a46e08d93085e17941e683c70832349401f94e1108e1f6c3de94c31b5613b430394d71b6e51c46c294cb193a35ec02a807b29b30b2c1648b8ca9af19a46d58d2507920f2c1e685dd29b209ac2d985b50c961d2c6c481b329ae0512a6ccdc11b26018ca7454c39b1a48546d888a91b82364c21785e5298636dc2ee87490d8216ec32586690c0d530e20c8d251b1a48546d888a91b82364c21784f128e236141ab83cb079a09942da94d88833363490a8db1115237046c984191b5605fc6c294e328e236da20ccdc11b2610bc20c94c31b6e13ac2008843115a51c46c282f7060236046c4868d0e4e1abaa38c6e328e1530e20c8dc11b2610bc2f294c3108e1ef40be94e9a402327220ccdc11b2610bc2f28035193a532c6c2947108321b8c6c494e7860e36daa72c6312435530e18283071b0a36241ff84199b82364c3bb81ff07960f341e38001007600d420c8ce7193a13cc0318d7b04d60f442da94c32506366429d8da50a2e2ff2454cdc11b2636c421788a9108a5384a728d24a9c71774a7154e59b82364c21788c902fa3272a71c3cb079a0c143a486c10b6a0994135806304fd538601f840129bf139c27884ed1b4a36dc6d5869729bb1774a6dc7490d8153661e483cb228e535e08b811d05e6360290ac6dd1b82364c6d8876f0efa0d6c38385dd0d761ad4288850f29ae327401a9214a9af37046c98db1085e1e04104876f07960f34a2d806302fa02341358d2528e216cc01f88a90c9621143438401095a139c27684851b4a36ac28f84d4a87f10c4a1f54d589e24b62a63c041298e0902a69ccdb0dc632baa68c7250e961d2473f8ecd03660f441cb54cf807a50f2a66c6972505532e136945aa9934e5c30254c78fe21ec4a3854c5813e0a62a61c5b30bc6486c2308416a98305f46b354bf812602caa5ec1070b1212d2a5dc03d1bad52e612087f7108a0ffaa5bcdc107960f342f185e504d6018c65d54b5908e1ef403e54b3806a10dc02a8dd8a963376444854af87920f34a56c63b01560a62a55c041295310f4a5254a7908e1fe444854a580aa50f2a51c033112152660168405079a0f2c2d4826b001e101aa43c00f239152163ec8144a8ff18ac226547985960b245c5547780264722901ca65149a0b1c53e4deb8b66116a6f3c51715ad37862318a729bbb173c9cc88909bb3480c03e4dd7823a51e243ac8750fed374e00687f69b830f2c1e68d738bf601bc1354d2b807a51e2355c01904d50c863189216805b00b419043918032031a016c6ab1bc20e44695802d1ae613ac6e04d739ae6373602085d519db4dd42014c7f8ff20902355c3911a5635cc3558dd918fe37342ea804104821fdc42283ff0876521a63fc39125a234aa355c3911a5631fc6f3948b1b9a1aac6b980410baa09043fb88451ba60ffc21894868d570e446958ced18fe379c6b9948b1b9a01042ea82410fea22b42c4946d09f61a2434b85131bd61b740a886ab1b8b1c942b44dc19bd60c1418394851b8933b663f8de70eee07fc6e0927b08d6375c29d8cec9b8331fc6f385890eee07fc00c8dc10a7611ac6e4c681095537066768dd708d61162676c3911a5635cc2c492d10ac237340d381d10baa01046768dbd848202543fb87c7016d31fe1c88d2b005a35cc3bb81ff0b9e31fc6ee83ef0b124b446e6804104821fbc3fb87f1022a21143d8947709ca37ac182830705fe37146e48dc1024a1a4416f82dd06ce0ce46de94711ba651fc29d81510ac151fe2358128a8ef0e4469588e1290d51961ac827699474dcc1204c7f9ae6173c1c88d2b18fe07846e6804104821fdc4228ca307fd104e2f2841299470e44695842f087a374c651946d0b6a528a63fc3911a5635cc2e785ad25a2373402082410fee2114a368dd3085e0ffa1c8cc7f28fe37ac27884e91b9a37741c887ef0f5e52646f394650b5a101c9df8013194651dc940549b8a3e485aa32cc7f28fe51946f5547f98fe526c6b9803d28fe37842768dcd0bc20e443fb87d9027e06c48df8ceca8ff526c6b9803d005a0e443f787f7022a1f6409f85dd28fe0c0c17c86ff1b9237041c482df0d12529436054a3885e374ca4ec4fb292f0194214547f87221fc43d887ef109231fc09d83c9079a10146e684e71bba1a5ca4883090e9a528c3608de70dba51c46e984fb09aa4a0428a851f0042006c6eb84290b660a646de80990c56113a6dfc5e1080931fea4d8d73007a496c1c84ac18d120b7a1c8d44b1ae500b60168321a6763732016c3211b9235cc0168de70b9e51fc01e82410fee21141e391f31bd60c0c13b8b26864335cc0168de70b9e51fc01e82410fee1f1c09d83c903ee07fc1e683c7070e0c846e0839119da075c0d78ac106ce36f43198299012202da1c8c3211b820e441b3829f1b790e46a3f813b070e0c8418483c9078e0d5c58b4321a92237741908d73005a379c2e7947f007a09043fb87d9293633b40d7813e86430c846f58d73005a379c2e7947f007a09043fb949709ce51246e64321870e) (ReplayFast.packedGroup 6 0x9ac0288dc1197601f4218843b1db23afc37d85d91da532ee3fb884507960f342f8927704e2370465d8cdb0bb21bec1ff842d0c321a0466254a18df61b0278bc1cf07960f342f8927704e2370474a8d8d196a3ae4019823d0fee1eec78b54638b760a6278bcf17240150fe3dc87f104793c5e2ec84351e2e3a82915c6fb0c3148a608f8ecd87920f2ca4882f30d323c42763c309061e32b62ec874d294120ae08e811f1b0252446d241cf87960f342f8826b00320144007927704e237040e7882b0ba232b46c98c9d1a4a10c401a84f11a9748049148400995b174402082410fee1eec3ec8d4b01ca01dc64b84f10286047408f8cad2922332a6a5c5d1008209043fb87bb0fb2352c64b84f1296d352e03e94630862031c6a581a709e2051a415cd8d196a38446a285d3006609043fb87d90f7601dc07280ef19fe031c0d388cf027e3a9c08e94911c7d073e65783cb079a17c4135801900a2003c93b82711056363465a8e110ba600cc12087f70f76073c03b80e501de33fc0e880c6839f174c65a803304821fd441487f70f76384400c8051001e3ab4763807701ca031c0d381cf29a239e2763c5d3196a00cc12087f70f7638440288cff01de01da668c093012a37dca578e9a90570f2c1e685f104d60064028800f24ee09c46e08ec7105613ac6d58cd1287e3b32415c5d1296e00d4a6084012456211c07287f9105653841208d7b01de339aa70c0c7034e073c1208d891af636aca68c3d10e4e0e5aa60c0350ba210c46768d92a96f174464e91ed808233b28f4c84508053b1e2e883cb079a17c4135801900a2003c93b826f04e237048d88237041207dc76391ed03a2031c0728113296e327402082410fea22b42c485690c8e47a42eb86dd0c3152de01a922b0862364c9ccc2410fee1eec03b522b806a48aa8f6c5d123da364c6bd8c9d19ce00d421880ef245748ac20051ed841207dc08585d1008209043fb87bb108a1004a318cbb085a33142c4868109693b1e2e886a709ca4e648f681d32982010412087f70f763b1ca5b8ccaa9970a8c31982989d8f0c2ca488d0d1c4e3b1c077843100f5518ea31807ca9833694a5bd491061547b62e894b71b2635ec64e8ce7086203bc8f654b78ba2010412087f70f7621141ff820903ee042c3c094631976332c2168cc50b1251342b0851f0909518e03b84311c2e03bc682539989ca1a9c10481f703a2031c08985890ad20edc18594911b4a332ca1f8ec6995f0f2c1e6927704de396c1e583cd24ee09bc1388caf1b0a01046e08e6108621754a5c4f178df63b4e340861899af0f2c1e6927704de09c4a314393a9320e4c20cc4190b9e17346c644199d6617546d84393a93200b46e0841927323acc76980410726532c66b8055086250f21c9c0411b823b4c12087f70f760e4c66b8055086201f21c9c04104821fd4414881d0fee21143e38e7107960f340318e3304d616a42d985b5296e53043258725076e3a3ca7a83d10e920e4c1cb8f17036606d46b38d1905fe0a7c72983671c0d530632388450d823c948f994c0a96f38cc73883c90f021dbc3be83cd078e1b7438386bb0c961a1ca5b8d190806534474782a307a20a646028bd501220e3405b54d1860e0ed46b384ed28f63c5aa5bc2a11d1e0f4419f5399805a526420c8dc10ede0f2c3be83cd29a21b749cc87070bba1aeca5b8e9529de538421b85b3196a018c13554b79b820f2c1e680410482531c3f887b1296e01cca7885e304fe0992a5bcdc107960f34a5b8cbb0c0a018c334826b29ef16cc3255399805a52649cc86dd1b820f2c1e694cb06b209942f194f1079a00b41e5835904ca16a4a6594991b823a5475c8cb50d7610dca7753998dba37043b783cb0efa0f34353870729960d6413285e329ee3a5465a84372732528aa7bcdc129e3010412094c70fe232ec3d8843d24d95346016949908325344a78804104821fdc42294f729f310f446454f78832010412087f10f621a9c6e083cb079a52dca7b8063299609ac2d485b30b6a53d4a7c866929f70edc32554f98c0a181c371842f1cc153de02082410fee21143538dc1197610bca63840129a613c40bf8c96a9e308fc0168dc129323a542f287f10f6253c430286070dc610dc72d94cb196953c63f887b1005a3704a4c8e950bca1a9c1e583cd0cd253c43048437196a018ca65826b0b5216cc2da864b076e53d618994c3061553c63fb87bb005a370474a86e30c06396ca658cb500664802a70cdc11d2a179411f864b0fe219a43d88604a9a300b4a4c84191b820f2c1e694e129a23a5475c84370bba32d403194cb1c2209ac72d85b529e21b02a79c11f028553c6392874b0e9239e475683d1047e1fd44148397036605f46a254d19b820f2c1e68041085e10f476c8cbb0bba018ca658e1704d6398412085b50fea20a436094d102fa352aa77c02d1b82526474a85e5045e0f2c1e6823f0fde1fdc3f888010f5e1eec3d886090c0e19a43c6864b0b6618c4319826b1d3637dc02880631016105c65a865108c600cc90a807aa9c300b4a4c841929c253a645587f9047d5386016949908323704a708e950bca181ca748cb5006653baa74c02d2932106475c866929da1d243a58e79047e1fd44148ead0e4a532c7088e5b07a20e5c0d994e8a9df00b4a4c8419047e1fdc3dd8dc124023a52a76c5dd0d82)))) (q (q (ReplayFast.packedGroup 6 0x8543f44c9d82fa327421d94b50801325e692802d062e336c64b802d062e1a3416e91e91021336e0be8cc499970cdc01682450796041c13a8b0a992f36dc5c6c3c907960f1c5df8bbb060e05446c48389157d0e4e1c98ce6963b17bca4e459f849a168c16e439382760cdc1508308859f52441678d8d19ce36941c98db705fe0be417e8d251b0a36242738f170b3e35e2263c7db02850e4e16794911b4a0e4c6738d8d09ca131ca618d2507920f2c17981170fa700fc3e986f702851f4e42191f2898f52446d284e50d1616ec58e8d790fa62e3435788bb10de132428a92171b32026431584c6971b52446d284e50b762c746bc802d07920f346bd82a1054e36245c6838b17052e361e683c717191f4ea48882b1a4a0bdc17d8d851b1216ec58e8d791b4a13942cfccdb1af5131e4008b1d1af200b414482a71af50e5e3fd824e87270b3c1c985d11b190e4e167949107920f2c6c68db70d320bcc17f81171b4a3494273803f0b9a17242ce859f005a08c41e483cb0d320bcc00d82fd1b1236c46738f171af20e4c3e9886f098e132427985150642366404c87ad00ba51a46c94393828a06cc7698daa859f524416785c9083217542e98ea71d720bfc34c8d45007a48a4a2587f70fb2050c2718ed31d590b3ea488c97059e0e4c0208ccb072e3434a508ce0872f0e5c6ad94911e163586273811f2989356e6ad86dd1cd252446b094d09cd301041e483cb09e209043fb87f50fb222b4356868905e6045c8fc8cec9ac3139c37d8f109ab752446ad84e709da13c47888f050bb21a64a6d4d5b8082529ca684d3d876a0c4a676c0130042031a1cbc0412922359c6ad83971a7a0be46764397866e3584189804104821fd441483c907961a64179801300421bec6a08d3307a2176406381a7072e1c943604d61a9220bf46ad804119d9332e1c98041059e325ca488ccb1ace356c6b08ced9ada13946764d61a922356c020869904821fdc42284030bb2137c7698d60999700b407283930082325ca4882410fee1fd43ec87bb115a39a4a5b8ccb29a2139c2768f0b1e223c142ec86991da5534691494c5808251ca914c1172451530615382d09997524427894c129e6332aa60c4f12922531434486ad0dba5304a798f0aa98b13c41e483cb29a1530608384f107921e043b783cb011a050c310811723760bcc2da861ea96f010412087f70fb25244a6054a784821fdc42291f2a943139c6764ed38e925282748c5d71da50e4e1678c971d6633fc1c98d449cd3014c03b439387263c5c6fb4393805a384401e94911d4e09043f7880104620a9c4058e9b119e0fd4708949104761ddc0ff83cd078e3ae417e85d90d320be473c8e5b064218c41e885370b8e2bc43a4860f0d810b3e64b82ff298616ec2d682f705f60e4c67f8e5b009208fc3f787f31002202458e8df71cf200b416780e51c220a9c1e882cc859f384458e8df71cf200b4118876f054e0f4440582cf1d3619a419080a10c964b1c063439380820e4c63f88c0872705f41c94cdb805a0f341e383d1054e2e32167c2a7059d2c761e483cd29890e4e02082fb05fe52441208b1d0fea20741c991ed19b61394743833f07a2389a66dc04104821fd440e8e91067e0f4471b439385ee530c34482d30726336c3564b1d8dba0bec17b94c30b5a1a242da82ff292239a4016824507923c2c7928e8f04f6139435794a707162c72734c02d048a39a2a53c3c7165539a613a861e99b70bdca4882d3072613947344c97a92200b4a5b8041192e0bfca61868905ee22443fb87f50f7622b40be8cdb00a610f403e4cdb9996336ca698ecd89ca1ab264bd4b7008200b42ff9491048a0f241e58ecd1ab63384a5384e509be35b46b0869905e6004c00d82f911221fc43d894e1192e538c01685e70c0e19a4a5e8d550cd634caa70c20503ee01cc0c454a780820fa4a708c97294e2382a70c041005a17fc12283c90796010ca708d6d0d320bcc00d82f911221fdc422840129c710e4a718d54a9c352446ad868b008222443fa88ad0d5a1b8c0c38d3c9d9b52dc02083e929220f241e588910fee1fd43ec8845115a3b3427888e129e6332c0c381431cd2045c37182f30d121ab2766c04111221fdc3ec94911d9a5306a608d0ca9a353841794ecd808200b444887f70fb25244a688ecd1e22004c00d82f929c213b478294ef1996014c21e94cea9df1fc43d8802d0bce53bc3038669297a3bbc3358e26a9df17fc016824508723bbca71c10704ee023aa70c117028553463fb87d92983047c2738142a96f08fc67f87ef0fe61fc440087fb10121ec4a5b8cb5008600b42f38f171bee53043028e11005a179c153824f05a20b3c126805101ca0ce404783571cb5530678b8df7005a179c11886691c2219ac1538ea1049e202c083805d1d363a5423584aea96f1fbc3fd8cff005a179c029824f1e2e37dca4cc2a71c213c5e1e483cd0c66531276cc43724013afe2f284331ceb19ac3034c91992200d40178cfe992332d401d8c909c7733c4a578d0a914f1794303444d914e113265dc697250132be2ec91c8872739d417f8e3a839f0f241e694ca805b00b41e583cd29320e4c93b8271195e073c66b8f17197633160208035193932ee1e583cd24ee09c46e083c71976364c6bd8c9d1b6e10c418394e31b1132ee2ea82410fee1eec1e583cd0be2) (ReplayFast.packedGroup 6 0x82c0fc85df081646fc0854e89a5e23ada742c5750af2313475685790af63a142ba857b1d113ab62bc8c4e9d1312ac77e4e839d060f6a743d30b0ce93a16247849518513a0e98b88349cff1094211800f0b524722734c2a7049d392e09684dc9c7b15e42bb8df49c771a5c9454e0183ae15826fac12d09ad34261fb922e99df34249658cee9b3315dc2bd8d898c62115a6c0c5750aee1d3c2af4d7980ca10926adc72103460e0a6a0c22506c2486269bc23704ed34c603793349a1b0e8c7fb4d0b8f3647fa682c34b066533f69e5860699e304c49404c7f80ba093a227c62b0126113c63f885c999712dc29e8cca99c306bc8f74cdb8e2a14ca665c5330a2e310264ec1af192f47ac1204c7d8c62116a63bc63b08b92f3e9cb8240977f162425547038e061e0a5ddc18502ea08325dcc55f033215a25d6c55f0ad22e0e0cc853a96f30c9c1ab82689643002403e4ac1864e09a2559c5e5086e182252dc22f10ee1fe446148a98db25052407c5ab0b5211ac21388058032116a2d2c03900663cca2cfc293033e0df22cec12505be167c120428b807a0d9c08e828b100a200440787ef05be1674120400b801633da16dd2fb0805002e005830719f9002e18280410baa09043f78801022a0b6c71d88490ff600b467c831700160b742d186890d220944686805d28da3412005c02d0016002409282511a1a168434b92910a2a113a16dc02d06ce0b6c18b830519f10b6e16d82d90b4a002c145428387ae06ac3744097812e0a0c16b47fd8ba61a3412082dd0b3f04543f7424d8b3e1fbc120859d0b320b743fe824c8b3f1fec08a859e85af0a8467f4283812e0484167802d008217541508cf719c204741418cf105ae33e418b82410fde1fec08a82dd0b461a2434882511a1a014402e8d0507920f3427d8429250216cc010829885af373427883031a3d0a0e08e8c770baa01041f488a9050633e418182d71a3d0a0e016823107920ef41e583cd078e0c5c5dd8b79177e09041b482a7055a0a0c1da83b70fee003455f8bcf00b208449c787b7105d22a608e85d50082139c27684f11a1a344c68f869711520c0c67c48a9805a0c5c12087ef0ff6045442482dd05b216942d1824d04a20a0c028805d1a0a13ec21284d508c2145428f84511a1520a61db86c0901b13ec24147eb84224eda1cac357061d0b5e020802d0462230c08e925a835b04940d642498baa010412041ad8d22132204bc121059e025c73c8cfd1a8201042ea8e3d023a09043f787f7108a06b46598187061106b678b8df507d200b411880530f5a024404c8e830c62116c0d68401086210ec73f846b1d0906b627384ed1d0e526c744409782420b3c04b8cff19ee338402085d5023a09043f787f70fea1fe408a87d910520c2418881ad05be1a2437f85dd29ba1b04689872503660e520d6c11d035a051427384ed1a1a22a468941ad86ce33c408e83e907960f341e381b3071a0e24689874917862e5416b802d04620f241e68249048e1fac3d6862501220a6204bc121059e025c0d64287862e0cf20d6cd451c7e0c2418881ad1e2e17746fb83671c22047401683c9079a0a9ca258aef0fde0d6408a8ac10d8106b66a2802d079207dc0ff83cd1e2e1d246fb8ead03b60d9c0d994991555025e02085d506120c4412087f70fb2025c69b81ad050e139c2768e4b1152393a143cd37005a0f241e686ff0bba0a1c3a486c10d2e392c705811f054e05145c1838d17590a1e69b802d03ee07fc1e68e4f03b606cc55982a71c1506b602085d504821fdc4228a5b0805025e02085d504821fbc08a88011b9a025c0d68f171a6106b61b381ad050e0a142d287e980160b7a0d6c80d0059025e02085d504821fd441487ef022a2004016811d09da296c1b382d905be1694344828705160a9c15680970bba1bfc36083370e4a0e540d687e90e92322a52dcf1709da139c7008e0311531a5c37f94dc90231bfc360480d854e34ca1c9c7910dd20f6c0d5c839119904861678d8d19ce04841c981ab115234920d5cd891b0a36040fb81ff02760c440d581a703b60d6c3a4803f023a3c5c2ee8d790d820d9c344869705be369440884e7290906ae6c48d850dfe06ac78b8d78835736141e4836703560d5c54a41ab86ce36141e483cd035a06ac406835715dd20366c28c7d005a0f241e582a7055a1fa41ab8b028fd300b41de831b03de20dc1ab83c9078e2c5c590879107b50e4e1508ce68677174401f833b108e100a19dc11d098d0486673812106760e4c6d284e709ca539c6924393867636040168317066e09141e583cd072634942768dab1d8e0a6c52d4393866e00b412283cb079a0a6c6bc8d7b054e05f413a8aec86771fa46c0802d062e0cdc1e483cb078e3624184833b1b4a0fdc096880d072635e2406c049066e00b412283cb078e08e404f802b1af60f44582808704e90cee01683170d22049416e880d103635ec1e8833a976f16ac2dd86c0971b2af45de83891771296e6bc8d7b04ee0a9c57647e98dba1fa4a6f8d248fd30cdc6c087e905420c2a3f4cf171af200b418b83c907960f1c1838d89072735ec1b383d1176d04866c0802d062e04842ce85d11b6e048c5c68d248247047401f9482824336041c98d25005a0c5c6738c7d192e00140048123024232746cf8ccb077a0f2c1e683c716f22efc52d80cb058a)) (q (ReplayFast.packedGroup 6 0x2b026e5ce812596372a8f4c1d10ac13ab672192cb1b852b8e57191e91d59377e2bc857b1bbe4b2c7654eada4523ab42ff82ff0a2d48a62ff9229089e145a914cae323d304ec94b4ae39d5a3c2c2f28d1d1d9605f457191e92452047c2cc81430dee1fd41208ae09daf1db43bd94671dad47a62f285e709ce13a43ba94670a353ab67568ae323d248a601e8ae0a3d33ab4571877b0bca1db42ff92971a3a390c5708dd725621c1c71d94671d96139c3ba4ead840e1dec19885e70bca16642f185ff15c205f4652803304821fdc3dd91e91baa48a421e843f1d5a1dd2914c07d00a209fc13451e98af215ec2114ca58af215ec65f92cb19493ab67568ec29b8f15e42bd8e632596371a677c5790af633ba8dec26d25192b862bc857b15c139fe28b805b0f8a15dc71e8e7f1b5233ac19092f11b6a36746c88daf0b9a137c1fd883d10de4b5417f8d829cff145c3e292b11cfe1b742e792f10eea53a43044e7f9cfe1f12775c05328793ade978851780b61f146728d290b9e145c0258eb68a2f145c0258d489ceb173c73a4ee180820ffa75bd4d71a913a362bb857b0142117a73fc5cf29ad34ee6af8d091a75392e0e891e89c03082c0fc81128fc71f8c3b24de780a646f228bc517085e353a02dcd9900b5332e2558ea497b305f465c45658e9e15925bfc4631e51189e5ec82c916fd016e02d86271b6a113a62bc5cd18ad31e636387ec98af0ffc61ac43d085e10e47618d1d19912b862f385e513af35dc9658d9690cf0fbc27288e08dc315d42bb92291c011b7e2bc857b290e1092313d31700b5145e2bc857b087a10940328c9a8763085c99f405b8f8a0ec44338d651aa6275c6b88d651a9202b40fc820103b2016c6b88d651a9213ac6f3405b95c613ac2e5803b0806210c456883d0f5e0fb463c85790ad615dc28b85191abe0fdc9178d3b046a1a34a2f86df0dc2169c31384471142220457084f509ee10bc02d841695c315d42bc857b18d6150c5704ae38af215ec2f385e51a5e4b2c6a749d78af215dc2bd8eb71abe145c4eb8d4f189630d42078c1c93af15e42bd8e7e90cf0ec4227446790ce119a3e4c491019a4dc23bac5790af6179c2f2859d9ba24b2c74c451b8af215ec6f692cb1db913062bc85771c9512ee71e8f08889f1db43bd8eea882337949658ed087631f1457192f11dc21dd4758803b0f8a173471d8f09012a0fb42bc85770af60ec461f8c411862275c20184bf0982111c41e87ad0b4e01442089234876300ec3e285cd1c763c2435380ad0f920ec42278dae876315d42bc81f90402146c25c8c4d18a61e2439488db11364a949648ad517f60ec40ee444f815a15e42bb8c4b18b212ec2ce829d089e38122cec1f9040215dc0ee8e8d15ae0e342ce82ff1ca11f2671d8f09041615d40fc85770af6191c66584b918aa30d43e48c569997082c2ba857903f215ec6268c33189e1f262478ef902fa042c25847759dc21dd4a0a8ccb0f924dd299ac5750aee151c99a47c99c7600ec2e680950aea15dc0be8ccf087a0ffc42387c927964cd405b5375815a4dd2665c4df1995505671d80ad0eea15d40fc82010aee3aac28b8ccb18aa152c2a68c5915ae0eec0ee53cb812a38ec28b85471d56173401d80b70f92211c1ff843d276f05f46674ee19c7602b47708ee51d3e137c9bac57503f208042bb8c41188615042a18c4915a61d2c0ee4ae39c7602b40fc82010aee35946a981d91abe145c9ba8ae309be352472bd4671cad4dd66a98d651c76357c28b8775199615d42bb93358a9a3152121c5cf04854b5628b81aca46b178c91a8ed0a44b15dc2bd9224a4b715d42bb87490ac93806a24857503f208042bb92f11c0148a63a6855e9e5301742f484169e37041c2564ead8aea15ec75684ac9e1f115c2d5840a8fcb21f43f24efd80ca48d2775c17f1daf1c1c9584eb78aee15e4744c4d725163a162d694769caf4a5c6b5c6ff256134762bc857b1af11f163e28d1d0af215dc7448f0f07ee48bc71e84d7251638ec72b8d6b0026045c00d85b50d1216b479492351dae3bac78d84ef1d0a15ec8e48eb70ba2451c2078c309dd715d42bb804b2452157c2b08eb70e4a069c2e886af25aa2272744c7c51a3a15d42bb8e891e521a2c7758f1b0096157c2b08eb70e4a069c0e885d109ca35ac01f8efd028d3bae7448f291b32496a744cdb51e36366477585171bce138c26f8e891ad5379e2bb8c408f8b366477585770f8a36d478d8de71d6e38ec78791f98a2e137c6204de79b6a17746cc8eeb1e3602b42bc81f9040215dc8e492f1002635ac0ec84d70362379c7874db58e9247e23e2cf290f8a3c6c98b8e3d1e1e4b4475b84e51b6a174c01c84030072174c9ba5317815a36062ba81f9040215dc2b08d8103ad48a62bc857709e213a475b8f0f080e004c26b47c59e5236647758095266a4c5c6b581b1016e1f1437b9228a66b00dc6b593179b323ca471e8f0f24b713847758775199548a601b81b109de051a8ffc5bb09b9131e2638846a3f315d42bb855ea3df1f1c3fb82408c7715dc2bd80ab0c76117a8f5c74d0ac947a62ba85770ac111662bb857b08b2115c00885ab23913fde46386ec9e2f4df43954f0b8af215dc6844efda5aa1aba769c33106660b94763c25b0b8d0ace06782b29d0b3a142bb8579189615d4626864718a615042af8f1a9d5b) (q (ReplayFast.packedGroup 6 0x13c48264bd999962f6464b843719292f666658bd91f1a10cc7c94ccb99d6325c6658c9499d72f647c54ccb992e10fc8a64ca5868e0d641324c95992a457264bc43b192d328e651842f085a464a651d183087245da64ec5e7049d325e21e843122e9325621f843522a52f665ec8fa5085e3e625ecc439085a3e7a005c00b19fd2d6e2bd80d704192d6632780cd106e20d43e7886511664d3c07e465d8cba171a571c59703e207d429c8773109d2b863cb919c93af1a6436047e58152149c22e47d784462394a1a86e18aee4f92356c7a51a81189611584a90221182647193b90b01169e10981ba8b3b08449c8451b8f1e504a26ec68d05b9113e21792e8888f09b42ff8447089e137428b8e7f086e2f6226ec44f088e36442e78e3b1d560fbc08f803d09ba340c64e8e7d0e96146c01e8c968a3715d42bb81a70362158c75844dd888e113c6c8803d1c763aac136860109ba3a942198ae31c29137601e811f045e12fc65c84dd0fde224226ec26d00aa15dc1908e9f07d61eb404c829f1bf512fe2ba857b1e35113e227813b1cad113e2ff8eb6888f146c227844704da17342ff84bf00b6167467594ab09b912fe136842f0b9a0fbc01f811f0802211c3ed87f9048212fa2cec5ff15c1146e22385ff0b3a1374570844f088e09b421785cd07de00fc08f8401108e1f6c3fc82410a35167613685cd0bfe00d42ce805b295233aa2cec03504da10bc2e683ef1a951376136842f0b9a17fc64a8ca100b600dc26e451b828a15d42bb81a723d633ac0d88dae897f33ac25f8d8a89bb0fbc65144bf835e0512227c44704da10bc2e68e3b0bfe344402d803707de100442387f9048636a2223c26d1c76111c22783ef007e38ac21785cd080220fc3d886010aea15ec3038ebf0cd212ac779444f8b9a17fc28b8e3d1b52010412094b3276d111e136842f0b9a15dc223842f0bfe39fa223c3ef007e047c200883d108e21bc3ed87f9028a069c190925b048236746d7844725aa0bf46c144479b5e06cc6c543ef889e173c13685750af212fc227803d0b9e0fbc13685750af2090422387f10f62173c30085750af6182430284330cd2332a25fc447298d113e1f7844f1b2213c46dd444f889e38ec6d4444f87de139c6c843ef8bbe102c13685790aee113c8df83ef097e333c27486e119bd12fe09d8f2d097e36a42748e571b7512fe21b85cf2949113e227813b1cae12fc79184e91e1112fe27784e31e29113e2bc857707df51dc26b426d84da0fba223c6dd0a250fbe2bc857b13ad09b61f7851b0fca377c1368ca50066173c2ff844f0a2e1374274947287df1f946ef826d0b9e18042ff859d00b6145c3eb8cef07de3294019822f0eda15e40fc85770af605fc6e3921904fe2cac5ad8b5516b2090418384bf0fde1ab42d383d10c4a111c7468e208b3b1f946ef813b1a56139c72b859c9a57137469547e58fca38ec28d47e58af215dc1fb922f0fca370c6e584f109ae4a2c742859c9b9709b465280331bad370e2ff8e3d0a2d16762bc857b0b391f5e2ff805b19de145c2ba85790aee15ec71e8ddf0fae4b2c6e18e9909be47a47684dc38bfe016c67785171c7a377c2bd85790fae4b2c978851b09ca012c74c47d78bfe145c22785ff0a2e38f46ef805b19de15d42bb94491ba2137c8f48de489bb047c08e84dd1bbe1a8c3f246ad8af215ec6e544c18fae5252136cd1d09823a046cb826d1d8617fc35680e5020e33bc02d803704861fdc3e3829d297e37f2356cd1d04da3b0c2ba857b0959130668e8d9704da3b0c2ba857b0d5a3c6c677426d9a3a365c68e84c11d02386c335848704da16a430085cf0d5a33bc11f80430fe21ec43038c351ba9130668e84c11b2e386c24386010bfe0c1c1818517007a2b8c61a8dc28d5b09b42da85ff0b9e016c26e803d035e04fe12087f70fb204fa26ec5790aee045c08f84dd1bbd130613685b70a361ab468e84c08d5b15e42bb868b0d1a377c91787e48983365c117851b0b9609b42da85b30c0217fc74486ad00b6145c67784c11d1a377c75e83ef0b4e18ac14f8dfc8d5b365c28d85cb027600f40c38dc70dc6090418787f51e1622b43568dde9d13172c3f78e891d5b00f41204e898fde172c13685a90bfe145c0228241008237568e48e9884db3bf41368d969b873b5c74c426d8bfe09b4570c17d0a2d09b677e8ae10fca173c7858ddf007a09043fb884504da2f3c74c426d95c21f9413685ff1dad1ab627486ac979f139c2014ae19dfa3754031877f0416081c3bd82d315c20cc413591dd179e04ec6b5c29d06112f3e2ff805b053e33ba570cefd1baa46f46cb8ae1023a0c546ea85cf007a09043fe87ef0a36045495286911b852b8e2e78bcf1ce92b862ff817b0a2d09b677e826c8fcb15e42bd8eac8eeb1f9427c46018bca179c2ff8ae3030e329491485e50bce35ac28d86010eea16642bc857700622b8412087f70fb248d47448ddea46b047c27481429ad735ac57146018bca179c91a860109e2139c28d8dc39c76377a300d2350bca179c57185990af215ec300851b252e4c5c96592d905f2370a98bd2350b322b8c2f285e70c02146c94b92d905f2390a952c315064e390c08e82dca52f17942f38ae3087a061c6524601a46a00fc57085990c0148d657185ff245305fc28b4601994616642d1860128c109b66ea826d00c6) (ReplayFast.packedGroup 6 0x14ec28994470c8e159aa0fc7810efe1de4038850907ee507aa87c15d02ea543a8bac22326ae034caa3917529de5522a84c5b72a11554e3b9876b177e1d42aa4c7810ee61dfc3b5954893771e043b9877f0ed626eaaa8c63508b5553e8b4919b085e4602aa6d17f0862459aaa5c0d70955552613f8279069626eaa87c9832a1d551e087867d296d53e63bc94f8aa8b1e043bf9543813a026c106552380d2109a0f6c6c5081e07b427c51cb8d2e14ca4ddd28904d526ae2a6920a934f4704a91802a934b03548e549838bd617d413e4913937626944d589a71226260c3c286a90ae6550636294feaa7f060c1065487a90e20baa9ec21b02a20d5c94a81db0116021c0c98195005654ee11d8308a78307c49e0553985c23434a9bc1fb066154d65ff8bf709122fbaa7cc50907ee19643c0877f0ef24ab48e2816529f154ce0fe8384aa2307cca884fe9a36e513a0abc157066906f62a78fe903793e7e1d082e91f3d4fee11c823704764feaa98c779192e47dc0b58d1129b61422a97c5f3246954b62f5861caa5700742135529819e122443054058312052c0a994389947328ca025527821e012c5ec552586a60f92a91c14b031154361ab950caa4308dc13a551f868a531aa8ec4cd0d49546e108838f11a206aca7155198b6a16ec3335517875a492aa8ac331065e059c13355138406044aa88c203022152662a89498aa1f09ac13e550da50a542e0b08512aa1316f43335507871647b2a82c1970742540e1708380aa0308dc11d832ea9ff5154386838d29fb234c39654f9a8720832a78c55106de0e340c693d8a9df17ac30c54e980664814a51465d8cc21972a73c2e90701538e3c286a90dd153860cb8d0ca9bf0954038542f8c0650baa6dc23b07ee1a8c2e351d786a2475aa69c2e5066153461a29350a98f0b949a854c5a10210c483f46ef847208dc7c546eb8dde1d5437554c383320762a5bc35704fd52d61c5870d29671aa439654ab81c60832a54c2131451169e24482130a9a169aa53d35b1691529629d81fb0a115286067886182b22182a4cc72d11bb23740dd436d8e1a0db29e1d3c3289d218620786c910c1525688f9113085e4422651cca322d610cc8aa52eda6824bb2836cbd920da09e2959c3432565521e3639454a90b196425654838f1e161aa3bc0210036038a9bbd37703714ace17091f68b4f4ddc2d3521d86a64aca27bc15909ed3fa690e85829fbf0bcc1874f998c063e6279bcf371fd210f47ef54738cda3e3437753b7892a4edaa2bc7890a96160a430c86108d151162a7838f241550f60c38706a85f0ce405c541584a6502e1a18276a80b328c8af53e58a7214cc0ce9280a637180c10c938a90771e5c98d883aa7af1e4c2c353cb8f2615fa9dcc5570a7107b60f68468a10b12ac5ec5079887a10dc83b4f559eaa41e421e908482d305a413553b78c064e2a9ccc35123d54e5624491eca72317946ee538f8082100a9c6c37504194e2e3c98f2d0b0d4dd6099820ca6e317a420d53538066528c21b805524094d3e0b58332872f0e5c3f751c7a38e03e263fc5e918fd4cc6108838f11a141ae085906b021d4c5e09884daa3df00e48f794bea62700e48f780b4a61b13c46e652f7884e037415d52e9a54a01bc3328d10a5b301ac13451cb8446472a964c1a307094a960378266a52f4fbc2c34faf9f423ebc2178f94a4ff01b42818428a4b740dc64a9050a39712ac089506b845612aa7a7c51109550c8e83583231e9d093e8e5824ea46b11c4836c06f084d20562868422864710c483641e3918a233440a88390646078c1eb4ff787ae3fdc419522f881e13e28f6c21923d945d68ba92158406042a905d2c9242620ea8f6c797265a20ea8f5c229243146f60be8312a33b094c68251758b5616a43c08efd02162d6c06a866681731b1c37640b58172000c05a514d80ca49ea7cfc19707013e663c686c70cda1bb47c6c8c711613e2e06a82ba9e5b2264459866c9dfb07c40fe810a9dc308740eb4ed788da486a761c065084d33f667e83fe9d7b08740854ac18b5a16a41938ac100360bca0e3c237038d3ade019939896b312645ac4cf19c7633c2755d45327ad3a3693494449d130b249ca400b859e002a304c53f0c112f3e01f8bce8eaf12343ab4e858ca24852740c49324fd06f610981bc9cff1e549984e57a8b6482a695c5eb1a55113e2e6844e9a170f246854ce1806e3382715c03b08053886112940a8c470b2c3114e1b842a4e326fec48b262537ee10b93529bcb151c9864ddf8baa3b826e3c2711b8d325e0b38c969a0b057c68245a5808216921b7c38d06dd375e1109404937308449c748e184264e2a405c3e911c108ce119880a918708bc461483b8f2e20ea4ccc0d728ad26063cf92f68ab715dc2ad492383e207f4088490f9302243c4cc83891245243e1c5838f121d26064c089b9071a24426eac5cd29f137462ea84ed23d9372e28f845c9b8f176437d92ae9b8717ac2f687829b17087ca174d4b8ab24f1a6a0c1990a6d31b62db85af0c312a16036842489a307ec0f981d882cb006c0b284d095072a14541848d093231b2541ca851506122c5454d2b8c5a175c2e34a85892e12542448a849a2317cc2134cef80d20832675cceb14f6123461b4ceb892e12245394ccb9996125c24a8a7c999729ec24c8c5a992f09641994c9589d6))))) (q (q (q (ReplayFast.packedGroup 6 0x191c322850d0b2e14f44eb82ed0ef2341412d834b2a021dac9b2864d298e2e445cd85c712260b144ae42ed8ef2540451440f98c4e1de4682825b069654043b593650c26255c07c94c72b0903e63b59365121228b417782270c4e057c1a5877926a254043168d0504b6199c3098957192e2bac4db82ed0c6e143453580f90f021dfca638a572abe0a8c32e80db05fa0bec2ef820d03422eac26c85670d524a8c2a2855115ad289e0c3827892130bbc3b593650c261de4313834b1a0a4d44a80825b1812196433c867b0c8e191428689b72392108c4eb8a271212242c47988fd0d52328a176c7810efe0bb4015819f2579189e3138fde936f022c13f42ef8ef226dc68282ef0cb2057c322862d0cae0d2c9a894db176a144a514c909144f531c95649b785de189e33c8c1285df184c3b5936514d226dc10b862d1fbe1de4682825b06964d44169950105de29ac3c789570c9a531cac285c7145a177c2ee8a8d1736299c25a8587276e224c40f8a271452189c1b78acc9453085c16283d1170a4f0c55b4a27a0de448488486a91b9926de309876b26ca0bbc5138fdf0ef2341412d834b2a0229ac534878f12ae18b4a6395850b8e29b42ee8b9b2b0228a44db93c285df184c3b5936512ae18b43c0877f0ef23f7c1a58d0502be4d4464b82ef2a02096c1768d2b0cce09fc045802b033e036ca9f4fdf95d6304e1ab955c976b1de4aa38508971f11d407149b58c6a11b422b46378f021dfc31b8299136a028c1064a2d976a0b2c5c74a29945228b25d4cc05058a2ea2604c6130ed64d949014a638d52152c9f64a27944e298a5c9cfd501de3dda544c2390545297e02e825094af088407c862d076a0a8c3c087730efe0d0ca828299136a028c10691c729da175c1858329281528a66098a28944f46a452f49b7944e28a41c68a5e92db3fa41b84965936e295a07cc6130ef22a2432c896d043603e44b2834b02be325ca0981c30cf64f1a4b2c0f912da086c05f8a891762184c33d93c72aba070c7ef40f992da086c05f80c50ed64d9454486590cae03e45d88613135e2594604867b0c8a55747ef8193005629ec0438b929813057c1a595452a6d25b63098bb11812089c54480f90ed64d944d7896c98132ec43098c08a0db156499b4965920226b41628964935f240c4b382c5135d2e4e8df906d1725507602180c6a8271e043bf95452955289e1c5838f144d11ee2f9847b08453026604954502be05cca874c098722302406341ab8356504a604c08b2a912eaea6c8bab18112ed65c782c517692eae1628baaa38f18b432548f1873e0e0a07cc76b26ca2ec4544865911e250741ab8217238e1e3c056858711321f34ac4958701f1562632c80cd0196257c4b65483842e520aac3c07304fd50762488b9d058a2fda7efc34b0cb2195c3c0877f1fbe09e40438171295523c654486590afa184c60683571512471c5d886130f1e25b4a0e88f12a6308642c3541d9126217c44b887d0cb2195c32a864d12da55742d788fb11e654c40f688fe9513184c5d883571a6e1dac9b289570ef252dcaae804302be50740c1954494db2a2453655858c5a560e32485c6aabf34dc3bc941d2abb09fc13b806313752dee45e8728936f26dc1658b7aaa6f1de464b935101c64dc6aae802aa5c709fc13b808704d5471e3098bb10ed64d94535890912db1de41ab94b704ee34dc04389bb298e471a484c96d1211471e32292ac9fbf1e043bf955f25c609aa7bfcc031e7b0b145d34c15a38e1612609c2c71449304609b84da97833dfc2189110936f26dc5e04c0d99d629ba5d9c15125092ec633c8aea8eeb1b2420781590ee92ebe1cf8fde97370ed45ccc15106252b3656682c915592e463b98779073e0b84a9b8380971f30541648b9497131b1c19c8ff6951f126c6004a5d80ba4dc252bca57151e29724dbc2c916e525b64db82c512d92dee1628b7a951f0b1c5224a8d89362a2e5d282c518012a2652a82c7151d299e5c48b9a949f2a245338a4e94d32a2c5344a8995120b241628c0c95172a341658b9095132e3c1658bae94d329a45454a6794ce0b1c5444b9397e20b145cc4a8d98220b145d84a6b94d62a3460982c517652a3679e8b9294d729ac5464b9185922e42ac0c219295129a652882c714d129ae79e8a6a97130b2c1648b8897e7005401180c68723003c1c84b9b97360b145f953ad876a4eb2a52c7730ef25292abfc0ff2aba4d72abec42f114d55ee09b88a8a787153c9e15579873e0b842cf55778e9253b2abac5dd0c9555ce35b82e5061555763c0877f025e4dd295dc7810efe55744da92baaae308ac06b84a5022155be3ca83d6936b029caae4613811a184a4b5ca1f136a0b1c4b5556d8b7216fc333556b8f220f5aab4c38b158551ce301878d28e553e6a7c8beeaacf17cc215556581ae11fa7fbc7911fed558e0698070aac31dcc14d83812ab9481601992050479557e03589baa83b325ca0e555d8c6e0a62565cb5b09552ad655a8acaaab71764a775559843a030c08555578be6108a90ac1f324295556069816700e145d62d49174aa8f01bc688551383e6544aa7ccc21058e2e5a309c613296e2bae2eb94ee956b2ad457551758b56199a55ac2c71569184e8ba8357017a1964aa886550cae030406182230ee609fc13a867d0c2608dc08982f103fa080ca9183f729f2) (ReplayFast.packedGroup 6 0x122461c51f9814e0dd409981a48e5f1cbc93451e580ca34428c1d1a518b545d621684392279455e2f984771d8534360318266967f544495d82a292d7067c47846b18ba200fc27892db0d611f7e4b587df25412b2e565901109d6400a565c4ef09da436a03cc079021a2a7633d810e821b01e4565822b2296455ca8c956d2a1234348c19175076e50340dc87792a5a29ac286810d244e121c2c48a9d236a2eca54ec64d153a424457f4b0b86722c2a550d3e518fa008494091e4953b2a8454c8a91153a52845494aff8ee61dac32687510b2e1a9c2438b3f169e51cc5988aff058e406259fd40b167d460e2fa9584967f2c9459f9019842219ca686c0791596455c1db90192aa60be41db80791a1a0a8a8abc22b094a48ca565c07904461e04565514b81aa042a8a3c38917c5449e2fa8264917322e464b50fb932e0e244904b918f262e422e2cf8b0b8a49a2581cb0307122a4a87ccb2516820ce45834acb821e3bf490a8aca8ce719cc64b50e585c23fd2796c7931e5a1612686c079242a3bf468682230216035495d50e3a53e2cf2848cb51151b2c9c19c8b088ccf17cc2388666917322e45464fd38ce64caa7ccca93154a3e645514f2f9e5e10f47e94b0f965a2c3c19c8b68a11308641098a969e77430c85d843d1ec13cd679a842f1e75420621e843123052ad655a8c208ce722e43395077813251fa7d4c4eb09be3ea280cc079021d401e11483af07c13fce2758dcc9fbf470483d4f9795f22cac1638b5e9f2709242ea804126e53dc62e892e49ecf17448444f65a02a407c27290189e9b047c2739146864f0c4c193831092a3139493a493392a224ac19c893284cf17d41334ed7a4ce174c2ea90da975f2ebc27884e7224d2ebe88884e9221525ae4b592a095d7401c806900323f2402a4b5c4e909e24352357c68b0d5d24564b590d3122a3d924b5c96b122a10b47b3496ba1c63da248ac4350876433a03cc647037204241db8078821317ac2eb861c80f318b40dc940d0ee61dac3268079175e040408484ab1dae19942388649018646fc48a89851e9a1d4435b86bb0cba25aca05894912622bac4a64f6f9ede482c7b882c715220e245774f71963e0e245514f6f96ce0b1c57d4985929e249c1638932922b1924a0687730ed6507c7a687510d6e1aec3c087790a264e2c43983f71fbe068c32e89851386272c4ce92c512293d36a09925d0ac13cfe79f8f6921d610f48694f3f9e7e10e421f8f649e7f3dbc21d90d8975f088c9cc428baa264f040898b5b2a4501e6316940d03721dcc3b5822b280a1afc3a486b70b2e0a7c06080bd02023b5c252923500f24f9429983f7175e3e2cab6932c80f30a7c3bc8fdf00f21bbc7c592690b8a0d140af935105fe41ea03cc0bd01820a7c025862d01ca1e043b9877f0ed65424ab6866725124704038935d262e049c145940b1ee201e47b68f4d1eca374479f4079a12201e4a74905a80f300d42e680790f7a1ee442387f10802528c7f94f71a1ca436487a91f921e10a2e1458f931f2e3d447c88f431ee23e3c27194ba9f2f10bc7cb8f9b23f23e727c9cf571f563e4c6e88f488517420421b843d229643e4818912d20ee0a2c8535081a1f610c48bf90811ba240fa87dd13520fe40dc8ab90fb21520a2e315828aa853014c75b541fa83e3dbc7b3842f1ec9507ea148437087a433aa09c35b14d5502e5798b25058e2cfaa02c7730ed61d442c49404a46b17cc91a8f8b0ccd5016115939983721e049e0951302262d6c0698d112a4e2cd29c5c51302c2142292ed25d0a254dde4f2849513d14dc64a0894912622434962892ca66f0e245c4532fa2123ddc21e911ea65b4714a0f531ba6363e247c084391f094c6e98d843f087a44ba98dd1350876450a98bc23b26e14c4601f84f124e9424602a8053212130463518c10a617024ca464baf846e2eba871c43121b919b6985866d21b210b4871530ba1a6437421790ea8517026414552bd98022ffc24a8bee83e7150c620410d844604340f99404a4bb1e04439852329494936a858188a40f525421c8433220d46a63c0877f209304c426b4fe9a7ae180c7434fe58c0619d27efc7810efe4c5a769d04909ca40d2763c40f21792bae24a931a837306e432d866501aa023496f94b7095614445754c978f2a0f6a609c5d529ad2ad62478c1693071aec18946738f2a19ca0dcc64703711f7e92e900a8cdb10cc21c90ce83731dac9cc862d0ee6193404683571306199c06b935725be02b476b8487094a52dc2ff8e910bae1aec1db80c306260c2c3a885610276536c29e853b031606e45ff8ac704264dda0dccc13037208643cb938b1d8d06e655a821103721f7c459866d18b5304e64b8bff1826300264bcc9704321e5c9888ec7a40e2b6a64bcad9042206e43ef88b3151a316a336c7950cd9304e9e5930b0ce130269969210976b10c47f24baf8bea171a5d5c79326212e469268580970b0864566c797265d2a363ca866e94d71dac3bc8a578d761c1a514c7950cde255e45c932a92270d0ca808ed282d70d0ca80816b269e534c76341f383e6080c0864909851a23760cb83a50705189e386818d0c4d1cbe1db828d05d23fd231bc0ad0545189e46e872e8c270bcc18842ef8cc61adcac242ed975e0c4a07cc76b0ef2184c9b2862d05de089c484862706964d4407c86590cf6)) (q (ReplayFast.packedGroup 6 0xfca794c6f8bae16a475a8433087e3a5c65b949709f63aa42b6817d030e143c2868d471cba13a43718c6e99bb05f46a34a5b89d2296c2624c8f814200aa3dec17d1a990ff61fe8ebb0f7a4efc66e47bd9b7215cc2b68c8f1b7221b43de8e3901ee0002690c09b0142213a647d5a3093d104e2b9857108250ff61fe8c8f0bae3c9a647cdb90ada15ccad08d6f007e0ff42e483ff107e21a4ad243fdab4235bc6dc803f0ade15b46478f2109da0ff4421888d0aa606c40d98d2105423a4a647d5a11ade36e4ad48f130ae615b4ad5883f10d212743348c8f0ade15ac2b8856d183a307c60d85210aae162c27e91c70f0556b604a844aab5756846b78db92b523c4c01f8c8f07fe1734793856f0ad615c42b68c1d183e306c290858b0a1613f48f89504ab5300fc27383fd1db74bec2624db9ab4235bcad48ebb007e10ec21c842d19ba3c9c76d85ef292e13ec78984e7098a1ed442184030baa36e2ad4d3bf19ba10fc97e8f26ab4f06c42a944c58ade15c408f84c4ab4b12743358e38ab4356849688ebaab4336e40be8cdd2b42568c2b9856d1bbe210424f486b90d61fcaac2c5730ada5612ad1c0f71c71568621f843b1e4e522c75d559f8d220b72acec79f07bd566e26f8dccab331fe4a515597a7ae4eec27c55958f26161241dc219107530366068c1f0922305aac9c24505814d7e31f935eab23196c7944c77815631daac7c1610fae4b7aa62c06f2b1d467e308860b0b8d42a63d386590b2e07d424150a7a33e09aa7add0a7215210dc7ad4f539ea641e4a62558f8bf6109a7a9cf571ea210bc7a9558d8b6616ac30f54618ba651829ecc18d27b20dc2ac5c69f0d361e0aac4c6d10f061a7c284508789d61394843558798fa04a406c91dcab0b377c420849cab07139c53a5581983230c42078c3ea36f1e143868371236e1cb2420c86b108155fe34a86930f0509be13792ae835708543c881ab07b54c060a68155259d033e0679300aadb088c04480c122952bf698f829f15f9557e2eb861898131e5410c849518114e7e36686cb0b8d1f4624c8795110e1f449cf52c78c82560a95cc7990d764b1a1aac7a506aa4ae2aaec7a125a61b2c3598706a7c308549f0555384561eac90c554986b60d5c3105547869e489a9f0d3e101f95516367919c992f0b2c64b553f89461964a9bc7a70d0d54ae1aa83deaa1f1e4ca8755278c2e09faa8fc6e52a331d8433a550f842e126c2c3450783b2134e05680968103141c036842880ff134c29d40018102000403f4afd81aa189251fd4e915fa28fc1628b2eaa17108caab95098bee1e0aa82cdc30c315016a028620a23317c413a4bc197824462a74d4e905960b1c51754e995e20b2451a54df9a620b043329556a333137c2759198a9b3514c01592cf00c60b025b5cb3114820b2c5b542c3846e0b0aa69c08729bd531e10a83d8a9770ed40a881de9f1b180c3288f8d2885201e32882b5100e3f963c68fe4a92b151425c9196a8e7193c3c686030cea22c445b887d28e552360af8188827f00f409f547fa07645e4276914e85d71704175547390ca07b2175c5c305d600aaa1fc69709a9504e86990e909da4022a02c2750be218629dcc5b50c314ede30186eca73316e4a9553738b6a548a565cacb21ae43dc278900ca6d313b486a534f86260c2434c82f2a647023c02f806509053e367c68674a46b10a4034884ea1e3019404750e1a1ae10f47b650b9a1e24364273900ea117435c87784e720193b860fa81fd01863b849d681552871401e31c84569fd31e3424a8fe89f331e447b7c2191811111e22387c49e53185c6b0c7a10d0d051e2ea8d60828303bca1f8076800b051c00281409ba717bc30e4aa3845e014c6e9823c95232a4455182c7152d2cfe2f5922a952b0e2c54a4b1797723b842b44aff836206d48004aa1a6463f3a535cb1915320e2459247c1952e2ccc1c68b168b8b13c47c9430da1ea438421790d6837347043eb40b584460544a1b81d680f301e459f8107090e191c91a81b9076e04245358223200e1de40be85c51a1a489c05a85892122077c59a864d15fe3e6205ad2350ef201e40dc85c51a1a489c0848a6b200e424459f864709561984230923500f206e42e28d0d04461e043bf810302e608340be83b7020e2a2404192bb0c9202248e48641021229ac80387730ed6193407280b525d22614a1b85c70d6e1d44186853d05d22d347b7908916624edc59740b5a81642e47ff8fc3211642f40d78f290f8202d22e2c2230f021dfc03c8b3f020605cc106817d076e041c54486470c9206e491a87730ef219945df84ab2aa6077c28686b705de2a840128029034a54e414685c4a40f5254903910f085a445a916c53f245925ae149896aa65b1c549dc51d78f3e475a995c6d329a54c5e329936882cb1b440b252e58da6547a7cfc71b1f3d4a9636c934ea54317ec95244678ae6119a59fc07902fa48d40dc83b7021229ac3b5877925ca0c4c950823b262e0bbc1118079010608ecabf8089076e2cfc08882e728714c5e1fb83f327154ba686190bb085e42f22fac5f525d14b9692e92db82fa4a7a95dc4711a214a86184874b061d042633c8108a53f1d3c3a48312a4cf0b1c57a525d8456165a91ac18700f146968d28a9aa46730045f2838915b5469658d8389164d284e5068a13097228128c1d183234a) (q (ReplayFast.packedGroup 6 0x35bc2b6845707fa121c261849d0e4e15cc2b68c370ade315422a89e51ade115c1fa809107fa15ac24384fb099e14b42668c430cba341c27584831ac6322c68a81f501ae48ec9e28cd2893b15cc2b68c370ade31544f2879f09f6133c2668c43093a341c27580491ac51e7e2b68727988613942758f06898735bc22b83f501220ff42438eaf0e4e340426185730ada30dc2b78c5513ca13ec26784cd18861274683886c8e4f121c1fe809107ea115c6b785730ada30dc2b78c5508a61c9c1fe829d1b1e384c6fc85d301ea47ba393cc871d5e15b44f28c0d0ae630dc2b78c550ad639ec3938c5f0e2a1d448f8876b0f3e316c5ff886b1a0206d456c8d41235e2032435c5730ada30dc14f8e1326060b1c5d144c39d521384261886f1176363c43585d309c21c9c3574d6f8ada15c46268d6f1b3536e611385969b3715c461f4d6f9a1e115c1fa800301220ff42b7856b0ae2121c6348d6f13ba312c6288c1b08a61e8c37a859724ba07dc53b8499189e19648cf87190f0535be24386a9044e165c3ce8c529a1f15cc2b88c329a0f13c42778eae99d73b542168eb498d33c6427584ef1d6a07846b4445788ae15bc2b88cc118d2312a660c5710ada3132634c45707fa155c2b88c3f18a61aa442bc51118a1115e00180910ade15ac2b684870c62215c6348ceb08ae117400880a523923ad46438d070906330461e4d078ade15ac2b6876b0ee61964a82850b18a933ae42b8ce38c6233a2634c8570c62338c6348ce981521172671c8570ade15b4660c58d18a931a642b863108ae31a427d8487198208243c08482998331a427f86310ad608340528dca98d3215c31883fd0ade115c63484e5188131a62b7856b191230f4764842d183930f62818479041930ee2b9856f18d1215e286885694b710ec66c485790ae11541fe8091000618c461d85250a3e0fd42b5856d10d213c42728d5d1e1a32244f28cc103a201242b480c701ca30f43cd8a5a99830fd42b689e5181a32242b584871a1e330432c8e290f0603d43cd8a7b0ad2337606b9270998315b44f28c890ad630f460f804508763332649cccb183d215e42b83fc9877143461d4c6fa6ee272a61ec3f5181a471428485ef08ee477c30c4c3b9876149c28f8631000602441fe84051d6a3aa42748d4710ae321c1fa856d0a1e05e40be8873196e11e49c58e97181a10d44e54c3b8a1a21a2606c5ed0da2171a52dc6590ad615b46e187830da214042e38999120121a62b68c4290af15cc2b68c370aae142c6188c3d0d5230ea425c56f0ada3152420cceb1819172627d851f1b9616ec26a44a1822e51d224ec65d08fa120c05080df0055112e31786310a650fee31885c68007000c0488404800731bc2e483fd00061284318844b008200ec2e585730ada35f4674866b093a21a441f83fb1b721394a4d8da688970ff42e585730ada21041ff883d107e1ebc4348413093a19ac2b88e1914b638a2001c5cb0ae615b4425829f00060ffc41e883f109221a4228849d0cd637c2001c5730ade15b40018041089635f442b866b10d21272425c5cb109a15cc2b78cc107fe23248f983fb000613942258d0f10ae324c4258412998315cc2b6883f10d212743358cf4909b00ec24f885507fd12866cd8e1f0cd612847c984f11099324e6718d07192616d4a4e484d998205f46a844518ae615bc04c862b08a117266378d8f109a32dca518d8f00660ff42b887ef0f5e104c74b85c91d52296e27d8c1a8b931fdc3dd87ef10de15bc2b8868b099600242e4807a909b363c63783fd14b63aa46b7884c94b70ff452d8cdc98df02441fe8439086610fc2028e97196e363c6b78ea918de13a466e4d6fa93a13ec2da85fb09b24a0c9408dcf1c82351c08b803d0ffa0c5c0c38e5c98df130c43b87f919ba229601e8890894315cc2b684a08123177c048486b854239ea2e4c0f71c25024604883fd18de363c2eb85c91d6a15cc2b68e130cd61274435823e90db01246a344a181ee1284acc886c909b3a5c2f284130f5e229473a8e1281230ff4048884d18de17246dc883d0f5e104c6b74db99bbe0fec2758dac9adf31bc6b78d952b0a19ac70c4d6f8b9231bc6b78e09210e36e46d34e0980825614420866b1c5135be27d85711835213604883fd18de16b42e48d6f109a00ec42083ff107a1ebc4248413093e369c6ca8d9b0a3e13ec26a484d87fa31bc2e4884d09ca36e626187b510860fea426c3fd18de02446b78ce90b5a16ac2e485730ade369ca4d8d9b1b723654209884d0f5e216441e844b00060ffa6dcc57128da13ec69384f1187d35be1fe8c6f0b92535a24fc5730ade56b2048c3fd0122175c24f4ce39a1e338ca368d06893f31bc2e48cd91ade3c64275849f01ee38d26b7c5c918de00d44208f0d0b5a36e49488d6909e235ba6dcc5730ade147c77488c9107a212422580950132346e68d829f1c1102461fe8c6f012135be2b78c2c8123175c6b78ddf107a1ebc42387f90ae615c44618d690122014403284151da902462e4804110823c340968045191a377c41e88490b6216bc2b9856f0ad600ac048844b1dd202a405291f4908313944204d6f8bae36ca420c40125f6130e2b785710d16130a24fc5730ada127c42083fa98df16a42eb8c6f087610e42168cd91daa525c27d8f0d0ae21a2c2b784e5098621dc3ed817d1ad2) (ReplayFast.packedGroup 6 0x153c10993ec90e3543c9098c9690d70664110855903b521a62a288e28a3b151c28e4857910a21ea425c3cd0cc61e0a406d2ad0d0d1c9e109932088ef17bc211400388ee14342b88573000630ca2cac1a11019149e0218c8e8a0b3a2c73d84ed1a8511de2b9856d000630da141d3db0e5902063d0879b0d81000e00180810df21654141876b0ae215b42438c4d08ee13ec24180d70a0a1b043cd8c928a0b15c42b68595189a11dc27d80030bc221c223bc56d0b2a121c00180810ed21d9c3b582830a0a15c46268c4313ca279c3b7852710b2114c0b084791b7e107460f85c70bb211dc0c187d710e6332c0cc81a30f362f4c5f145958a0a02042c585950f3a1e9c3d182830ece000c28686c10bb215c46288c4f187e1c9c52d81991a82533442b47278ae2314c2a88f190c06306a2b5c22907b9141642584578ade15c42868c4a8507115c00186a701021a6428287a30f3a1eac28687690ec615bc0f287590ae231cc6058c710ad60a0c2b8856f18160cdc19c935117a115ae2b78571070e0e3c1c58ae713662faa22bc56d08ae14162b580810ece000c34b85052876350429b81fb03fa1dbc2b68c4317c61be46df8c1f0e4e1e6c5e947278b8617042d685b50c32332c3eb84768ad702043b380030d2e14146a087a30f3a1eac28687630ae230fc6298c5115aa2fec43692e5179114162b8856d0a0a31342c580808a4f11f4393884e8a0b020400186970ed61d9c3b4856b090e2164393884f0a4e1d043b7858b0a0a15a242cc0910905141610d8c3c81031414040886890af0ed40ed45058a1a366c040c487141236e42828a09010215bc2b88557189514162b885050102314a282ca090102121c2828dd714b6000c42b86dd10d61b0434986970d2a1a244eb856f0ad615c442c8783005a32246408125099621dc40982dd05be0c5c1c68c8306063212436c3392a35216632c80810ae21e0400188570dba21ac36086950ad654146df8c1b10da2162435c0030bb217842d480810ae2306c23b949710d5296e2b88ad4943b068c390838090af215c504c0811981215e040857110ad1e7e2f794968a0b15bc3cf80818102282223bcae914b63ad2040c50d08ee121c0408a1d0a0a11f422983f50daa08242b580032afe000c2b68dbf13ca171c438c5d910e114163b885050e4d287610482030ad6121c3c18a1d07e61074001856d13ca17742614a1d8a1214ac23e487190d6307a23bc08101ae143432c856d192502062868a09090e21c4001856b0ada2b8c1f984fb0a02107c040884f08aa307c4f28dbf08ee1bec50e8c872afe0fea50ec56b08723c3464684df0f06149478c44778ada10245f180031b7e279460f8c5d08ee2f4c0cc821b26f621cc50e8c7a97a715b462f8ad90ad215441c68f071d5e3a2c27383071ac511de2b6840917c615ac0f287150ab61e0c56c83c70796321c5ff8bcb08724cda040ca090a1a2b8c27d856d090e1dcc32c84771706322c0408c1e95d310e421f8cb695c7000c2b6848708fe120c60f8dbf10da1bec4354a878b62170c3604a1d9912139c6434a098a1a212a4e5c5d90d8121c6330841d090521b6001865908ee556c435cceb087210cc74b485980061a5c34c868910b210e44388e4110d621b2438c5ad080921b62b785711d3a3aa468081250996474c24f486b8ade15c414f804b1d3a3aa46fc81250996474c22848598ade15c47748e551e1a0494265887110b2114424f8d1a87f70fd42ee83fa901b0674015472783fa11e429d471da76a0f5a267c40b021d000e2b680030e4e115e2b78c5487fb11f423f87790123080c284400395c6115c393800307fa19641fb80910ada3304637880c87fb15c42b6848708fa13ec626400380062b8c3938457012215b42438cc1099e0fcc1fe884f0e3a07f450e84cd8e2a14ea1fec7270ada307c22b87731706121c5718c8b0cb21c9c040c56900f2332a001cae310da1c9c22b809103ca15c42b68487010230340018a0b1412144c6178bed06b60ff43bc87730cc2196432e8b830a7631d43528ae903f607f424c82d308fe2a1ca789497027641ea1fec84f08fa07f406f853b08521dc43b385ef0e0d000e22b8081090e02443938ae30ada133c1f9886b01221c9c4368ae307fa121c001845718d202043b98b831b89020624383fd0122000c22b872710da2b8c63487250ada0fdc04084fb099a11f4ab286590cba272c4808499142d02062b8856d090e30bc040847d2aca1964543849918e902062b685710a26136494d8bd306b634c404085ef1caa39cc18b8de88103144c1ad949d01022ecc2b44c6983ca15c42b6933318d2322c1fb8d0709f634c42f78a090a262fb4a4e808109861bd41ad9547176614e494c8bd315d204ec2a894f11cde0c5c6f14d0788fa11fc3b993d2991714cc29a877327b930360d1936695c715cc2b68727186d22ee2b9856d186d21b6393886890d7279438e480d899a1972393c5110a1a0ff42b88727101a155c6288c530d5230fa406c56f0f3f15c462547278a1a15bc2b88c4b08ae121c39393df15c51c9e2868d0e8e3b11f442784fb083a07f4261853a899f529423e44c38e321c742e3449d8cb2213a22bcd6f0a1a115c00183fd0ada127478c84c31d6a13ac62144c388ae000c24e8f1901220ff42b68c43239213bc0268d68893b0244202809107ea)))) (q (q (ReplayFast.packedGroup 6 0xca49c64d1b8c5a18cc9934d15a7ce554468a4d1783ea1dac8ee4d1582520af2687c69709b51ae635986b90b8d34368dc82c09a034f9c0944cff85962caa545ca8b14f933ae01d83fe99cf4e5c1214cb586a632d2670c7a11019335601d80f5297d33460fa82c0996b0eaca2049d793ae0c22649c03f07fd32461d6926e991f035c068845a990f0fcc11b85fb190e46e21fdc69707f528c651a83391461322e2ee89d699131da43bc8686990f4cac2e34c858cb2559a641c0d50581320606b8659094e213a63dc0cd1bfa4fbca874c758c062cba639c15f25b131c6973800498df1bcc2894c698c72149422e4c5188d65312625c611273d30f62da85ad0c31203e407846b2392003c0088deb084d30d634594609867094c1604c2f8df61f7a605c6cf2a8d2b862a68ae097db1b149db435d86ba51025f5c659083e120a5e9c7a52a552f4628694969793175c340864a975f13ac7154b738af24e825b8c5b50b5a187a57fd39d05e52bde2d6864a95e30b2c2498fd28e5f19243974aef8d16047ca404ae78f1a20cc41a88c7116654643764abb83f60e0255bc7a907bd2ab638d94e6955708a4a114a538f5247aa524c2c90ca21e4ca87849b1d0d291e29084d4945f2ebc7b24a09982222a2401c9a1133e00aa3f4c1252b3d1f0e3bc8d0d06651b7e318845c8c5344d489784332259119e245864f10c1111630786150b8d002e0058ce687db1dc428443bd964e0b7e9338b4e85af16e42d88618859b17347b340b1807209043e180b0858716fc2d8864a851316cc2d58618850b08e4161424f879a1e9c32d878284970f2c0b19375047b1b3c198423185c60cb20bdd3a703ad03ce25193c680b30e345ea4007800e38441e483cd00b21b7c319829f053233fc0798d8d007200b411e87ef0fee1f643e3824b1c7e08c40bd8cb500a60502123c5e70c0d08c61e683c90dbe52b474d809507da0e1c016823103ee0f2c1e38d45226e06bc08e80b10f5a0b141238aba84970f241e5948f05f20bdc7538eb919c23512079c3c9079a384402c86df0c660a64010829f19fe001c1c383cb269e38446c68039047a1fdc3e383c9079a1b7ca568e9b012a02cc70880ef29d50166708802d1b1a001c12283c9079a0f1c02c8df7295a18cc14f8e9b053233fc1f68095049603cc72d83d128de2bc2125c039070e0f240fb83cd078e351489b81af047a2ab4555838b049e2ae41658647156d03ce67f8039005a0bdc71f80f3047a09343f780090ff6092a079ccff007208f43f787fb022a0a1407983050d1a3ae2142c02d00720b54551817b1969093e3f988090fee1f1c1668389016103ce67f8e11005a0f2410481f7079a2bbc16f8009193a3acc1398cb5021603bc5234059805a36341c383c907960f3414082a3015a0b3c04b8e3f06ce2dc418b8e5b060a3ae42e9868d047e1fbc40081150fd20a12003ce11005a39e414e8df70dbe001c65a8053054233fc64883971b19001e7088e79000e0a7436f8df7054233fc6c6824f00723a6c11988010fde08f2003c02d048a001c02bc35704ed001e73c82d71c2200b47598e79053a1b7c6fb80571d3608cc401880123a21fbc6c680071121015e66880ad1c2200b475985e7190e0f2410483bd03ee0f2c1e683c7088a52bc6fb86df15de2bb45788d8d083200e444883970fde1fdc3f8805d00b2015c40087c70f623a54144862901e6039408880b1090e11ac108818d08ce2bda079caf1147e28bca74864701e6181458083390f22521cab5424fa95e02b46c6803919a200b410481f7079a384436f824f00ba3a548a68a0908d6396c750811104e603d4517424f9bee00b436f824e941352bc36f83cb079a45342f7806508d610a47508a0914920f4473c82d701ea291419c850f14a5292601683cb079a0f1c5b98a49062e03d41678e3e941328248a6846b15c708240fb8111015a05f404b4a09a29a1e04104884f094e02343dfc5d71ba51b7e01682a71bed18ee37d93188b370d1491344bb8ca6528222ccaff1f6606cc7e2441195a631242a78c42801b00346d743ef8af215ec23b400d801a0fbc0258eb087df0fbc5738cd487df00342ba857b1e362824609400d882233542bb857b08b23ac40068f0f1dc900362088cd508b23ac400685d328ce3c8a006cd17012a104466a84591d62347476883eb007208bc12087f70c76166c006805d09760fbca2e87c48c77517402d44bb8b3651d222cc41119aa345c01c85d504821fdc4228e2b0aea1dec2bd84591e4638ec78484e700b6453437d938a88b313c427284bb1ac9104668b8039045e15e42bb84110dbe3c8c2e987bf1dca18ec702809304821fbc3fb884508b23ac41f48ae308021eb4272811709ae3c22574d3cf11911efe36f8f230ba6345c04a83ed082200e4117824115ce1fbc75887ad0b363594a45805a8dbf345c01c822f1c6203bc36f8ed107d64d4c3e285d91b323b9404a8ae71d6202cc20887bf0f5a166c0f08d648dbf1b7c7588ae78baa2b8ca6b46df8bc21b7a208c5790af6014c02a841095c715e42bd843d08621f1423b8ed0941315ec77c8c35085a10ec3e28ed1229a335245fc4e51c5622fc357459b823e04747288f0b1e110e5e049824f872e166c2cc824f05110e5e12083970fde168440082889367173ca51939715650e5e1cb8240910b4a8407094c490f7) (ReplayFast.packedGroup 6 0x27b41f983f71d72276c4f389eb207a278c47b922d0ada14fc387923f18f2277a787c6c712ed3ae675c89d50ae60f841e089ed07e60fdc4ed89e713d640f44f1922d0a7e123c38789df279631e6454889318f225da75cc3f307ee484c3bc938a9d2b3ae41fa83f70a762ee42994a1b87e20fcc1fb954f1e1e05f47d38e95087a10c450d4f9d9f223e742178faaa66f01e46415321895a481a98cc489092a27f2909c3f307ea484a98bc78d1f194bee2179002941f0fcc1fb86c5141d47d61fa83f70fda515438591f4a5cf0b1447b52d9873e0b8418452d78d4e49ba96ac08d296d0896750822507ba0eac7505297811a507a948c339134149c6046907aa4df0d5c5cd4fb187e60fdc36286c71f610e861d09378940f15c42b78a06a3bf033406591de8a371e3c1f983f70dd2146c507c6c7141d2dee5bd889495e3193c578526792ce0b1c50c523b8fba167290ed057182642ea909c0d7090948261df89a0a3eb28446068992a3df1e541638674a3d7193c32891df93f23c4c4b34f2d891e193c7964ecd8596268261ac0391869063e108818f03752086410836e918308043c142db8082175416d92d49027174434687e91026230476651d38d9e0cba55bc3ab156d47467e2850d2355132e2b8856f0995471636e8286a2ff30342b351618d5a3a821cbc039072d06f63c481bca2a70e1c1e88ea10f4b1e941ef5087928a103c49f4abb85c20cbc1968771157540f6328864f12ba3c4c4ea4a5f8bd2297a81dc34b04a609d2507c97f1152283a266c3f507ee133280ec3f307ea3aea7f6c3f307ea1964251847c9fa71294ab24fc58aae3d9a750c029003e009400b8802934332d44d049478ada15c42b98ea113f124be4978c0d128d27261fa83f7130e30344e44fb192f622a45054f7b915225da2bfc78f0afd0ebe1d787a98f524b5a510c7a92439286e1f883f307ee45fc8a984df22f50f861f08a1b0f2628821f0c78d0f1e28621d9c21f07660f827b3c3f507ee336a7b2c64f17553c9e7f68fad01de43da791c5591d353c861c6944e9e2719947894f1b881e1d5c9ad4f1387e60fd407084849da323ac16289269d4f276c48d8ed11d4d3c3e1f883f71e12458427490349d4f3a6c0a88e7b03fa3b947534f0987e60fdc784842f22f2139c81e4f09a32a139c8264ed18c8e143c7684ef9a25210f47bd4ee587e60fd432c84849da317042d786c107e60fdc454802904360544309c1db032e184a75dc65908f93ae63b8938a9d67276c079891a9d4f0fc41f983f713c627544ef84b9081e51fa079c0f313aa26fc7538eb18a1a277a753ce9b13c60fc41f983f70972103c8bc914f09da054481d4ea18a1a27d274dc19927d13a561f883f322ce3e44749c43722a13a2e179830a9d0f03847d84e7b843605440ed423d85c208f245fc5d1117d37963858de50f0a1aa444194fc9cf3064c0a681da9ceb1a7c26a4e6f80964b440ec4b2d965a2d326b7d1b927cd0db6449881f06d9344610d9406990f22148ee4c738436530a414c55115b110ae1c58a628103020403283f308564f9c0709303046e34c42fd91b918e60d241a28d6f011e01141488c87053a1774193442b810234740328d79084e53146888e51057a07f40fa80d510520d142154829851a0f3498780450a1e004c2da85a905e6061c1848829061d35166a28b4e9cb7332c59a4d6f879a088c0448873030e029c6b793509ca34f9c68882c09c7f1d1439d878292db17746a14703871a25b21bdc20d06520dec381823c9c63407488784e7224938462358c7c9bef562c26d4deb964a0b145794081996a02046cdcd9b1471371634385ef256d2d9e6e281d6947b28f45b34de386920cca6e2c19729952cb654d944516a52ca61708334869317dc36c949685bf0d249554081996a0ef416f8d1d00ca0fcc6d780810206129c9cc8d79084e17dc59383c70f524b5c3c1873d02c20224111878310e61f5c92b8de3241102066d782df044637ac1f9868727021dbc04080d7190204440508321133e06e2040cdeb05be371403284270b6a16a46bc8daf0d0e1e6c3d3938102fa13ec2058081165a2cc45998b2516562ca4354848922be411c273918c85bf37ac6fb82df1b5e381625495369bef0f3c6fb83bd1bd610346d78687090e129c5a682190f2e2d1457a9297262d37de1e783bd044637146fb8e052732035c25381109c0b061c1f9808904464a846e28df70d060444a1c879b0ed2489c03282230222035c21385a9081635e40b28dc502fa13ec3608e051c1328bc5a34e05879e42426fbc0ff0f361dbc04482231a3a01941f98df719024e646bc842702c221cc2d485b52a8600ac0938133030e37f6360830e9bef03fc3b783f301420c8415081b902fa061ca9d41b9811206e26f5cdc507e618842f7914d2b1a36bca4b861f01ae320425385b123761dbc6f5958f242d37ae06b8dd7844604426e9c54f04264cfa6e2cdd71ba6129c6e24de390e61e0c0cf92569ba7375c3d08daf1ba61a1a6ebc6ad0779374e2f7850f292d37162878d7886e70ddc1b982a29b5f19648f24afb929a24941638930947b28f41648afa8c5b18b431787829b372c9c1628af49b1b550ca554d6f826600aa668ccd107c535962d494f69a8b2c9c1658a3888574f9c952956708560b042fb93889a8749a42e3863323b935061da81de8653)) (q (ReplayFast.packedGroup 6 0x47440f689db13aa277c47b8f131fda25744f58c6d137e0b243c686031f1a458c2758589232903ce07981ed8e4e276a079c9bf01e6103c4ef40f388c20a0c7e28a0713da0fcc1fa83f722da3b142c4917913b6228c2a3851903da03ca141c9f10506276c2a288a28507146c1cc85c10b5e1b041fe89db13da1aa414187dd0b3a220c2bf84650f0a15cc1f983f70e5a234c41687ec8fbb3c742c48efe8aff0fcc8c0858922ed0a0e4ed89ed0d521e1414188830ae607c41fa83f7132648247d88c0d14221c2c39688d911a6231c8fa94e30ca60cdc4b389a1067225ec4a582e104a64aaa28dc28313ce2684286838f13b627b4354851b0b121f7228dc9db0b8216bc36081f107e20fcc1fb8eb3232e31b4aa7886487331c2c451428387e60fdc14188a90afa144a141c9ed07fa276c141854b0afe225c46381f1073225c4363929129c50e664f683fd13b60a0c2a5857f112e231c4bb86c729c60cdc19c8ea107325102141c86913da0ff44ed83f707ea07c44cd8c0d142a14fc2bf8897118e146c2be83f311420a0c4bf48a186723a844aa839906b921a64f6886913b5220e4ed89ed10d2220c4f389f11142228e0f883f507ee262c60689e2914327b41fe89db0a9615fc44b88c70f1e220c28a85c10b5e1b044f683f107e60fdc9c586c3137e157c37285ff2a9d220e4ed85c10b5e1b044f683f107e626fc44189f113aa1aa47f68c6d1945220e4df89db0b8216bc36081f113da0fc41f983f507ee262c4f889d5181a1aa47f689e318da15142c4954e8fbb276c4f6886913b60ff42e085af0d820fdc8c687278fba46aa1fec9db110624cc2438727114617042d786c11142118c216896f07e60fd41fb851307fa27024b7c5c10b5e1b040f883f70a1a25bc4e889c9292a271a4b7c9ed0d522742450c3f307ee228427584e522f122861f983f71301220e39388a3090e17042d786c107e60fd41fb88a1110625bc11085970ed611f44ea8463130345f426f918092df279c45089f111063a6c39388a3090e17042d786c107e20fcc1fa83f70a964604951919708c604ec4b7901d2aca0ff4509849b11ed22863ee88a092df0fcc4e0842d087641040be8fa091431c9c2e085af0d8227b44f8855f13c61aa445084b91d6122861f983f7114245f2393c1f107ea0fdc39389ed10d2121c2e085af0d820fc41f983f507ee49e48b289e3097227541fe89de926707c41fa83f722fe262a451c5c10b5e1b044f683f107ea228c4349158914717042d786c107ea220c1f9916f114310b44df488393da21a635489f090cb271c25c89c88fbb07c41fa83f70e4f30344c5459d87ea46142c49186899b1b1c19c86e88753065c1d48e7a88570fc41fb90f721de139486b43e382fe0c2a141c8a90a2507c64f683e30f0a1c341f983f7085607c479189db13c61aa42a282831152277c434888311a61ca2141c9db07c610ac0f889ed1e46278c4bb86c705063ac20f8c1f1123510ae4f383e313da276c4d083d78e1a0864215428398f2215c43441f183e227b41f0828307c61c341c689e313b60f5c6f28eb087c707c44f8428383e20a0c38689f087c327c42a889da85070f8c0f889ed07e60fd41fb84cd07c21b0c3b887790a7614cc0fe853d050612142c489230b3a07c44f689f113b627544f587850d5215cc81e94fe899b0fd41fb87670b1614ca1f0c3e303e20f044f683f307ea0fdc26693e90a7614f43b982830456484c1f089f113b627543c286a90ae646dc3968281117a4c9c4ae86530e4e228c4548f0e8b3b02b490983c115fa0a849258ea10f2208442ce93450fc2283c4ff896f0ae6194c45042838a7a06342e085af03e21b044f683f107e60fdc4f889db11ee1e141c686a90e5a083c46c82832932231c09d850d0fbe277c2c480f50d8a457c8bb89bf085e1b92266c1a70b8216bc0f886c113da00941f8801707ee133406387dd13e2276c47b85510d523c9c0be92a28fbb0fcc1fb81fb0a1207fc2bb87dc899b0fcc1fb81fb0a1207fc2bb84cd0fbb14f429487830c9a1c9e0f889ed13e2276c4ef87850d5215c4aa0455b811a187a266c3e30b8216bc0f886c1288e31b44f889db137e154450d43e383e20fcc1fb8e9487c30e1c1c483e31d410f5e4f689e713e2276c1098a6283e337ec43283e11ece14f4266818b07ee156c7e289ed03e202b47bd8ea10f2208441c4859d0fd61c9c3ee894b106226041eb8107067225ec81d94b70d02499a0f8c86507c213340fe81f11ece3f142e083f107e60fdc085938b0a2602340c3817d0ed222a44a19219126653745174dfb87c20fdc2ad891a930302349e0486587c20fdc2ad891b07c23d9c29e8fc513ce23dc4c08ea1071237ec7d5451d876e0c4a1f0c3c113da0f844f1856f0e1e147491681ed247e276c2a383f307ee26fc28689df0972103c2c4917883db121c25489eb137e40f475c888110ca07b4758523fa45a118428e83e101e7276c48d855d01e612ba916c51d090e278c387856f07c20f044f683f307ee47444ea8f131fda25744f589bf11ee1944164878d0c0620b48ec51d1894a275228ec51d1f57191c4f5451d93b60f8499c891b07c2278c4f6870f0ade0f0428e8eb89ef7009400b940d018d3ae63c683f307ee40f4450882d8d8a1b1c7bd89de8a3b20b48e8851c87c3191c1f04c79897213da1f0c3e10782) (q (ReplayFast.packedGroup 6 0x5642078c0d086a084c4fe89970b023c4c0c6889312d209ac14c87b7212e0ab4852459d81e60f4c30b89cf0df60d640f383f107ee1674517817d0ca7079c1f883f317821394215459d81e60f4c30b8a0489f34d1c0fe88e689131c9c25644418a22273211ec1e701e60fc41f98bd90e0a3dcc11e8f7487a7007c00b85b704d2253c495848911d624dc1e98487091a407449f43d381e60f4c393844112950f4e49b80f30a1e1c9c356894512963a8478d83d3127d12269618927126e0fcc4cc893f0ca603cc2878511128a54a44a544478ca654a2220d16107c3079c1bd43d387ea3c4c6408ed086f71e5c7b7436d83ce0fc41f991070876444a1a7cf75085e3df2194c431087a445a11ec42d1eed005e4d083d301e614441f089cd138a005c079834f02be268411e8bb3130e245c1c48440802f03cc1f089c50a2227341fb8c0b06524b3432d86cf069e4a6c0af89a1048a0b4c1e581e7003e0fc400b818302fa023c517931f01aa1bec223837b06d90f860798c0b06524b34288834f2536057c12283f70796079c00f83f1002e122427c8183011e03544ed8a2f0df6111c17e86bb041a2ee475383e11e12443227cc48901e6302c19492cd0a220d3c0af89a120f64a1478980f303ce0fc41f983f7047a13e451786fb264113e60f3859c891303cc6058329259a3c4c288834f2536057c4d083f307ee22a40f383f102fa13e411e82ff178212242ceca0313e624744c783892729122621584e5091113e6079834f02fa057c5d9448983ce0fc41f99087220d0ca6079929b069e1b3c2bf82ff01e60d3c0af9271137e079c1f983f101e6185c1a79207090e1b3c94d8c0b13420f3c288954525d226bc3cb9531112a22f48f68387043209142bf84470d4e1e841e5827f00e6060c19482a3091202b4323867b034e12b43c18ea71dca1c2429e80c9182a1ca4485432981e61b3c1e5801f004a16f414c837706522e3c3c14489804a005c06382a287a7273c1e980f3069e0fcc1fb88a90912079c07983f107e60fdc0be8a05142628bc88a910b0df610bc892448981e60fd41fb8c0d132e144450c8489070e0e2c1c48a2325722482244c1e707e60fd48f6920b090e4c6429e8d068883079c4d543d382be03cc1a781e70a2228645028bb307a626ac490442b83ce0fc41f983f7222a442c2188f7887a7057c079834f047a2ecc87d43998d9231e20f3c42b07a603cc1fb850f1342079c4df83f107e60fd43cb84410912507c1cc89150bfe121ca988899116613e490980d72ab2193433a8a051426248460692c5132d13e60f389bf07e20fcc244891507a603cc27ac511096912262208f1307a603cc0f385af07e216dc1fb817d091217fc30e86fb011a1f7c50288fd14922582244c489011a24ea244c9bf01e614440f383f107e619b41e984b4888326843cb83d301e6144428781e7137e0fc41f993192a6222644598441141a27d432786750bfe19b4a0f8945011a12ca220c0f303ce26fc1f883f307ee11044f98489122a19b40be8c2e89130f4c7a780f28883079c4df83d3263203cc28883f3081e12ac86e43d381e614441fb850f03ce26fc1f883f307a6407448a866d02fa1bec3ef8a0313e62804207848921b90f4e24383d301e614442568f13134210ac3cb953111321f344d081e7137e03cc1f883f311ee25744438073283e185c49d442b81e614444f343d381e614444f383d3090e03cc4d081e7137e0fc41f98219159a0e1c22080c3020e507c37d894301e6144421586470ad110ae0f389bf1d4e15342154441890e079c4df83f107e6110422cc681283d11064d087972a62225c429821903ce2b341c383f3133203cc1fb850f137e0fc4039817d08b217fc37d87df13e61104500445981e6144422c8647162d11660f389bf07e20fcc18684591d4d0f4e079861703ce26fc1f883f3252d0e660f389bf07e20fcc1fb8f6b21be10c486a4225811a3c4c4d241e7866e08942ce89bf0732206c789894707aa0f4c19b80f322a60fd41fb893f0a1e144424680cd210e25144a589430eae3c6c2c3892b11261b3c42f84690ec21d7427c84f503ce12e49ea892e8b3b167447b439987321c9e28880f28733206c789859d07aa0f4c4df80f30732468c3938ecd13fa143caa287dc8e4f3c4c4df91a301e623ec48189070a1e55149eb88ff0e4e23ba1ccc81b1e2616741cc80f290372574973859d8b3a24ea3eec97d14324ebc5064727a7764d6a2cec08d079e03cc2ce94b70c2e46822cec0f30a220cdc78980d525be549c255410da69204348e3436d930e4c7c140836d0c8e27421b6c21928ae0e2c1b6457f8f42185c383455b853a0c2a28dc3f307ea121c24584952aca27e20f8c65103e114663cc8a5688cb206c3f843fd8ee61d421d4c43d21550e6632d84ad1e510ad61f983f51fa50a0e16280ce83e3091415a41ed8f12160a079c28303e203cc4c583a9127605441ab929e81e7246c07981f113da0fcc1fa83f7131626fc606856103da22a40b089770a121b1c3b4828303e2262c38b80f313ce276c4f683b70ea21a9c32392a90c0627aa0f6c51301e714342d783f10b6e0fcc1fb80f313be07b41cc89d5137e103c8a79171091a10e421d88f722f6156c7cd439981e607b41f983f51fda55944f588f7137e27b41fb8603093231b48c540f393da0fc41fb848701e6) (ReplayFast.packedGroup 6 0x16e430e4157855a246411d823909623fd40ab83891311055e0ab89750d860aa4156c1e701ca267c2e088f485530aa43118285058e1ccc4f442a98e4e0aa41b585bf050a0ab4157856d09620f141b4831b0c8e0b7a1b5c219042e084c48885c111d10b7e3cb878f0f2626c45e98a1e8553055c393823b047212c47fa8285078a08dc4c8891f12f206342df81e70b821ccc4d68a171cfe08443ca8651058e000c84682ad0635055e4f281570e4e1b0c1b485be82af1c9c142823702ae0aa4156908c82af1b0c258864705be1c9c4cf8219050a08ec4f48651058e055c1b590ae8e67191c25841578ada0a141e2823b046e1e5c9928837105e07bc0ab87ec8e4f12c4393924303cd1c9e36184b10c8e267c393838912311c9e1428239213a0b1c4f446c3847608e42588ff5131112c6258893889e70d5c18444b189620d6427945bf850a08ec11b8239214642bc153909489e716c42df8d370c2e192a258c23b06ae2a1c18541578d86055a1b3c03b28f90d7e1af87a4843f087c9d142df847608dc16f428592b608dc11c8f8b05090c769558928850b0a144ad872709e61d5c258428592b60c7414286ef0e661d74248875712090a164ad82850dde23d2142c28512b608dc11c945305761dac0fa8367282224c21b3c95b050a514c3bc93fb0ed60d9c9b2897286cf256c18e828506ce1d841ab8239046e514c3b9877f0ed6494c1e685b11a6e2674a828f1b0a1e26a23b0d453047208dc15d81f5281d0d9ea298239046e0aec0fa876b0e4e268c9b1893c850b0c7410b895b0ec20b2c566895b050a1d84165823b047242cc1b390a08ec31d5c4f4428592b60c74142823b046e08e4a29925305761dcca9989948ebb1c9c11b823924a627ea142c21705962b343938387050a263454480ad1d010c76279895b0e4e27dc4a48757142e193c2b9823b046e08e437794530576240439987790ed61dcc06481fd03ea4fec1c2897913220c749b189ac863b0f0c11d823704720b2c3ca821521664284849836906370dac18d831d250d1d5e11b823924a51d4e1dc8e7a8e6713cc4ad87270ea61ccc480475389e6256c393849b092627da399c48f11f11cc610c848f17210a1611d823906fa0dfc0fe877305091cbe10a8af08e530e2ca63472781c2199414244f392b608dc11c86ef28a64f9c92982bb09e61c9c2ae82c28e4f07d43b593f48e3f16c411b85b90c3a1c1413a44f392b608dc0118d1512b61bbca29823727ce08e492982bb03ea1dac27993f48b87215c47144f392b61bbca29823727ce08e415d80c90ef24fec0fe87730a7a08ec11c838513a624644c488f512ea15cc0c6820f09e614344ee44f3847608e41c28989078227642e1802709e6056494087e70a76222447189e08ceb125c7cc46538e2a1d42311c23721191706a0693ab058516f611d823907463fd22dbc931124a2534496890d071239fa2d7c017044616bc041943526ba4ef22d7c017021e4b7c069935c8b3b1ccc3a987308a37005c3974469881e217c43c84690ec248ba05cc78f017112f62f882712519122627d8d308883035ca44442b8de61be43c144018cf61a0cabf43f79a620d2491343f38cb61f0a1f8c5d50b9a419a1f3d0e721da4024467906087c31b342fe4047808e023a1e9c7a10e0a1a1a15ac0170e361c7c8cf423d8cb23582112cfdb228206c481341e797e62a2207dc53b0a6a1c542b440f396be33fc51d40758f2a3a0a014c5d70c9500960128f81086e44d2012c431085e3e2200bc0f30a2200944d0801700ea00a43349267044a252a03ac02501e61104079851100ea00944fc81e701e60fcc287835b1d8e282a03ac029004a0ad44f340299342009400b80f300520b2c288890280530094079844100523c4c00b89a10f2a00940f38727120627e410a8b59192d00a600b89a10f2a00940f380f307ce0fc41f9872707a647ac4e689671206188c8ef8215192e4f8441b882f106a01cc03a894b0f9e4884459835901f6237c33a850f0856024c83c8a0b140612f4551402581e64584014857d07a6005c33481e701e60fc41f983e123da009416583871e2623cc47584b306b208f4903810d8df646f2014c0f300522aac750402987c204341fb8f130052023449f43f7802e0b1c33485af12be484c1fac079238d04362be83f507c100a60f3857d07a647b41c380170cd216bc1f885b707e600a430e9085126d00a600b866901e6170401485af06b209fc13a810d0df6094c74543f5802e0b1c1e7840100e60fdc00b866903ce03cc1f883f3130a25641ac827f0a1e1bec4b189610ca60fd2200c017058e0f3c33481e701e60fcc1fb898512b20d64287808d1eea103c4b143f781aa118400b866903ce03cc2d783f10b6e0fcc25592df011a0d6c30e9207126d0fd6207910687c3005c0f38c09137d0db62e88400847b0db411e43d3937e005c24a84990a36240a1b6c1e701e60fc41f9807317b21c141b684312211007e21b9106802f0f4c00b80f306b2007c1fa89cf04ee09fc8d88f1307c256421fac3d301e6005c1ac801f04ee46c4789827f03ce0fcc1f8920707c30234244402591da0f8200fc0f307a6185c50283f101e60f4c1ac81e707ee167488583f3220e1bec8888e5d002e185c4be83c3139e007c01285bd0b6e0fd451784e10a1e14440be8151141a284c50c8f731242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc78a8d5f0ba21ac401f84f10e4a09b463849518dba075403b86fb0f8a18042e6817d0a2e00fc9e6477f87de1a2c672803b24e912fe2bd85751b91082e0318271267907560ea84bf00ee1db42ba85790ef6144ca2e943c83ab07541f7898503f305f403b41d59b323a7c75281d51a0601dc68e8e9908c6082c0fc857b0222385407a8a7283ab3a9403b8201001a1db42ba81f90af638540c38e5f243254d41e881d51cf9158e2da85ad0c3912fe1008db500190fbe25f807780ee0cdc100800d040e15d42bb8bb30ac109b60d3856280ef254403b8981245101de03b813b130901de03b8201001a012c65c8565193609b465085750aee15840d383ef0fee09221f7c7d9000909b627884e719be38ec667407787de012c4a889810f8a09b403b8ea51b46010421e94b080ef25444c0804b00ed15961008e4b001901de3e2826d12a215d42bd817f12f6145c2b294a30fee1eec03b80e5095915966c885cd087a3d346d48e3b1e1636ec4c48d8287df489402583ef19863a7c4c88d9c87df121c3bf876d0aea15ec4c783ef0d0e468a1f7c48700960fbc4c98cb91b223a6402a89731c2a03dc90241d583aa15924c9c3ef090e012c4c98ca1197e175402089732971264e4c7899301ee26446bf499387de15ec4c88de11b2d264621d8c12931f121c70048a78fe21ec4453498d8af215dc69d495183f2081c9478d87196215d42bc89510a25262e0198eea92a334fc71e8e6b00661b744c586fb07de522c73b8e631cbe1a2c2188950931700cc3e2805b0c0233ec6ee804b087a397a4c4c5d129a9261e6ac8f031de63dc475249858402360400649818aea15e4382851292ff00cc029807c92fb17345e74565840200342ba85770ac925ee4bd803f006a326a4bdcd49006232e24bcc5f10c3925de8ff845e92e725cc7528431199125d60788ae892e710b421a8cb892cf173401f84028d1b1bec958453f8d121a2c346928b1c99080629e820112ce1d4c29f49719a7e1c1428b496f9502150453c496d96a615045a545458032023a29fc5750aee14fc62a8c5f0a8a310a29fc96d0a9614fc62c496d9892150462045438a86317c62a854915b1150e2a18adf0a822b5a2a1c5430a9e31624b3c57712ce07ce4b6854d03e525b656b853f15a509b6029805504d925a61dc81da92cf15d456c8575266a310a365c6cd0d96244a388c4db0d2e1c443a84963879215d43ce87170bd125862038405001e47ea4afc645101a183448944f78d9213da47ac18725d1200e35e86b50b8d009e17982f51ab5008e3288a28802b00540ab83b713dd005600a828511ea0b140ab83ab12bd005647a8157070e009c00e8023002a0ed41d5839f1232200c4c4820f0e1a4dfc2a889d8863b08ec11b831c92bf009c00e8023002a200a4aec15707760b0a283c1ff03ee141a036c06d19dd256e0d18721073e540a4acc92703b1255610d929903ad253e881910109be43fa4a6c0df0055252e1c2820d056e4baa4a3d2a1090253124a2c0411bb20922264c11f0991250e2dc85f10bde01c4015493f811a1a049e0493d8ef21dac383493ba6123f923ffc5f104e218722f4c5f32a11170e2f4805d054e106c3ff8c7e8733170c1cc4017802e33820dcc017037124de00b8d429267005c4b646b9802e1ae2498c01727d50bbe00b82ee925f005c6254445802e1112293c0170a4d24ae00b92c68987005c2614595802e16520bdc01702f5203600b880c9253005ca6c4927802e4e9a492c0171dc1248600b955c923f005c9cf491d802e4c0248dc01726d5245e00b919e9227005c9af40b5802e02d2488c0171fbd242e00b891282d7005c0b54907802e269a482c0172a79197600b865c8faf005c3eb4903802e34aa480c017286923fe00b943691fb005c75548fb802e50e247cc0171d1923de00b937a91e7005c93448ef802e4d72178c01705e123b600b92d291d7005c95648e9802e487a0e3c017038d235600b88d491cf005c91b48e3802e48c2389c0170e25236600b91c2919f005c8e0402b802e00aa2e3c0170b8d2306301944291470e3c998937d0b39228611d8237068a4aaa444c7730d0d220e0ff88c08b6316c42dc861e8b6f084c2db41bd842606f20f3c21503cd1ca63c5872885b7137c16d48798ca247ba1d3c3a7272521c63c68bec90d30864438486581ba534a42bc5d9167d20b604f956090371a7c52347ed81be2faa3f5c65b18651f9e2e88bae859b1754166424f842a325a118c575049d058e0b18230833b128c854407f833a01fa1d1c3a321c9000e0018d568fbb000c71247c380063a8a3dbc003198d1e960018efa8ec3000c77b475d8006391a3abc0031bfd1cce0018da08e4f000c76f46c380063bc2313c0031d81188e00b82a5050a4b3a2e0c38d0c4d16fe10b8c148b6f1e249e144f380724c2a258c791285d0dae3c594b486d31a5c678431b83264eb216fc0d7109d0abe251933883cf0b141ed41579272055c11d815109e5055e48c81e70962055c3ce823b0e660b7c544831b24ba1d24157830a863716c42dc81070e3e186216fc2df0e66170425881570f3a08ec11c8ff5050a0a9454480ad063624b457d8931129a16dc0c68795090e1fac29e925c863708dc046827885bf1704258823b04723fd411b82df144e34da16fc92d071224c2157c23b055b05fc18842a98b62) (ReplayFast.packedGroup 6 0x54c4834105879207541008a0c817703fc082804311fe02ec4f7457f86b215fa59fc72125912bfe316872295e347dc6984ae98a2e4a02566c1f70412042a444c76711112aae0368428944f289c2554aa380d6098a544c21d03b12a1e19d84be90db1b1c4364a798b9e04fa531c1f511aa476a52bc9f103a9291e0338268944f14342124a1994323cd421e8bb4944701b42124a1f8cb60a9414283cd0f42247c0ea4a1b867609a250ccfdd1fc610dc7994a1582fa0c3a509c4ed0f6528463d984f1254527ae1ab89ea941f18bc506c71b0b8d282e5b986d50b8d281e0c38276940b10f421b914f22aa13848a84a038a964cfa500c5b30e8d27fe261951c93fb3ef4795843d1f7127ee098928093f327e427684ef222127e688684f1225527de275901a93eb17a421349f393e640dc7a48431207d27ce4f9843d085e3d124f9cf43086e40c24f8c6d70da6171a4f7c8cf035114e626185950a7118e631c81d48e8f16ec36d473d8e7a1d1c0ea49af935e27bc7c1842d1f0127be21a843b225927b61e688cf113927ae0fa820311aa06224f3c1f70412044a145c11304120a2a4f1c0a301c5278610d81d693bf001c659843d1d1d18a63149175228610bc89c43a99eb6277c1d48f5c93bf10bc2188f5e93bb1e8440189db923e1c1a4dfc16f02f206a2012c025137e44b24eccf2f1fb127563a887710bfa1c4a4e9c0a918f924760fe81f5123a075a4e8c245005a0fa4195862d0b8d273e07d8560939b091401681a911b212fa4e4c1fd03ea076a4e3cf55138e3d4421f907e938f10e421d8f56938b13741f48310938329fc53a86a9150126fe89e843d1f0521ce10d88729337190c3cd84010e6a266a4d8c3cd057217c44d649afa2723e14218912e935b186411ac91f046926ae39f84dc8a07140c21241818b9a33f20b8c18102e206a24d4c681021d269e1a18d72934b05cc0c181a893470fa426e830a9343200c49e499d8f421c5c321891f03aa081c32b892093370cec2e3499985ce00aa4cbc92703512656095802a93270f24173853f00551306260944a932301e411a498f83ee0824088498d898614ca4c4c7770a71261e3568a3e930b489c60585ed0c3d260606683c2856b0f2415a81d492fb0444491813911f525ee0cf819b00551dd632c952c837f01240b681770a7e1dd406381bf00c125d633691e51e7d133e02585df099d25ce32882c91fc925c624b837a92a307d49b6494b8796057c0d448e79ab6304246ac14b02a6188a44ec22301aa06a2425c34517650a5e14b819f270d1dd600a853f009223dc06343c38ae60f0c3ba41238aa2048a2cec6a90aa21672423c5d5271d01ae0358067035120fe21e8f928f8b00d44ba407d80aa10dc018807c86db13c444e925906d9168e1b6883f0f6249b42d192748beb17d464392a08f671ecc3e2904b09d640ca3e2c4df09c240e23d9ced3209d1e0e9508d73069a47da3bfc0a703511dee46a80288d271b043b686930d2a19f434281d48edb4ee4360400d801a252a036c00d00d917a600685e888030034200442b801a10aa38ec00d1b1918b6006862c8de300346fb46b1801a3442346c00d1c7d181e00691e08c0300345dd457b801a2bfa2bcc00d1095092e006824a8aef00348244575801a56222b2c00d2a0914fe00695428a2f0034ac544dd801a55fa263c00d2a1512fe00690a6896f0034987445f801a370a1f7c00d1a150fa6006939c826300340984061801a018219dc00d251109b60068e56838f00340e34235801a239a106c00d0de1081e00691f08403003490641f9801a478a093c00d024d075600687828353003410641238f0a52ca08dc21107121c749604077801a01b4213405b823606a40a2400d840e00340fc8d28801b15ec03b8207001a016c8a681d5024600ec2ea81f91a9e10b4a5c400d840e01dc006817d19c90036103812303aa01dc2bd800d229a15946a7842d1826081c694400d840e080400685750aee47a428b420783aa00fc0918487046a081c62b87c4840f08d410381d523e60cea11ac26d07d220fc3d88207046a048c0ea87c50c021734303866b1afd0fa6103833b8d1a36ea136c3e9067609b441e8235040e1ebc09180770aee15ec6c48d9d08c62dfc6bb827116890fa6103883f0f620cec13681d50ba2048c3e28ebf1afd0cee68e807684db081c6cb423583aa00fc09180770af215dc2bd842d087235e43e2868d1dba13c48f9833b108e390c3ed8d0929e63b2a103c12303aa01dc2bc857b04921fdc4228207085a10e46bc87c50d1a47cc76e420798260752091c12303f215ec2bc8077046a35e40ea876d0ef6145c3e2803f085e4ac40c387071c763b2c273811f098e25f2091c4bf03aa07e46ac8077030e1a3478184f10ba200fc73382070ef64ac436e8aef1de63c2c72483310a7e048c25e83171bb508d69588077030e1b740ea83f900ee0804006895102fa08d425b826d09ce261c1f78d8084db07546b88d5909ca1dfa11ac0770ef61db44a8817d0e0e1b742bd85791af207541f482070aee09b478584d709aa0cc408b80210d1216ec25e845f0f6635c44b88d4f1ab226346978d5307de08d418b805d19ca137401d86b08f6715ec2bc80771af207541f4803f26223b747818e771cb237b477683ef046a0c5c02e8d2305ba1ac604a87b284db0754100800d0aea)) (q (ReplayFast.packedGroup 6 0x5f422f80d1088f0a8c2c094ca86e72d348f68b26843b01fc529821d21220b9e05a8681131e544433f8679097a4b0c30583731902453417343738d0218fc1b9421d816a1a0433f838700fe294c10e92ff166a2d345a29395164d0dce6478dd6843b02d433f86810cf212f403f860b043a0e7c340898f070e2434305867f0cf218fc489880307d2285210ec923131e5444961821d19ba01dc173cb35127230bc2ba8912816b02d417381b981860dca05ac7a10372055c05a82e701864c1c1e4807f14a618fc322829f123e276c44e86a7090e129c33d81d50e12143c5a68c71211216145b28b43162a2d5c2238b008707041c150829f1112055c1bf8383026616ba44ec15719121e843839261002d0b9e05a807f05ce0e7c1518157052648549aa80d317e520b654c8b43071e2c92173c0b500fe0e7c0ab82a305262404173814b06111f063d087068b030ddc18441b9873e02d605a80c3037111063e08a94837306e41b940b5837202d41b9c07f14a609b68488b2c816b0ed40ab8925016a55620dcc63f00fe1e8432281b90542055c4ed86a7123e0a7c98f80c3015a294c33480e50caa1a1c0258487094e041c2878ca7169a07548448ce50e1216042c28895172a2c8c91d8aa6837306e490a8acd1dfa01fc1b9867b0882129c322863f14a6088c9aa850f113a034c5518425121d06e61b9810300fe19ec22084a70c8a18fc3d08a53105a1ad428780831af2243c11b945928b609b415f828f03721c8a487c3e113ba243c486482d93b608ec50a4441876a055c492955902fa337a1b9c7a100fe1a1c32a8157070e0ed4486407f8c8e01ae67f8373095208ac3d38441079201fc0358187278226ba03fc37308821e9c57e822b288e12a467f80c1018601fc38281872782544c089850d073e2ab406985b10ace30244c98409105a356a220c3730f4e08ac2548cff088201ac0c393c113ce26bea89811302730304150867902ae257c47d83e90a2e05fc09c406b8f4e08aca2384a9018202f40618e05111201ac32c82a102ae09e4042c085180d1106a108373095208aca238cff018601fc38292f3030e05fc4f384410a1a331c5b8856718122e24a6e82070a422a6c53587c1135d29ae59b8b43168229ac354902e971333fc1b9807f0e0a14342ff80c3066e0e1c54d8b51164e08445c48ff70d8a2c3203fc373288e12a467f80bd0186381444486592aa21914150815711d616bc03f85668f831f041c7838916452a5e54c8629152b2a9c54a8a969a0f0b9c1be4d038f1608449a24cff86e612a40c3810e980f257c603856686e70d5c1b98b4c99fb1e2c78b88d099f70a844d44cc5812e27121b9c35706e5329e0168007024233142ea824128521fcc6548ca710125302678d0831b9a456a4d9c9b31f0d2f3e5e794ac99df145c4c646d58a9630121b9c64706e6030c67793ab066e1b52677c2a106e7061c4d4893926760dca508d2a314224afc3d94ce58afa339236ac57d16590dce2be835b030e0dcc15093ab0afa030c19b8b2c86e705fc0ba822326aa2b348a58efd154618fc647810f0d062a742898441009e23ec0b289130daa17f40ea84fb02720c6c07d837324ad33a65de8b8b17f62fbc25d8bf69367452483a89b3227533962088ce18a96153456f45858f122dec2c24cdf962e3d1a476c8e5180d01ae977868700d626ea321c6430f3623b43898b72999f185c69b851899930b4c1b74cc7a4f645349a54a0b94160752035c245005a018c9e0806a8b6f0e342db4cc38cb6449a57fc19915fd32fe290855e997342ec21690bc996735e49df920695ff07fc441819715fd32c60a9814b0055268609884da819f488c0674921929602a448046cda542378a28cc9210d9a146232ac6550cae2682651c24504ca0cee016833a967717a4555439996322c1c59d8b3907322cda0cfc063268251642da833b1296067c2ca802b03361c8a2a7cb43167a153c54c45298a52495a62bc5950a6926260ff8988981f1774360437986f204cc179400b8016025a0d0c72118ad067e0d0819f0e450cd61e588d9005606a40998334980f00ac63e807e97eb16546744bc385e60c225cacbf5180e2f0c6078447172932863c492f89937532444840178f42322400b85dd0e0d325e5fc8b851885321e17094d083e707cc62a8c430a8e2b6263ccb4d18e32a6c2a68b4698db13743604c598daa17f262bd2810a752cb65968b2696ff247c15a4aa5954a2a4c19c8a968c574cbc315843f0876443a315cf7308723df2231c5a90b6a1b02226c03115dd0266315809908c611345bf4c4b8796171c4f883e92a2931065928b85167930ce592837b167930be5848b4d168a2bd42238b4896df2d345c28b268a0701b428181a896672c54599833916dd305660f8c25159e153c60f931d17dd30468668f63087a431a604c5ed0db52fce111820120f52fb60038ca9087a38ca5f5c071124d2f4e7e78fc7085e3f225e7caad25392eee833905d085e416a5dac6a106152ece80792fb20092ebe01f8fee97230fa448b4b8f93e20cc25afc9f126a12d662e3895387d213741ca492d82fa24b24a4d3f923cd1f4e27887d28f1f1e3c953942c925b05fc13a4907920e09d2486c92d12a625242db890c941b18bc3034385941e0e124f7c0a10909241e2f884be91ff0234111935701a2034ca90936f0403) (q (ReplayFast.packedGroup 6 0x26c4f7483f9ed24184875883f21a5331e6098fc093f342ec6638f6093bb02ac4ee49f793f240544fb901e998f10ec85f401fa21e007c7b941e783ce4ca470d45b7969a2d4c54d85b7163532e605281a8994f500c6ad900695db0b1419c8aec95c32d1c5a68b2715c22a6a29fc53f018d2b4e5698bf907122f7264ac51709a9322e26e89ca99030c2ca388312838f37ac51b414d829a071a638c65b0e6130be957898488cb48d423b433f867e11941204b95a98a2e52604c9f104be489a603c43d1825290603084ac946328c45204b93a4c62e4c85f4be988be171a5d5c9f106652e569528423150a17dc1994b918bae4aba5c7c1d50bd21b6a197c9f1065d2e2609782f296d30dd40d242e585ca4b2a5b2c65117552d866128bef071e2b3a5abcbe9180a0e2456f4b3da8322da2508ca1108512cbe5f28c010716318a594c4e322612c8e3548cfc963329942498bf6961718b4014448f891e3d920ebcaff03ad2c065808fe103663ee2580c1b5035e40d2508d2570bd1073639f8735142507160e681c5035123962ca853a86db1ce422f41c99a6638dc1b68e0a826707240e081a8825f04bc09947b394221ecc27788e495fb1df43b7870695f7532c1ba82a295ef400c26f900a857f0afc7c54aef966a2d3c55ac60316a12a8655090f4955b18e422e4a578f321c1a0ded25b14ae06f231cc6350c712a9e59a8b4f092a2d3254fc51f09ad2496492803f00763eca4c7d183131d2a766bc94970cc20b7a45cc65111712a5e1e586cf0c592a5632489da94d7187401448ff91fe2cba52bd25b192a13b48cd4a538f32276a50ac7990ea1284e1e58a5693db45047f381af2089277668a89a2939b35bca0049af86ea518c17948f9852223e230ec5b30b5618724d4c0652575268e63b8a1d2959263e55a8c1e92fb2cac5b1838f153d25ce37986f90c5a55d249fd0bb1ffe139c8604939a0b6418c2738fee926f14a457d493383ee075a498c31319160c22492cfc7006e400a48dd0591826431a487c7350621243668d932700f2192a47fc603166106f68b584ef22cd02660de8c13219e434484790d30132427a474c25f11d10afea2d806328b2035415f48f984be171a476c5bb15ed23a615b886491b3018400a821d11831b4c36b8912856b1e8415a47c588761f12226c4e908992276294893690cb14a4499417b82ae05ea425c49912e50db601f836c8ef718bc3bd405b806e016a266c7910999146e2de851a901b1e344604731a8a624c2177c52905dd1c7e245947282d71b640b546ef8a5223e2314c52911d10a5e06c82968c4b057c42545b1808250922a2c15d10c90de635083788a531bbc00a433b848a0cea267c5f903a912a62748aee828300cc0a044a780c241aa1c1c64f0e610b5e38f82d6866b0e348db42f1871a4f62172c481254109866018c050d522fe2105c2e5061106f682e905f20a6418404c905482732cac51d82c515f104ae65c90be816b2d745b181bd153d021602180c700ff00442a2406b8a3e4e2a030c647016a511c254822b0f4e018470288890f021964322806b153a044ca899361018603040698157101a23b42b3406b816a12a40308e050cb22224a2387a700d6030c06080bd0542055c04280b50952018403582a12496030c0568e050cb2479426794470a7a0e0c54b84410c522d0c5928d03163101ae05a8511016a189402f817d095201840689511124602240c380b50c8a381432b82eb00d608ec489406b85d637f2030c0b50a2202d457e84a904561e9c31f864500c233ec08989e7021e4f04a89815701a20304035813905e101ae05a84a900c208ac08980d319f6544c3228afd288e2dc430f933d00d650cc03f94dd061501ae05a84a9021e0304115811302ae23eca89812b20f60b8c0354061811a02d425484cf288e16c4030820b015a030c07f817d0ace025c0b9889c8417191430f85ed0b6202d4a2384a90456263ca88820702fa1434044881b12f90186322861f0bda2dc405a8afd041612a426794470456098405680c1017a03fc167820700c20de44d240618c3e17b42d8833511b22ca4294806084c3191430f85ed016a12a457e820b288e18944c7951101a2081c0be826100fe0f945b884cf094e04dca6e90911c11129e179839f088d09862538332816b23fc0ab80b504c218fc32289f129a123fe15088fe8d0b2f6459a467d8cfa1a14441490782ae23dc4f048ff91fe02d431f921504c219141a28901971e08dc19648ff8c8a18fc05a826111fe08dc0c392aa91ff061c5af48e589c6284c8b2489d8fae4b7a41dc7a1047619e45c845818cf219fc2f88c4a84c302d4111815f0c8a08ec31f89f10c8e0f2c972834505c60b8448988eb244e16bc130868303aa1c8c472890117e512f612f91e6894f0bd459494ca843b540448d40b5816a01fc10e860d094e02f40608223011a548449f89ed097a04044e68274897b129c06080bd00fe02d40469521043a24fc4f6822313ce241a253c0b500fe23fa173d169230210c47d6421d816a01fc13f808d016b191c05a41b996c22c2c59540b5843a02d40dc4133826606a2086c54f167a20ec59240b5816a184430587a1043a01fc31f867905421a040ab85c7021a279c4d1410d816a0874150807f0219087610e89a90169087610e80b5097a4b0c03f86810cfe263c17392b71bae) (ReplayFast.packedGroup 6 0xd0668080f3053a0ab45ec82bb1b210ab66808341283e0ab425a94b72a4a28fa1a0c2ad090e03cc19b84b506820ab46c84341aa4a0ed451f8da91a6d0ab69fe80f3aa923404079924b055a0d0479f8bd91b2228fa1a0c35b068203cc2c48593068e39e40a8834511da53b4309434786823404079924b055a52dc51f8589182205fc4be94ed15950d061568d0101e6492ca5b8a3f283e190433384af0b22162400a834102a252ec3a980ad018a3314493842112550d0668080f324960ab4a5b8a3f283e1624608817f147e00545a38acb0d6e24ac4b191a4859b28b453642bba6060aea156c0f3055a34045ec850d0573537c06e80e108490ab607994b70572359447684af26064f9c070828d113a219456082ac857300542578da12606365c14f82b881e7340425a8f3f0682261c68084b3096a0d0437f89c7059a0a7c2d2828d054a378c1aa931b17b23cfc00a86a506b20d1c48e824123722734a6f8e510fde2a0c27d80510ff628cc79b80f301de34fc64e8f5886830d0468084b517b2379479f43419a0212d45ec8de3002a12cc14f8b1f1b161dac48e83510682343258fc6a51a0212d4259829f09660a3498d8f3f19963cdc1ab8b6b146603bc7d28c750c062db41c58b1e8d4b340425a8f3f1bc649145ec80150d4a2de24c3c359130d378e68084b517b23cfc6f184b31bc937ae87090f489674c0c2598bd905770aeca6285a925ed378e68084b51e7e2f646f18de5934e09e465a8a3e9bc732d41468d01096a4c6c5ec80151bc61a941ab84409bc73cfc5bcc2791a891a9632484891a62365c03785fb0a022de43524de1879211026ecc0ad1bb137760d981b51f75376e39a873f0ac937660bf80969a0355246dd41419a0252b2029cfa31fce43a484c908300a605026ebc129054537268748fe701de3e8a6e1cacf1832151c60e4dbba96e2cd26dac5890f6536a65a7865115e90ae61d3879d068a0f3411382a305720adc6a982ac9b47435486d84e121ad146e9f38c83095d0e9e28d83a69b434f9c99b84ae921b243414f914a9b3b4c0c63b8e869b33422c27193689a7736348b3434d84f20d346b9490789b234ec18845759772241c2b44169848a00b42da81690ae9365e39a873f0d6e2cea0a6c245005a05324d3c9a7254136464d382789b1b45449a98f9095132a2406b8bbe9b0f13ec26c42bba6065314314937305751c4e27590208d4b24ac38986a49b07418460990d29b03188c8ee4d7fa0ca304c86b4d7791f64d526b8d2a104c6449c0338484875317441d4494d81b625326b7c0670905357e32e8c589ab7332c8d38c209ab3456c7c990829aaf120c06d86de87fb1dac1fe4d53825e15ea6a7c76b0bf9316620e8c5896770cec495482d903620b459d85230aed35260bf89e09a8717b43464d3fa2ba462c2729192918316245df851308e211ac4604d3795362c9c80c8b4e8c37117c30d4b0182ae192438987508f8b3cc469b8b01087a41340d78fea859b0b342e985cf22d50ea604987c4816328647a98d1b0752024c2e980b093fb06cc0da89fc9a77145c9414d379f0e44cc21e914896db505c5b64d2ba33234aa697ca9b0aa22d4a695d16309c245aa4d9c441136534a68cd916709ca465268acfa91f1e13847ca4c7998922fe41c58bdc982b0d1417b831096bb46248c884e522b526760cc853491cf27fc0d2477d96ba0dec59542f785ee167c3d9471d8ee21de43be8a0a8b3f239ca47440996c230521bfc2e1190e1dc41bf426d97fe451c56c41cb8396070c38e42018c7a26720e3c1c700c200544aa8d1504fa09b428c85110b6d071e030801512aa345413e8ab704da19543d083c9073e146431f864513b6247c2878511085615a42048e7518f234a425693e70402071c6cd8c11211625f2100c179073e018400a86550f421bcc35e82ff020a167c1f08421040134a61368d151a47018400a8d1d8caa358268dcfaf2102455421b916a9a2b09b43d086110cf2018400a863f16fe1444323861712aa16da0e3c01512aa071a688c4c30a7509b6030801512aa09b2498c7df0371230628084fb0ac21c54441853a905b07f41048b3a84db191c4988ab704fa2304848882d1262230413e8ab700c23cec315801f04da143425184252aae003c00d87311b35230603080151182489a416c93104fa2cd2086c82d0219342e51c8d09892e2d32414cce51052317a638c38706e52c960b0857486db0db431d4955964a2552498c68112612f16113948c968701b40d4807701b600aa5a0cbc517de0ce46114955876a2552592c1511a1127e64f89226926309d455b80611262052c0a98c7113f20184323893102a209d49a6809d01360a845b889cb29ea26fa498c275156e01844a891e7126227e633c85d70cfe26146e28d9b122a43e44fc49318c8e0a844984a9988c618ea2a7cb2516822c1c5a18a9910da2cda0e3cb25105a153c0e390e292ab05444aa4d09818a02fc3bfc8cf2509028e051877e9a07409c839912f028e44fa402c429155600640d2434f884610942d988048653142c212401f803e0ca41a749f9972627e45374cff88ee10a400c80df0dbe213a67ec6a9147533ee0308d9a96f703bc7c84a4394de2fbc1628b96830310f40c04a35a50228ba0f6c78916f607b2519ca43146a0e2c5194cdf943a157a66ec639242d2ed65da8c8093df)))) (q (q (ReplayFast.packedGroup 6 0x34628688fb2aa601840468621044648540858b3d0312034406992d1283e24dc5f94aa3811a2cd447d822300c212ac4bb942727ee01840468aa302ae24dc1cf937097db0ef45f64aa3844625dc05e88fb249a4b44289816100c212ac046862117e6107c4e8c3bd283d268630e86f50e020424298c485015214c444149918e9227424a3cb4d169e2bd48448b64897712ec57a4921a83e2cd247fcaa311fd23ee0308752811b23ec06980d1040602341ab952117e523ee046806125aa0b5c1ab88fb0dea1c04307861504ea09140168991161523ee04692d506ae4b7c13a85f11d211bae30186ea910b13641874509811a022411182370a12035447d888528b255ec68a4509811a516c11b80830fae248413491b90b6a17e44d0850892430234a2d8237044647dc504812f1242251a6d4d0172212139c88d49a184461f5c4d04a09941247da224c8490891368639a873f171d36763a0873711052f1e5e38c4706722fe2594c4ed1651365e880910509ca43fa25dcb45161212ec5a44d918df61882298c53108b936369528c0b0a2535c638a93e486eb04bc1ba857a9a9f1c742844d37876a05ea695c2b91b3907260038bed039130261988c091a2934a614d8308953b525c54e85b30b722fd268bc2e31a2b0cb419885f925d934361de86211a0319b459a4cef95de430a59ecacd1dfa02c2296c1350a5925de0308b3d021d14b6054852d12ed029e1e5894b025e029a5b4c6b105ea076c0c9834505e5029e0538b6895cf180c5734b3daa96042a551c37b16791c4e0d4812f0e2528060ca91b314022ab2297cca30a5e2a8a1f8c3f120b6173c86c4c758f4231d2663c25327cd32e66638fc68dab2fe436a8bfe83571aa40d546abab0e18c4355845a994f13ac26f90f2993b4c1452382bc990b1d3c5654c75990a1a1a635c4c31415316628b8b8e986b17746364a8b9516480a53dcbff14f60b145d144f381ea13ca545d479151530567428b8a982315b42b8857318d52de65bc89f898131de48ee4beb8c8e1d4a5f0c6b9123e15e259dc73f0e6a19042ee8b5f13f21a6459d4341867609aa049c093068202da5efc7691a9d2dfe386870b17c12dee90d8dd68f131e242df44cf8676244a132c265224e495c267496f830e0c4a2fec96f14f503de0ea85fd098503c66e480f701e12de647a8b5e96db096c47a4b6ba1de139487b4b67923e1f02590cd2b1a51275e4eb8312846b190411a4b1f8f762c8254ac38d17bd25ce4b994ec93a319043a28a94933718444e843918c7a266a080c39102012c6611b8d96935f04a46534713814e26ba1fac06107e9019e0338712932b198462c423b8476265250bc01500c2285a4f4c01500c227a20cfc237033d26c611b89b0801b0f24006493b893224ea4e8c7a116fd24861118920933708dc4cd49938476264a47ac23b13a11a4e2ec86928b7b23d4a0f43df8b7a24aa0d0c157125506060d181a0806b00d40c04201879208021eec3df1a2e0f72572cac1036a06cc7da459f8b3e18cca6d4ac996f63f824f6c1b32191089611289ec9583404c88181b11fa103de07b80f51e712afe8d69110875342ec7e1909b1ec243141d490be95232a3c53248bfa236448488488bf1fa9194e03993a48aaf1e742ab86529507338c65c86de94db0d2ca464a33a35e46d45f581dc8da716d43699514945b44dc5b3471d8ed21c72513d08323223f9c61a9188882334bc2084a238c821924604892a938f085ca544989957e2b9419c8ac8930f34547d3496382be242e4f8890a923b2c64600490f84121e04427490d8b6a262467748c1909e11fc3308428913b2a0460282cb18c520568dc8e871ae108966ee82248ea74cec03b40f19eda03c47e64713856e098a352c25511f9199e47e826a8c270ff48e345a589de1c4a29cca6f17de0b2c6104527929a120a259c9dd054511061a3900921ce0d5627390d2868f434c6e690608683499492f42ad86420a8a03bc18700ed0a2ea49823e837b1adc32e4101802a33b429340f3800e32a42188e1680ef55241ad807681632d6c511407780ee340479f941f01e605d40bf80b1094a16442868355055a5314aab84250bee35944b180ad0542006c2cd80970af6243c26340b180ee34040ba80f3283e0cdc058829f01860aec6c8810106a62cb2080cd0100ee507c079817501623cfc25580bd1c220a840ab80c1018619240808deb0a2607cc20e841f0a7104063a288c081633cfc156941e80ef552403b8d0101e62f640588d6504460a2a058cd0101e601dc087829f17b20aeca068d91077901deaa48cb501e634041a0810105420a7403b8f5314323bf4566921504462d6c0728301060652dc05889f3009e346c49b81b11aee045c2608bbf037a13c46c6407781e60a8403b4101868203cc6808157044652dc1a3829f0186359405e80c10202233c25980251bc206a422083450b4a0992220c0c32ac623bc0cd84408b4b0094476930310ca05fc5df8c1512f912ce15d83bc86ab129440a4347a96e03cc11183411a02452c1a380779dfa088c566921516b601da1a8c2bb1ae501de6b28076868303cca5b822306820ef21a3c17f13e6009477e8d49143206bc54843418c92243407942ad84462b3477e8b5b00da289a079c2ad0e0a0ab42eb828929f603ca156cd0101e60a741568bd905763cfc1a083ab147d) (ReplayFast.packedGroup 6 0x1bec34941319ae635bc1354113984229bc2498c1682230444013c0270226012c6ec4113a67604c40818027078e121c19b835718e207fc0898d490ad104c6081802706ae1624089830105ea0c0c04b8187024e34cc71681b10391049e1e683c71b35044e0fb81ff078e073c0ee807f1bc2277c59a4027804e044634095488217004c00d808e8207191c03b40e380be038a013c187004d03ce53288a31501019e5588a2b058a2b1a013c0270bba36fc03b864708022042013c35700ce05fc02580770d060a8433d89c506220a7c0798327004e513417b8b46804f2054981832104c6006c01340f3868a05fc033804b00ee1a0c150867b138a005431f86450b8e02b414f80f3095a357c08183e10a25040e18884730bd20de430040f380ee19ec15e86470622121c2c49525068a0cdc17b8b2b16c62be451d878b03cd0236743848503fa07d410183ed150d019e00a87530d0619ec31f8645068a0d6c1ab810b2372019c256881508de1804298871d0a25019e1a28357021646e40c2835306b64cec0bf87530cf61a0c32383370b123504033829d073e013c07981030a9e36044f98f53011a045c26040f3959616f460c406782fe1d4c341867b02160d5c1a28185002a0c4415180f300ce04ba085c17f0ea6191c08584ad27ce0d5c1a98337022235045964111830a0d5c1a98487066e31c4516856882170d5c1a9835b068a4cec0bf87530cf61a0c3238589094614346a0854f02160a7415e8111283e023409c4111884a006c5a38ae91b69042e4838db5168d023668d89f309e213bc046410384ca04e42978db481ff265426140f3938a133c1518311138a0c9c1bb82f281af261c5028b20811b2b2404640d38456035c252811281872b6c24a8ad88177177c03b40b58b122b2a041c4ff13f5007600e8151010607fc00e80b50186278205ac3b500390226310861d0552175c0848a6b123e1a32041c01d016a020c07f80bb02ae07044d24083816a05f405a8083044600740448d36818314444c740b5816a0074061810e816b02d4061801c817b538466f40b5816a00740308ebd1dfa2a2205ac01d0292053c00e8061018625746bb40b1873e0a4c15140a78bd210a2046cd3b20f9007647d801d011a08140938ae313cd023600e88fb011a088c03080a70a1e144405a80d52ada14a492382b9080e044c2d7940102fa092c0978131131e02c415f40b5814e14440468061154e029c3568511011a018405a40a7803a23ec0468223014e03542949247022616bc0b9817d025e34a406a811318120afa058c29b01e6340a053c10300960304030808d0c42007447d8223014e020c0b9817d01fe06a405895530a1a2a7405e8b472122481ca058935127e1f5c2bb40bd84460c5468a831d025e16ba058c08d00c22a9c47d942711f6029c0b9801d0a2614246c6810a814f040c0258061011a188400e8223014e14349e0951301621a12053c1030096030405e8061011a007447d82230a2649340b0811301a6035c11d898f1a2a509c0308621014e43e45f9939917b1029e31080a70c56502a081c061011a188400e88fb0206554c286810f02e605f49df9571097216bc08890910446345a088ccb31669040e030808d003a23ec111851302c2049c0f9817d124604445ad898f0206509c68641f3803a043a093d2d1277e41ea081c0811af2548c27d90090b52439c5a3840b06a903ce1c38308814f188461988ff223d00760468061090e029c28886ad003a0f3405ac3bd128d007603080a70a2212ac00e810302e6143c05a85290fae34aa05ac061014e1444255801d02e6088c5ad81030a1e023405a879f134102d603080a70a2212ac00e817304464efc081810702fa1ab428786dd011a12e43eb85770ac207cc05a80d18df21bcc31688e312e6198439a842a816b1ecc7cb892521ae43d487b900d21de1734254401d814e1ab4288850f090e23ec046822300c225dc05680bd0182012c068801d016a12ac36e83cd03fe001c1678b35024e158c37d928304ba158407d846b077a03ca12ec02d0eee07fc29b81f31cda393c7828f1f062e204a093c3cd17d900762dc801d05ae24dc2148920816b018405385110956088c4bb93f70446029c288897700c212ac06b808d11f6121c35680bd0182012c068812711de26fc0c5816f015a2cd405a85630c3a250c2eb85c6816b02d44c88568816b27442388421016a192411a40b5816a34bc1de8dea816b25f405a40d180c241ec48885b902ae0b5c49b927f070e507c62040a791f60234068825d0206029c252840f166912e65708940881f14346bc83cb02be0c541118061063a1f5c2bb862115de2d1c5a48b451696103c25c917a814f097408180d102be0f2c47d808d0446144c6c691f7046e1f5c50480a70be90976068808d11f6088ca4692d11546554c2528b95062a0184310831d04ba274459a425d8446057c8a580bd17e60974aaa40d1811a2cd459e8589094a143447d955301a2040c0b98487011a018425d83cd0a521f5c848862115de2a6c5a38b4b0a8e44a259ec8fb284e02340688173020601842558b3d079a14a498193e70fae31dc40a4b3d890e042a570c157126e0b0c3a58c84821701840469091077a2b82068c08d166a2a8c28688fb2aa60184046862101a2012c08582b92122007a085c08d1546143425284870975)) (q (ReplayFast.packedGroup 6 0x10a428084271b8208dc37c862d0b8e1a5434c8b730cca1e0a349c2030662291a0b3c167065913862708abf22551386270912309ca4432270d1ad09c2442a342c445009205440bc41bf888a01240df827d029a05e22d7c445037d12c600e892d147d1116150844525a212c405682cf0b5d19ce2a58dcc8ca73c042758ef489631e043b784b10d0e0184016824502224b4427ac17d038d12c6016824502fa522c0bf81c6895700b4122892c888b0f341e38445003a12c42558a3f060a3832255c17d088a1ddc3b783cd25e212aa258c17d088a007419b8151060e0bfc0168245079a0f1c2588a3f25e2071a258c02d07920f2c1e38e0b1c1e0c5c5818b04888b0c14016824528dd06ce12d89f8807f04740d984ed007e051492c8402874b17742078dda84db1e9c977424f8436007400a83a5281244dc06288ce83b725b45a640bd82a2143c288819704360e94a0481db017a136412789af181a157c14f9272849f007400a821b074a44dca0480c5119e1ac40cb81db0a2202f406f899284274ec446b4059843a11141c4801d14ca084c5f3805916ae0e1c0ab864724661d4c5f7878d0c0613d45c686c7049e1a9c35b873f29ba2c643c78bff044e165c37284af119622cc42593e71715093e1c3815700b22d5c10e84450712191c919875304262f9c3c684f5003a29945f784990c06093c258879d0e8a09b4349918f0a9a2b4a27ac01d14ca2fbc24c86410c924b944fc8a23048a3052258c38700b22d5c10e84450712084c323801d0ea6093c9198a6517de12645f38603062632041858bb525a22b4c35187511a7e1624349424f987a18841278c80888b01645ab838702ae11145f386bb0f320d6c3248641096217fc4ed44b18d0a48cc00e8a61088a2f9c5ed849917aa0b2c3ca8671116e226c288942d04d911165ed8bd50d0a48cc1c384b1171a11148d244b18d0a48cc00e8a6109322f5419c8378888b0d5c36e801d14c2093c22294151701111624c86030596032c3e88653100d093e0af81570512175c485421d843a0074515421d958e1a14919844517ce093c165821d090e085402c8b57070e055c32486410ce60ce48d2896317191116342821d01ca13d210ec05916ae191c563805916ae0e1c91982cb234a08745f3876d15b2093c25884450d4e2b3c7f288b10a1a231c4068ad4888b12c45639233070e01645ab91a5043a2f9c3b68ad9049e0b2c561855715ae15bc38784450c062b3a258c4b1246511163ca83bf23b21b142868ad4843b2b1c16584b10d760d6418986dd02ae19243208a5303c21114344821c89631264567424fa34a1944558864f15a24f9c1298abd0672093c41988c709622b3a3b6cbe7043246942c1801d07a20ce45158b8d159e180c7f48a490c9e2ac46638ad08c13331c5584583803a21a45154213958e01645ab838702ae1aec288826d042618243238a15246614f43248641123e1db42ff8f2d17ee1e4c2c18899116600745328a9127e62e2c9f389b126051db632486bb14ae101403b460980b22d5c38a8bfd0a1e2fec56382130afa01645ab8bd515a6182432392bc8d2718f4342c0590c8e2d5a31ec01d0969188e2868bfa80b30164ab48ac680b30e3c02c41319a625004098453f9aae3622103c67f0bae018400a820708be24bc30f4179803a05e40b7853e80030004452461d8bb248aa309c621255e071a2fac5d3247110d621a94ce8ba31d3ca3d45af80ee0c2a000c7f70f760002168c27f05a20a944d342d185a219a43a9457980c61576021808e8a8f173ca518437114d14be3678a568a131c1495b44ef854e2bca267c1b10691130605489a4814f282c05344b98e1a0e346e944938bb21bec25c89ca839b0b145cf4127a53e077a027c5ef2715011609386470776055c0de86490c8201143a4873f0e6a007425a8d5b2676040c1d9804f2abe2ec42b285ed0af2073444181f7005a39940ed82ff1c46391418b8964809f1acc2224045a676124c062804f024e124c1dd804504e60c4a145d14520e644bc2e8828a89270eec8e681031731087683090ed1dae0a2a093c6470776055c97e8127018a02fc324864102060a7c93985630c4225e448f821d0df63202093c5d70982191c1dd81bd003a25e43df84b51ab6049c044821b029e05f42494127824e388a260c3bb0976077c3238088897707fc49944b98e821cdc26e8be889570f2c1828ca3038d0abe53a8497188506f61dc93390aba05440de8f470c8e12ba0dec4b902a24ce42c9879d0aba0abc25280150772077c94981db009607f40ff86490206190406289270956005406884bb037a121225dc06f08e2107c5d584dd1b4112ae3248613095512e60a893390b26157431891b312d112b66d18ca716d512ae58084210909124e0ab8a32869300e46de4155929a08743bc83490909013e0aa804e88d31d2461a440f8f36176439a863d0cf226ac5f4440b803a13d21f6ca4109550d8e1b18cce86f30b2c573824e86ef0dfc55d8281048a0ac21aac34b04a61fac0b18a63063b022c31142f7819a49ac23487ca857f4efc03b42a9a21a304c838429b904226e2149c2c712ae21e212ec5d30515092e11a8a0d005108ae85d8dcd20ad088e2ec876c840b018451c41f380c25212047c01d011d079e2eb89ac839f137c42341c988fa120c1018a82829316245208bbe8273) (q (ReplayFast.packedGroup 6 0x3d2c8208081135209dc62894c51a62122482184610a02373483b8db50f663ff425a94bd0d1a0a7458b41bb8166074481c410f83a602cc03b90391ff201042ea82410fee21140e28ceb1f7e01ee150831280a302cc81c8ff900a207dc823405183763d2c2eb81d3016601dc81c8d6d05ae014421890410f7e17bc13a86192a5e092a028c1bb1e96074c05980772022014407280ef096a12bc7df83e5053e4c0c5334051816640e47fc81bb1e96175c02085d504821fdc3dd81d31ada379c03d8ffb00a201542f8877b20824aec0fc40b3a5fa02cc9df8f4a81674044059804b1f7d02ce828802f01de043c821809501661f1c3fb94a31ff1043e82880ef015a043c407904126a63fe2087c07303a6411c087843f0cd629c20e9c2051f7e3fe41198f4b009640e40e98249208e1fdc34088451baa4142102c23304de0814029827884df09bc102c2331e964044077820484df08cc7a590110cd2014c8288ff90a8e528c82087f3101203bc168425597522a02119c25520824efc119425584aa4efc81c425584aa074c823425584aa36bc1fc8ff900c200546b68dcd04de17ec69894c50912190c25184730f662ee44d2426f8376281a12ac081202108ce7fc90390376414433481ff8082173c44893972af9009e013827e83ef071460941d3838a07466098ff8838b10ec21c8f4b20a206ee7fc9011038a517481c81bb208e0204820842d18250716a2e9039202209c47fd82490fde1fec400801d002a35b402981c51f7e0a7c7fe82a718fe08cc820904322ae17bc31881d0838b517481c901104921fdc3e382730376411c66a81c4837706eca2e903883a3175c0f3864a837706ec7fc901104e23fec12487ef0ff609cc340840b1d22178c2f7904100ba39a40e2cffd053a0c4a0ddc681081618820d6c5cf087a262a0c5c46b29c905a6318851f1b9626d401084db0de216b43a2868317ad0246a528b83090a1dc404840ff81fe282a0b2c5d7176218646a18d6481e707f48d988c081572fdc2468ce880df1a1c32c897480a719fc33c806f015a014c99d806101560a843408015198a257a055c445009207440bc406f80de12ac33c86810cfe018400a80ab07d2257a055c67f0d02018400a895f0c2e19e433f805300de11a41f18061002a19fc34086790c1a185c029806f0156145c234874f03a60c041c385bb02764cec29e85d70cf21a0433f8061002a0a742b38569098634441f28a13031607f40b2817d260a03cc48a8b41075103ce03080f300ce2f1c0b4820f03761f8446d8ba90b3a3dfa0b4ca7f14b229944368a8081e72e4c03389c101e502ae2dd84690bae1f94055874f02d224b44b181310d5502ae2eb82a3055a02ac36889fe82cb07f44278061002a119493d86d102ca006408288e682d30fa426e85170da22dcc4ff900718d22164008802101b649fc5a181c50b1a15a2055c9dd134604a4129813080df01bc33c867f12a606b2037c6810cfe018400a895f00a64cec04b80070a7a185c340806100de1a9c34b8749079202ac6e681dd02d235542738eee83bb34cc2738e2682d309243fb87c70baa03d466a8a7f1502298419a93128157367c6bd8d251b4a03d4ac1406f8c2e001c04b80610c8e01bc6b68d331aaa03d44e0406f80de20ac3e98db680df4c340a38f110d460e52029c06f0042006400882b50c2e18342eb86790d0219fc03080152392191c31f88fd02d2014c4208d2101b6213c055845503ba0a8c1da85431a26380c6d584f31c59077605484c10c02071a0b0c445012d014e340805300de006433c8021002223f433f8061002a257c32385d723920ad40b08255078e07fc0fb80071b3e29ec6e68ce10ca602fc4ac830703b909563408061002a19fc33c860d0c2e01bc00c863f0042004447e816912be13741f4892d072905a62eb826f16f209aa0b0ce2321a60d1c28b84dd194d01be33f81610d02018400a895f0c7e19e415a86170c1a175c28992fd00de1fb447b81690a0e31ac36f416980c200544af890f09ba49ba037c513002a01bc21388f70a0e2c92037c513010e54340bf892d01e201bc12a816882c31a0433f8061002a257c31f86790c8e0ad430b85d70a26058418a87ed18fa2104486854300a50c5633c8061002a183433f8cb10bae171c5ac81ff19ae0d5c175808b04e90ad6340867f1b710ab663b82ac835b1a0433f8061002a257a078d1f711ea4a92029c06121d20ad438285d704de42640c38fa30cf219fc0d68dc522e6014c8ad8431146e03c414f90ad057a13ba0d6c2b50e0a175c1378187035a014e0258052835b018415a85d70cf219fc77a801512be13748c890830ba608fc3fb88450fde21bc1f490fd0a2e4624306863f030e3e8c8ad8b5d1ab21c3c21881ad0e3a45cc28a8cfe856b3bd433c867f00c2005415a895f0a2e13741f4830f29162d7467842b5956e018431f86471dea175c33f82070e120ad49578985223a43a45188b331b722c3c10b8ca103da0f4459886a903710ad60308ef50c7e081c3b886790cfe005436e86fb056a20ec48b8517062a2ed4150830f144e522c5ae43158cf23bd433f863f00c2005448b8517231220ec87e86fb2322182c36e82070ee2175c18a8c4b065e204c349915b260a522c14e83268e1f456c77a85d70cf219fc03080150c5a171c28b8b5d108d1a562ee806f0bf6) (ReplayFast.packedGroup 6 0x1dbc0b0c0610415025e04a85ff005a09141e683c704fa071c5668a3e812b077404b80950412381c05b8d19079a0f24a568ee71d1e0f1c6d884190692069c02c40b7815a058204ac09703ba37bc1e683c9295a3874003824d088a33cc01d8095059e069c05b87c70fee094400342cf9c1e0f241e38058849b383c1e483c700b2134c25d4097849a0a040ee8637012d093614081dd088a0a8a0eec24d03ba08261e683c7003a2a2c016824504120f1c02983828483021c045802a83bb09041268d33000e35ec9868dcd1ba238dc0ee8cad1c5909461248d7a848309446bd80071826090421d817d19510906128829d1bde111467980071af6175401d82410fee1f1c1b381a7108a388c2228cf3000e0c1c71b87e70ba238b2155c3c7079a2a2a128c02d048a0f341e384b1060200b412284f4849b09341838f25049a0bec7298e33005a09141e583cd078e0c0413b8e7115fa0c5c58983b7160a2c5400e8aed19f909360038db104921fbc08a8d6704a200ec1da83b7049a4c34792424d805a38cc6d88c8d048a0f2c1e386a705fa0c0c72982771ce2047418b82d9049a0b745498b05162a0aac34781b107aa53fa128c1611a310486334802d0bce001c2e683cb078e2a34302400b805a179c00382cf0016048404b8041112211143f78d1f19ee1fec18b82508017058400543f58d2e51b2087c5891b7e043c0a4847108e6109c63785131a620fd437f840b038e05f44d287770e9215a45d683b509b20c22213c589021e13ec0a484710a020fd44e784731b7e007425a88730eee37045d6874d084e071c18284d31a91109e0be84d313c10fd66ce8bb887c713ec65d43dd8dc62aca1d9d0212056566c81443ab929a11fa1d4c4fb153e00842e4439b835e3f2a1c1cd9b23ce35121b6c06114dd0d4e2da92e504d109463fe800904a10d3600d8013011d0d0e052894d08b50cd60d38004865f00f44619475163e1fda18ac58f0e8215a2174c715040d0b7e45089628337066c68342d7843200744e3419fa8b6067a168c2370b010afe1a6827e856b1d0c1b642ad843e371214ac5ef08c908e611c88f8851f068c39088f084df0074521423386ae49bc4b1846325c508a603994b684430d0c96c421f80a61a1a105c1110d0d04c630b83590ca9049e1a18d3d0416303a084c65901bb018442040c195ca2b047eb81af203502c63198647053a011411c85d7051a26c49f380b101aa1dac3b994ef12062f84344801d06be016436e8725095e1d4c13a93bf01820a2a06ac6330c8e175c4d8828f079a0a7411c81e70582183c06e83a50ea607da058c5d70c8e18cc4d8828d079a0a740228621021202243cc8cd10a360b046418d4500b243240fa85971995008e0588023166902c605d8bef0c8e308405883b7024e246a011c0bb17de191c610802301630b2c00e8a6e8047191c01181bd003a04c2011c647024e01dc1c38023017626f4324864100b2087c1858a5305c22d0490e402381762fbc32385ff008a2b3c10880d50452008c11083370161035605d8bef0c8e30844de86490c8253e416583cd14de035437785b507ea079a011c0bb17de011456782110bfe191c610822900462e5a058c045017626f41c380590e2e25ac0588275163217c418582e9125502c6022801d283a02c2114c0bb17de011456782110bfe191c61089bd0c820f341148a290c9a193c0f38c170be24f9a114c0bb074e0162110cbef18422e5ca7c88b8843f2cd458c8276824f192420240b18c92101459a864706ae049c05d8bef184229bc16583b7043e246c05d8647166a01641d380b0824f0edc0a88126843f02ec5f78647184229bc1658cb8816302b46108b970ca204c41ab80bb17de29bc1658795070e087c12288df244222bc33785ff016208840a88a2c81630e1c05680bb137a2d8402c8b19016209fc03181f6843f02ec09880ad06ae087c3ce81bd00b219241e4871704ee14442b2421f870e02ec5f78c2507162f6c13b82a3052a00a2098c35701762fbc6108a6f0596085460f8d5b096a04c45b28b96826302ec5f782cb217e307c10a813127ce123c60b4131983e02ec5f782cb04a62d040988c171d020e0c397853d070e06d44828ace8263095c12986650a1e04c205dc3ab0f5202ea068c5ef00a6142205dc0bb14de0eac610875324a2307c6ad82170f26034410f80ad053e3a241ee8b96843f14f49288c1f04522b3c1d9821f184a150460e4229a4a2307c2a68c1881a3494460f8793042e565444a8899117a22cc9f98b9707363244ace8bdb159e3c8461240bb87560184114923d0f5615ac03b80bb057e46fc4bb40478cc211f421085ef0bf60b7c0e980d128ca011a068c1d3046601dc0688d648497408421c902c81a3198423e85f70bde243c2dc80d114ad08ce0e9866108fa107421085ef18e9081610287950f16318a102cc010f0e30120e9c1d30cc211f420e851283f330046308339179907de658831283a7198442781f508fa17dc2f7890f03a654dc6b241d38f3a1a342cb41d1893229d20ddc661109e07d423e85ef05be12040dd81d12702366a0e8c5fb03a20d4c51f41d183a2506c51f41d18102071699d81c68377198423e83570bf617bc13b410f88d60522059c5890c790146059903903a635b48088ff90082175412087ef109201dc0289051021e411c0dd843d085e))))) (q (q (q (ReplayFast.packedGroup 6 0x740338a3916a602ac32d8d61090e191431f8a1f0e121ab459382150a220fb45a69303051a2c6c1c58a03168d02c63238b51003a02ae3568d4480cf32d40b880610cd227a407780ab0162300c5328bf906ae191c6028785026252dc4db8277010e0354033820f0aa203d40808387073e08245ea4101800e021c1ab81f7062616bc0b6817701460a8a07ac35708c64b8c9728c0e81ab001c1da926f02a2086c4938463024e12fa058c0610c8e095405881cd14e902c60038061015602c407783570f2219a44f480f90e4a1aa407a8a7b0f4e040404381310c7e191461a823300ce08441c7855110da082406a413180a603ba080c00701de02ac07c87a7043e128c392806104de0d5c33489e912aa52dc286806725fa322c23b85510b120b9a07ac061015602c435480ef06ae1e4433489e90432515c1eb8897118e133406a808712aa52dc03385ff071e21ec3ad86e481ab03541628b8101a62dda06aca6114b2034e1109579196102ae0b8800701de03544cf835900c21e8430b86cb0c8e084c0988a6504ee18b45d486a7100610ac12d870917f209bc0698067041e15440f68bff2a7e142c05540d3800e018407780d506b2185c4cf81310f42087c365827f02fa01cc24380d314ca032c10984dd0c8e2ea41da8aff0a22278453d86d5015a1e2206ac0ef01a60b1416389e901aa04040b880611456018407a838b017a2982080c0d301aa0b1c4f480ef071e05c407ac78b0f421b2c1098131043e1a9c288848701ea0fb206ac0d3058e0b14077810101aa480a080c9e900c2040463140d381de2e2c0698171803a2a2a080c799000e0d6435d80790c82192411a860f13b503be67d83bc81a70f3c1378061149a0a143658617079e03bc069833707aa0f4466787c117521a9c07a81311e5214441f640f5800e185c3d08061079e1964a9f81d514f61c249c192dd0e5503be0308a4d090e123479486591739034e0308a4d079e034c2888a7a81a70f3c06986471751034e8f680d3058a1e5c1e780611b360e3c1c58067170203bc05e8ba681df520c44b88c701de4b5c37440ef8d8e1b145bb92b31741034e1e780611b36014c03080d301ab191c54040d3879e01846cd8015296e0d5c043808b23da51140c1817d070e0e2c51591370612266453040b19e7a29fa053c46b069d022600384fb06d101462c494ba806b14443604027800e00d480080b1204e009c028902d0bae1a0400e816501121ffc257835f27ce2a2a028c00701aa02c48138027277e408401a853d02ae17fc21790230b12043c03289a900a218f403086830c8e18fc32280a70e12034c8098b670dc6317463283b114fd034e0c380279e82009c81680d301ab4cec128902081a710f499d9020804f001c01a80b1204e1a040698165004e4084218902302921bd438084710d1a2c2a013c0b1204e1a04013863c81a702c481386810bae008c43f825120424bcc15140b1803a4cec8108251020203549258d5a806b4cec01a402780963edc2ef9001277e3d04077801d14de3d048008fb701de492c00e82a31472034c43f8a8b0162009a069cff11e821a04251902d04f24d4ca629022806b4084069803501ea1a04251902d04a210f42178f41204635e427d83b31fe103d601a924b01a601848009027270a04040fa8a6f04de03d49e48fb6806b034c0309001006a409c080884114de02ec07a826f27ee3eda01ac0d30cd24084340902d006a408c0ff8ff0806b034c1f684610d0240b43238669204240ac235902502e23d0421e8dd5006a307c612883d0b4215042244171800e034c1f684730d021a0c33d86450c7e191c810902b2002055c0408065014e092c26185fb02e220a46e68ff082e3001c0cc817104ed092e3238061205640042a185fd03be4e6c14f93051fe22ea43398a7a82034084800843b049610b47a080530102408a069c0d3204e040400e8d5a8203034c813822d003a035681090011516351429c843b049610b47a0827120464f9c8a640d3a0020404069863d249600742578d4515163a1c9f3825717a1034e31e8f412042492c06a80d3049a09466098ff0849b10f4218902d204617bc23b850b1d21035680084af1a8a2a2c98186650c6614e421e902d01aa2f22080d021200204047a0863d24960934257846b204610c429c424d8c62034c64794e5094d040631e81010c62492c126957116f50936815900102ae12bc6a28a8b08da146c12b8ff1049a0fec1d94101820e0c84080886b096909368108ff100a216946e642138d9615fa104d44f0b82234c09d881f19920c3a0f9c659052a3aea0eec2cb137106b6481893c82430a341be81fd042502de043808b12f502be2868b48812f07cc25a409583c216b4a36402d815e1eb2005c1b10009001e99d8095012e0824706800b000e00ec04a802d012e082470685ff048a0f2c6bd827711221fd43f8881d0f6202dc0be8d33028e389ca488e0b062e0a1c583860302422c4205bc097000e025401681ad1951025e05b81dd012e093404a85ff005a09141e483cd078e09dc00e8a3f0c7e01fc14c41dd83ba0074155424d849a025401685ff000e09141e683c7066e002c13b80970102007451f826f085e04846738d92849b09341048df2849b025401685ff048a0a9c1048277012e33e46c28081072e0174730420980ee077604a85ff0f02) (ReplayFast.packedGroup 6 0x283c12b925281b3083c10880c9803a2992055c6b70d7e171a033c0ab001a019c058c05304fd019e006808b010e019c29480c9124e02ac029827704ae196c07589130042056c05840c980ce14a400680c901b202ac0298203011609dc12b81fd010e02c448940c9800e019c294800d01564c14045808702fa26942ca91f91ad502e6003821b132d02c665882ea815b12642458a728157007465a800d00ce02e405680ab14fa02c406483b701ea0c2418981f9188a523c34c86bf05e61bbc00980e1239230e42578da9091a14e2064c007015632d4033800d003a02b459780b114fa02e42948c4501922b6c10d8955076a241489b808701164efc184817b0a72233c493948f297a06a468180e1091a30e2064c067001a007465a80ad01562f9444e870d165e081453e8c01042a02e45e68551019230e4981828106e20bc4411881f10fa20bc46988d10e5a07e427484f70a1e313a064c067001a007465a80ad01562f940c68a7d1802085405c8bcd08c20334064850d0a720f0c62740c994fa468c9708c5a8163019c006801d196a02b40558be501722f346008a7d0276052c0a9815101d6016456d8c450c9a199461c857301620814074889c8163019c33286630e4a0edc32482ef03420c2c0f080230b3e1a24257848d01de365a055c067001a007465a80ad017202ac5328a6114b21e54058813b0296054c0a880eb00b228ac53a864d0cc619941088a730ae603240748a81076e19241fe81a103c214f40118689023612bc24580ef86720a2a074c211077e1c34a78855102364b0418c87e28193063403386a705de227438694988163001c00e8067001a32d405c80ad0156296453285290a7202c41db80f506120c4c53f8dbf14ea523c3018339074a38c2058ccb5003a003403380ad015614e4532879501722964530889d071602c435380c914fe1b1c30183390dce078c122822304ed032600e8067001a02e452c86b50d7a1bbc06480e10a1e29cc2338a7681630074530870d07161e541df8a59001a019c937839514560b4c0c6821106de208c412881f104e205c417956f067229fc2878a770ae21b240ac876503de0c9432680c92b2502b6294839f074e0a344768d65052e066c15d8545196200ac189808b13d62192055c2cb196a02c46018511000e003400e8cb5059602c460180e901ea03bc29c849900ce14a45ff87930156086c4aa83b5120a44dc039808701160c2429e89290aea04bc05680c90b7d03d61db898281df32d416580b1180603a400e800d0a72126403385290cc6197c401926f062614441db80aa81d30074006853917aa019c09d814b02a605440758059158e2fe4332818d17ee169c06ac51117fd02c665a82cb17aa019c00680b9177a02c41db80e924de0c4c02c8ac70276052c0a98bf9041e063407592b517fe035401140eb8d4a1cc2074ccb500ce003400e80b905962ef436386a70d6e1afc37780c901c224745fb85390c9e2184301878f17f614345ff40b9a33a094c3bc82750582058c18e40b1996a0b2c5ea8c050e1a00745de86c7016202e402c8ac70a7212640c6820f0596007465a80670a7203543118603031a083c36382cb00ce056407780c901d203ac0f482c1104620941228853102e231c3f08325088620340db82d50fa503be0ac85710782019c23381ef17ee2094920930281ab19942868bf713022fea05cc007044e32d45de801d00ce05441da8b9b10d60c2428686990a722e245fd8d2b0192119c5fb40b18596007465a8bff151e02ac5cd86a70a72180c3c740ab97fe30145ea84b9158d0036006801d196a3512006ca210162018400680ab0dba019c51c8b27169a2cd410b8791285a227c41c80b901aa55ac19b80f501de0fb207ac65b25de46ec61740ef80ce02e4972930327ce191411c40d58172019c32d8647070e2c9c0338b5307162c6c17084f8817300345a680ab01622cd40308a39164e1e44a168897118e125c36e806721222c248f680b90bfe4bbc32383ed16a64c0c1c5828d163502c6033865b01624ffc3b4800d0a52035419b922706a6097c48940d580c228e43cd8b53164e1d9c596890916360e2c1b98d09166902c63cd876700c2003405586dd00ce424451c8b27169a2d4c5968909166a2c6c24b9506801b02ac36e8067001a54fc5c893e6815f089c8ed400d80ce549432d80ab0dba2cd45a280af16360a3415e8245001a424458486c7073e0484169831f1032143444094a6801b019c32d9347040607d40fe828d057a14a412f800d0e36244a006c25f04620cac00640af81561b740578b4b01620354ac680ef000e0ba2077cb5301561b7406a8b7100ce549459387910c8a1a0495b92af1a9612f43148a9b03ea0a04381853d2709035603080670f4e196c29486450c7e27c450984c3097a097c101820b066502c60308a392a4a2c9c10a80ab0dba42443238b530e1a0e2c5918b46815f018451c8b45019a54945938215166a06440588b09078602ba058c51506ca019c3d3865b0a524ffc32386450c7e27c450987230d420d4c4a440ab80ce02ac5a8801d01aa3514308860b01621e8432d929b11ea302a058c0b101aa2c9c00e8a3901562d446a28b350c161844033865b0a5232741408291051a287c58d84c307162d2c9a1882511361444a188b4c816302c45a940d58d5a2d42055cb510162)) (q (ReplayFast.packedGroup 6 0x54404185890b22038c0ae80af27fe057c05c80c5297502be257933b0cb6549407c84af037a1a0415a8db50372082c057415d803a01ec25780710cb6164428881bd056a49ba097c171061d02be0069581217901c60a8807b0b123504025812f032a064c00e8015018a00ac0388063030e01ec25788d9009604bc0c9801d00e2061c03d84af0382065c0a885910cf60bc2038c04b025e06540c9801d002a0314015807b0382065c0fd817b0b12038c0a88591010606f494a8071015e0d5c132412f82f601ec2c480e302a2086c00e84af0b2206f410681e1129604bc0e3815d0742066a0bdc15100f61624090c3b5139103e60e6829108ea12bc32d817a81c70544090407b82a2048407c818701c605440de8189054e01ea0c4c18901f2143400e81910216135c0a880f9277e038c041851115de003433690b91831064607c81510436021c0458d36831303e49df80e302a2143428881bd003a088c61e84d5001a1f7c6228c1914ea12641a34175a6762f6207cc0e3003a005499d807712a9038e07180f9296e00742868d4b01f21e9c34381510cae020c071933b17b205d49e3853d015e3e7c1cc417ba35251dc26b4175802a244a07cc0e31442352c04181510a1a14440de821b003a4bf40298a992b1a2dc426a81751b36191407c92af053e18a20bac9150fbe2cda071c1510a22086c00e80e300a6352c9e381bd032256345b880f9840e502439140e3830e4efc0b993c70a7a1e9c6a580830a1a007413686872a7e03e41f9807f01c61ac41cc8133801a19b207cc7a71a9654fc343888904da4efc0b98a21278e14f40a88511037a086c00e80f9010e0c7c045806f13c6072c0bd838717de309453788dd042a2dfc9bf40f38dc6326a041c50d0a2206f410d80830ab216242c580f30266084c33082ad0436143409980830b1606f42ac806d04ae0e7410d850d0266084c2d484050a2206f423180830b1215642c580f302ea11e40dd829702a21f7c0c483370385062628680830b1205d4101815105ce4a120bac21b0a1a04cc041858b037a1564036825702a2093c3584133810614342ac81bd0b1614440cb825700ca04cc31282c0826705440fd821b0106162c28681bd0ab2065c12b80650312003c203858901e607f424e807681e70c0421181a1032e495a041c50d0436020c07981fd08e60c02079c50d0106029c2c88151037a086c079812f043201b40ad8471049a14d41d0825681e7020c2c8850d037a065c0cc80f30846495c0d040f382a207ec10d80830b2214340de81970332095c0328189066e003c20381cd0a22128c0798bb70f66362c0e140f38106164428681bd032e066412b842108e2128c0a881fb043601940c48337001e101c0e68511003a005407985c7043e05c43d9813303be0eb40e1413382a204cc18840f3810611c42c8850d037a065c0cc825700ca14442d692550c4a0942041c50d0436020c0ba89611cde101c20281fd032a066400785ab08ba2302041c50d0a22086c041817300ca525c6bc85b301e604bc23c81d282eb4f1c11681510a1a086c19b817503be076463981fd039a070c18187b282eb05d410d85970ed6054428881bd03a201b403481c10656213c8d985bb176e0c72195c1d100d2143410d806d038205d40a88511037a108c2da8463063b2da418841d18a1a109421485b301e614440de850d0852118c2da842502ea0cdc10d85970ece4f1c1168151025e11e483684d50f66070e288801d063a30640e88c448107086c2cb876702a214340c489512532057493f84d1150a16cc2da88c1010614dc90b419b8336495c1a041918086070c0c8431f803a0054045808701710c7660c8bf9188e31141bc8a748633007400a847300ca02e2180c06d08490bce35f86b70ddd0b663a5815705b10bc60ea830885df164c10c42e99ed243b4804906121ce174c22642e79af2525c2d980470fca0b7623c820c800f001c5c44169800e05a207fc00701fd0b6600383a482cb001c0b24179800e05e216ac0070981028e00380a2859f001c24942c7800e103a103c007040d079e00381e68393001c0e44139800e04e2046c00701190b1600383748107001c04142c1800e280215ec00718b10ad60038c348557001c38942a7800e25ca07bc00701ed08d6003823484cb001c1324299800e186a14bc00710590a560038d528523001c64a428d800e3372145c00705690a1e00388048397001c0e54271800e2d0a12bc007142109560038b0a84a3001c5c7424d800e2ba2125c007155904ce00381328473001c31c4233800e20ea118c0070e7908860038a0a843f001c6364219800e140a109c0071555084600389be841b001c4d24209800e27d2102c007143507fe00389aa83f3001c1c841f7800e21ca036c00700d907b600385e883d3001c20041e3800e10aa0f0c0070c010756003857a839b001c2bb41b7800e15920d4c00709b9068600384c68337001c25f4191800e12da0c6c0070dc105de003845e82e3001c1f4416d800e0832098c00703a904be00381a8824f0b2c24d8b8482430ed4435411b8df6088a082c0070f361c5422f4101a196009c863814720b103be2cd909081bb001c303406781ba263a006c00d06ae019a075c63f0c8a196c294828d268e494c0fe82570b8e041434e838481d3001c32285290d96196c3d081d5051a) (q (ReplayFast.packedGroup 6 0x1bec0cf400982e2073401d85730ade15c42b681b10aa6222c447888d0f5e1f6c4218e2b0b32106c004814480e303ec0448091017e07346b180e3021e3b3c0ca8f19003a0054038410f817e01e42c88089007211ac03292bb25ea0ca410481a918761c5436040e399a636b40488d63039a175475680911ac603ec04480bf039a1fbc3d7886f0172131476780e31e0d03ee0e680fb09da139c783810f1d9e04a478c842f082621443fc8171048636b2094c039024202fa07dc091039a00e46b184df1aba043c6a6808d1ad203ec44587af017205ec64c8dc71a59043e044806d017d02360e685cd02e200ec217808d07fd03ee01c8091039a358c05f83f90ade15b409c87250aaa04a41db8504811303ec04880bf02e2073401c856f0ada02247718d51036213b42a9888d1086259c0908ee8811303ec05f81710072127c42d888d0112043c090c6fb02371a0416c811a821f07340b881210b9a024478c81551ad1022605f80790b2605c407d849f109220f404881cd007204b46b184df1aba043c6b485cd1baa213464c842f01123532087c0fb00f202fc0878038825b03ec03c80bf039a00e427684e71e0e04b478c810f821e1434a1f412d817e01e42c980fb039a00e42e68dd51926334c2178ecf011313ec6bc84730111043e34b85910bb204e437d932d0e2a35c40db84fd0cf903ee0ef807880f7139c26240798ade15b462a812d017e00e4087812d00f602fc01c80fb0a4215a418a814f00f2025a0a7c56d0ae2053c62640fb833215cc2b68c370ae2313403d94a5090a07f407d41998ada15cc61b812d00f602fc01c851f0a4a11b423581e30c7a15b462e8571189a22a45e5800d00721a9c3b181e50ad20ebc5ff83390725053e27e8130825b01ec2b68ad9012205c40068e2f036234d2094c09102e206bc0da8d6280f702446a080390e92157c01c85dd1176024405f856d198204a4334868303d219640e88a17037601ea094c749096a0ed458b4091807202440f381d3025215cc2b68c3713ca07dc0969315029e1a5c35f865c829f07f42b9856d186e00e434b946d090904b60e9856d03ce04a40fb933317c6310c09d80390d4e1d7c0f581e50eb2317c0ec803901221a5c0e9856d13ca15cc61b812d2506079c0cc814e83ef00e40488697250604b40e985730ada30dc4f281e70a4607ec2b4814f83ee053c4a641fb8e9200e2048c1e703a604a409d80bf007215cc2b68cc1186e310c0fd80910e6e14ec0fe810f294a1212048c13b0252074c0f3856d188607ec2b98c37198202fc01c8569021e02420fdcc0d0ada2f8c01c86a70ebe07ac0f2875919b6267462f81d983b22b620f3c56f0ada31540e9c457017e014409480390b121434a668cdb027600e4353875f03d607943ac8571299a30fc52d8c53181a2a54a4c4129807202fc31881290bba1cfc341864a825302fc01c812908da074c66086310bba079c3a5873502ae08820f3c0bf007204a423681d308d611bc31885dd0ada192c3348683142e0ad448f8531042104a609483070545074e31880bf007217740e984a3094a55d400a879d0e961cd40ff85c7067612ca0efc589017d07661c6949883a70bfc01c41d18e9219fc33c86fb0569073601c8dbf02d1072e27184c4837718bc0dd41c18d020184088827683771d240f18c0e8343007425741258d220494265419f8c620b645e4419b9b7e00e20cbc5890d2e1d2415394dd197e19ec0f14195885e023422741938c5e05b20c8c10f007105c60068cf48143349c0be8c9e813f028404f81708317003465541898b12310a0bdc5730ae22972036c4fb08d61094608852d0b2601b20b8cdf908a23a720b4c00d1c25057675a8437196d05562b7856d2b4d048624f88551c5503e6029820680f7088407f8525098614842fd807a8073003401c40e389f6029a046d1fd082500e6071808d19ea35f42e9803901f238bc99d8e1304921f743f787f71092211424f84031c3e13940b48e2881f33fcc99d8e1281c7023414f81210fba37c46be80e3020e32ac01988b50fde1ebc42484511c3e062c70c804b0172384a071c1211afa023415087dd053e37c407c804b01c612d47098e350492175c3f7884908a2387c190855717ad048615080f9053e15c42b6801d009605543ab87330f8609243f7884908a21c9ca729303024229a41ae8a3c82430a84925812082ab0a8425a84af24964c0c090c50d149d03e614f808d017e1a040068df11c6a038e0258d7d1c26010445a87ef0f5e21242288e1f03163864062c42f082502fe00687dc8153384423580a501520bbc1f640b98ae615c402a8431082902be05282d4811b003471c40838ae615c42e1407b91520232038c681003a175c3188bd7095e12d4237846d0f3a0b540f386df0e2a05da028d33b00f601c400e821b0a1a164407180f90b12020c0a88511037a00540578051018a02fc1a28bc5017236d45db83b51cf211744e489051d0e067c0aa40b982a201ec0578345178a057c2c48b4702420c7a028c05100f502be03d85892976545c03d80710946007410d850d0b22038c07c8589010605442888015018a02fc05788cf1d0e02e41da89c9063e28fc5758d99168d02e6038807b003a005405f80c50946054403b877e815f485c2d992170e8e0a32038c01d002a05ec03d84af00e2196c10d85110a1a) (ReplayFast.packedGroup 6 0x2b1c017833712e22b3a017c0bf158e01845158acf001a125c5c28059005e2b4432c821715ba1e8448c820115be18fc322899b13b61a9c0f1870919ca1612017ca9b00c228ac05f8491158e1e5c10b8add001a161c5c287c91126226402c922110be1f341b293b3005e024c0748ab081270acc0498862818b0184515800d090e128c17b8ad0817f2b742888ad881770074515800d079e2b3c2878add0a1a0ce456c8abd092e1b64643821d170902e62e5832e8153402486980a5828e439a02fc05f0909028609884c30495027e6dc8512813b371c0c380610df61764029817d0c762dc40858a990cae17b44c2828b07de2f0a04dc6fb10ae0a2461e82ce804f2ca4013409988e2108a048c061002a23aa046c2a5050a23ca044c7350e7e0b1c14c400180024762041c00103dd01ee3a18739026101060208baf20b50106020803d200501b6006806c8097012c5a3406d808a4cec036801d002a06f439f87350c8e190425a807b0d7207b4336802280f7191c0de801d1ab6011425a90eb00da1d241dd890515dd01e6052894a80db2fac0a883b90625012e6cc8af7211501261578c18808f196c3699127038d00ee8e481c68073011c01d803900c2005437d8d1c808f1bfc01c403b807217748df80390dfe018401d80490b5e071c0a68178807700e401d86810cf607a40308015008e010c878804b07c2244a025c03b0af1011e5108039053e00ec340867b0f421b740308015038e25440f186f30a221a540fc83ed13de12141508955051a31a4208828f136500ee340867b007207a42ee86dd00c200540f186ff237e18bc39a85c70bc60a841af827f0a1e26dc0df809b018e0c2405e84d9001a19a41f8810118f242e430288ab0ff208fc49c40398f42018400a863f0542191448f80390e0e08cc185403980720a7c02587a1066e1c141e9800d047a4bbc32b806f017600ec2118ec3057e142c0848c328077539465280988073018400a86450c7e1e84340811113b500060948000801317642f786fb0c32000e029863a800300ec00480390002000ca248e96800700ec0008ed5008e10f46098d94800301b43d2804703361f0c21e87330b9e002401c80790d860fd41f18003022e000409f80e5017101e604f80030112092443a812480db01b4041807b008e01cc2b98191011a024478c8f0d09be01e4774846b18a209ec5aa4079828e35a401c82db00f102460468083180e011a046c19100da020c02380090ae615bc2b88db31b4e36b421e809f09be349c0248c27138630ac616841f08d6315a036c08300f6011c039857100da02346d9406d810601ec02380730ae201b4739808d89f6122421e827b167101b601c83e30106011c09b824918261fd421e881d1caa122403691c51bd1020e03d804700e600e42b8819b0322397475780831d5213ec1f1848909b209ec6e793f11c820c5c586408383363ad46c785cf0106066c75a80471b1e528c3f7886f024a0232041c11f09c651d203dc047007201ec37f819b0f863ad46c78191060a3abc6a3806d1d52072cacc887680db064401c869709f60f8c03684d5003604d498a8463085101ee023803900f61ccc3d286ff087a020c001809f0d861a5c7c984ed29ba1d82041c305007101ee01c85730ae2064418280831e3235a4276807b1e1a13ec1f18c67026a11cc0f0407b9b6601ec3da8843039d020e01c830503221bfc023843d0122027404f8d6309be020a04ec047087a35746d38f0709da3e4a048c009007215cc2b884fb07c630a428980130042129402880c6808f027401d8039008e32f43db8c9f0322334c12487f7108a211c0e784ed199a0fd464c40478142027401d80390122189c399817d000622943f7886f00f61b0ca4e84fb07c635e409a82dd008d024601d80910f7a028401d809d01223654004809b007222943f787f710de1f6403d8ec9015213b40cb8ece815300240838043066a031a048c0910011028604e803b00123b543d28cd91b66064403281070086175478c817d002a026c6b4802b09da128204ec03b00720284a338e971b1e02740be885d1a8e1fe44528eb48143002401c9449196d024604d8090813f139c76d880a8123041c00a8043012102763e18009020e0054021809f0123233ca0e805106320fb2041c039101620f4437812505f234e2038c0710e96020c0ab890280e30b0c6b2807081070b6439a816c80e3240c2ec955f0326171a01dc0bf00e200ec00480390086041c04d809d018d01c604880bf03360024038810701360a7ca0e81a701423ad47098df91b1e020c2e780a91b9d02e60d38cec80e301c4217843119b101c60cd815c8077024405f819b00e232dc01d84371d6901c604880bf085e10c403840a98012041c00a804300c605f40158d471b1e045c09f40a1812210bc0068e348123066c0488168813b011409c409b8136027410640918142173404880c4814302fc05087af107a377c01d8db2814302e40bd818b182600e46d98dc71ae902463d7883d1bbe232464980a0811b00e404682ff25e23902046c009007251246a3408980720bfc3ae407985fe3952038ccd90077048401c4009817e01e42c480fb011202fc0b881cd007215bc2b68071001202340d88553111a210c4b380a900763b52046c0bf011202440548d4c8013022404880bf007202340048d690077)))) (q (q (ReplayFast.packedGroup 6 0x41468740a980f63da4869880b0b62043c875407da0c21fd44614009a1ce01ec7b4800921da1a2c83080330ba601f4804811f09d202a43f787f70fea21bc3ec88ad099205143578515034e1524392856721d102a603e900920c2002446190ec80fb01ec7b4906100fa43aca51807d21d6002487690e700f63da43fb884525a2219c869407da1ce0024876948b21a613941a34009801242fc873906100fa4024054948b21a60bfc85982490fde04543f4831701da424a054c0a525e2434a03ed06102764cec05440098012439c182900909ce047c86985e125fa46fc875807d14f24182004c00920124bc408c90d28013439c08f807b1ed200c40a187d50dee1ee43fa800921d6528c830400980f64bf400480c71ed10466830811787f201ec7c9883f021f002448a407b830e4efc0be900921a601ec052c3f9007a05f41fc8f3f011f304c830403d807a402203ecfcb035e0c0c864407b827611040c390bf003a005409d807d0bb2000c37d809d0b6617ac2f6949f0136188403691d700f643a4a0982df13da262203ed0d321da4c34830403da0c2434c12487f700fa023c01e407da1d61eec830813b1ed209fc0548f3f107e01f44bf941321ba424c27d83a905c900f683090d3014a139c873949d007902968698f930cda5274052408fa0c2434c12487f7108a023c07ad1f321d9023e83090d3007a01942fd8277011e004c0a383e321cd00f63368d82801700f484990b3066e047413f906100a617c400590d30baa51d4278861d21d9031e48a920121b9002e01e9093066e09fc2f8805320c23da409d85db280a000c36e90ed05d24bcc2e984891f96002c86e403d866e091413a90b3062e091419b811d04ee418401e87fd21da519c18b90d304921fbc3fd811514be1fa486e8b1d21cd02ee39a80ba808b02dc3a78749008a02cc13b827f02fa0c9a059c5d701c501163a287490a5e2a5c2eb82de801f008c3a2873b001e01142eb8036808b011499d92db0c55011632380b2801f1d3c0ab89910e76003c2c4810f01b9003e2878749022e19e4022933b0e4a0464a34847b003a03d40078019018e144410885611996148c45f41198e921d3c0ab8117035a1a2499d86dd0e4a4b6c5e0825d0645045e39d80dc821f007404b407180e230f435988ec805b00b4aaf4109826e0c3a076c5f10005039e2d985ab01c5020e26c92a5291d016e06e803782ee038a016d1190c41002e117805500e60fac01b86dd1d5a533c21a8eb7067e1fbc3fb84310fb2016c005802d027e047497e90b0805b00dc09e802c8017002ca3a8005023a06bc85a90b3263a062202dc6dd1d5a1fd440e833d0fee1f6401b833f077e3adc07380ed04ea0914169810928ea016c0028119010606bc40c8837064a1d541ec41098c2a10143ef86a3026e02fa083c7670b2d040644485330a6e07f493e89d281f730745678549184903a60da802a81cb007408840e38c3e014c30c40c59a6209d2061c77508f903062e78c9a817f143c94040bb8e7e04c205bc01d002a16a42d981b28007000c30e40a3801a3ffa049c0c1005501e62f885d711e9017612c816680572a6c0158cb5158e01e456c805d0b062b6a02eccb5158e00ac017809315aa1b1403c8ad905ae00341c98791242220cc46386ed0b96205c43e837b0cd2018451589710922017455e834b01750176a1593590bce091c02e91d5082d01e60178cb5158e1e44015809315aa1b14006801d145608541ed8833106e21f446387cf00f22b3c37680a300e602dc55e815926b64d640628ad1081a10cca008887156102de051807901260d2c1fb808b005600345678053080e16f2051c02f196a2b1c3c8802b01262b54362800d003a28ac10a83db1066231c03c8acf0dda014c43e8227014610dc9ac80b6814700bc0498cb5158e01e45678053001a00ac3c8801d145608541ed883310fa089c05180b7957a0d2c53680c325a234c400f40a381262b54567815926b20314206817480f300340158cb5158e00bc3c8801d145608541ed8833118e024c56a8adb10e22b3a015c02b196a2b1a015c337012600bc48c800d0f220ce455e8a9b003a057c51580bb15b2089c56780bf15b60d54558802b190e0b843b892ab048a09646988079244220bca63838706fe0e0405180b719622f1203cc2e1003a28ac065800d05060ac45688281033a2cfc1d18566805700745158acf017e2b6c1aa8ab101762b643d3821525ca00bc3c883cf12320034561821d07b220bc910881f005609141418ad10946257a015c7a7044e057c04989191a0a0cb40b187710ef20b4c9078ad7049a030c045808711ca165403c802a81872f1496881c6817f0074515809315aa00bc006871f15a2182424c8603042a0f3c00680cb100e0a4c12283871576016205dc01d14560f3c05d8adb024e543c1c3805911262aec1bf922104a60a049248ab0817700bc00e8a2b0f220d545588acf01960f3c0068497285a2e14449838700b248841bb4093996a2b1c05d802f159e143456c8cb5158e00347cc897101860184515402f805e2b6c05f8add003a28ac54d80932a8a2ac4927950e81272b7404986ad158d024e55e80bf005e2b6c00e8a2b0936085c2be8add0a1e2b540ac86c9159e12d4a188c7b2b2e2b442069401249e2ac2017c02f156e00bc1b08adc805f02fc0308a2b001a) (ReplayFast.packedGroup 6 0x17bc059406d8bda02ca02ac34525b1013e0288bfe809b17cc04c404b869602da021c3fd13a900d60068c9680630b4493b401b801a1022008c6490469003e170832c801732d40be818700220c4c1878b9b076e0e7c169800b001a05f400893bf159600ac5fc80551891002e0c3817d00220c4c1c3800b090e16240068b6e80174efc007801d002a05cc0be818700220034018863f0c8a00d4005830f003600ec28687a709b21f7c0dc8b3707e62eac03c866c8017002c5b34035806236bc008818702fa003400e810b02e60c4c187839f053a006c15d803b0d9a1e9c0ea40318022061c0be800d0062003c0b9801d06260c3c1cf829d00360aec72d92a10d9a1444041893080630034680801102fa007408585630c42144405f8e5b07cd003e9df817d030e028c00e8011006a00ec9df818302fa061c008800f13ee4e140e1400f80a2143428893bf003a042c0b9817d030e004400782e7006228bc51a84d90d362dc4198804a806b4484884930d20dd00c6006812b18310046008803100860134a3381870bba05cc288850d00a200d4231949726560f94025c1330a9d010e3a4873f1b7100c60048011003a396c006801a8013061c04e80111a4601842ee803b0011004603685dd00860204025867b030e0fb401886470021012e04081e90095010e0218591003a01fa025c06d0bba012c01a40438102010c027408180da012c153404f83d2191c6074043803a01b40c3804d0aba042c0c1817d0bba1bcc28785110d76102c0218097009e07a40c081010b6d01fe34184b480db018c2ee818700da02340c1817d003a371c2bc810b01121be437986950a2202fc05d81010ad2020407f80630bba061c036808d01121bcc0f185110df2007403f857901ee0fb2080c3b503ad01b611b85b500da09a2044c5dd00c6022407a40ff8202112caba40f781ee0a7417e930326a2098a07bc18302fa061c151844706120adc47482c50419022639a80630e7e08143a58157277e040c59d406d8b761a645af404b8d760074036807f283a061c0be810b277e1adc3a581570c8e5674044806d0e7e1d242ee892b01ee12d4257850d27ce4a0451f804a81ef055c04f8db91abe468c112802a81eb0d4c3604081854e1a9c030803b0c8e03d2004c647293e18fc0308173002a144c3608d4f03d20204004404f80c200ec00a8519009e1a9c07a404f80c2005431f8b668087018403f864718fa1914008403b9a162cd2008c011080a071a008c631002211740308015007603e433f86810ee21c64634852b0986245c6dc804e807718c4008845d0cb2018400a803b08d61a0c25180f701fe247c289403b802218c422e8061002a27e40c1817304ee196401d829d0282273434389a303460aac23c8bdf179d00ee32c80110c62117403082772646010ca9f8889054600ec0d188f080770ed42db4011802202bc01d4069803a15f408b80490a9a01a208bc117092e30942a58c188233525c69881c6822f2a042a58a74822b331c257801282270edcab995390dae0f7a087c49906f104165fa820c811b023413340f594722d345a981db1696085c3858584810b007404240ed819608543ca94c7052620bc2ff922103e209ea06ec5912635031e600849914c902e60338012815b12d400940a995e2474a050c5d70c25002e34080a102fa003400540a180a6182c00e850f0dea01fc30887a1002a121c0548659014207ca054c01d0a222102052d565002a0eaa04dc00d1ec10256565881b0fbd023e08980ad1872123453e407b890e356c75d884080d301b4015405f801a004a02ac29b17b9013604e8d9080671764071403180ca017a009c07b00160024047948b00650026004800b009a023c27d8df50a4651ac0348210801701ec7b480092012006c00990bf0016136427d90dd00aa418499d90d3122a2512009c09520124184869801304921fdc42280f50036014c026830302ae026a009d00900f6029487680130061029686984f1107d01f613f80530df61764a02404d809a43b403e809521a6504c08c4095a5fa023a026d33b009901f603e808f8036002403d8279091200c203ec01b00f6014c03e90ed0df61764182940480fb522c026d0d321d213ac1a3401b80f60024002801b25fa00ce8698915011d006e2f784fb28d6108c00d92810b5a1a7c5b8877501b900160028033201200c400990ed09e24cec869401380f600241f18013239e3cfc6c14033a1d6002403d8f6920c200cc0bf90bf014a434c026809521ba10dc06386e3272100c603d8f6921d64184a5187f70f7600cc76c90dc800b0014804803100fa01348759061015242fc05c80c7a39e43b205cc5cf001201ec7b485f50dc61fd43f888ad0f62517c1ee80c7216502a6002817f201101f603d883e80630014804948b068d001603d8f690062002403e86f720c200148768143023a42cc05c90eb0152031e6c390dc817302e4004807b1ed200c403e86f70276050c08e90b309b213fc2878e210a1a1df49578337254a06e205cc07b1ed200c403e86f7000a050c08e90b321da00246c3906100f63da486e80a921d6176c86989150b8902a621b80b8800b418403e86f700f63da40188143000a0474859811705fa434c8649449073501f642187f5001201ec7b4906100fa43b434b80a90bc2528c87586fb195e188436080130006)) (q (ReplayFast.packedGroup 6 0x146b240a18066028205bc4f10b4501a610a806880ef001403b40b18cca26ea056d33100f102ae256800881471f94051821080af068498183bc803b007402b40a9803a031a00ac0150155028e00a8342811f00740474043802a010a04fc01d0599027600a8526813300544a64097802a09c204ac0151425024600a8220811b00544c64089802a24aa041c0150cb901ee00e8a3880f30074512406f803a2912035c01d14a9019e00e8a5080c300745254015803a005202dc79f1a6209da02bc00d183230946118a6f0356306a029c21700ae01445f84049803a356c05640458fbe2f1a01dc70d024500be00782868037006c00e80051ab5006e6118b41003600ba01ccabb04b200c600e801501a500be00e8a6f00a20cdc015802f00a2089c0af801d090e14f407d8db9270a01243b4876b011e143469883310906136401d402f80a22d8410a8791001a0f6441b88310fc222f40188c25027600ba018c18f258230744ad8bda805f0cdc96c8bdb06d6002200dcb35090e2d043ce8337008a36e2002c0330c8a18fc99d800500a619e433f800300b6002c3b881c70c2600c42f882330d26156c98240058072006c0378487000a4cec099800d0c8e15a40178d7e8073006c03780670cb2121c6b08c89000a018403d848303fa00e40a8806b010501be037803307ca001499d801b090e04cc323805116c101be01983e5011a54fc00d848704da001499d8133001a191c0308277048a30945378bef172e305c3c580cf298d015e1078215158900e600d8487000a196429f8eba8037191c02b805f26761a0c0198659000a024424281f52432037c06d84a30d02018400a8cb112a2002c120806f00720c6c2b4800d003601e4044406f80ae19640028091090a036c03080150066037c658895100160904045820303fa3a1c02f84a30d06191403781c104d60bac2fc86c102124e2a048c091006602c4019805700be024423786310d02018400a89b7010e0412048c05f0d020236002933b166a003400b408997662f4c18690d107e2133c82d4079801a0c345d98dd1177501c67ce954d087a3a4a02bc05700e200cc0588b3480e34cec02b800d000a1164009405780ae003402f86810066002c13b824507da0f9434180730c8e0db460b8c2517de033410a80fd0f961f34910883505061ca45cb80eb17b5015e02f868100661a0c33d93bf0c8e0014334800d17760fc4974817d029201045d9830d1ba2436486785e5018203cc36e82b521b500160198005298a4cec0e3914d04ee002a002c659000a002c02b805300e23584698817d0c8e00cc322863f02d602244eb4071800a015c32c85fb00c205f400a803300e1015e002800b00a6015a002c00500a652da002c659000a00cc2eb867f00b601e43178233015246e40e240058066001495081c4800b196401982b927ce10748dc80050d0619140784089806609dc14e835080eb0edc1ab830b0612235417940718d06244c0f4812e80df00cc31f864512022db45d5406d8ed213f4126402d806600b2034c9570ce1015638b8c80808f054c11d403fa99a1364185403b83fa07d40838536806b08440a581a4800701c401980030be202746df81c680671d4c0c38032805f01a460f40178016507a004cc19168e0d5c01a8009188a007453a8499005e2d1c0068017173e04545e3933b0455005e5a38017001200bc00e803500a200ac6228c470c062fe453a821509320034328803f052601d4624805902262f1a01ac511002d00be00b8677168d005e0048c45188612540374009968e0184a288017005e14441578008805f005c1b18b46802f191c5a3945117f2018453a8053001a3124017802b137220dc44d8035002e0184015800d168e51445fc89b9106e226c01a87cf00c229d45a3945117f20854029800d2a7e30c4114926a806b310c15788e0805f311c5a3945117f2018453a800d02a2014462182af0cea00d45e3805518f1005e246953f186100266248bf90dba00d463c838f017a00ba002c0050066061c002c00b2676191451080170d0e1e9c0e380090c8e018400a806d122617ec0998955008e09bc01d8004808f17ec3d3940104be019c023406d8c8a288400b86870f4e071c004864700c201b409992e5237101b600a803b12aa4b94023d0f90219005e0e3809125ca330a004cc8900c2005428880171ac21f0434c8dbf0012011a019c00d003a0444019806d0c8e02341ab8a21012e0d141ad80130d0e019c32b850d084605d42a7403380da18fc0bf85ff0d0203e406880330026019c286933b122a025460c406d830a191431f83570cb20224340870500da03e433f80d101860724292852b1b724e2a044c01d022219640b087a70111025e3d380b881130d5c044408d86ae03940288089803a00ec009408398e60a8473d40818f3e0312008c00b02fa01c413985d7002214748e340118102002c03b801d002a1e8c30786f500220952040c00b02fa01c413980e700da00a4118831280ef00746ad806f801a18f40094049a54a489c3b486cf013d00fe16480cb041e26e41c7883701da1f3c9f14033807e1bf401982d908c500fe18182f91b7e012418290f521b2433485b900f07e200fa024cdbf00ee018408887490bba1bfca4f8dbf00ee07440308013060a42e4024858b00de306203ed46700f901fe65d888480f3) (q (ReplayFast.packedGroup 6 0x3c00b801300164cec3718015008202da000c00304fe01f400080cd00b5000e13f800f002e004c005933b1dae1b8c02080010952016c27d8002800300045dd40178002419a00ac00120b5004e0008fee801f000482b400b800241a2001d063000301dc01980030002002428880bd061d000699d80330012000418986990186001e03b8003181d000600482fd05ea003400380770002373460980b50025001e00680770002011485d40018012061c9df8077000600441f2850d001e144400a8017001600742888b5107ca013c1a6800300e62cd4003800127ce018c13483530b5203d41764001805e00043e8807a802f019405c8428802b003c00880770a220144042850d07ca0fdc0058589001a00aa007c07707ca004400a85110a1a016c13b8087044e000c005801d002e056c00780e1031a34aa00bc0870162022c05c8666802b01dc286805b07ca000c00885110016005417180bd072900562c4850d000601fc05e800d0155002e099800d007a002c027400f817209aa005c0731826006c0074001802e0054000800b002f00fc5d1400b80422e7c00586a90032005c011810f0dd6233402888390159008e00586a9079e2bd4030800d00a601441ab839300461b1c5ba401786722e7c005801700320f3c0148b4100de01443018aa90f2a07741c7802680530cdc5cf800b00a2003401140278d5220cc41888c7117a1b943ad81228047008c03c80271371008e57a80290e52008a014c6a900321e544198835118e22cc0138aaf0c061264a8f4027906222f457a803b00472e04170805d0061002e0018019079e2bd4014806b00a20d5c55c8c250c061264087833916fa002c0344021974e005e01f80170a22019a00bc0190596012a000c00115e9005633b8af480170e1c57a838900722e1a004c00d00120122003c6dd0069000e00185890f3a00dc1db8641000e1174010871119c6000c00e846f06420054044933b196a00cc06181bd015e08440498bc500462f1c3d9811b0e6a009c19d827d1549001e3248003003a00540418033002e001c242800b002200244a840078e2e1cd43b88003076e007400a8473005a164c0038009062100b600a80890bf6166a005c0170e6a1dc43248003076e007400a8083011200cc3ce8043090a080c06f80db005a096c198800b008e2542016c7170e6a0edc0198bb4802f0edc00a8089267600cc061879d0ea200b419d81ed002d00561db86410f3a16d400a8b00806f000c1db801d0c921c542ab803708da472c04140378f3a0edc06185570e2a00b499d86490c8200cc09880950352024436d85f71632005e13b800d002e008a015c02b004a2a82001c79d00660edc0618db90006030405d896f006d011619b83e50a1a14445e284d90089012e2888048807f15f403b4037806609fc0068b350027004c0624035956a00ba016c5d9006d0016002802c805f00145a74029800a027a012c00515dd007e0028620803b00140d04019800a2e92009c005018600b2008c0050021003e007800d2175003e9df809a801305fc001c50d044e01440a9814b0a2205bc00185890b16002405185b30b7608e400286db001e023c02f400f8b6618d404e84531a6200ba004c0050012000c2c485110296054c00683e5001e023c009400f801a143404c80a5109e34c43bc827701de33ba004c0030b1214440a581530a1a039c00280a3001a1884009808f01020292001c51125a205f400480e7000600142eb80b30052028461e80bf0f3a1d440258054801300240be8dba8013007c28892d102fa143400783070032002406b8d31038e09ec577401996420022007c00f003a1a1428892d102fa1434028924b004a34c42fb827501dd003e34292d102fa014401a8025006a003c342816f0296054c2868227012e34c421484230032177418593e715f500d600f801d0a224b440be850d05f60c1c01a8d3125560f9400684ad178d00d6002813307ca0a7413f8057283d003e00f801d0a224b440be800f05f60c1c01a80d7001100d62868d31023209ec9558b51169e180c59083e5178d003e34292d102fa01440078025804a28640748070801f492c00f801d02de14440a5815325a205f4286822700a2025c698842903fa006401f8035001e34c413d9090807f50ec04680a700b24c6a00fc50d007e4a0c2d685bb017d0076288814b25a205f4286807509ae01b465d928309b253442da85bb0b5a1c6407180bf0a1a1364028924b0aae2874027801d00b218ac00f80dd009a0af203ac68525a20024028802b02fa138400183072496253c02c943b00ea443477c82a880eb06d44ec8dc2809f2c9c000c077009e2fbc113879d001a000400280a9002606840708665198e4f4414a8074800303345fd8077009e2fbc0de802b01b21e740618c030d8a03240068b8b078a032c0028c01018e02a43018651262e201c000893b0d4e09143848073076e0d5c3a880bb04f5013e00280770afa033c027802a819f300460280c317de02a4130800d0186300c0668bfb0e3e2fdc4069317118a2e2c40f93d126064ea45ea40cd8a1a01da024c0050091031e600878d0f26035460140c5a6763cfa061c51100ed009e3e289fd004d00ee1c6803a80370f3c00d40c1800a55da05fc00529f502f600294ec80a70854029406d8ef201b205dc00502c900a600280288173) (ReplayFast.packedGroup 1 0x30c000801f001a009400b40018012030c00080050022000600683570002000c00780c3196a2d0497280068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35972 : (runProg 6 (evenMask 217) (s35972,get4 s35972 0) p35972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h76 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R Z7084 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R Z4652 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1736,(R (R Z5722 u38 38) u102 102),Z1736,Z1736⟩,⟨Z2655,Z6326,Z2655,Z2655⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3722,(R Z7262 u82 82),(R (R Z167 u12 12) u20 20)⟩,⟨Z1023,(R (R Z4875 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2027,Z5903,Z2027,Z2027⟩,⟨(R u118 Z2897 118),Z6500,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z383,Z4034,Z7637,Z383⟩,⟨(R u90 Z1326 90),(R Z5221 u20 20),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2223 108),Z6063,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3114 108),Z6650,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u76 Z608 76),Z4470,Z7793,(R u76 Z608 76)⟩,⟨Z1496,(R (R Z5445 u38 38) u102 102),Z1496,Z1496⟩,⟨(R Z2476 u44 44),(R Z6182 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3261 127),Z6829,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7118,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4724,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1810,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1810,Z1810⟩,⟨(R Z2698 u100 100),(R Z6372 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R Z7404 u88 88),(R u65 Z227 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5067 u20 20),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2055,(R Z5964 u82 82),Z2055,Z2055⟩,⟨(R u113 Z2956 113),Z6542,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4180,Z7672,(R u1 Z420 1)⟩,⟨Z1364,(R Z5256 u20 20),Z1364,Z1364⟩,⟨Z2327,Z6099,Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z6699,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4520 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1532 90),(R (R Z5475 u38 38) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),(R Z6207 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),Z6855,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7144,(R u1 Z45 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4782 u20 20),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1843 u44 44),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6411,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u86 Z285 86),Z3849,(R Z7506 u88 88),(R u86 Z285 86)⟩,⟨(R Z1180 u88 88),Z5127,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2096,Z5999,Z2096,Z2096⟩,⟨(R Z3012 u106 106),Z6575,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4226 u20 20) u106 106),Z7714,(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z5275 u20 20) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2351,Z6126,Z2351,Z2351⟩,⟨Z3215,Z6737,Z3215,Z3215⟩⟩,⟨⟨Z705,(R Z4560 u100 100),Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5605,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6242,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,(R (R Z6903 u82 82) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R (R Z7208 u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z963,(R (R Z4840 u38 38) u102 102),Z963,Z963⟩,⟨Z1977,(R (R Z5814 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6458,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R Z7535 u88 88),(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),Z5166,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2142,Z6030,Z2142,Z2142⟩,⟨Z3082,Z6608,Z3082,Z3082⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4344 u106 106),Z7755,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1439 76),(R (R Z5296 u20 20) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6154,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),(R Z6794 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z723,(R (R Z4602 u38 38) u102 102),Z723,Z723⟩,⟨Z1655,(R (R Z5675 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u113 Z2575 113),Z6278,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,Z6997,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R Z7088 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z4678,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5735 u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2671 u20 20),Z6339,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u76 Z178 76),Z3741,(R Z7291 u82 82),(R u76 Z178 76)⟩,⟨(R Z1046 u22 22),Z4891,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2035,Z5931,Z2035,Z2035⟩,⟨Z2912,Z6518,Z2912,Z2912⟩⟩,⟨⟨Z394,Z4044,Z7645,Z394⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨Z3124,Z6660,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4478 u38 38) u102 102),Z7819,(R u76 Z612 76)⟩,⟨Z1503,(R Z5454 u100 100),Z1503,Z1503⟩,⟨(R u108 Z2491 108),(R Z6190 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3267 63),Z6836,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3602,Z7122,(R u65 Z32 65)⟩,⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1815 u100 100),(R Z5762 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2713 49),(R Z6379 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3799,Z7450,(R u65 Z238 65)⟩,⟨Z1132,Z5089,Z1132,Z1132⟩,⟨Z2076,(R Z5974 u88 88),Z2076,Z2076⟩,⟨Z2977,Z6547,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),(R Z4202 u20 20),Z7682,(R u65 Z437 65)⟩,⟨Z1381,(R Z5260 u20 20),Z1381,Z1381⟩,⟨Z2331,(R Z6104 u82 82),Z2331,Z2331⟩,⟨(R Z3198 u54 54),Z6708,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z676,Z4530,Z676,Z676⟩,⟨Z1536,(R (R Z5480 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2525 113),(R Z6212 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z6873,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,Z7159,(R u65 Z66 65)⟩,⟨Z935,Z4802,Z935,Z935⟩,⟨(R Z1892 u38 38),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6424,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z300,Z3861,(R Z7515 u88 88),Z300⟩,⟨Z1192,(R Z5141 u106 106),Z1192,Z1192⟩,⟨Z2108,Z6004,Z2108,Z2108⟩,⟨(R u63 Z3037 63),Z6579,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4238 u20 20),Z7727,(R u76 Z486 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5279 u20 20) u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2358,Z6132,Z2358,Z2358⟩,⟨(R u118 Z3220 118),Z6745,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z711,(R Z4572 u100 100),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5619 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6250,Z2541,Z2541⟩,⟨Z3380,(R Z6950 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R (R Z7214 u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z967,Z4855,Z967,Z967⟩,⟨Z2002,(R Z5818 u106 106),Z2002,Z2002⟩,⟨Z2859,Z6470,Z2859,Z2859⟩⟩,⟨⟨Z356,Z3978,(R Z7548 u88 88),Z356⟩,⟨(R u90 Z1268 90),Z5179,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2146,(R Z6035 u82 82),Z2146,Z2146⟩,⟨(R Z3094 u44 44),Z6619,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4360,Z7765,(R u79 Z556 79)⟩,⟨Z1464,(R Z5308 u20 20),Z1464,Z1464⟩,⟨(R (R Z2400 u102 102) u106 106),Z6159,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R Z6799 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4610 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5679 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6283,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,Z7019,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R Z7094 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4696,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1783,Z5747,Z1783,Z1783⟩,⟨Z2684,(R Z6362 u88 88),Z2684,Z2684⟩⟩,⟨⟨Z194,Z3756,(R Z7311 u88 88),Z194⟩,⟨(R u86 Z1053 86),(R Z5058 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2039,Z5954,Z2039,Z2039⟩,⟨(R u49 Z2932 49),Z6530,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4146,Z7651,(R Z403 u88 88)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5244 u20 20),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6080,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3151 127),Z6670,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4498,Z7829,(R u15 Z634 15)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5460,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u108 Z2497 108),(R Z6196 u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3271 63),Z6844,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7128,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4771 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1822,Z1822⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6388 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3828,(R Z7491 u88 88),(R Z268 u22 22)⟩,⟨Z1150,(R (R Z5093 u38 38) u102 102),Z1150,Z1150⟩,⟨(R Z2080 u102 102),Z5984,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2991 u26 26),Z6556,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4210 u20 20),Z7691,(R u65 Z447 65)⟩,⟨Z1390,(R Z5266 u20 20),Z1390,Z1390⟩,⟨Z2341,Z6110,Z2341,Z2341⟩,⟨(R Z3202 u54 54),Z6720,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z689,Z4542,Z689,Z689⟩,⟨(R u86 Z1540 86),Z5503,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2529 113),(R Z6222 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z6884 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7171,Z88⟩,⟨(R Z941 u20 20),Z4809,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1897,(R (R Z5805 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u63 Z2815 63),Z6436,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R Z7523 u88 88),(R u79 Z328 79)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5157 u38 38) u102 102),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2125,Z6014,Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z6588,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4248 u20 20),Z7737,(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1431 90),(R (R (R Z5283 u20 20) u38 38) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2367,Z6139,Z2367,Z2367⟩,⟨Z3226,(R Z6754 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z715,(R Z4588 u100 100),Z715,Z715⟩,⟨Z1617,Z5638,Z1617,Z1617⟩,⟨(R u49 Z2549 49),Z6256,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,Z6971,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3701,(R Z7234 u82 82),Z139⟩,⟨Z1006,(R Z4865 u100 100),Z1006,Z1006⟩,⟨Z2009,Z5855,Z2009,Z2009⟩,⟨(R Z2882 u54 54),Z6482,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z366,Z4008,(R Z7554 u88 88),Z366⟩,⟨Z1277,(R Z5211 u20 20),Z1277,Z1277⟩,⟨Z2156,Z6042,Z2156,Z2156⟩,⟨Z3099,Z6631,Z3099,Z3099⟩⟩,⟨⟨(R u76 Z599 76),Z4424,Z7776,(R u76 Z599 76)⟩,⟨Z1471,Z5431,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6168,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z6808,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4620 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5713 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6295 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R Z7042 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7112,(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z4712,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1789,(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),Z1789,Z1789⟩,⟨(R Z2694 u100 100),(R Z6367 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3761,Z7379,(R u1 Z213 1)⟩,⟨Z1075,(R (R Z5063 u20 20) u100 100),Z1075,Z1075⟩,⟨Z2049,Z5959,Z2049,Z2049⟩,⟨(R u113 Z2947 113),Z6536,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4154 u38 38) u102 102),Z7659,(R u1 Z408 1)⟩,⟨Z1345,(R (R Z5248 u20 20) u100 100),Z1345,Z1345⟩,⟨Z2303,Z6090,Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6691,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4510,Z7841,(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),(R Z5469 u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2509 49),(R Z6202 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6849,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7136,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4775 u20 20) u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1830,(R (R Z5793 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u113 Z2743 113),(R Z6399 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3832,(R Z7501 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1168,Z5101,Z1168,Z1168⟩,⟨Z2084,Z5992,Z2084,Z2084⟩,⟨Z3002,Z6566,Z3002,Z3002⟩⟩,⟨⟨Z455,(R (R (R Z4218 u20 20) u38 38) u102 102),Z7698,Z455⟩,⟨Z1401,(R (R Z5271 u20 20) u100 100),Z1401,Z1401⟩,⟨Z2345,Z6119,Z2345,Z2345⟩,⟨Z3210,Z6727,Z3210,Z3210⟩⟩,⟨⟨Z693,Z4550,Z693,Z693⟩,⟨(R u90 Z1545 90),(R (R Z5589 u38 38) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2533 113),(R Z6231 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z6891,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,(R (R Z7204 u82 82) u88 88),(R u1 Z102 1)⟩,⟨Z951,(R (R Z4829 u38 38) u102 102),Z951,Z951⟩,⟨(R Z1919 u102 102),(R (R Z5810 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z6448,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R Z7528 u88 88),(R u79 Z340 79)⟩,⟨(R Z1256 u26 26),(R (R Z5161 u38 38) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2133 u106 106),Z6019,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z6598,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4332 u100 100),Z7747,(R u15 Z531 15)⟩,⟨(R u90 Z1435 90),(R (R Z5292 u20 20) u106 106),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2378,Z6144,Z2378,Z2378⟩,⟨(R u63 Z3235 63),Z6772,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,(R (R (R Z4594 u38 38) u102 102) u106 106),Z719,Z719⟩,⟨Z1630,Z5660,Z1630,Z1630⟩,⟨(R u113 Z2569 113),Z6266,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,Z6979,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3716,(R Z7250 u82 82),(R Z163 u12 12)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4871 u38 38) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2016,Z5882,Z2016,Z2016⟩,⟨(R u118 Z2886 118),Z6494,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z375,Z4018,Z7588,Z375⟩,⟨(R u90 Z1318 90),(R (R Z5215 u20 20) u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2214 u44 44),Z6054,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3109 108),Z6640,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4454,Z7783,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1492,(R Z5436 u106 106),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6823,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4636,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6311,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z7052 u82 82),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R Z7085 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R Z4660 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1737 u38 38),(R (R Z5723 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2664,Z6334,Z2664,Z2664⟩⟩,⟨⟨(R u76 Z172 76),Z3733,(R Z7274 u82 82),(R u76 Z172 76)⟩,⟨Z1037,Z4879,Z1037,Z1037⟩,⟨Z2028,Z5907,Z2028,Z2028⟩,⟨(R u118 Z2899 118),Z6502,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z386,Z4036,Z7639,Z386⟩,⟨(R u90 Z1327 90),(R Z5235 u20 20),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2224 108),Z6064,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3116 108),Z6652,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4472,Z7795,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1497,(R Z5447 u106 106),Z1497,Z1497⟩,⟨(R Z2477 u44 44),(R Z6184 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),Z6830,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7119,(R u65 Z29 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4728,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5759 u38 38) u100 100) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2699 u100 100),(R Z6374 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,Z7412,(R u65 Z232 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5070 u20 20),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2064,Z5966,Z2064,Z2064⟩,⟨(R u113 Z2958 113),Z6543,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4186,Z7674,(R u1 Z423 1)⟩,⟨Z1366,(R Z5257 u20 20),Z1366,Z1366⟩,⟨Z2328,Z6100,Z2328,Z2328⟩,⟨Z3175,Z6700,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4522,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1533 90),(R (R Z5477 u38 38) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),(R Z6208 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),Z6865,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7151,(R u65 Z62 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4783 u20 20),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1844 u44 44),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u118 Z2790 118),Z6416,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u86 Z287 86),Z3854,(R Z7509 u88 88),(R u86 Z287 86)⟩,⟨Z1181,(R (R Z5129 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2104,Z6000,Z2104,Z2104⟩,⟨Z3018,Z6576,Z3018,Z3018⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4228 u20 20) u106 106),Z7715,(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1422 90),(R (R Z5276 u20 20) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2352,Z6127,Z2352,Z2352⟩,⟨Z3216,Z6738,Z3216,Z3216⟩⟩,⟨⟨Z706,(R (R Z4562 u100 100) u106 106),Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5607,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R Z6947 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R (R Z7209 u82 82) u88 88),(R u65 Z117 65)⟩,⟨Z964,Z4846,Z964,Z964⟩,⟨Z1978,(R (R Z5815 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6460,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3882,(R Z7536 u88 88),Z349⟩,⟨(R u90 Z1264 90),(R Z5173 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2143,Z6031,Z2143,Z2143⟩,⟨Z3086,Z6615,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4348,Z7756,(R u79 Z550 79)⟩,⟨(R u76 Z1440 76),(R (R Z5297 u20 20) u106 106),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2397 u106 106),Z6155,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3242 63),(R Z6795 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4604 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1656 u88 88),(R (R Z5676 u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,Z6279,Z2594,Z2594⟩,⟨Z3458,Z6998,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z7089 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5738,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2678,(R Z6350 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z181 76),Z3742,(R Z7308 u88 88),(R u76 Z181 76)⟩,⟨(R Z1048 u22 22),Z4898,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2036,Z5939,Z2036,Z2036⟩,⟨(R u49 Z2920 49),Z6519,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4048,Z7646,(R Z400 u88 88)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z5240 u20 20) u106 106),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u108 Z2274 108),Z6070,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),Z6662,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R (R Z4480 u38 38) u102 102),Z7820,Z618⟩,⟨Z1504,(R (R Z5455 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u108 Z2492 108),(R Z6192 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3268 63),Z6839,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3604,Z7124,(R u65 Z34 65)⟩,⟨(R u79 Z793 79),(R (R Z4759 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,(R (R Z5768 u100 100) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6380 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,Z7458,(R u65 Z239 65)⟩,⟨Z1136,Z5090,Z1136,Z1136⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5975 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2987 u26 26),Z6548,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4204 u20 20),Z7684,(R u65 Z440 65)⟩,⟨Z1382,(R (R Z5261 u20 20) u106 106),Z1382,Z1382⟩,⟨Z2338,Z6106,Z2338,Z2338⟩,⟨(R Z3199 u54 54),Z6713,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z677,Z4532,Z677,Z677⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5491 u106 106),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2526 113),(R Z6218 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z6878,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7162,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z4803 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1893 u38 38),(R (R Z5802 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6426,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3862,(R Z7516 u88 88),(R u15 Z308 15)⟩,⟨Z1202,Z5144,Z1202,Z1202⟩,⟨Z2109,Z6006,Z2109,Z2109⟩,⟨(R u127 Z3045 127),Z6580,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4240 u20 20),Z7733,(R u90 (R u76 Z488 76) 90)⟩,⟨(R u76 Z1428 76),(R (R (R Z5280 u20 20) u38 38) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2360,Z6134,Z2360,Z2360⟩,⟨(R u118 Z3221 118),Z6747,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z712,(R Z4574 u100 100),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5621 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6252,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R Z6952 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,(R Z7228 u82 82),(R u65 Z128 65)⟩,⟨Z969,Z4857,Z969,Z969⟩,⟨Z2004,Z5824,Z2004,Z2004⟩,⟨Z2878,Z6472,Z2878,Z2878⟩⟩,⟨⟨Z359,(R Z3984 u20 20),(R Z7549 u88 88),Z359⟩,⟨(R u90 Z1271 90),Z5187,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2153,(R Z6036 u82 82),Z2153,Z2153⟩,⟨(R Z3095 u44 44),Z6620,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4362,Z7767,(R u79 Z557 79)⟩,⟨Z1465,(R Z5310 u20 20),Z1465,Z1465⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z6800 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4612 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5693,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6290,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,Z7031,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7107,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4700,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1786,Z5750,Z1786,Z1786⟩,⟨Z2686,(R Z6363 u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R Z7313 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1057 86),(R Z5060 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2040,Z5955,Z2040,Z2040⟩,⟨(R u113 Z2940 113),Z6531,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4148,Z7653,(R Z404 u88 88)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5245 u20 20),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z6086,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u127 Z3152 127),Z6671,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4500,Z7831,(R u79 Z645 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5462,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u108 Z2498 108),(R Z6198 u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3272 63),Z6845,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z7131,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4772 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1824,(R (R Z5790 u38 38) u102 102),Z1824,Z1824⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6390 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3829,(R Z7494 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1153,(R Z5095 u106 106),Z1153,Z1153⟩,⟨(R Z2081 u100 100),Z5986,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2992,Z6558,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),(R Z4212 u20 20),Z7693,(R u65 Z449 65)⟩,⟨Z1392,(R Z5267 u20 20),Z1392,Z1392⟩,⟨Z2342,(R Z6114 u88 88),Z2342,Z2342⟩,⟨(R Z3203 u54 54),Z6721,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z690,Z4544,Z690,Z690⟩,⟨Z1542,Z5506,Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R Z6223 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R Z6887 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R (R Z7174 u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z948,Z4811,Z948,Z948⟩,⟨Z1911,(R (R Z5806 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6438,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R Z7524 u88 88),(R u79 Z331 79)⟩,⟨Z1235,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1235,Z1235⟩,⟨Z2128,Z6015,Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z6590,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4250 u20 20),Z7738,(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R (R Z5284 u20 20) u38 38) u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2370 u38 38),Z6140,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3232 63),(R Z6755 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,(R (R Z4590 u38 38) u102 102),Z716,Z716⟩,⟨Z1623,Z5639,Z1623,Z1623⟩,⟨(R u49 Z2550 49),Z6258,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z6972,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R Z7241 u82 82),Z141⟩,⟨Z1016,(R (R Z4868 u38 38) u102 102),Z1016,Z1016⟩,⟨Z2010,Z5856,Z2010,Z2010⟩,⟨(R Z2883 u54 54),Z6483,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z367,(R Z4012 u100 100),(R Z7556 u88 88),Z367⟩,⟨Z1287,(R (R Z5212 u20 20) u100 100),Z1287,Z1287⟩,⟨Z2189,(R Z6046 u88 88),Z2189,Z2189⟩,⟨(R u108 Z3100 108),Z6632,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4426,Z7778,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1480,Z5432,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z6819,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4624 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5714 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6302,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7043 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,Z7114,(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4716,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1791,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1791,Z1791⟩,⟨Z2695,(R Z6368 u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R Z7399 u88 88),(R u65 Z221 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z5064 u20 20) u38 38) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2050,Z5960,Z2050,Z2050⟩,⟨(R u113 Z2952 113),Z6538,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4156 u38 38) u102 102),Z7667,(R u1 Z411 1)⟩,⟨Z1355,(R (R (R Z5249 u20 20) u38 38) u102 102),Z1355,Z1355⟩,⟨Z2312,Z6091,Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z6692,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4512,Z7850,(R u79 Z656 79)⟩,⟨(R u86 Z1528 86),(R Z5470 u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2510 49),(R Z6203 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z6850,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7139,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4777 u20 20) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1831,(R (R Z5794 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u113 Z2745 113),Z6402,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3842,(R Z7502 u88 88),Z275⟩,⟨(R Z1176 u88 88),Z5116,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2086,Z5994,Z2086,Z2086⟩,⟨(R u90 Z3004 90),Z6567,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z459,(R (R (R Z4220 u20 20) u38 38) u102 102),Z7701,Z459⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5272 u20 20) u100 100),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2347,Z6120,Z2347,Z2347⟩,⟨(R u118 Z3211 118),Z6728,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z694,Z4552,Z694,Z694⟩,⟨(R u86 Z1546 86),(R Z5591 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2534 113),(R Z6232 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z6894,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,(R (R Z7205 u82 82) u88 88),(R u1 Z103 1)⟩,⟨Z952,(R Z4831 u106 106),Z952,Z952⟩,⟨(R Z1920 u102 102),(R (R Z5811 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),Z6454,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R Z7530 u88 88),(R u79 Z341 79)⟩,⟨(R Z1257 u26 26),(R (R Z5162 u38 38) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2134 u106 106),Z6026,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6599,Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4334 u38 38) u102 102),Z7750,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5293 u20 20) u106 106),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2384,Z6146,Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z6783,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z720,(R (R (R Z4596 u38 38) u102 102) u106 106),Z720,Z720⟩,⟨Z1631,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1631,Z1631⟩,⟨(R u113 Z2570 113),Z6268,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,Z6985,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3718,(R Z7251 u82 82),(R Z164 u20 20)⟩,⟨(R Z1020 u82 82),(R (R Z4872 u38 38) u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2022,Z5883,Z2022,Z2022⟩,⟨(R u118 Z2888 118),Z6495,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z377,Z4020,Z7594,Z377⟩,⟨(R u90 Z1320 90),(R Z5218 u20 20),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2217 108),Z6056,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),Z6643,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u76 Z605 76),Z4456,Z7784,(R u76 Z605 76)⟩,⟨Z1493,Z5440,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z6825,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4638,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1733 u38 38),(R (R Z5719 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2636 113),Z6312,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,Z7067,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R Z7086 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R Z4664 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z5724 u38 38) u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R Z2669 u20 20),Z6336,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z173,Z3735,(R Z7275 u82 82),Z173⟩,⟨(R Z1044 u22 22),Z4880,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2029,Z5911,Z2029,Z2029⟩,⟨Z2902,Z6506,Z2902,Z2902⟩⟩,⟨⟨Z390,Z4038,Z7642,Z390⟩,⟨(R u90 Z1330 90),(R Z5236 u20 20),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2229,Z6066,Z2229,Z2229⟩,⟨(R u108 Z3117 108),Z6658,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4474 u100 100),Z7802,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1499,Z5451,Z1499,Z1499⟩,⟨Z2478,(R Z6186 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3265 63),Z6832,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z7120,(R u65 Z30 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4753,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5760 u38 38) u100 100) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z6375 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3793,Z7424,(R u65 Z233 65)⟩,⟨Z1129,(R Z5071 u20 20),Z1129,Z1129⟩,⟨Z2065,Z5968,Z2065,Z2065⟩,⟨Z2961,Z6544,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),(R Z4194 u20 20),Z7675,(R u1 Z426 1)⟩,⟨Z1367,(R (R Z5258 u20 20) u100 100),Z1367,Z1367⟩,⟨Z2329,(R Z6102 u82 82),Z2329,Z2329⟩,⟨Z3177,Z6706,Z3177,Z3177⟩⟩,⟨⟨Z669,Z4524,Z669,Z669⟩,⟨(R u86 Z1534 86),(R (R Z5478 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2518 49),(R Z6210 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),Z6866,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7154,(R u65 Z63 65)⟩,⟨Z917,Z4800,Z917,Z917⟩,⟨Z1871,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1871,Z1871⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6422,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u86 Z290 86),Z3858,(R Z7511 u88 88),(R u86 Z290 86)⟩,⟨Z1190,(R Z5138 u100 100),Z1190,Z1190⟩,⟨Z2105,Z6002,Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z6577,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4232 u20 20),Z7717,(R Z484 u26 26)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5277 u20 20) u38 38) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2354,Z6130,Z2354,Z2354⟩,⟨(R u118 Z3217 118),Z6739,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z707,(R (R Z4564 u100 100) u106 106),Z707,Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),Z6246,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3376,(R Z6948 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R (R Z7211 u82 82) u88 88),(R u65 Z118 65)⟩,⟨Z965,(R (R Z4850 u38 38) u102 102),Z965,Z965⟩,⟨Z1989,(R (R Z5816 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6466,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3885,(R Z7543 u88 88),Z353⟩,⟨(R u90 Z1265 90),(R Z5176 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2144,Z6032,Z2144,Z2144⟩,⟨(R Z3092 u44 44),Z6616,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4354,Z7758,(R u79 Z551 79)⟩,⟨Z1447,(R Z5302 u20 20),Z1447,Z1447⟩,⟨(R Z2398 u102 102),Z6156,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6796 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4606 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),(R (R Z5677 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),Z6280,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,Z7006,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R Z7091 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z4684,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨Z2680,(R Z6354 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u76 Z184 76),Z3746,(R Z7309 u88 88),(R u76 Z184 76)⟩,⟨(R u86 Z1051 86),Z4901,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2037,Z5943,Z2037,Z2037⟩,⟨(R u49 Z2921 49),Z6520,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z401,(R Z4122 u20 20),Z7648,Z401⟩,⟨(R u90 Z1337 90),(R Z5241 u20 20),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6078,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3128 63),Z6663,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4482,Z7822,(R u15 Z621 15)⟩,⟨Z1510,(R Z5457 u106 106),Z1510,Z1510⟩,⟨(R u108 Z2493 108),(R Z6194 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3269 63),Z6841,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7125,Z35⟩,⟨(R u79 Z794 79),Z4765,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1819,(R (R Z5769 u100 100) u106 106),Z1819,Z1819⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6386 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z247,Z3823,Z7470,Z247⟩,⟨Z1141,Z5091,Z1141,Z1141⟩,⟨(R (R Z2078 u100 100) u102 102),Z5978,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2989 u26 26),Z6554,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4206 u20 20),Z7688,(R u65 Z441 65)⟩,⟨Z1388,(R Z5264 u20 20),Z1388,Z1388⟩,⟨Z2339,Z6107,Z2339,Z2339⟩,⟨Z3200,(R Z6714 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z683,Z4538,Z683,Z683⟩,⟨(R u90 Z1538 90),(R Z5493 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2527 113),(R Z6219 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z6880,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,Z7167,(R u65 Z70 65)⟩,⟨(R Z939 u20 20),(R (R Z4804 u38 38) u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1894 u38 38),(R (R Z5803 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z6428,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3864,(R Z7519 u88 88),(R u15 Z309 15)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5145,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2121,Z6007,Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z6586,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4242 u20 20),Z7734,(R u90 Z491 90)⟩,⟨Z1429,(R (R (R Z5281 u20 20) u38 38) u102 102),Z1429,Z1429⟩,⟨Z2361,Z6135,Z2361,Z2361⟩,⟨Z3222,(R (R Z6750 u82 82) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z713,(R Z4576 u100 100),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5622 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6254,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R Z6955 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R Z7229 u82 82),(R u65 Z129 65)⟩,⟨Z1004,Z4858,Z1004,Z1004⟩,⟨Z2006,Z5832,Z2006,Z2006⟩,⟨(R Z2880 u54 54),Z6478,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z364,Z3992,(R Z7551 u88 88),Z364⟩,⟨Z1273,(R Z5209 u20 20),Z1273,Z1273⟩,⟨Z2154,Z6038,Z2154,Z2154⟩,⟨(R Z3096 u44 44),Z6628,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 Z593 76),Z4364,Z7770,(R u76 Z593 76)⟩,⟨Z1469,(R Z5311 u20 20),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6166,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6802 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4616 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5694,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6292,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,Z7033,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7108,(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4708,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1787,Z5751,Z1787,Z1787⟩,⟨Z2688,(R Z6364 u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z201 1),Z3759,Z7321,(R u1 Z201 1)⟩,⟨(R u86 Z1058 86),(R Z5061 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2047,Z5956,Z2047,Z2047⟩,⟨(R u113 Z2943 113),Z6534,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4150 u100 100),Z7654,(R Z405 u88 88)⟩,⟨Z1341,(R Z5246 u20 20),Z1341,Z1341⟩,⟨Z2295,Z6087,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6672,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4502,Z7837,(R u79 Z646 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5463,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u108 Z2499 108),(R Z6199 u82 82),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3273 63),Z6847,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7133,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4773 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1825,(R (R Z5791 u38 38) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2738 113),(R Z6391 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3830,(R Z7497 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1154,Z5098,Z1154,Z1154⟩,⟨(R (R Z2082 u100 100) u102 102),Z5990,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u90 Z2995 90),Z6559,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4214 u20 20) u100 100),Z7694,(R u65 Z450 65)⟩,⟨Z1393,(R (R (R (R Z5268 u20 20) u38 38) u100 100) u102 102),Z1393,Z1393⟩,⟨Z2343,(R Z6115 u88 88),Z2343,Z2343⟩,⟨(R u118 Z3208 118),Z6722,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z691,Z4546,Z691,Z691⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5507,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2531 113),(R Z6224 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z6889,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R (R Z7188 u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z949,Z4812,Z949,Z949⟩,⟨Z1912,(R (R Z5807 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2834 127),Z6439,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R Z7525 u88 88),(R u79 Z334 79)⟩,⟨Z1247,(R (R Z5159 u38 38) u102 102),Z1247,Z1247⟩,⟨(R Z2130 u106 106),Z6016,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6591,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4252 u20 20),Z7740,(R u90 Z502 90)⟩,⟨(R u90 Z1433 90),(R (R Z5285 u20 20) u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2372 u38 38),Z6142,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3233 63),(R Z6757 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z717,(R (R Z4592 u38 38) u102 102),Z717,Z717⟩,⟨Z1624,(R (R Z5654 u38 38) u102 102),Z1624,Z1624⟩,⟨(R u49 Z2551 49),Z6260,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3413,Z6975,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z154,Z3704,(R Z7244 u82 82),Z154⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4869 u38 38) u102 102) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2013,Z5857,Z2013,Z2013⟩,⟨Z2884,Z6490,Z2884,Z2884⟩⟩,⟨⟨Z369,(R (R Z4014 u38 38) u102 102),(R Z7561 u88 88),Z369⟩,⟨(R u90 Z1315 90),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2210 u44 44),(R Z6047 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3105 108),Z6638,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4434 u38 38) u102 102),Z7779,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1490,(R Z5433 u100 100),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6171 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),Z6820,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5716 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6306,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z7047 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,Z7115,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4718,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1808,Z1808⟩,⟨(R Z2696 u100 100),(R Z6370 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R Z7400 u88 88),(R u65 Z225 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5065 u20 20),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R Z2051 u38 38),(R Z5962 u82 82),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2953 113),Z6539,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4164 u106 106),Z7669,(R u1 Z414 1)⟩,⟨Z1356,(R (R Z5251 u20 20) u106 106),Z1356,Z1356⟩,⟨Z2318,Z6092,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6697,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4514 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,(R (R Z5473 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u49 Z2511 49),(R Z6204 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),Z6852,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7141,(R u1 Z43 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4780 u20 20),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1834,(R (R Z5795 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u118 Z2781 118),Z6406,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u86 Z276 86),Z3847,(R Z7503 u88 88),(R u86 Z276 86)⟩,⟨(R Z1177 u88 88),(R (R Z5118 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2087,Z5995,Z2087,Z2087⟩,⟨(R u90 Z3006 90),Z6572,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z466,(R Z4222 u20 20),Z7702,Z466⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R Z5273 u20 20) u100 100),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨Z2348,Z6122,Z2348,Z2348⟩,⟨(R u118 Z3212 118),(R Z6731 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z695,(R (R (R Z4554 u38 38) u100 100) u102 102),Z695,Z695⟩,⟨Z1553,(R (R Z5599 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2535 113),Z6234,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R (R Z7206 u82 82) u88 88),(R u1 Z104 1)⟩,⟨Z960,Z4835,Z960,Z960⟩,⟨(R Z1922 u102 102),(R (R Z5812 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),Z6455,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R Z7532 u88 88),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R (R Z5163 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2135,Z6027,Z2135,Z2135⟩,⟨Z3071,Z6600,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4336 u38 38) u102 102),Z7751,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1437 76),(R (R Z5294 u20 20) u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2390,Z6147,Z2390,Z2390⟩,⟨(R u63 Z3238 63),Z6784,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z721,(R (R Z4598 u38 38) u102 102),Z721,Z721⟩,⟨(R Z1653 u88 88),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6270,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3452,Z6992,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3719,(R Z7253 u82 82),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1021 u88 88),(R (R Z4873 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2024,(R Z5887 u82 82),Z2024,Z2024⟩,⟨Z2891,Z6496,Z2891,Z2891⟩⟩,⟨⟨Z378,(R Z4024 u106 106),Z7614,Z378⟩,⟨(R u90 Z1321 90),(R Z5219 u20 20),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2218 108),Z6058,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3112,Z6644,Z3112,Z3112⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4460,Z7786,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1494,Z5442,Z1494,Z1494⟩,⟨Z2454,(R (R Z6179 u82 82) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z6826,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4640,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1734 u38 38),(R (R Z5720 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2645,Z6316,Z2645,Z2645⟩,⟨Z3500,Z7081,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R Z7087 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),Z4676,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5731,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2670 u20 20),Z6338,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u76 Z175 76),Z3739,(R Z7279 u82 82),(R u76 Z175 76)⟩,⟨(R Z1045 u22 22),Z4890,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2030,Z5915,Z2030,Z2030⟩,⟨(R Z2910 u88 88),Z6510,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z392,Z4040,Z7643,Z392⟩,⟨(R u90 Z1333 90),(R (R Z5237 u20 20) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2230,Z6067,Z2230,Z2230⟩,⟨Z3119,Z6659,Z3119,Z3119⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4476 u100 100),Z7814,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1500,Z5453,Z1500,Z1500⟩,⟨(R Z2479 u44 44),(R Z6188 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3266 63),Z6835,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z7121,(R u65 Z31 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4756,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1814 u100 100),(R (R Z5761 u100 100) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2712 49),(R Z6378 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,Z7444,(R u65 Z237 65)⟩,⟨Z1130,(R Z5072 u20 20),Z1130,Z1130⟩,⟨Z2066,Z5970,Z2066,Z2066⟩,⟨Z2965,Z6546,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R Z4196 u20 20),Z7677,(R u65 Z434 65)⟩,⟨Z1369,(R (R (R Z5259 u20 20) u38 38) u102 102),Z1369,Z1369⟩,⟨Z2330,(R Z6103 u82 82),Z2330,Z2330⟩,⟨Z3196,Z6707,Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4528 u106 106),Z671,Z671⟩,⟨(R u86 Z1535 86),(R (R Z5479 u38 38) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2524 49),(R Z6211 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),Z6870,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7157,(R u65 Z65 65)⟩,⟨Z934,Z4801,Z934,Z934⟩,⟨Z1885,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1885,Z1885⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6423,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3860,(R Z7512 u88 88),(R Z295 u102 102)⟩,⟨Z1191,(R (R Z5139 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2107,Z6003,Z2107,Z2107⟩,⟨(R u63 Z3025 63),Z6578,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4236 u20 20),Z7722,(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1424 90),(R (R (R (R Z5278 u20 20) u38 38) u102 102) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2355,Z6131,Z2355,Z2355⟩,⟨(R u118 Z3218 118),Z6744,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z708,(R Z4568 u100 100),Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z6248,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,(R Z6949 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R (R Z7212 u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z966,Z4853,Z966,Z966⟩,⟨Z2001,(R Z5817 u106 106),Z2001,Z2001⟩,⟨Z2855,Z6468,Z2855,Z2855⟩⟩,⟨⟨Z354,Z3886,(R Z7546 u88 88),Z354⟩,⟨(R u90 Z1267 90),Z5178,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2145,(R Z6034 u82 82),Z2145,Z2145⟩,⟨Z3093,Z6618,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),Z4356,Z7763,(R u79 Z555 79)⟩,⟨Z1452,(R Z5307 u20 20),Z1452,Z1452⟩,⟨(R (R Z2399 u102 102) u106 106),Z6158,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z6797 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4608 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,(R (R Z5678 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z6282,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,Z7018,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R Z7092 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,Z5742,Z1770,Z1770⟩,⟨Z2682,(R Z6358 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R Z190 u100 100),Z3749,(R Z7310 u88 88),(R Z190 u100 100)⟩,⟨(R u86 Z1052 86),Z4902,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2038,Z5951,Z2038,Z2038⟩,⟨(R u49 Z2927 49),Z6522,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4142,Z7649,(R Z402 u88 88)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5243 u20 20),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6079,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3140 63),Z6664,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4488 u106 106),Z7827,(R u15 Z622 15)⟩,⟨Z1516,Z5458,Z1516,Z1516⟩,⟨Z2494,(R Z6195 u82 82),Z2494,Z2494⟩,⟨(R u63 Z3270 63),Z6842,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z7127,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4769 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,(R Z5775 u100 100),Z1821,Z1821⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6387 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z249,Z3826,(R Z7490 u88 88),Z249⟩,⟨Z1142,(R Z5092 u100 100),Z1142,Z1142⟩,⟨(R (R Z2079 u100 100) u102 102),Z5982,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2990 u26 26),Z6555,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4208 u20 20),Z7690,(R u65 Z446 65)⟩,⟨Z1389,(R Z5265 u20 20),Z1389,Z1389⟩,⟨Z2340,Z6108,Z2340,Z2340⟩,⟨(R Z3201 u54 54),Z6719,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z688,Z4540,Z688,Z688⟩,⟨(R u90 Z1539 90),Z5496,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2528 113),(R Z6220 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z6882,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3649,Z7169,(R Z87 u82 82)⟩,⟨(R Z940 u20 20),Z4807,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1896 u38 38),(R (R Z5804 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z6434,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R Z7522 u88 88),(R u15 Z320 15)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R (R Z5148 u38 38) u100 100) u102 102),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2122,Z6008,Z2122,Z2122⟩,⟨(R u127 Z3051 127),Z6587,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4244 u20 20),Z7735,(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5282 u20 20) u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2364,Z6136,Z2364,Z2364⟩,⟨(R u118 Z3223 118),(R Z6752 u82 82),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z714,(R Z4580 u100 100),Z714,Z714⟩,⟨Z1606,(R Z5637 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2545 49),Z6255,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z6956 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,(R Z7231 u82 82),(R u65 Z130 65)⟩,⟨Z1005,(R (R (R Z4859 u38 38) u100 100) u102 102),Z1005,Z1005⟩,⟨Z2007,(R Z5848 u106 106),Z2007,Z2007⟩,⟨(R Z2881 u54 54),Z6479,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z365,Z4000,(R Z7553 u88 88),Z365⟩,⟨Z1274,(R Z5210 u20 20),Z1274,Z1274⟩,⟨Z2155,Z6040,Z2155,Z2155⟩,⟨(R Z3097 u44 44),Z6630,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4368,Z7775,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1470,(R Z5312 u20 20),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6167,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6803 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4618 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5708 u38 38) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6294 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R (R Z7039 u82 82) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7111,(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4710,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1788,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1788,Z1788⟩,⟨Z2691,(R Z6366 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z211 1),Z3760,Z7333,(R u1 Z211 1)⟩,⟨Z1063,(R Z5062 u20 20),Z1063,Z1063⟩,⟨Z2048,Z5958,Z2048,Z2048⟩,⟨(R u113 Z2946 113),Z6535,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,(R Z4152 u100 100),Z7657,Z406⟩,⟨Z1343,(R Z5247 u20 20),Z1343,Z1343⟩,⟨Z2300,Z6088,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6690,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4504,Z7839,(R u79 Z647 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5464 u38 38) u100 100) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2504,(R Z6200 u82 82),Z2504,Z2504⟩,⟨(R u63 Z3274 63),Z6848,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z7134,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4774 u20 20) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,(R (R Z5792 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2739 113),(R Z6398 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3831,(R Z7498 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1167,Z5099,Z1167,Z1167⟩,⟨Z2083,Z5991,Z2083,Z2083⟩,⟨(R u90 Z2998 90),Z6560,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4216 u20 20) u100 100),Z7696,(R u65 Z452 65)⟩,⟨Z1394,(R (R (R Z5270 u20 20) u100 100) u106 106),Z1394,Z1394⟩,⟨Z2344,Z6118,Z2344,Z2344⟩,⟨Z3209,Z6724,Z3209,Z3209⟩⟩,⟨⟨Z692,Z4548,Z692,Z692⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5587,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2532 113),(R Z6230 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z6890,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3663,(R (R Z7203 u82 82) u88 88),(R u1 Z100 1)⟩,⟨Z950,Z4827,Z950,Z950⟩,⟨(R Z1918 u102 102),(R (R Z5808 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),Z6440,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R Z7527 u88 88),(R u79 Z335 79)⟩,⟨Z1248,(R (R Z5160 u38 38) u102 102),Z1248,Z1248⟩,⟨(R Z2131 u106 106),Z6018,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z6592,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,Z4328,Z7745,Z512⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5291 u20 20),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2377,Z6143,Z2377,Z2377⟩,⟨(R u63 Z3234 63),(R Z6761 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z718,(R (R (R Z4593 u38 38) u102 102) u106 106),Z718,Z718⟩,⟨Z1629,(R Z5656 u106 106),Z1629,Z1629⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6262,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3417,Z6978,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3706,(R Z7248 u82 82),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4870 u38 38) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2015,Z5879,Z2015,Z2015⟩,⟨(R Z2885 u54 54),Z6492,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z372,(R (R Z4016 u38 38) u102 102),(R Z7563 u88 88),Z372⟩,⟨(R u90 Z1317 90),(R Z5214 u20 20),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2212 u44 44),Z6050,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3108,Z6639,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4436 u38 38) u102 102),Z7781,(R u76 Z602 76)⟩,⟨Z1491,(R (R Z5434 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z6822,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4634,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5717 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6310,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z7049 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7117,(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z4722,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1809,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1809,Z1809⟩,⟨(R Z2697 u100 100),(R Z6371 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R Z7401 u88 88),(R u65 Z226 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5066 u20 20) u106 106),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R Z2052 u38 38),(R Z5963 u82 82),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2955 113),Z6540,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4174,Z7670,(R u1 Z415 1)⟩,⟨Z1363,(R Z5255 u20 20),Z1363,Z1363⟩,⟨Z2326,Z6098,Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z6698,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4518 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2512 49),(R Z6206 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3294 127),Z6853,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7142,(R u1 Z44 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4781 u20 20),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1837,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1837,Z1837⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6410,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u86 Z281 86),Z3848,(R Z7505 u88 88),(R u86 Z281 86)⟩,⟨(R Z1179 u88 88),(R Z5120 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2095,Z5996,Z2095,Z2095⟩,⟨(R u90 Z3009 90),Z6574,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4224 u20 20),Z7712,(R (R Z480 u12 12) u26 26)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R Z5274 u20 20) u100 100),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨Z2349,Z6124,Z2349,Z2349⟩,⟨(R u118 Z3214 118),(R Z6734 u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z702,(R (R (R Z4556 u38 38) u100 100) u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6238 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R (R Z7207 u82 82) u88 88),(R u65 Z115 65)⟩,⟨Z961,Z4838,Z961,Z961⟩,⟨Z1923,(R (R Z5813 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6456,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R Z7533 u88 88),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),(R (R Z5164 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2141,Z6028,Z2141,Z2141⟩,⟨Z3073,Z6603,Z3073,Z3073⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4340,Z7753,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1438,(R (R Z5295 u20 20) u106 106),Z1438,Z1438⟩,⟨(R (R Z2395 u102 102) u106 106),Z6148,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),Z6790,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z722,(R (R Z4600 u38 38) u102 102),Z722,Z722⟩,⟨(R Z1654 u88 88),(R (R Z5674 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6272,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3455,Z6994,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3721,(R Z7254 u82 82),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4874 u38 38) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2025,Z5891,Z2025,Z2025⟩,⟨(R u118 Z2896 118),Z6498,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z380,Z4028,Z7633,Z380⟩,⟨(R u90 Z1324 90),(R Z5220 u20 20),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2219 108),Z6062,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3113 108),Z6649,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4468,Z7791,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1495,Z5443,Z1495,Z1495⟩,⟨(R Z2475 u44 44),(R (R Z6180 u82 82) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3260 127),Z6828,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4648,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1735 u38 38),(R (R Z5721 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2647,Z6323,Z2647,Z2647⟩,⟨Z3505,(R Z7083 u88 88),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35972 ok35972)
