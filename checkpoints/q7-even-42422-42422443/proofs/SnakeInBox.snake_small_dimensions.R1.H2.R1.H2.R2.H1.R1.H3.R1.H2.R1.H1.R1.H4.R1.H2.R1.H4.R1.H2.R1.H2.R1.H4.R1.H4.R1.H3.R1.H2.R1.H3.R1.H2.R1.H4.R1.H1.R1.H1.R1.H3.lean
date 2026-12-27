import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s26463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138551552344142) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 117654187327540) (lf 31338833158153) (lf 31338833158153)) (node (lf 1827035) (lf 8707836055084459556872) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 9003002018643323879512) (lf 3293449) (lf 3293449))) (node (node (lf 1138699) (lf 119853210615824) (lf 1138699) (lf 1138699)) (node (lf 135252212596886) (lf 122606687084582) (lf 135252212596886) (lf 135252212596886)) (node (lf 16577781927) (lf 891794094777729044) (lf 16577781927) (lf 16577781927)) (lf 3260741)) (node (node (lf 10182728842672787832836) (lf 1134990677303361560) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1908933) (lf 122610042732580) (lf 1908933) (lf 1908933)) (node (lf 16577896691) (lf 972875381952888868) (lf 16577896691) (lf 16577896691)) (lf 3277173)) (node (node (lf 14698373275) (lf 1116992771199516712) (lf 14698373275) (lf 14698373275)) (node (lf 65426781003847) (lf 1099000917913403462) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 1044928579018096682) (lf 2056315) (lf 2056315)) (lf 89620667432988))) (node (node (node (lf 1597575) (lf 119859854573658) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 9298276005921082507318) (lf 59926403964941) (lf 59926403964941)) (node (lf 942147) (lf 909804095509135372) (lf 942147) (lf 942147)) (lf 3375385)) (node (node (lf 11476885643) (lf 83566373699608) (lf 11476885643) (lf 11476885643)) (node (lf 12550824107) (lf 1004410478170505224) (lf 12550824107) (lf 12550824107)) (node (lf 7449960523) (lf 801722101290909716) (lf 7449960523) (lf 7449960523)) (lf 3539279)) (node (node (lf 3691175955) (lf 10469408796) (lf 3691175955) (lf 3691175955)) (node (lf 15772377291) (lf 1099000915765919782) (lf 15772377291) (lf 15772377291)) (node (lf 13724936103172250566708) (lf 972885277557686308) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3506557)) (node (node (lf 10537312397) (lf 1135024762163740712) (lf 10537312397) (lf 10537312397)) (node (lf 53332287348761) (lf 1044957723861254236) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727732084829) (lf 972875381952938034) (lf 68727732084829) (lf 68727732084829)) (lf 13087146024))) (node (node (node (lf 4630683653) (lf 83570400100368) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 138546787385422) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990819) (lf 8560054939110678544396) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 5301739535) (lf 83570400264216) (lf 5301739535) (lf 5301739535)) (node (lf 614467) (lf 1004410478438940684) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 9002902902068126203924) (lf 1941613) (lf 1941613)) (lf 3277149)) (node (node (lf 31337759301641) (lf 136349911810076) (lf 31337759301641) (lf 31337759301641)) (node (lf 1810573) (lf 1004418177570586674) (lf 1810573) (lf 1810573)) (node (lf 16712130775) (lf 1062977062656868388) (lf 16712130775) (lf 16712130775)) (lf 10939531280)) (node (node (lf 122056126677134) (lf 12482723884) (lf 122056126677134) (lf 122056126677134)) (node (lf 67626206978123) (lf 6567707497755597504520) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056891) (lf 891820483057057848) (lf 1056891) (lf 1056891)) (lf 1335348))) (node (node (node (lf 4765048839) (lf 360464) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 981902372954128470) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443613413) (lf 8707754992490189996044) (lf 16443613413) (lf 16443613413)) (lf 3375413)) (node (node (lf 3422773267) (lf 10201186328) (lf 3422773267) (lf 3422773267)) (node (lf 47834057990151) (lf 1004413777510744084) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129856946281) (lf 1062940778772611108) (lf 62129856946281) (lf 62129856946281)) (lf 3309929)) (node (node (lf 972861642219094152) (lf 7516553256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12470512451469747699730) (lf 129757338239032) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 1098969576328593446) (lf 66528305946681) (lf 66528305946681)) (lf 963877532842246168)) (node (node (lf 88255274414891845003001860) (lf 100062001020980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68725987057755) (lf 747672308692598792) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 990910671452045368) (lf 8658034801) (lf 8658034801)) (lf 1135007172595253302)))) (node (node (node (node (lf 155655) (lf 14362894422) (lf 155655) (lf 155655)) (node (lf 10920940896786378440712) (lf 119854284357684) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12986944728738600517664) (lf 666609713080860684) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326221) (lf 9003074085033454960744) (lf 3326221) (lf 3326221))) (node (node (lf 5033271307) (lf 136347495694352) (lf 5033271307) (lf 5033271307)) (node (lf 31339772813337) (lf 122609103093823) (lf 31339772813337) (lf 31339772813337)) (node (lf 62129454227497) (lf 1062930883167944724) (lf 62129454227497) (lf 62129454227497)) (lf 3227975)) (node (node (lf 10182836931263069331460) (lf 85765396955164) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 15637979273) (lf 134155384815652) (lf 15637979273) (lf 15637979273)) (node (lf 16577880275) (lf 1098976173398310948) (lf 16577880275) (lf 16577880275)) (lf 3375481)) (node (node (lf 51129237069837) (lf 102262098051112) (lf 51129237069837) (lf 51129237069837)) (node (lf 103367511432038939215052822) (lf 1044957722653294666) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255266907) (lf 8707755008982864412714) (lf 8255266907) (lf 8255266907)) (lf 1116999920441557020))) (node (node (node (lf 1335443) (lf 138549404860512) (lf 1335443) (lf 1335443)) (node (lf 1400975) (lf 138550948364346) (lf 1400975) (lf 1400975)) (node (lf 1925349) (lf 1044912086343516172) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 1155085) (lf 963853888912687128) (lf 1155085) (lf 1155085)) (node (lf 16845856939) (lf 1004421473286946824) (lf 16845856939) (lf 16845856939)) (node (lf 7181262891) (lf 8560090972305744085012) (lf 7181262891) (lf 7181262891)) (lf 3277139)) (node (node (lf 10268893319) (lf 100066027552796) (lf 10268893319) (lf 10268893319)) (node (lf 1810635) (lf 1004411579963850794) (lf 1810635) (lf 1810635)) (node (lf 1135043461982863588) (lf 1044943972181000228) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3408255)) (node (node (lf 990878240020267148) (lf 136347495694376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1549291054346977304) (lf 1099005867393450088) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 14020102025499227619436) (lf 1098976173398360114) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 107214866432044))) (node (node (node (lf 13221568645) (lf 10469212176) (lf 13221568645) (lf 13221568645)) (node (lf 133603213598867) (lf 136353804124246) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852597349) (lf 8560090967907697573900) (lf 7852597349) (lf 7852597349)) (lf 3326245)) (node (node (lf 1171591) (lf 83568118628376) (lf 1171591) (lf 1171591)) (node (lf 1663171) (lf 1004421473555382284) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 8560280123490093989908) (lf 68727060930605) (lf 68727060930605)) (lf 3440993)) (node (node (lf 48932092846101) (lf 85769423945756) (lf 48932092846101) (lf 48932092846101)) (node (lf 1062970471896088716) (lf 1062972119552196658) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577781975) (lf 8560054953404329705510) (lf 16577781975) (lf 16577781975)) (lf 734172511369134104)) (node (node (lf 2214797329) (lf 786476) (lf 2214797329) (lf 2214797329)) (node (lf 104575551798932480008470554) (lf 8707529810309797806088) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 974959) (lf 1044942872669356088) (lf 974959) (lf 974959)) (lf 13087146036))) (node (node (node (lf 13355786375) (lf 117653515960336) (lf 13355786375) (lf 13355786375)) (node (lf 11363716797751741530148) (lf 1135024762163822678) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1892455) (lf 9002983962463372509196) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 10403094675) (lf 10201464856) (lf 10403094675) (lf 10403094675)) (node (lf 1035945575395639430) (lf 1044957719029415956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657386792662171752) (lf 882798990016725028) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3244397)) (node (node (lf 3959660571) (lf 5234917416) (lf 3959660571) (lf 3959660571)) (node (lf 133605361344659) (lf 1004418178778546244) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950943288) (lf 8560280133385698639910) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1135014318682636312)) (node (node (lf 10847144904496058220550) (lf 102262098051124) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1567320846489067610) (lf 765686707202113544) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3187075) (lf 1044956066809086008) (lf 3187075) (lf 3187075)) (lf 102265520914490)))) (node (node (node (node (lf 1106053) (lf 1597552) (lf 1106053) (lf 1106053)) (node (lf 10994736873683535806474) (lf 138546787516468) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 843877) (lf 7231790286609372577804) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 5033385995) (lf 702645108243398680) (lf 5033385995) (lf 5033385995)) (node (lf 66524279136281) (lf 127558314950719) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282196222757368004648) (lf 8560036929110215540756) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162443)) (node (node (lf 702645114753925252) (lf 963856087935942684) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15638143113) (lf 1004410480183771174) (lf 15638143113) (lf 15638143113)) (node (lf 16309182643) (lf 115454224302116) (lf 16309182643) (lf 16309182643)) (lf 3473785)) (node (node (lf 10477894764999764770828) (lf 14362001448) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 135804250415255) (lf 1004423677276291154) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 8707854088174666743850) (lf 16980599003) (lf 16980599003)) (lf 10939170856))) (node (node (node (lf 872488965) (lf 702645106632753168) (lf 872488965) (lf 872488965)) (node (lf 1958031) (lf 14630469710) (lf 1958031) (lf 1958031)) (node (lf 1925351) (lf 747674507715854348) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 9887652997286160605194) (lf 1116976278524985368) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16980074653) (lf 1099000913752653832) (lf 16980074653) (lf 16980074653)) (node (lf 15906726091) (lf 891794094777892884) (lf 15906726091) (lf 15906726091)) (lf 3490135)) (node (node (lf 14429642899) (lf 963856087936253980) (lf 14429642899) (lf 14429642899)) (node (lf 15906463941) (lf 1004423674591936554) (lf 15906463941) (lf 15906463941)) (node (lf 138555110105316) (lf 1062964968028782628) (lf 138555110105316) (lf 138555110105316)) (lf 3539327)) (node (node (lf 188431) (lf 100059182432300) (lf 188431) (lf 188431)) (node (lf 14564384921) (lf 6124949611188743929864) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245805) (lf 9002902918560800620594) (lf 139105067245805) (lf 139105067245805)) (lf 119859854393388))) (node (node (node (lf 882786900221427845) (lf 1134992876326060048) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1089973376418857106) (lf 136354072559706) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7315693637) (lf 909804095509299212) (lf 7315693637) (lf 7315693637)) (lf 3457321)) (node (node (lf 1224996691971784716) (lf 83570400329752) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 178125514752004) (lf 1099000914021089292) (lf 178125514752004) (lf 178125514752004)) (node (lf 16980484331) (lf 9003074038853966594068) (lf 16980484331) (lf 16980484331)) (lf 3539297)) (node (node (lf 84628054252200188107210772) (lf 9298275991627431346204) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12322920488879339945998) (lf 107756703440952) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 9002812839971183280166) (lf 2039929) (lf 2039929)) (lf 107212584615960)) (node (node (lf 319523) (lf 117654187327532) (lf 319523) (lf 319523)) (node (lf 120410684874907) (lf 801715503818375176) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1062958370958917688) (lf 2056431) (lf 2056431)) (lf 138551552344116))) (node (node (node (lf 13356032135) (lf 1116992771199516688) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258007) (lf 1135026961187209306) (lf 65424633258007) (lf 65424633258007)) (node (lf 7047274535) (lf 8707908114877520871436) (lf 7047274535) (lf 7047274535)) (lf 3440955)) (node (node (lf 14161207443) (lf 963853889584152600) (lf 14161207443) (lf 14161207443)) (node (lf 13356277897) (lf 122606955348004) (lf 13356277897) (lf 13356277897)) (node (lf 1990771) (lf 990885382684229668) (lf 1990771) (lf 1990771)) (lf 3375473)) (node (node (lf 10537361555) (lf 6442876968) (lf 10537361555) (lf 10537361555)) (node (lf 1089990970752647314) (lf 1062972120760156228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 8560090984400371990570) (lf 136905775554777) (lf 136905775554777)) (lf 107212853116956)) (node (node (lf 15503646887) (lf 7516831796) (lf 15503646887) (lf 15503646887)) (node (lf 14832853149) (lf 9002812823478508863496) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1099008059235991608) (lf 3293443) (lf 3293443)) (lf 1135014320964337722)))) (node (node (node (node (lf 1597573) (lf 117658683703382) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 12214730806) (lf 15771984011) (lf 15771984011)) (node (lf 843843) (lf 801717702841630732) (lf 843843) (lf 843843)) (lf 3195157)) (node (node (lf 11476770955) (lf 702645112269930520) (lf 11476770955) (lf 11476770955)) (node (lf 66524279021593) (lf 1004393985495842824) (lf 66524279021593) (lf 66524279021593)) (node (lf 136355080093924) (lf 7969759133148945661972) (lf 136355080093924) (lf 136355080093924)) (lf 3359055)) (node (node (lf 85772108734596) (lf 1134992876326158364) (lf 85772108734596) (lf 85772108734596)) (node (lf 50033081278475) (lf 1004421475300212774) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724936103172250681444) (lf 129749620293668) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375485)) (node (node (lf 86322065875085) (lf 16643981352) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076798002144061472918) (lf 1004423677678944344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 9003074050948594499626) (lf 16846250171) (lf 16846250171)) (lf 1335336))) (node (node (node (lf 1409392645) (lf 10200743952) (lf 1409392645) (lf 1409392645)) (node (lf 32439284441139) (lf 16912449614) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990891) (lf 7231889365801174908940) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 10537246853) (lf 10200907800) (lf 10537246853) (lf 10537246853)) (node (lf 516151) (lf 1004396184787566604) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 1062930883168108564) (lf 16846250187) (lf 16846250187)) (lf 3359067)) (node (node (lf 7896026202252887867526) (lf 117658213859356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1810629) (lf 122607492333618) (lf 1810629) (lf 1810629)) (node (lf 7986667575) (lf 1098997064119549988) (lf 7986667575) (lf 7986667575)) (lf 10939170832)) (node (node (lf 1826971) (lf 7516618796) (lf 1826971) (lf 1826971)) (node (lf 1794139) (lf 8559919828922833928200) (lf 1794139) (lf 1794139)) (node (lf 16980549869) (lf 9002983983354093436978) (lf 16980549869) (lf 16980549869)) (lf 136352529055788))) (node (node (node (lf 4764803079) (lf 327696) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 16912449632) (lf 64325255864371) (lf 64325255864371)) (node (lf 6778560549) (lf 1044912086343680012) (lf 6778560549) (lf 6778560549)) (lf 3391789)) (node (node (lf 1543675923) (lf 819738701508034584) (lf 1543675923) (lf 1543675923)) (node (lf 1876165) (lf 1004400583371014164) (lf 1876165) (lf 1876165)) (node (lf 7584211023) (lf 882796790993436708) (lf 7584211023) (lf 7584211023)) (lf 3342691)) (node (node (lf 119307280507029) (lf 5234851880) (lf 119307280507029) (lf 119307280507029)) (node (lf 50033618214931) (lf 122609640030264) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621122665) (lf 972868784883171366) (lf 70926621122665) (lf 70926621122665)) (lf 107212584894488)) (node (node (lf 1400995) (lf 136347495825452) (lf 1400995) (lf 1400995)) (node (lf 9224371956933029675162) (lf 990866690986508296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 137455464202462) (lf 1098989367538040888) (lf 137455464202462) (lf 137455464202462)) (lf 12215148598))) (node (node (node (lf 9740061028098481635332) (lf 786448) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 135801968418983) (lf 1135043453861691504) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638257863) (lf 765693303332306964) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 1220629) (lf 9150566928849641881624) (lf 1220629) (lf 1220629)) (node (lf 15638143175) (lf 122608700391460) (lf 15638143175) (lf 15638143175)) (node (lf 7986896947) (lf 882803388063301668) (lf 7986896947) (lf 7986896947)) (lf 3506545)) (node (node (lf 12550627475) (lf 12214255656) (lf 12550627475) (lf 12550627475)) (node (lf 65426915254355) (lf 1004421477447696454) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905708437736) (lf 909820588183715882) (lf 136905708437736) (lf 136905708437736)) (lf 89620667285532)) (node (node (lf 57727112241189) (lf 786484) (lf 57727112241189) (lf 57727112241189)) (node (lf 794719) (lf 1044909887320424456) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 9003056050843736145988) (lf 3178761) (lf 3178761)) (lf 10939531342))))) (node (node (node (node (node (lf 155653) (lf 14362001443) (lf 155653) (lf 155653)) (node (lf 57728185999397) (lf 117655261069364) (lf 57728185999397) (lf 57728185999397)) (node (lf 1827031) (lf 8560280116893024223240) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 8707908156658962727000) (lf 3326217) (lf 3326217))) (node (node (lf 1006739467) (lf 1117012562409111568) (lf 1006739467) (lf 1006739467)) (node (lf 135252212498582) (lf 122607492390962) (lf 135252212498582) (lf 135252212498582)) (node (lf 15503777959) (lf 972858889278357524) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 10182836931263069331474) (lf 1116976278525575192) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1613961) (lf 122610311200804) (lf 1613961) (lf 1613961)) (node (lf 16846332147) (lf 990889780730806308) (lf 16846332147) (lf 16846332147)) (lf 3309941)) (node (node (lf 8043618171440365453450) (lf 1135007169977434152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834326425623) (lf 1004418179181199434) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615731) (lf 1062942977796014122) (lf 8389615731) (lf 8389615731)) (lf 107212853477404))) (node (node (node (lf 1204363) (lf 10939662432) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 119859250413626) (lf 59926403915789) (lf 59926403915789)) (node (lf 942115) (lf 945832893064970252) (lf 942115) (lf 942115)) (lf 3424537)) (node (node (lf 13624369291) (lf 819738698689347608) (lf 13624369291) (lf 13624369291)) (node (lf 12550824091) (lf 1004411577682149384) (lf 12550824091) (lf 12550824091)) (node (lf 7449960491) (lf 7231925398996240449556) (lf 7449960491) (lf 7449960491)) (lf 3162451)) (node (node (lf 5838659603) (lf 981870486713958428) (lf 5838659603) (lf 5838659603)) (node (lf 14698504331) (lf 93462716678186) (lf 14698504331) (lf 14698504331)) (node (lf 139104933028083) (lf 1044942872669356068) (lf 139104933028083) (lf 139104933028083)) (lf 3539325)) (node (node (lf 121506572181645) (lf 1117012562409111592) (lf 121506572181645) (lf 121506572181645)) (node (lf 66526426882073) (lf 1062972122370768988) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558109) (lf 990889780730855474) (lf 70926889558109) (lf 70926889558109)) (lf 138551552344104))) (node (node (node (lf 4630814725) (lf 1134990677302771728) (lf 4630814725) (lf 4630814725)) (node (lf 92487031319405306755432466) (lf 119861129461846) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929278100447367282850) (lf 9002776796880513089548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941)) (node (node (lf 5301723147) (lf 1116976278525018136) (lf 5301723147) (lf 5301723147)) (node (lf 680003) (lf 1004411577950584844) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 8560262109091584475156) (lf 68727060930667) (lf 68727060930667)) (lf 3318163)) (node (node (lf 48930482233365) (lf 138548935098396) (lf 48930482233365) (lf 48930482233365)) (node (lf 1941645) (lf 1004421476105519154) (lf 1941645) (lf 1941645)) (node (lf 16712130743) (lf 1099005860212703268) (lf 16712130743) (lf 16712130743)) (lf 10939662352)) (node (node (lf 2214830105) (lf 639020) (lf 2214830105) (lf 2214830105)) (node (lf 51133398212635) (lf 666607515399782408) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 909834881834975288) (lf 1056879) (lf 1056879)) (lf 1597492))) (node (node (node (lf 9597689991) (lf 6442811408) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 981902374027870294) (lf 64325255864357) (lf 64325255864357)) (node (lf 15906676933) (lf 8117540246923703418892) (lf 15906676933) (lf 15906676933)) (lf 3391797)) (node (node (lf 5570256915) (lf 117657945423896) (lf 5570256915) (lf 5570256915)) (node (lf 12027736546106338197510) (lf 1004418175557320724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926084186217) (lf 1098969576328445988) (lf 70926084186217) (lf 70926084186217)) (lf 3342697)) (node (node (lf 118757524684948) (lf 136347495268392) (lf 118757524684948) (lf 118757524684948)) (node (lf 12470512453668770955282) (lf 134155384815672) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621024345) (lf 7969876236634862157862) (lf 70926621024345) (lf 70926621024345)) (lf 89620398997528)) (node (node (lf 88255274414894044026257412) (lf 100063074762804) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 53332555816989) (lf 7969741112153366380552) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 1044953867785797688) (lf 8658034785) (lf 8658034785)) (lf 1135014320695902262)))) (node (node (node (node (lf 155659) (lf 14630469667) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1135026961187029044) (lf 1400875) (lf 1400875)) (node (lf 106390194929471084095537184) (lf 6272559594774731063308) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3375377)) (node (node (lf 2885804043) (lf 138546787385360) (lf 2885804043) (lf 2885804043)) (node (lf 66524279136309) (lf 122609640030271) (lf 66524279136309) (lf 66524279136309)) (node (lf 66528037642281) (lf 1098959680723779604) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)) (node (node (lf 86321931657363) (lf 819740897712603164) (lf 86321931657363) (lf 86321931657363)) (node (lf 1908953) (lf 1004396186532397094) (lf 1908953) (lf 1908953)) (node (lf 16577880243) (lf 107756703383588) (lf 16577880243) (lf 16577880243)) (lf 3408249)) (node (node (lf 18143888187405) (lf 1116994970222805032) (lf 18143888187405) (lf 18143888187405)) (node (lf 119311441748167) (lf 1062972121162809418) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 8117540263416377835562) (lf 8255135803) (lf 8255135803)) (lf 1134996726765027356))) (node (node (node (lf 1597587) (lf 138551552344160) (lf 1597587) (lf 1597587)) (node (lf 1958059) (lf 102262098362426) (lf 1958059) (lf 1958059)) (node (lf 1990885) (lf 1062926485121433612) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 24740957921293) (lf 981868287690604568) (lf 24740957921293) (lf 24740957921293)) (node (lf 1126002723126591642) (lf 1004423672310235144) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 109412288176133265261412394) (lf 8707664924895688933396) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342675)) (node (node (lf 12282175639) (lf 9150404801462079504412) (lf 12282175639) (lf 12282175639)) (node (lf 1941707) (lf 1004413778987139114) (lf 1941707) (lf 1941707)) (node (lf 138555110105330) (lf 1062958370958917668) (lf 138555110105330) (lf 138555110105330)) (lf 3441023)) (node (node (lf 270351) (lf 138546787385384) (lf 270351) (lf 270351)) (node (lf 1549304248486510616) (lf 1099008066416705644) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 14020102025499227619420) (lf 7969876243231931924530) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 13086867500))) (node (node (node (lf 10000375941) (lf 85768349646864) (lf 10000375941) (lf 10000375941)) (node (lf 837769598262853778) (lf 138552827412566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7047258181) (lf 9002812825677532119052) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 9346855575561) (lf 10200973336) (lf 9346855575561) (lf 9346855575561)) (node (lf 1728707) (lf 1004423672578670604) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 8707854076080038838292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473761)) (node (node (lf 48932092846089) (lf 1116978477548699676) (lf 48932092846089) (lf 48932092846089)) (node (lf 61028197556295) (lf 1098976173398417458) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 8707628905994274553894) (lf 16577781943) (lf 16577781943)) (lf 878287699444989976)) (node (node (lf 6509830169) (lf 917548) (lf 6509830169) (lf 6509830169)) (node (lf 104576584825608357357961242) (lf 9002677715489687502856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 909375) (lf 1062957271447273528) (lf 909375) (lf 909375)) (lf 138546787024931))) (node (node (node (lf 11208351879) (lf 6442876944) (lf 11208351879) (lf 11208351879)) (node (lf 11363716797751741530132) (lf 9298276023513268551766) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 7449944167) (lf 8560280119092047478796) (lf 7449944167) (lf 7449944167)) (lf 3506487)) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 1630405) (lf 1062972117538930708) (lf 1630405) (lf 1630405)) (node (lf 1657395039200723052) (lf 891806189405683748) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309933)) (node (node (lf 6107144219) (lf 426024) (lf 6107144219) (lf 6107144219)) (node (lf 1089990970954113218) (lf 1004421477313478724) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950812216) (lf 8707908129171172032550) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107212853018652)) (node (node (lf 88859811120682653817520134) (lf 1135009369000722484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1567305453124927516) (lf 7969759126551875895304) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3219847) (lf 1098999263142838328) (lf 3219847) (lf 3219847)) (lf 107214866743354)))) (node (node (node (node (lf 1138821) (lf 16643981347) (lf 1138821) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 102266795671606) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 942181) (lf 8707529812508821061644) (lf 942181) (lf 942181)) (lf 3490065)) (node (node (lf 5033517067) (lf 85772107743256) (lf 5033517067) (lf 5033517067)) (node (lf 31339638497305) (lf 1004379691844468744) (lf 31339638497305) (lf 31339638497305)) (node (lf 13282196226605860028456) (lf 9002758786880050085908) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3244363)) (node (node (lf 85772108734610) (lf 85768349745180) (lf 85772108734610) (lf 85772108734610)) (node (lf 1044953874094915720) (lf 1004411579695415334) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2007157) (lf 118753161838628) (lf 2007157) (lf 2007157)) (lf 3506553)) (node (node (lf 85837127537679366701088780) (lf 14630469672) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9076798002144061571270) (lf 1044957723190165586) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 9003001993354556440618) (lf 16846315739) (lf 16846315739)) (lf 13086654504))) (node (node (node (lf 1409359877) (lf 83565836697616) (lf 1409359877) (lf 1409359877)) (node (lf 16040386703) (lf 786510) (lf 16040386703) (lf 16040386703)) (node (lf 1990887) (lf 8560036924712169029644) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 9887652997285959254020) (lf 1134990677302902808) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2072733) (lf 1004384090159480844) (lf 2072733) (lf 2072733)) (node (lf 15906726059) (lf 909808493555810324) (lf 15906726059) (lf 15906726059)) (lf 3539287)) (node (node (lf 12282159239) (lf 85769423798300) (lf 12282159239) (lf 12282159239)) (node (lf 15906611403) (lf 1044957720505810986) (lf 15906611403) (lf 15906611403)) (node (lf 2023543) (lf 990910671452045348) (lf 2023543) (lf 2023543)) (lf 13086588963)) (node (node (lf 86441664369572614215221262) (lf 5234917420) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 136903762043033) (lf 6272523563778688778248) (lf 136903762043033) (lf 136903762043033)) (node (lf 139105067245789) (lf 9002920932959310135346) (lf 139105067245789) (lf 139105067245789)) (lf 10939531308))) (node (node (node (lf 1105927) (lf 2953117712) (lf 1105927) (lf 1105927)) (node (lf 8929061901273685835922) (lf 138553095848026) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7315693605) (lf 945832893065134092) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 1224996691971784712) (lf 1134990677303001112) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1459221259480481796) (lf 122605478903828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484325) (lf 765703198936973348) (lf 16980484325) (lf 16980484325)) (lf 3162467)) (node (node (lf 84628054252200188107210760) (lf 3490021416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12322920488879339913230) (lf 122608700391480) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440393833) (lf 882796790993584166) (lf 66528440393833) (lf 66528440393833)) (lf 89620398637080)) (node (node (lf 352291) (lf 1117010363385823276) (lf 352291) (lf 352291)) (node (lf 138003407855771) (lf 74770549080072) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056415) (lf 1098987168514752568) (lf 2056415) (lf 2056415)) (lf 878304194132918326))) (node (node (node (lf 1122313) (lf 12482723856) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 9298276025712291807322) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6912794663) (lf 9003056020057410568204) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 12013756563) (lf 9298122867041077215256) (lf 12013756563) (lf 12013756563)) (node (lf 1777863) (lf 122607492284452) (lf 1777863) (lf 1777863)) (node (lf 7852679251) (lf 1044928579017981988) (lf 7852679251) (lf 7852679251)) (lf 3408241)) (node (node (lf 10537361547) (lf 7516618792) (lf 10537361547) (lf 10537361547)) (node (lf 8929206034056095482002) (lf 1099000917779185732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456473) (lf 9002812842170206535722) (lf 136905775456473) (lf 136905775456473)) (lf 819744752848519196)) (node (node (lf 1035927981061849222) (lf 138546787237940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16980353181) (lf 882780298319167496) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 8560262135479863541828) (lf 3318163) (lf 3318163)) (lf 639011)))) (node (node (node (node (lf 1138823) (lf 1117010366271782998) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 136351656640566) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 843811) (lf 76969572335628) (lf 843811) (lf 843811)) (lf 3277077)) (node (node (lf 13624254603) (lf 9150287705672744402968) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 1004396184519131144) (lf 1531963) (lf 1531963)) (node (lf 1925227) (lf 8117333085738890510356) (lf 1925227) (lf 1925227)) (lf 3408207)) (node (node (lf 1237015) (lf 10469343260) (lf 1237015) (lf 1237015)) (node (lf 12175256455500754599946) (lf 1004423674323501094) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724936103172250681396) (lf 134148203675684) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3391869)) (node (node (lf 10537361557) (lf 16912449576) (lf 10537361557) (lf 10537361557)) (node (lf 9076798001593970114710) (lf 1044957723592818776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 882803388063350834) (lf 16846119099) (lf 16846119099)) (lf 1597480))) (node (node (node (lf 2483134469) (lf 963853888912556048) (lf 2483134469) (lf 2483134469)) (node (lf 63225610018867) (lf 117654187327566) (lf 63225610018867) (lf 63225610018867)) (node (lf 1925315) (lf 7305676342096147333132) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 85771370446980) (lf 963853888912719896) (lf 85771370446980) (lf 85771370446980)) (node (lf 1597507) (lf 1004400582834143244) (lf 1597507) (lf 1597507)) (node (lf 16846250155) (lf 1098959680723943444) (lf 16846250155) (lf 16846250155)) (lf 3391835)) (node (node (lf 1253401) (lf 119857237147676) (lf 1253401) (lf 1253401)) (node (lf 1941701) (lf 1004410480989077554) (lf 1941701) (lf 1941701)) (node (lf 113038991888536552793096246) (lf 1044956066809085988) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 100066497314832)) (node (node (lf 1237135) (lf 12214255660) (lf 1237135) (lf 1237135)) (node (lf 51133398278219) (lf 8707493781512778776584) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980549853) (lf 8707908135768241799218) (lf 16980549853) (lf 16980549853)) (lf 138551552344108))) (node (node (node (lf 2617368583) (lf 6442778640) (lf 2617368583) (lf 2617368583)) (node (lf 29140480991253) (lf 16643981424) (lf 29140480991253) (lf 29140480991253)) (node (lf 15906709733) (lf 1062926485121597452) (lf 15906709733) (lf 15906709733)) (lf 3162419)) (node (node (lf 3422724115) (lf 819738702581776408) (lf 3422724115) (lf 3422724115)) (node (lf 1613957) (lf 122605479067668) (lf 1613957) (lf 1613957)) (node (lf 7449960527) (lf 972868784883023908) (lf 7449960527) (lf 7449960527)) (lf 3178857)) (node (node (lf 119307280507017) (lf 360488) (lf 119307280507017) (lf 119307280507017)) (node (lf 63227757748243) (lf 122610042732600) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621122617) (lf 990883183661088806) (lf 70926621122617) (lf 70926621122617)) (lf 10939990040)) (node (node (lf 1466531) (lf 1135043453861691436) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029609626) (lf 1044909887320260616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 972892974139195448) (lf 8658067577) (lf 8658067577)) (lf 13087719478))) (node (node (node (lf 10268778631) (lf 917520) (lf 10268778631) (lf 10268778631)) (node (lf 135801968418967) (lf 122604673818632) (lf 135801968418967) (lf 135801968418967)) (node (lf 15638257831) (lf 801722100888141844) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 29138736029715) (lf 9298140881439586730008) (lf 29138736029715) (lf 29138736029715)) (node (lf 14564253833) (lf 122608834625572) (lf 14564253833) (lf 14564253833)) (node (lf 8255332435) (lf 891810587452260388) (lf 8255332435) (lf 8255332435)) (lf 3539313)) (node (node (lf 14698111123) (lf 963870381587218472) (lf 14698111123) (lf 14698111123)) (node (lf 48934106587159) (lf 1004423676470984774) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905708437720) (lf 945849385739550762) (lf 136905708437720) (lf 136905708437720)) (lf 10469269532)) (node (node (lf 31338833174537) (lf 917556) (lf 31338833174537) (lf 31338833174537)) (node (lf 778331) (lf 1062924286098341896) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 9003074065242245660740) (lf 3211529) (lf 3211529)) (lf 13087014990))))) (node (node (node (node (node (lf 286725) (lf 14362632278) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 1135024762163740724) (lf 57727112224777) (lf 57727112224777)) (node (lf 70925010313249) (lf 9003001974662858768392) (lf 70925010313249) (lf 70925010313249)) (node (lf 3244301) (lf 9003074076237361938520) (lf 3244301) (lf 3244301))) (node (node (lf 1812045835) (lf 1135026961187029008) (lf 1812045835) (lf 1812045835)) (node (lf 1107986125593821334) (lf 122608700391487) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1908841) (lf 990873288056274964) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 10182836929063844724740) (lf 9298275989428408090648) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15638143173) (lf 127558314950692) (lf 15638143173) (lf 15638143173)) (node (lf 16443662547) (lf 1044932977064558628) (lf 16443662547) (lf 16443662547)) (lf 3252619)) (node (node (lf 1286173) (lf 12482723880) (lf 1286173) (lf 1286173)) (node (lf 103367511432038939215151174) (lf 1004421477716131914) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615707) (lf 1098971775351849002) (lf 8389615707) (lf 8389615707)) (lf 107212853608476))) (node (node (node (lf 1335435) (lf 13087146080) (lf 1335435) (lf 1335435)) (node (lf 1351139264859242508) (lf 12483035194) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 106994141370981130044981282) (lf 972854491231846412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 13624500363) (lf 837753097467265048) (lf 13624500363) (lf 13624500363)) (node (lf 16845856947) (lf 1004413776705437704) (lf 16845856947) (lf 16845856947)) (node (lf 8255266891) (lf 7305712375291212873748) (lf 8255266891) (lf 8255266891)) (lf 3195219)) (node (node (lf 5838921751) (lf 85769423585308) (lf 5838921751) (lf 5838921751)) (node (lf 1053962173196812426) (lf 122606955462698) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028069) (lf 1062957271447273508) (lf 139104933028069) (lf 139104933028069)) (lf 3359103)) (node (node (lf 14832345237) (lf 1135026961187029032) (lf 14832345237) (lf 14832345237)) (node (lf 66526963769369) (lf 1099000919389798492) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366109) (lf 1044932977064607794) (lf 68727329366109) (lf 68727329366109)) (lf 13086654508))) (node (node (node (lf 9463472261) (lf 85764591550480) (lf 9463472261) (lf 9463472261)) (node (lf 133603213631667) (lf 14362083414) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876069) (lf 801717703244398604) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 5301723143) (lf 1134990677302935576) (lf 5301723143) (lf 5301723143)) (node (lf 1614019) (lf 1004413776973873164) (lf 1614019) (lf 1614019)) (node (lf 62129722712109) (lf 8707836061681529323540) (lf 62129722712109) (lf 62129722712109)) (lf 3375457)) (node (node (lf 31337759285257) (lf 981870488190664732) (lf 31337759285257) (lf 31337759285257)) (node (lf 15906611397) (lf 1004423675128807474) (lf 15906611397) (lf 15906611397)) (node (lf 16577880279) (lf 1099008059235991588) (lf 16577880279) (lf 16577880279)) (lf 136350381572112)) (node (node (lf 2214830097) (lf 14362001452) (lf 2214830097) (lf 2214830097)) (node (lf 67626072694859) (lf 7969660047360073564168) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007727) (lf 945863679390810168) (lf 1007727) (lf 1007727)) (lf 10939531316))) (node (node (node (lf 10134560903) (lf 100059182432272) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 9150566962934502342742) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443547845) (lf 8560262104693537964044) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 5570453523) (lf 119856968712216) (lf 5570453523) (lf 5570453523)) (node (lf 12027736550504384708614) (lf 1004421474092253204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323242088) (lf 801734195516096548) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506539)) (node (node (lf 118757524684936) (lf 138546786959400) (lf 118757524684936) (lf 118757524684936)) (node (lf 133605361377491) (lf 1004411581708681284) (lf 133605361377491) (lf 133605361377491)) (node (lf 66527500640313) (lf 8560172046994641551398) (lf 66527500640313) (lf 66527500640313)) (lf 107212585173016)) (node (node (lf 1368103) (lf 1135007169977434164) (lf 1368103) (lf 1368103)) (node (lf 68725718605853) (lf 8560036922513145774088) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 1062968266563715128) (lf 8657969249) (lf 8657969249)) (lf 102265520767034)))) (node (node (node (node (lf 286739) (lf 786467) (lf 286739) (lf 286739)) (node (lf 10994520700901422022666) (lf 7516979252) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12987084341976450695200) (lf 6567707499954620760076) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408145)) (node (node (lf 5033287691) (lf 1135043453861691408) (lf 5033287691) (lf 5033287691)) (node (lf 31339772715033) (lf 122610042732607) (lf 31339772715033) (lf 31339772715033)) (node (lf 13282196226605860044900) (lf 747678905762365460) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293511)) (node (node (lf 86321931657349) (lf 85767141785628) (lf 86321931657349) (lf 86321931657349)) (node (lf 1777801) (lf 1004400584578973734) (lf 1777801) (lf 1777801)) (node (lf 16846315731) (lf 108856349229092) (lf 16846315731) (lf 16846315731)) (lf 3424633)) (node (node (lf 51129505521677) (lf 639016) (lf 51129505521677) (lf 51129505521677)) (node (lf 135804250415315) (lf 1099000918181838922) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 8560262121186212380714) (lf 16980599027) (lf 16980599027)) (lf 1135014318951071772))) (node (node (node (lf 7158066364012550996100) (lf 138551552344176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368207) (lf 1135009369001033786) (lf 1368207) (lf 1368207)) (node (lf 1876163) (lf 1098955282677268492) (lf 1876163) (lf 1876163)) (lf 3473693)) (node (node (lf 9887580933094851559428) (lf 83569326489624) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1532061) (lf 1044957718224109576) (lf 1532061) (lf 1532061)) (node (lf 16040960235) (lf 9002812830075578630164) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 14429659287) (lf 102265050841116) (lf 14429659287) (lf 14429659287)) (node (lf 1663117) (lf 1004418177033715754) (lf 1663117) (lf 1663117)) (node (lf 136355885498596) (lf 972888576092618788) (lf 136355885498596) (lf 136355885498596)) (lf 3473791)) (node (node (lf 221207) (lf 136347495825448) (lf 221207) (lf 221207)) (node (lf 1549304248956297240) (lf 5460866824533992112136) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 14020102025499227553884) (lf 8560172053591711318066) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1335340))) (node (node (node (lf 13221601413) (lf 85769423388688) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376620322978) (lf 14630518874) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7047258149) (lf 882782497342423052) (lf 7047258149) (lf 7047258149)) (lf 3309863)) (node (node (lf 18143082815497) (lf 981868287690702872) (lf 18143082815497) (lf 18143082815497)) (node (lf 1613893) (lf 1044957718492545036) (lf 1613893) (lf 1613893)) (node (lf 13429734148749317144620) (lf 8707908119275567382548) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490145)) (node (node (lf 84626873552489231146975240) (lf 1116978477548830748) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 43435743043599) (lf 1098976173398679602) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577650871) (lf 801731996895559718) (lf 16577650871) (lf 16577650871)) (lf 107212584583192)) (node (node (lf 6509830161) (lf 16643981356) (lf 6509830161) (lf 6509830161)) (node (lf 104576584825608357357895706) (lf 747672307484622856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 1098986069003108408) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 138549404860468))) (node (node (node (lf 13355835527) (lf 138546787024912) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 119854284406874) (lf 1499191) (lf 1499191)) (node (lf 7986815079) (lf 8707854071681992327180) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 14161191059) (lf 138548666662936) (lf 14161191059) (lf 14161191059)) (node (lf 14564253893) (lf 1099000914557960212) (lf 14564253893) (lf 14564253893)) (node (lf 1657395039200723048) (lf 945849385739436068) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342701)) (node (node (lf 6107127819) (lf 117653515960360) (lf 6107127819) (lf 6107127819)) (node (lf 981902380672499858) (lf 1004423676336767044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445145505848) (lf 9003056034351061729318) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107212853051420)) (node (node (lf 10847144912192639614982) (lf 639028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1567320846287716380) (lf 8707628889501600137224) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3252619) (lf 1062977062656868408) (lf 3252619) (lf 3252619)) (lf 107214866874426)))) (node (node (node (node (lf 1204357) (lf 16644595832) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 119858981978166) (lf 12550758539) (lf 12550758539)) (node (lf 876647) (lf 9002677717688710758412) (lf 876647) (lf 876647)) (lf 3522833)) (node (node (lf 9597722763) (lf 8043483061248158040088) (lf 9597722763) (lf 9597722763)) (node (lf 66524279119913) (lf 1004384089891045384) (lf 66524279119913) (lf 66524279119913)) (node (lf 16712016103) (lf 6567806583544469602324) (lf 16712016103) (lf 16712016103)) (lf 3260747)) (node (node (lf 83572884127876) (lf 85769423487004) (lf 83572884127876) (lf 83572884127876)) (node (lf 1663051) (lf 1004413778718703654) (lf 1663051) (lf 1663051)) (node (lf 68727329415221) (lf 120952453529636) (lf 68727329415221) (lf 68727329415221)) (lf 3187075)) (node (node (lf 10478164982626875818004) (lf 786472) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8191327264458147414166) (lf 1062972121699680338) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 8707908131370195288106) (lf 16846315707) (lf 16846315707)) (lf 107214866432040))) (node (node (node (lf 2483101701) (lf 83566373568528) (lf 2483101701) (lf 2483101701)) (node (lf 130853293572238) (lf 917582) (lf 130853293572238) (lf 130853293572238)) (node (lf 1892547) (lf 8707610877302113878028) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 9887652997286160605188) (lf 83566373732376) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16912957596) (lf 122604942032908) (lf 16912957596) (lf 16912957596)) (node (lf 16040943819) (lf 972858889278521364) (lf 16040943819) (lf 16040943819)) (lf 3211609)) (node (node (lf 14429642887) (lf 1116978477548552220) (lf 14429642887) (lf 14429642887)) (node (lf 14832722061) (lf 1062972119015325738) (lf 14832722061) (lf 14832722061)) (node (lf 8121147479) (lf 1044953867785797668) (lf 8121147479) (lf 8121147479)) (lf 10939072528)) (node (node (lf 1269911) (lf 426028) (lf 1269911) (lf 1269911)) (node (lf 16711884953) (lf 630578718380752904) (lf 16711884953) (lf 16711884953)) (node (lf 16980599029) (lf 7969939293626715226162) (lf 16980599029) (lf 16980599029)) (lf 13087014956))) (node (node (node (lf 1543577607) (lf 3489988624) (lf 1543577607) (lf 1543577607)) (node (lf 31339638579237) (lf 917600) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852564549) (lf 972854491232010252) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 1224996691971768328) (lf 100065759117336) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1459221259480481796) (lf 1004393986301149204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 138554371817700) (lf 801731996492808228) (lf 138554371817700) (lf 138554371817700)) (lf 3260771)) (node (node (lf 84628054252200188107194376) (lf 100059182366760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1728595) (lf 122608834625592) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 891803990382542886) (lf 66528440295513) (lf 66528440295513)) (lf 107212584681496)) (node (node (lf 417827) (lf 1117012562409111596) (lf 417827) (lf 417827)) (node (lf 9224371956933029675210) (lf 882780298319003656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 972888576092618808) (lf 2023663) (lf 2023663)) (lf 100066497511478))) (node (node (node (lf 22541666230281) (lf 14362001424) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407757334) (lf 138546787516512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040927463) (lf 9003074034455920082956) (lf 16040927463) (lf 16040927463)) (lf 3522875)) (node (node (lf 14161240211) (lf 981868288093667352) (lf 14161240211) (lf 14161240211)) (node (lf 1908935) (lf 4228317220) (lf 1908935) (lf 1908935)) (node (lf 7852679219) (lf 1098971775351734308) (lf 7852679219) (lf 7852679219)) (lf 3457393)) (node (node (lf 12550643867) (lf 138546787024936) (lf 12550643867) (lf 12550643867)) (node (lf 1761367) (lf 1004413780866187334) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 882798990016839722) (lf 136905641238745) (lf 136905641238745)) (lf 878301993364799516)) (node (node (lf 31338833174565) (lf 14362001460) (lf 31338833174565) (lf 31338833174565)) (node (lf 138553297944732) (lf 972852292208754696) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326211) (lf 9002983993249698086980) (lf 3326211) (lf 3326211)) (lf 1335374)))) (node (node (node (node (lf 1204359) (lf 119853210615875) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 138550679928886) (lf 24741897609229) (lf 24741897609229)) (node (lf 942187) (lf 882782497342259212) (lf 942187) (lf 942187)) (lf 3293461)) (node (node (lf 11476787339) (lf 9297861658262689251352) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957909018) (lf 1004400582565707784) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315742795) (lf 8707628896098669903892) (lf 7315742795) (lf 7315742795)) (lf 3457359)) (node (node (lf 3691192343) (lf 837755296490618908) (lf 3691192343) (lf 3691192343)) (node (lf 12175328513094792527882) (lf 1044957720237375526) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724918087124272316468) (lf 891820483057057828) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3416479)) (node (node (lf 10537361549) (lf 981902372551442472) (lf 10537361549) (lf 10537361549)) (node (lf 1777753) (lf 1062972122102333528) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 891810587452309554) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 10939531304))) (node (node (node (lf 4630618117) (lf 981868287690473488) (lf 4630618117) (lf 4630618117)) (node (lf 32439150206995) (lf 119853210615886) (lf 32439150206995) (lf 32439150206995)) (node (lf 1925283) (lf 7969759128750899150860) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 1171471) (lf 981868287690637336) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 76970042261516) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 8117450179329202356244) (lf 15772246187) (lf 15772246187)) (lf 3440987)) (node (node (lf 13745439023113) (lf 10469769244) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613965) (lf 1004411580500721714) (lf 1613965) (lf 1613965)) (node (lf 16712130803) (lf 1062970465587003428) (lf 16712130803) (lf 16712130803)) (lf 102265520603152)) (node (node (lf 1826967) (lf 1116992771199516716) (lf 1826967) (lf 1826967)) (node (lf 67626206978131) (lf 666607514057605128) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980484317) (lf 9003056040948131495986) (lf 16980484317) (lf 16980484317)) (lf 10939383860))) (node (node (node (lf 4764852231) (lf 136347495235600) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 16912449648) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443580645) (lf 1098955282677432332) (lf 16443580645) (lf 16443580645)) (lf 3309875)) (node (node (lf 5570207763) (lf 9297978751853001097240) (lf 5570207763) (lf 5570207763)) (node (lf 1630279) (lf 1004410478975811604) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 990883183660941348) (lf 1958123) (lf 1958123)) (lf 3211625)) (node (node (lf 119307280490633) (lf 117653515894824) (lf 119307280490633) (lf 119307280490633)) (node (lf 63228026183699) (lf 122610311200824) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528306077785) (lf 1044926379994841126) (lf 66528306077785) (lf 66528306077785)) (lf 13087473688)) (node (node (lf 29140078370853) (lf 12214255668) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224371956382669815962) (lf 1062924286098178056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 1062964968028782648) (lf 8658067569) (lf 8658067569)) (lf 100066497658934))) (node (node (node (lf 10268778629) (lf 16643981328) (lf 10268778629) (lf 10268778629)) (node (lf 100617260679318) (lf 122605479125012) (lf 100617260679318) (lf 100617260679318)) (node (lf 16040911047) (lf 81367618846740) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 29139004497941) (lf 83570400690200) (lf 29139004497941) (lf 29139004497941)) (node (lf 15637995657) (lf 122609103093796) (lf 15637995657) (lf 15637995657)) (node (lf 8255332403) (lf 909824986230177828) (lf 8255332403) (lf 8255332403)) (lf 3178869)) (node (node (lf 12550627467) (lf 100062001020968) (lf 12550627467) (lf 12550627467)) (node (lf 65426915254343) (lf 1044957722384859206) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905708339416) (lf 972870983906426922) (lf 136905708339416) (lf 136905708339416)) (lf 13087506460)) (node (node (lf 57728185999399) (lf 16643981364) (lf 57728185999399) (lf 57728185999399)) (node (lf 778327) (lf 1098953083654176776) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 9003002008747719229510) (lf 3227913) (lf 3227913)) (lf 13087146062))))) (node (node (node (node (node (lf 90119) (lf 14362001475) (lf 90119) (lf 90119)) (node (lf 57728185999369) (lf 119853210615860) (lf 57728185999369) (lf 57728185999369)) (node (lf 12987084341976450695256) (lf 9003074032256896827400) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293453) (lf 9003056064037875679324) (lf 3293453) (lf 3293453))) (node (node (lf 2885787659) (lf 7516979216) (lf 2885787659) (lf 2885787659)) (node (lf 31339772813353) (lf 122608834625599) (lf 31339772813353) (lf 31339772813353)) (node (lf 62129454243881) (lf 1044916484390027284) (lf 62129454243881) (lf 62129454243881)) (lf 3162439)) (node (node (lf 10182836931262867980292) (lf 85764860084252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 14564237449) (lf 129757338239012) (lf 14564237449) (lf 14564237449)) (node (lf 16443662515) (lf 1062947375842476068) (lf 16443662515) (lf 16443662515)) (lf 3277175)) (node (node (lf 51129237069845) (lf 981886979388424232) (lf 51129237069845) (lf 51129237069845)) (node (lf 103367511432038939215151126) (lf 1004423676739420234) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615675) (lf 8707746001783609655338) (lf 8389615675) (lf 8389615675)) (lf 1116982328255512604))) (node (node (node (lf 1597579) (lf 136350381572192) (lf 1597579) (lf 1597579)) (node (lf 1400999) (lf 12483166266) (lf 1400999) (lf 1400999)) (node (lf 1892581) (lf 990868890009763852) (lf 1892581) (lf 1892581)) (lf 3522841)) (node (node (lf 7453250302387237781643) (lf 10200875032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758555) (lf 1004418174752014344) (lf 12550758555) (lf 12550758555)) (node (lf 8255266859) (lf 7969795161945964691476) (lf 8255266859) (lf 8255266859)) (lf 3227987)) (node (node (lf 10268893331) (lf 1134992876326256668) (lf 10268893331) (lf 10268893331)) (node (lf 1663173) (lf 1004410480452206634) (lf 1663173) (lf 1663173)) (node (lf 1135043461982863588) (lf 1098986069003108388) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3383707)) (node (node (lf 14832345229) (lf 7516979240) (lf 14832345229) (lf 14832345229)) (node (lf 1549304248956297302) (lf 1062977070374420584) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 114852675792889672658419804) (lf 1062947375842525234) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 107214597963820))) (node (node (node (lf 10000343173) (lf 85767141687312) (lf 10000343173) (lf 10000343173)) (node (lf 133602945163411) (lf 14362214486) (lf 133602945163411) (lf 133602945163411)) (node (lf 7315726437) (lf 8117369110137863028748) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 1171595) (lf 819738698689445912) (lf 1171595) (lf 1171595)) (node (lf 1630403) (lf 1004418175020449804) (lf 1630403) (lf 1630403)) (node (lf 62129722662957) (lf 9002983966861419020308) (lf 62129722662957) (lf 62129722662957)) (lf 3408225)) (node (node (lf 48929945329673) (lf 9150566931048665137180) (lf 48929945329673) (lf 48929945329673)) (node (lf 14832672909) (lf 1044957721042681906) (lf 14832672909) (lf 14832672909)) (node (lf 16577880247) (lf 765703199876530214) (lf 16577880247) (lf 16577880247)) (lf 138549404860432)) (node (node (lf 6509830173) (lf 14630469676) (lf 6509830173) (lf 6509830173)) (node (lf 50033349713947) (lf 8117233999950018412552) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007679) (lf 972885277557686328) (lf 1007679) (lf 1007679)) (lf 13087014964))) (node (node (node (lf 11208302727) (lf 426000) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 1117010363385905238) (lf 64324987297813) (lf 64324987297813)) (node (lf 1099008067021611204) (lf 8707836057283482812428) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3359031)) (node (node (lf 10134659219) (lf 10201333784) (lf 10134659219) (lf 10134659219)) (node (lf 15503909063) (lf 1004423673115541524) (lf 15503909063) (lf 15503909063)) (node (lf 13577380161132323242088) (lf 93462246801444) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178861)) (node (node (lf 118757524668552) (lf 100059182432296) (lf 118757524668552) (lf 118757524668552)) (node (lf 120410953375891) (lf 1004413780731969604) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950943320) (lf 8560262118987189125158) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 1116982327987077144)) (node (node (lf 10847144912192706764834) (lf 12482723892) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 68725987057693) (lf 8707610875103090622472) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 1098997064119550008) (lf 3162371) (lf 3162371)) (lf 107214866595898)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1335408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380184383522) (lf 138546787385396) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12987084341976450662432) (lf 666609714423037964) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3440913)) (node (node (lf 2885902347) (lf 702645107438092312) (lf 2885902347) (lf 2885902347)) (node (lf 66524279136297) (lf 122610311200831) (lf 66524279136297) (lf 66524279136297)) (node (lf 13282160193960349040680) (lf 8117315071340380995604) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342663)) (node (node (lf 702645114753925252) (lf 10469310492) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1908873) (lf 122606687027238) (lf 1908873) (lf 1908873)) (node (lf 16846315699) (lf 111055640920100) (lf 16846315699) (lf 16846315699)) (lf 3449251)) (node (node (lf 51129237020685) (lf 136347495546920) (lf 51129237020685) (lf 51129237020685)) (node (lf 119311441748119) (lf 1004421478253002834) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 8707836073776157229098) (lf 16980599019) (lf 16980599019)) (lf 13086588968))) (node (node (node (lf 1089541) (lf 1135043456478969976) (lf 1089541) (lf 1089541)) (node (lf 1958055) (lf 14362001486) (lf 1958055) (lf 1958055)) (node (lf 1876131) (lf 6272640659568023879692) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 9887652990688889487364) (lf 83570400231448) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2072763) (lf 1062972116733624328) (lf 2072763) (lf 2072763)) (node (lf 16846266603) (lf 882786895388934164) (lf 16846266603) (lf 16846266603)) (lf 3424599)) (node (node (lf 12282159251) (lf 10469621788) (lf 12282159251) (lf 12282159251)) (node (lf 14832722117) (lf 1004421475568648234) (lf 14832722117) (lf 14832722117)) (node (lf 138554908754148) (lf 1044950569250865188) (lf 138554908754148) (lf 138554908754148)) (lf 3506559)) (node (node (lf 221199) (lf 1135043453861691432) (lf 221199) (lf 221199)) (node (lf 16711885015) (lf 630578717038575624) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025498824900700) (lf 9002893911361545863218) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 1597484))) (node (node (node (lf 13221666949) (lf 1116978477548142608) (lf 13221666949) (lf 13221666949)) (node (lf 1089971177395601554) (lf 14630649946) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852630117) (lf 891789696731381772) (lf 7852630117) (lf 7852630117)) (lf 3326247)) (node (node (lf 1224988445433233416) (lf 83569326587928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 178127595151426) (lf 1062972117002059788) (lf 178127595151426) (lf 178127595151426)) (node (lf 13429788191944845590572) (lf 9003056024455457079316) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3514795)) (node (node (lf 84628054144109948558278664) (lf 1134992876326748188) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12322848423038629232654) (lf 1099000916571226162) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9150697582724241866934) (lf 8560090982201348735014) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 89620398571544)) (node (node (lf 303139) (lf 16912449580) (lf 303139) (lf 303139)) (node (lf 121510733439179) (lf 765686706262540296) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 972886377069330488) (lf 2056439) (lf 2056439)) (lf 138546787147828))) (node (node (node (lf 11208417415) (lf 12214255632) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 1117012562409160794) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047274567) (lf 9003001976861882023948) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 12013723795) (lf 8043744270026546003992) (lf 12013723795) (lf 12013723795)) (node (lf 15637995717) (lf 122606686879780) (lf 15637995717) (lf 15637995717)) (node (lf 1657395039200706664) (lf 972870983906312228) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3285391)) (node (node (lf 6107389979) (lf 119852807651368) (lf 6107389979) (lf 6107389979)) (node (lf 1089988771729391762) (lf 1044957722250641476) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554793) (lf 801734195918815274) (lf 136905775554793) (lf 136905775554793)) (lf 89620667072540)) (node (node (lf 12282290311) (lf 119852807864372) (lf 12282290311) (lf 12282290311)) (node (lf 16980353243) (lf 801715504221143048) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 1099005860212703288) (lf 3285391) (lf 3285391)) (lf 1135009371618508858)))) (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (node (lf 15772115115) (lf 12214599734) (lf 15772115115) (lf 15772115115)) (node (lf 942183) (lf 747674506507878412) (lf 942183) (lf 942183)) (lf 3178773)) (node (node (lf 10403029131) (lf 702645111196188696) (lf 10403029131) (lf 10403029131)) (node (lf 66524279119897) (lf 122604673597448) (lf 66524279119897) (lf 66524279119897)) (node (lf 16712016101) (lf 765693304271880212) (lf 16712016101) (lf 16712016101)) (lf 3293515)) (node (node (lf 85771907383428) (lf 1116978477548240924) (lf 85771907383428) (lf 85771907383428)) (node (lf 58829979639883) (lf 1004418176765280294) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727597867061) (lf 127550328602660) (lf 68727597867061) (lf 68727597867061)) (lf 3219847)) (node (node (lf 10478164982626875817996) (lf 917544) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9076798002144061571222) (lf 1099000918718709842) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 9003056036550084984874) (lf 16846250203) (lf 16846250203)) (lf 13086867496))) (node (node (node (lf 4630585349) (lf 819738698689216528) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 16643981390) (lf 1466419) (lf 1466419)) (node (lf 1892515) (lf 765688906225369100) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 10537246859) (lf 819738698689380376) (lf 10537246859) (lf 10537246859)) (node (lf 516155) (lf 1004393985764278284) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 1044916484390191124) (lf 16040943787) (lf 16040943787)) (lf 3277145)) (node (node (lf 14429905047) (lf 1134992876326469660) (lf 14429905047) (lf 14429905047)) (node (lf 15906463885) (lf 1099000916034355242) (lf 15906463885) (lf 15906463885)) (node (lf 8121147447) (lf 1062968266563715108) (lf 8121147447) (lf 8121147447)) (lf 10939105296)) (node (node (lf 1269903) (lf 6442876972) (lf 1269903) (lf 1269903)) (node (lf 136354006220952) (lf 7231754255613330292744) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980599021) (lf 8707836078174203740210) (lf 16980599021) (lf 16980599021)) (lf 13087146028))) (node (node (node (lf 2617319431) (lf 100059182333968) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579221) (lf 16643981408) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852564517) (lf 990868890009927692) (lf 7852564517) (lf 7852564517)) (lf 3326251)) (node (node (lf 1204243) (lf 8043600154838469885976) (lf 1204243) (lf 1204243)) (node (lf 1459221259480481796) (lf 1004396185324437524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 91263223513124) (lf 1957999) (lf 1957999)) (lf 3309923)) (node (node (lf 84122774184073) (lf 102258474057768) (lf 84122774184073) (lf 84122774184073)) (node (lf 63228026216531) (lf 122609103093816) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440295481) (lf 945847186716295206) (lf 66528440295481) (lf 66528440295481)) (lf 878304192119652376)) (node (node (lf 1368227) (lf 136347495694380) (lf 1368227) (lf 1368227)) (node (lf 8191345281055680184474) (lf 972852292208590856) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 1062960569982206008) (lf 2023647) (lf 2023647)) (lf 107214598160438))) (node (node (node (lf 9740061023700435124228) (lf 14630469648) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617327796375) (lf 1135043453861691488) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577798375) (lf 747678904554389524) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 14161436819) (lf 981868289167409176) (lf 14161436819) (lf 14161436819)) (node (lf 1630345) (lf 14965735460) (lf 1630345) (lf 1630345)) (node (lf 7986896979) (lf 97860293378084) (lf 7986896979) (lf 7986896979)) (lf 3482023)) (node (node (lf 14698127515) (lf 100060793061416) (lf 14698127515) (lf 14698127515)) (node (lf 48934106587207) (lf 1004418178912763974) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521933528) (lf 891806189405798442) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 837759151358033948)) (node (node (lf 22542605918217) (lf 14630469684) (lf 22542605918217) (lf 22542605918217)) (node (lf 1826911) (lf 990866690986672136) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8707908145663846449220) (lf 3350935) (lf 3350935)) (lf 119859854393422)))) (node (node (node (node (lf 1335431) (lf 119859854442586) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 1116992771199860790) (lf 59926403964965) (lf 59926403964965)) (node (lf 876579) (lf 891789696731217932) (lf 876579) (lf 876579)) (lf 3326229)) (node (node (lf 13624270987) (lf 83565836828696) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957843482) (lf 122604673761288) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315742763) (lf 9002776801278559600660) (lf 7315742763) (lf 7315742763)) (lf 3490127)) (node (node (lf 5838675991) (lf 85767141883932) (lf 5838675991) (lf 5838675991)) (node (lf 12175328519691862294538) (lf 1062972118746890278) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936101522781798452) (lf 945863679390810148) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3473789)) (node (node (lf 14832345243) (lf 1117010363385823272) (lf 14832345243) (lf 14832345243)) (node (lf 66526963769431) (lf 1099000919121363032) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 945853783786061874) (lf 2072701) (lf 2072701)) (lf 13087014952))) (node (node (node (lf 2483200005) (lf 83569326358544) (lf 2483200005) (lf 2483200005)) (node (lf 63225878454323) (lf 7516979278) (lf 63225878454323) (lf 63225878454323)) (node (lf 1990851) (lf 8117333081340843999244) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 1140973579) (lf 83569326522392) (lf 1140973579) (lf 1140973579)) (node (lf 581699) (lf 122604942196748) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 9002893894868871446548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291)) (node (node (lf 48929945346069) (lf 10469900316) (lf 48929945346069) (lf 48929945346069)) (node (lf 1941725) (lf 1004413779524010034) (lf 1941725) (lf 1941725)) (node (lf 16712130791) (lf 1098999263142838308) (lf 16712130791) (lf 16712130791)) (lf 1597456)) (node (node (lf 1826959) (lf 1135007169977434156) (lf 1826959) (lf 1826959)) (node (lf 51133398278171) (lf 6124985639985762959368) (lf 51133398278171) (lf 51133398278171)) (node (lf 1139548161054703836) (lf 9003074055346641010738) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 13086867508))) (node (node (node (lf 4764917767) (lf 3490021392) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412501) (lf 138555109113976) (lf 64324987412501) (lf 64324987412501)) (node (lf 15638241477) (lf 8707745985290935238668) (lf 15638241477) (lf 15638241477)) (lf 3326259)) (node (node (lf 5570224147) (lf 102264782405656) (lf 5570224147) (lf 5570224147)) (node (lf 56630687948871) (lf 1004411578487455764) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958119) (lf 1044926379994693668) (lf 1958119) (lf 1958119)) (lf 3228009)) (node (node (lf 84122707067016) (lf 6442811432) (lf 84122707067016) (lf 84122707067016)) (node (lf 12470512453668972421186) (lf 127558314950712) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 1062940778772758566) (lf 66528306077753) (lf 66528306077753)) (lf 963859940656201752)) (node (node (lf 88255274378863047984037892) (lf 963870381587218484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1810525) (lf 1098953083654012936) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 1098993765584617528) (lf 8658067553) (lf 8658067553)) (lf 107214598438966))) (node (node (node (lf 83572078723204) (lf 16912449552) (lf 83572078723204) (lf 83572078723204)) (node (lf 135252212596902) (lf 14965792804) (lf 135252212596902) (lf 135252212596902)) (node (lf 16040911015) (lf 882786895388770324) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 29139004465157) (lf 1116976278525444120) (lf 29139004465157) (lf 29139004465157)) (node (lf 1777861) (lf 122609640030244) (lf 1777861) (lf 1777861)) (node (lf 7718199347) (lf 945853783786012708) (lf 7718199347) (lf 7718199347)) (lf 3195253)) (node (node (lf 14698111115) (lf 100063074762792) (lf 14698111115) (lf 14698111115)) (node (lf 48934106488855) (lf 1062972120894373958) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905574121688) (lf 990885382684344362) (lf 136905574121688) (lf 136905574121688)) (lf 981891931620196380)) (node (node (lf 57727112241161) (lf 16912449588) (lf 57727112241161) (lf 57727112241161)) (node (lf 778319) (lf 8560262102494514708488) (lf 778319) (lf 778319)) (node (lf 3260681) (lf 8560280160873489334360) (lf 3260681) (lf 3260681)) (lf 138549404860494))))))
set_option maxRecDepth 524288 in
private def p26463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x396e0248bf51b8e194c2f68dd5058239a2729c4850625376e0248485062610b4213807105d11ab60e8847103fe015c0f4469180e20c4a329c0351a2517b62f683271b8d186e37486428bdb38ac16684850656119a211c6ad0e4e1882210c2051c190b3e2d284ce809301241818dc6809338ac6f3861b09e6376c210841d009202040118445085a10ac167867b0bd21a442118c550136375418f83b906e1108e7158de70c3613d46d084230842107420b80490102008c222842f085617b472a8de50cf617a43298e531afa0884109829b04a1394e01e8e628c37186c6f284631b8e0af468981cf00920204011801b088a10b42138b5b1caa19ec2f486910da617b462a809b013237546be84a9084a0c7c23883b91ab211bc6e782e9085e10b4215842703e60dc41cb45ed888a38ac6f3804908c6371c72a86830be6191c33f85ed0c0a344c0e78e8d004610bc2158e531baa396c6be8e7503c209747308da09cb719ec2f486531a26073c040821d09520842729c1cf0102008c0098b5b014a028c04f8d7d043a02cc72581851ca632d230dc4c11c56121418184668bdf1b9c38a86d2865f0b0424e8424809338ac6f38e73085e10b46898e930c36371c024802d1d32396c65a803f08c637940e784451d0239d46be849f043e078c31f86450bd217bc3298701042239e40498de1065e375274cc4f309ea376c07b8da09d03344c72d8cb5007e38ac6f38e731d26073c22281e10c8a17bc380861b1b8e118c6f28e790672378273cc5a50a3d396e74c8d7d1cb638ac6f38e731a263a4c30d8dc70092073c22284631bca3a0473c863f0bd2192c23881e900c20bc46e74e999a26073c7158de71ce610bc2168e930c36371c024802d01d6368427a80d7088a118c6f28e790c7e17a432d824104da03b46ed86d30586109c24f842508e207cc6ac4e85885e10a410f8e849cf33a5c73c8c549d03344c7398b5b03f235641168e809d2f073c01d822303c53a5624e84cc9d2710bc216826704ba32d46d0804701d600b2738ce711a25186e6898043057a073c7158de7088a186c022804718aa32d41338e4f0d0617cc3238e4b03c2087473a8d7c8c37344c02181cf1ce638ac6f38445085e10b40168e910d021a0c2f785f30c36191c74a8d7d1cea07841338e929d2b010c74a80d7043a315473c8cb50176099c0c281069d2b073c0f18e4b1d27097465a80eb1b413a4615e82d69d1f127c11084cc9d0b086c6be4e739ce6344c01d8e8518a93a362318d130086371a745c0bb03320702741c06500c60a9c0e04e739ce63a0c6894e63888a0b4c33d85e90da6109427a8e631b413a2616984cf1d0f19fc374c7050dd13a16032806300222d6c05d819d03813a0e0338d5903a20194031801d1c56379c222842f08562d6c0fc81e104ba368412882a30381077e0e88e2b1bce1114217842908c6344c6f281f903be078410f8e7784ba39dc6be4e739ce6344a73ec24f1b4139ce0348dcf08de019c6ac863f0bd2192c02981d103f207a2715ce731c56344c2328dc70086073c2308de5088a10bc216842716b639f40f18e0d03f208146ac8bf500ce39d40f98d7d045a3a0465a825b1b4209dc741802d01e60702741c49f057a1114217842b002a01141288c550536021c7374e5d9cba194a740c42f085a011c73fc0e7005939f67158d1308ca371c02181cf08c23794222842f0852088c10f8c551afa086c11382a11ab236840fc81e104b632d473dc04b1cf3068405d4e7784360a846d04e7583f2396a715cd1308ca371c02182bd088a0b4c68984611bca396404084651b8e010c0e784450cf61a0c2f485f30ca6191c70681f91ab2089c7158d7c9ce7191c2f986831a2611946e38e7180860af422282d49cd717bc380851e9ccf344c11184c10076379c0e78445085e10ac15e82cd08ce39ac7338e4b1b4232d4075825105360a846be8087093e39be10986530bd239b633d82d69cd70af4734c4450c8e17cc34182d69ccf0754222845d1a26379c111825d03c539962a681370501398e217842b1cc30a841284e5f8d22397638a867a9cb7089c6ac4e59843e088c6be809918a9395e01e81d3043a11640ef4e55857a0b3a729c1111ca3055c0e04e4f88aa010416b4e4d81ba041a725c45704ce078a1cbc54d026e0e5a724c1c70366102c31987270d89391e2d580d30e361c743064e45820e390e3228e418dde186a31ac3cd03661aec38e86349c7f15bc2ec4e3d8c4a1b3c38941198b220f62089c119002a044a71dc099017538e62b985d88c9f12742674005800a000c32740e781d2039c0e04e1183b63842327c4f5048117de2fb864e9c6f1934346c6c30d1938d62e684ed0e4a38ce39386f09c631c5434846878bd21a1a717c7150ca538b601181169c57127c1084e29825a0702354c5ef0d511b7623782e28bd717ac36e4e278922105c28c4e25899e1a4438a86e69c4703ac08b46978be61a5a710c7150c95387e23884909c3b03b408b4e1b81aa386636586118dee184209ac131026a00b2099c133025e00b270bc129024e00b270ac07103e51c6633687270e3114c6075824e8a5714c4215852a9c2721f443c839f10e938460758507049d383e09581649c1b073c0ef4e0b8096045a168c2bd05a12eb67058bad006200d46044bad9c162ef401d8bac9c1700cc01c803f175d) (q (ReplayFast.packedGroup 6 0x7440f6431d85820c720f0c1cf03c1078e0e781e284870754121436185860d82171c2bf05c50d7e161835e87930fec1e4435187fe0d4231bc6790c6d19d633c86748c4f19e431346158cf218520d9c6cf036518be367862e8cef1b3c34f46138d9e184a312c6cf0c49003e33b800e8c9319dc32446098cee1822301c6770c05197e33b865e8be31b0c2f846078d86181a37ac6f70de91a7637b869c8ca31bdc32846658e1e1992357c70f0d5d1bbe38e871a8d771c7435d466f8e3a19ba331c71d0cc5196638e86588dab1c9c36a45f58e4e17d235cc7270d711a6639386988cdb1c9c33646678e4e199a29dc6ef0a751c0637787008d831bbc36046b78dde1ada349c7050d25181638286048d6b1c5c35a46d38e2a1b4a2f3c7150bcd1a8e38a86a28b9b1cb42e647078e621732372c7290b991b6639785cc8daf1cac2e646d58e4a173229dc7070a7512ae37284aa884b1b5421246d38da6109231ec6d9084918ee36b8424836718ec0d946398c7206ca31bc63d036518ce31b81b28beb18cc0d9400f8bea003a2f8c5f1001d179e2f3800e8c57071c1fc840d0d8e1c743158169032a1c6c2c385ab0d8a1c9c336825f053b0adc14e429f856e0a7a1e5c3fb07950e161fe8384870f0ff41c3438987fa0e221a7c3ff069d0d4e1ff835286370b0418d431f85820c7a1b1c2c306c5102e1fc840a880f0fe4203440987f2102208cc40102313b0e0eb8ec29da707647694ecb85963b2a780c1cd1d013a862548ea09cdb14447364e4f857a393a74bc4531d2d38ae15b8e2a8be70afc2f943d588020f52192c2c9064914c60ed853086d70b2c1b541f383ae07ca10dc1d90435092e0ed824a849f076c127437385960dca1b6c2cb06d90e6e201839a8733100c1cc425383b6094a126c1db049909460ed825085d30b1c174437185960dc21c9c40307250e56201839487bb10041ee43d988020f621ebc40107ad0f6e20083da80e30b1c03842e787620b9a760c2cb1d813ade0ec8eb6872f100c1cb465383b6194a77fc1a502253bf636486238e1e188a77dce1503e611ec1894ef98336070277bc0411d213b5e0968ed702c11ac636786b08cd31c3c3344ef580d60702779ceed0a393bc628e8eef9d223bb634187029dd7036c16a4ee98c3a1c0a773c48108f615e2348c0670d2108ce2ec8233038101c6038848305d1032606480c700593b962a18ee382560a021b7c2cb06dd0b9e09682e68da3071c36881950c6319e4318440f87f2103a770c12b04f93b7e364870d8e1e1c3276ec47b09313b6e023807e9db3173c2df42d5857a01040828e9305a90dbe288836e85cf100c2a482e707313b5e2018e151d8615241cc436f81ee0dba76ac99911d601d443e4ed3859212f42214ed1809638ea767c1b502bd195e33b86569d9b06f40af4ecb81da0dc2010c019004201fa764c47f1d853b1e00e807e9d8b100c1db4ec380ce07ca760c40108060daa23fc48108fe1762120c1d504813afe16580ed06dd3af6165836e9d7711bc02c849100f23ae637086018d86180275bc4bd014a086a75ac44b092108360e9808704193ace26f84dd08853ac61bb83aa9d5f074c04382129cdf08847374ead85d20c4a755c44b05a93aa65f48c97028e35f2753c5cf0af93a962ee85aa9d4700f416b4ea183a6024c10942d788a20b5a737c451093e0af40e98087007a39ba341c6c30d053a7e0da81648c3b1b0c30e4e9d8532147274dc5bb0a553a6615e818f1c9e192c749c6850c3f19dc30f4e8d886210cc2ce4e1589063852742c45b08f61632741c71b0e3a1bca740c3f90bca103273fc453093e074c0438e97042239f6717863e9cf316342ec4e77858e100c1744e758126084232dc7150cb539ce739820103f63362739cd5303ee342a738ce7108ae114c6fd4e719a4a113c6934e6d81ee0dca139c2b904e539a60ef867c85a700dc169406d858e01b4174419387f210340c98e678d8e398e38e862a9cc304b40b24e5b8bca0fe426c83531c6713b42c7ce330d3116362c7858d088538560eb8e14879b05ac1e646cd8d9e1b3272cc04b1cfd38ae2c5816f0539194e28880f7049d17be21285ef099d192e12f80db020d17ee22681e08be711cc03082e48bdb38342f4c07708bf19040efc7170bf5012622280491bc6117c6898dc7039e010c2f681df0bd2078a0efc0491bc6344c22d8de508ba117c6e385ed03be399c62a842f085a2d6c10f8e591cb63a146be8d59054e07dc1148bf5008a3a0c0e08e1700fd17b632385f30d0601246f1845f1ce2371a2f4c0491bc6117c6e3845d08b637947338c551a26379c133825d196a3684197c0eb05b3012c0d0811683bf01246f1845f1b8e344c02181cf08ba379c22d8de5088a10bc2148e0d03c2087c72c8e76809311140248bf50ca617b46ea82c105b235640ef8dc71cda17a432586ac83bf118c6f2832f08c637940248bf505b2356402b84711a2608140e786531cb2077c31f85e90c9607a2197c04917ea0b646ac805708e2344c10281cf1c56194c2f68dd51bce1114217842b1c1a18fc2f4864b0da607ac197826d09ea3a6473e4ddb827601e216cc2d91bb5396e10f82271af9376e0248bf51a2608140e786531c56379c222842f0856371c6ed8e5b03c2099c12e8cb51b4203ac128824f054204dc6be8e5718aa012c0d08165021d) (ReplayFast.packedGroup 6 0xeec18f461b8c361332826c0b307ca193a825c1490209412604390478c7e38bc108504588de123a821c5051d7941067348e90a07f00dc7488e6900ed40f617283751d7940ee10380370d0a19f430185eb00f20a4475a4e5d9cba3a4281cc11f1f8238f671e8150a05b010c81681e0a06f016403c50358abe27f27f5c03f028a08047f55033887214a2818c011003a0452817c5b90a5d40b632085eb1ffd40ae0218f5f03c140a602c814500f1409e04380aea04b010c7af81e2a0471a0c74850218c8e1a0c169501f8d621b627a6c4a9063919ae7a6866aa03b0e945304ee98892097c774468b8d521a2a7a8c44d1ea217ea80dc3a114dd406622f8e0c9dd313d4774501789fe1b4a721c03f04c205147215015829601e2809c0890c8e181c059501186ee2922807c09309520c7a806c0890165402e0d4818f12793ba62ae851c8c4b19ac31281509d3b1414293461d89ea036c77482410cba196c30e86fd1d3a0412774c28d051e0414774851ca013141c1265007810e02ca802c5b90a55400e0d18e0a9c87041472185faa00311bc02c82e49fff11bc75a438b87163afa7fec4ff01ca0d827fdc0ed02293fe628e87010c893fde27a851c9feb14147654fd787463f5a7f9c2b70b0e1b527f8c0431fdf395479d8e0c9ea7143c7a945ad8b0e16b27bfc4851efe0c4a7f6c6a908493e5e0e680c11f2e103a7f5c07908be07827f4c0791fcf39a41684fe5823e178c7f1c1cb02a2188c364840e9fc306042cd83d89fbf05a42c3829c9fbb177c1f0840c9fb707347b04fd9839a103a7ebc11f0a6a0e1a372c6690ce119be33786e49fab22cc26488ae9d570f9c4cd45af9d5616ba535c3a5074229aa7e9c4d909d5396604c81d91cb13f461f28a589e3f071c0b583e31e3e102a07ac29101e909d6148811d0a6e09d27e7cfcf1bda15847044fcf8aba15946f84fcd874629127e5ceb703b20f74050817b043610ec0164f1589163c527e4c13707353cf60e58f3c9f8f0f8444e4fc58b0a3b227e1c1cb02a53f0629a856a81eb04747df40f181ea03c40e04fbf8bc6072c1d28f3c9f7b05dc19083da9f7711547488fb99dda14627c3c1251f0d3ede02781149ee33dc47484fb58cda0a7a7d9c5070a593bf636a8efc9f6303040e28f479e8e3ebe70c80d09ebb17940e68f5c9f5b1aa41b14fab9eb203427d4c1cd07f2034c30586110bea1b2c09f840e9f4f011405d4f079e0e0642742c3f90742047c742840e9f333e640bd824a9f4b11842944fa380ae07aa7ccc6531f3209327d0c4bb04353e7e0e38f469f3b16142d64f9b8c4a19aa317c62f03293e6628783d8825f04bc13e4f9786a21a743654f9584fa151c1284f93847238aa752ceab1d493e4637c84ea9f1f03ac1254f8d826e0e627c5c12d07313b262ef8ec89f130b2c16483d69f0f14e41394323864605fc1ed4f85803a043a7c1c5dd038a13247c0c0ab0df5183e31b86a0829b183c0a64f7f80e6034a7becf0f01a518c631881968c5f18bc339472382d2161c39181969ef7188c31945c38992170a7bcc04b017518ae1f3862a9eef08dc1404f4b86a60d442378f4b063d3dd60578f738c121a127b8c4911edf17ac33e4f6d808e018c0164f6b80c601fa7b4ceab08153d9e09581629ecb10a421c852c8d771aec3634f63839201d40694f61818203427afcf3b1d213d7626c80c10df505c60b8817300593d6e2828ebe9eb3184431c469b8d761a6a7abc6991dfb1bc42754155881e3bf40aa4f558a8a17627a9c50b0bb13d462488f4f8bd619027a6c6cd081d3d2e34b863a9e93175411a4f4787ce177c2064f4582d2161c14f4e29880638a27a1c10d021600b27a0c6d70d5e0e2279fcf1709d53cf62078efd02a5183e311860e9e7719243424f399c32103a79bc1bb02bd3cd609982829e670f9c7904f318b360f72790c1c701563c0479086cb035e18440684f1d89b23c72124c59502f2092415547238b5a18c631887229e5f05bc2c5829e987b30f41118d8e9e5b065c795cf0501a13ca609582829d933b242064f2782ee0f6a792c4d906a13c8e22982231d2e186c2674f21838e3c822e1c5dd1e463c02277c1810b360f6a274c4ef0b8613a2791c6c70d961bbc37a85ad0b8a13aa790cf011e3f399c0cb4f1d81820d4278dc169032d3c662f3867a9e2f3c442074f1589b213b2789c40d1e231b3437c4f0f8d32182a786c47b1d853c2e0698f098c2a13b2783c0d51e0b18443164f038d521a0277dc4d909c93b5e0dd81649d9316b4755c6ef0d8d3a667808e8b9c32034a744c6830c75195e32b863c9d0b17d4362406580ea02ac06a406380c601940e04e7f88b6126270dce1b1e0139d60d986d88df7034427586158c2a1bea725c0450176006c03f4e4988aa3bc2713c70108491cc622d8edc8e5f0304069472d81ee1444128472b8022007408b472980963a2a393c3f91c911c9615e8e888e3b1124713471b83ae3bea38bc1d71dad1c560eb8ec88327071c0c9470f83ae0322167c44f059d1c1601b8eaa8def075c74242d7857a0b5a36ec2231cfd0b4e15e82d28d9f010474c46c3895239d21e6c3fb07991a7e15f86dc8cf300fc72545fb839e17ea325c0410c95083e0e9820e8427074c109421183a60842206c3f908190b9615f82e484eb0ae413a41eb83a207aa0f3c1d103cd07a60e881e883db))) (q (q (ReplayFast.packedGroup 6 0x2ea42018401059639b45a384f5018a04ec28c855114860edc86e455b8aa20e8c47d434597521154748867b0d4613cc062835f0276175c86e85791d89031685b8b89068a127483e8b6f018a2e842ad8b9307761a9c4038ba909e60d8c0058003063e397c16b4807900e2c12353c49d0d4e1aa43498681063e000416b4807900e2ba483e8b6f018a2e842ad8b93216e2e241dd8345093a010c16b867b1c621a8c18f905b01262d1c5998e358a0e03ac8344807a0fa2dbc2ad8b93068a010406e82d70d0a187c0828b0504c22d7a2adc34520fa2dbc2018401059639b45a3909d15d2010406d82d70d0a187c082825b160901a60348e76818b100406283f5030a41f45b78341159a00f41a2840305ae1a1430f81a515d243340808b9301ae0db2062d07d16de0d04566803d216e2e24044834508a212744038a9107ee167c2dd8ba905ae19ec340867f1c621c04374831f20ce132c26c8b5f018a2e4c27983c50a3214d42ad8e34818b41f45b7834508a2201c2018401059639b484e80c5168e2ba412f851ea14b430c574507d867241f45c990a517520d1426090b71712174c2008ba10b7e0eec858c5a514a541f684e90bf037a41f2852d0a52162438617f8b9aa1bf080458250b1900e425e1bb82eb16f939ae73586808c3b099c5824345868a2b341a18ba6868b2e9c85b8b89217e0d14230833f17420cec5b7803d213e2e4c1dd861d213e2e4c168867b076a1a8c7d9905b168d18762008a4d100e175c5cd839f0afa29422dec0a90372100407c818f03520eec49d4345974e2ea430e8ba10b7a0d148588b5e868b0d145b78b0508ae00ec7488457213a2e4c27984010d021c0484b851ea1bb100452685d7173615dc1cf8a508b7b2ea4574803921ba2e4c2de8e410d02393c1a28b6e8b7b037401c8401020206142de83f4a1bb100c20082cb1cda0db45a380d704be0d140828b6f1c821a04727507d86060bfc0b0461d974e187401e833b16dd18765d4861d0676430c5d48b6f08aa3a4433d86a31c6242dc5c4808909e60eec827831b06c6129407190b717120eec4038a91080229341fb8a4f10ee17940e680c1218e396a30ed0b71712100c2008ae9031e43745b782c5160a115c133907d02122e4c7208e6d0c8a2d1c0f0861d16bd43760c786cf1c9e2d1c34290c10c3e2e4c06e8100a1b7427457442cf84420b3a85bc403080242dc5c990db064a008c1b650dba16e2e4c21c8ec0a16f42dc1968acca1b310044a18a5307c6296286bc6eb0d063a8a85bcb05219642dc59950cb880212f605284bd064942de8658ae906562e9c40390d716de0bfc17590b71735435e1618ea31cde1a1414d86491d2e2d7c131825517522d1c86ac0eb21a7141c12850d1843a2c12865d0cb06562e9a865d0cb219a433e1938b6ea19b00e406e82c321563a8a865c18f06522e82864c59f07e9431e1c18381069a0d2c73a50c5803602ea84bc59f212d430e84e8b92818b100c200835709ea2e4c7368b468187030c06285e6a17f2c1485f88caa177100485d50c18806100484d50bf914e077445c50bd81d6045247dcec51735225644a90bd11ea0f9c47d50bd87c60f9448050bb91ca239c1f18892a173141c29750b786ee2df285acae904c22c12858c263160942be20081a5215316ec1fa4807837a100c47190a9100e2dbc18182ff02c942a62008403148629142e981b9174242c41f190af127242a45c483bb17263b0484e8505035242ce1a185bea153100c196832b159a2e9c85489c4900f201c1948b88900f0f7c20084031486291451788070632291c26c833f06822e9c5668ea3007a1a1430490950bca02b40e39091081942c6201840107c2290a857c403149542b60218b04a1573a4c08046b58d6a19f2854c2231609429e2018a2ea14b427c5c950a38c0a17f284ac5e51e02424678884ec8cdf162c3378f92a1172b348488ac92116159455f508ba12a2b34225908aa14342745635095a12a2b32846c0ed06e5422e84586e10d0642347485091a1222b3284ec4030802427284fc5051d814276076836ca1370b2c7365091a122425684a8abea13316f484bc1a507e942561018ab4a12342342258e910d0a19f432485eb211615448488ab3200a2b4455a909384ce0782848d08d08963a4433e85eb211615443428603080642441db508fa11e2b0a848c40302760574549903700f22b0c02b908f80e22ada846c0431569422e22584031ffe2b0c0388e1f156d42264a1870387c224ea37ec4111d21001622a86fd0e06196c34180051d21421e27e858704853f1e76f856a912b22547e38896a10b3dbc2475083889615940fe8490a1030a6c10d507f80c207a2827c089209d2fb610e8beca0fb022406e818f0776041c30b8e310d460c7c83dc41d06c541e61288439043541de1508eb6a0eb0d8400482e4a0e70a8410d50718b220f52837c63f1c1941b62ae848c815f0224057506b8586038c04285e6a0d30a8412850678112127418e506588de01641714eaf893e0884757506388e23e8a830c46f09213f262a68fc8a0bf010c0f14e2581121274712831c976f00ec01a8bb6a0bb3c0c748505b81ca13fc1b1505988c214ba82bc14700f1016e0e8808b00b6003a811c429206517de2fb86848cbb408c32e50559c4207a2829ce911e060d82828c2231c190b3e24f82cea09f) (ReplayFast.packedGroup 6 0x1b4c28384690a5e134422146a18d46427c5c885d70bce0d8434984ff16f62d1402c8fb315560c342be469d86b2179c3498b7b06ee01645cc830d15551a4e201807116360bdc02b8aaa8d1f073c58146899c6217f633d8e9086f300f405986090d0a3a42029c0a906920d3c044909f00a60eec5b4844b007a3a4434286090bfa02cc0c283e506f117f62308aff043a2cb42adc5b9077b12cc26a405381520d24230834f0112427c0298b69089600f4748867b0d0238c4360831f09360ef41f6859f09a9014e0548349069e156c20084031486202c518846101120b042dc8af90a5e00ec2198507167618cc07286ab001e014c1708e7716c9156e2008a31149a02a41a4846109820d3c044851307ee112c01e8e910cf61a143408e310d461824360904f0c661074252836301be038c1de83ed015a167c2ef80c1039a16a429787210a0e2a0c0d943bd880229340548349030a0f9c1bcc5b921b10d3e84f8b8316ce112c01e8e910cf61a8c1bc8b8b08c20d3c82d808f167d0d3e5c3909f17062e2c01e844b1d2219ec1618403077e0ef42ad8a45146620341ab835901860d3c5c282f316ea11bc17086d30bce136c04384ab86a219dc255434f9466100c5228a8907ee0dec1bb8b75069e0bdc3508879154a033431b455b970e11841f085b915fa27fc2978507167e09545ab4379815213041a44335a13e022c201833b05fe0c0c175833517062e145c5855b16ea0ddc4e24335a13e1a3c1bc8b95171e2a9c5bb8447006201642378381066a1a242fe82e4866b1a4c19a45fd8bfa1b7c03c86058746124219ac60506690e061028afe86f3022420183f708020eec5268a311016290c43b8a4f039a030426c85e507022a1c5bf8b7906a612741bd83790d421a7482786370b9a1a5407184fb1f590e0616083f706ee0e045468b9d081e111c24e86c50d321b5427d8f4a8d1f0224160909f08062e645c88ba315562dec223849d00620164237837705ca1a3c344868d0d260c7c401863b06ba003a3f9d09f015206e42008ae715c206a457183bb0c6a24ec5708ae7213e2b8c1dd84010e1302ac43b4635877610044e346338776416a310c5eb09190cd637483348c3b03ac128455b84462bf219ac089093a413c18f833504462bfa19ac08920990cce22c905e8633401c7b982d682db072c19990c68283428c03b40c5880619d2045c08b16de43840628ba1066a022c5b7909f1726425c19a909f1726022c5b784030802290c1dd8327171103162ad808b818a42b404540c588b22c12047c507205d022e19a909f1726031409d8e910d0a19245af808b01ae03740728ae9168e141c12881150096011c5668aad160a437c72b82a11665022e30e8e910cf618cc1798b7d066a100c84f8b93058610040458a311016290c06182e10bce050404780910e1105062008403148603140e58a911d0a1794527408b8c3a3a4433d82f316fa0cd484f8b93011605b4062863303960cd45af839d213e2e4c54883f706320eec1a68409061a1b1455681410be90c6606281cb0d461a1c19a909f17260b0c54883f71712432c59981d301860c641b0841709e213fc1728b470c4213ec02f86348c43100c1f083e3149624e415889f504a203ac85a431985860d5c18c408b8c3a03145af808b15d205141868aac866717942ef84ca81170cd484f8b93080628bc062811f0c3a3a4433d863305e62df40e5839d15220fdc07c808b00ba01640a786210bea05b61df83331741022e07c80c5080628bc08f87f30c3a3a4433d863303960cd41ce909f17260b0c54883f70bce05b447d814f0c4217d4046808b0e131c245c448fb96be437c4c6480780c211cc1714633866a100c5af909f17260b0c2008a4d148a28cc406835906ae0c645be807105f62c7455681fb13290c6620082e105be179c36980810632126c1928b888c3b175c30e8403018a2e6c7e6857d14ad18765cd80c50806175c1d083a50afa292219ac33516de0c0c30e8b89066a433a30ecaad066a2dbc30e8ba105fe03145cd8807028e0eec852461d866a156e19c8b6e868b100c200836d1d8200742198e76866b42b45d484551d221a04380863309e60d142ad861d0a390cce1e3816f1712432c199833516662e9c7378acc8e13432c599455b818a2ea431984f308aa3a4433d86a3068a03741b0813b0ab51afe76f856c8d7b14d42b687130e121ac436a834b07111a9e1109006868b031409d8403068a15447628b9b0ceb0e947e6434595d22ea431984f3068a115474886810e021a1430480c50276146433a8eff174119d620083bb07ca16945c48ba721960cdc258832516662b3404090d1016518ce1a28ba908aa3a4434087010cf6196c34280c51522100c1fb840117260b2c7368b4721b6016e27a861f08aa0af412f864b01b6147c28e81c302d6421c121824107ca0f2c08e86bd0d7e19a433a863704ea016c7a243459752115474886810e021a1430f867b0cb60af40628a91080610041a28b93059639b45a381d509ea1a9c5d0909d15d2097c32580db0a3a070c0c382410c660f9c28f463388060fdc2008a61147a04947eb80c30d5e18ca403c0c50806175c2008b9b0aee201c80d8a64900f100c20088fa8d4f2ea434087010d0a187c22a86a70b3e201a47dc3a32039201e2018401059639b45a3909d07ea2ba40c2864a8d4f)) (q (ReplayFast.packedGroup 6 0x542070caed15ce2b74224803d1d2219ec7188089015206e40d4839d05c60c7c25284a1083e107418d83590d0e0b041a6812301c20b9402c830d15290386224803d1d2219ec17080e10bcd048e57380a9037206a4200893b0e1218d2070c123089200f474886810d821c0453e840307ee100457182cb1cda2b64070818d0a6a0cd20c6c3870d661abc31b86d7031a10141f542e386b2112401e8e910d021c0433d8687058229f420183f708020eec1e08ae3059639b456c81d509ea0d442a985590da6128418b86d90d620d741c2838700be0b8a1aec40314760f8c4984359880611c42378ad500e22b7a1a8c4f5066b147412e8ad282832bb4573808b0bae0502007c00f14a107a6576808b0bae0bfc0a0cae50aee1574071c6a1001f295c1f18940801b014c19a800d001e0bfc2eb85770ba610045288a5707c2297c19d85be801f0cd4029800d001e427417f84030802038c3498b9e81c7022c2e984010aba2e3c1dd833b0b7e42c45ce40df8dbe1a745cf400f81162e3406f800f0abe2d5a06fc5d705fe15da007c00f05fe2e12007d09d1706100c175901116e9003619a805301160d7484e800d057a112c01e800f01be2e0c5c684f31d2219ec07186d3039e2bf2071c40308e211bc58a807116e9037e01e808b08960af484e840307ee02240a08a8b172e038c382867b0d0a19f43438e211c62180c2f5831f063a0f041c080df16ee01c458b847100ae07a206fc46f00b20d2c06f82e4828300f4344904e81c742740a0400f866a014c1ae800d0116427420a800f17062e5c25484a1094a2cb40718141861a2a9a071c03d08963a4433e85eb0d0a180c33d8687213a2a2c1fb82f316ee016417280df03fe089c58b40df892201e42a98559203e3f5a007c41d066a014c1ae800d007a022c22583f71d2219ec34286870d4618240a08a890d2a2a9400783630016002406f80e306b2136c2358351019640fc1028afc86a3183c1a8446b807a063406680ac86b34194235400f807a112c748867b1c421a1c20a8403001e41945ba8071162a015c0ff81e8801f162401e844b1d2219ec35186870d0a107c15e86a906b2003c061808709551aa62d1846b85e62dd2007c40306b211ac0078b7500ae01c458a44ab815212aa34ac30d06b912ae26d8349098212aa313c6270e0d168e20e841520e911ae1ac83e985c2179a0a0c33500a60d74006803d0116112c748867b0d46107420a839d01120eec1af836300120fa45848141061a2ac20a0c67d0bd61a143248603007a112c10286a50bf6123c0a080790bc20a5c81c43e9883a014c19a835d001a00f4045844b1d2219ec35183bb06c6038c1af812301ae00247188089063618cc254867d0bd61a0436087010d0a182424d8415073a11ac18683e90d2a1a9454e8a9b0b460a84009821a8d4b112c10284908d2b100434a43e988963a4434086c10d0a1924301855f07d204ec54f820500f10fa62ac855f073a10043528a6d07d2122c28b85fa8d4b0fdc2008fe5107a23dc06081cd0916103c03c86c514f617d22d1c5190b46043c0c280ad07d61a5e06081cd1e72034a235c053066a0d74006841d007a022c2258e910cf61a8c1dd835f06c6048c044867d0bd61a0438086850c1210541ce85d7080211ac77885190922168c34a8579080229bc47c83e705263cf403a80ac8d2b0ed4528446b81160e262af8af6801b42741ce808b16ce2dcc5b4844909e611ac18685cd001a0e2457c400d87760b0482786950d2e1aa431d800d06c51736201847108de1686588807116c90e261fb8a850942022c2a98559094a173437a849d082a00ec2798449154208141c486a50bd613ac247438989420fdc25286d90d621b341dd808908020d7c1b180090246038c1c48141081e431c51e4141831a03340a080ac88d72dcc84e8b6909e6022c2248a85073a0fdc57c81cf08d610542d086ff0bd612441018b528b4314741318b5288d70eec27984490582413c34a86970e021aa431d851906be0d8c235846d08de16842d181231e810d7619a80530116175c2bb835d16ce2dcc5b5855d0d420eec84e8b688d431004528435d8bae014c2bb833501161a841ae86df8abe15745ad46ab88062c640388b788d43022c5cf85d70aee0d7434ec56516c51a4e5cb83bb149a0e7c521468f88062c840388b8086bb0d745c6909d08022e5c1dd8a508c7b100c200908c86bb00f422584011d221a04380835d14a2295c1f083e30a32297c4a084f109ea13cc158861d16810d76225840308020b2c73680ed06e613c421c842b0a3214742cf85a506ba097426a8b4886bb1354583433580a60cd2178caab05e22dea19ac335007a00c45b6830315550cd65d2909d172213cc045835d08922e1c04482c10152100c2eb84010d1e0d245d1849d05fe15dc5cc855d14922944409835906ee18f419a800e8d1f1a3c19d8b6c8d1f1a3c84e8b9109e60d742248b8701120b040de85d71d2219ec35186d309521a4c598905b06c62d1406b82a1044e0a0c1254693a13a2e4416084030d3a0c5c517435d880611c4237834f963601c45bd43358d262dea029c0a901161fcc19a834f00a62db41a4803d0896427c5c880891d2219ec71886a306ba0c7c82d84a9168a38d4598435d8d1e1184045844b213e2e4416084030d3a20245178805062e1a84072835d168a) (ReplayFast.packedGroup 6 0x19c0de85d7046e0a040f942ed8cb607543698243093642020a0c1a102250156234847108de015431a806902821abc307414188e211bc176814108330984307405580aa0e74039846f08e206f42eb84850c1e05942be814b0ce11046201868880ab11bc23882ed037a100c2eb84850c1e1aa43478055059e050412a86af00e20a0c7088b0c80ab11bc238860f00e603e4766814508de11c4354868f040e1aac17f85cd006e1a7420884190836100484f8ec50c76154406e8e9111ce2384472867b0d0a19f4061861f0c0617ac0808079092605ac1f180550bca1c9a357c2ed08de11c4242800d059e15640a08255065e2cf2354c2ed04c60502350c20503c11a762018a8700e22a0234ac9f9074227d2349c03f02090bb6238846f0c1e12140a0820305da1aac2b285d70afa2662344cb3d00e22c32338c56511d518ee2018b1700e22dda31bc20303c118d62018aa300e22a62176c47108de183c0a082030c6a010c01a85cd05da0c1c55146358822078432386830dfa0bfc2e646278af20eda310c2cf01d6003416c85588c1f100c5aa8071161d16260258583834238ea2acc403211d14560fc820515311336075804b0229130e04c90728283100c0a0440588c240ba090c00d068604821acd08b15810b3e0068ab3059e0d0c57542cf801a2acc2668ad3039e10141678aed0986022c1ac844d058218ec341851515ba154e0218e908a2b003419e8ab2859f101416744db8802026c1924405893a127c57090cb15ad0b3e1678ad3001a2acc0458405067a2b72202c405099b0cb4570440580860b0c22681cf06b23a4433d86850da6192427884ff15b2101400a804504a22a541c2821f05422b5a202c341089a0d640218e910cf619f42f586850c9238c42008ae707760c7c04084051c1a123c26489a5056602ea261c403080213cc27a8ae321362b62255cab921962b12252c1cd1c3512860ae8ec483cf09bc0f3446b849e0aaa1c3cb8b07762e52135c387129d0486845833b15810036006832b04d6048456942cfa13e2b8a135c26b02420034865808b15e20ca458182cf064e2be2167c49f0442021c22382bd007a0b3c584909d15fe3a8c737867b0d0a19fc14d86a30c121ba486a80b3099e2bcc1f2905a8843130c246441d9ede3ad21c4ce891d450b3e15e90d7059d09ae5838121801a022c090826b089a432c171803b0636383432386831d220c9c5b8431b84062d82087c023021d09ae18d800d21960484171808b04d6021c01d8389080b080c56d4389893e11348238e0c84d70c6c00690cb02420b8c01d808b089a09ac80386090c0e1a14323905104063a441938b5284d70034090831b093e432c171803b011611340e7840106520c9c1c484cd099e09ac31f86471c5e1a0c757829b1d222db42e682cf07ca0f9c5b9881d21aa1b4c503823f167509ae24f803b089a073c8288e970406121c5a982bd1d2219ec71786d31d5e160c11f851502d20a7413586650ce10e2601d844d0dd61bb4341864920a2080c7488b52870f29c41f18a7486f70f9419ac3e714990c6e00681212196022c1938b35007611345938f5f00761134828820316490bee033807e85c7088c10e8b3482430cac006408f88c2023a070c0eb021d037e310867c801b108400680e105c60bec18d841d093a022416083350116111c84e84050242414410181f906f6022c20185d7061a15dc06f8b5b16b22c3c0388a4906ee2d521bdc385039e111c84e840308022a9c5588a9909e601c455181a508de0fd42cf85ee8243108400680e105c60bec20e909d01162bfc584838902422a5c19c800d01c20b8c17d841d070e2be2090ca7f08060fdc2eb840100e60c34580857714ae384c5248a51146e0734060837b078e0482210c00d215e0382202c4010c8e190c3038404883f011c7638114883b0cd418d8afd215e42745c1808b088e2e34279808b16ae080c2af82631ff23832202c6e90166133c1f5c18521910e1e04582fb001a0384171831b093a022419a844708020b4c39286850b3e1824059818507e90cd601d8031007a2be41818a9686370c6c01d8b0686370cd4557808b06361a143248b07070b1134210431b866a2abc5c5808b160e0814226906f0636022416081cf089a179c70680d70c8e18041c2804f1d222dc21c2c31b1bb604521c0c44d1c190cd60238335003a0d760d2811686a315944fe433581162d8484e8b951db604ec0ae8b9d0aca0c0c17b8b7116fe112c74886810d6e3ac218dc40300b2015c5bf8071163d0bee171800d01c20bec8578b0716c2022c2eb8bab0af2157c13189fc85f7003419c80e1001a022c17d844704464274045840115f22bfc0d283f50b3e16ec5848e91071213cc7dc42fb867200ec01e8af885c7038400681e9880242620c6c4b304350506238846f02472bbc0388afa81c300340708ae082433d6406940e186722b7401e808b08963a4419f8aeb011219fc3748401024206141fa859f01c2193a090c33f15d62b7401e808b08963a443428609016603861118ad280a716ec297400d8152022c20181b907ee014c0068ae715c229f40d48aed0582022422481e915ba00f4748867b0d0a19f47108e310c0618242f58141073a0d64171831f083e128425280e115be01c417d8ad5152a015c23581ff0bce3ad403c81eb0242154c2af85590c4e)))) (q (q (ReplayFast.packedGroup 6 0x3ea207dc357060e05b4034844b00823a4433d8e3100be0afc2c18ac916020ca419f81cf170a2e74833808907d1031609d8357060e01a422580411d221a14324867b00be1044062837717222bfc2c18ac7039e38c415f8329067e2e0c5ca906701123a5c17080fb0bcd03162088357060e01a422580411d2219f42f58073028619ec343805505ca0174225805508060314522848d0bca1034365861101a621d2208c13b00be0d5c03383070896010474886810d6e03e420181b908020f7c0628411074e290c1f18939035202e403f441187be04ec07c805f00d206e41d083770b06402c563435782da01a416e8e52860f05b403482dd090a0c4c183909f16d10c1e183816d16d601a4201837715f20c6e20889f4860f05b45b58069090a0b3c57c909d16d20ddc5b584030bae12142be8b530aca080c4cf416d890a0c6c17f816d16e2048417f831b02da2dc457c844d213e2da418380dd06ae2b042dc84fb0d5209845a945298a0e14a2354c03f1c8a078227dc401030a063c1fa8b6c86af0c6c17f816d06862dc20b6c31b05fe01a402f830715f205b41ab8b5306b709844a94357843e089c593416d889a073c84f8b69150a121400682cf15820cb41868b67154200d40b68385043e1624593416d80b2127415f805507ee100431f86470c861a1c36986010dd2419417284fb06b60d5c81b85f1149a02440b6469da196087c55c4671a11224f2183c31b05fe2d4c101820715f20c1c54b434b9d26041a18dc67106360d2c354830d0d391aa62258485006e1aa400682cf02422ad4567902103c2383412a821f157638d455c46a9806e01a4225904120511a76225848515262a5c00680391ebe0cba1a5c67104060d2c18d844b090a2ad4006803901ba3a44342861f0d3a040414981068d3b10040c290a9156a063c581467195ee121418d8abf001a00e42258e910cf638bc02f867116c2088c1138b250d1f127c04382108ce311842dc84d5039e12c42598b57164a0874361463588c2156a1a5c31b213e2b1c5ac8485001a00e42258e910d0a19241a5820315fd0d2e01c8aff065f09840f0431b80d212141a5831b059e04845838b61040618d412a832f16910c6e1a5867106860c6c58346898276160a338c04108963a4433e85eb00aa12442a890050896010474886850c922c1c0f0826116c118d62258403090a0b3c0908b070086078481686470aa218041db813b02ba40dc5574583808a0bea2acc5e31e3d0d2e1a585590406081c2c1455995ee08141868a9e869701a4225805f090a0d2c16780411d221a1430186490ab22bdc1869029152d15660f08e0d04c2087c1138b248697112c1a5902b0ab200dc2c1c30d152d156622580551d221a1433e86030bd612442a88ec5061a04ec81b8a968697112c02a834b15ee3954342867d0c0617ac2488297061a2a5c01b90368697012c225805500863a44342867d0c0619242f58e0d0922087c2a88ec50276057481b85831535017e02f8b1900d21564588844b06963a4434286030c6a2bbc1868a990a2a40da31ac0690ab22c441a5844b1d2219f42f5805f163206f42eb813b0c6a3b142a88fff161e0a0c31dc28d13b918d6034855916220d2c2258e910cfa17ac02f8b1902763b142a88fff05262c3a313c2a1056917361dd907b209d156602f82ff16310d2e0218aee80bf1734588844b0ab22c5403484030802017c55b834116363954340870106962c5c1bb83bb14850d2e2018401090a0b2c736909d213e2c341a582ce80bf1734588844b00d212142ac8b151502015420183f70802003401c8e910cf61a0434386a30e02017c58b82cb1cda427c586834b9dd22c8202fc0dd06ee29145218a2f05ca0d841e383c5069a0d2c02f84f710ea291c0e685e51ce917362e6833d156d17361ce81bd03721214054800d01f20ce458d81a90606063c54c8161028e224a2acc3290ab116867f683608ab312141968ab7001a2c6c8658b0b064e2c4422580411d220cb43428ab70c12063c803821d15dd10660e786791cfa1b0a208c26106062d4a11bc4030bae3b34313406980d2048e201812280d3121411b82cf00d2427431d4069858608dc242800d0ab201a419e841080d308dc242800d0ab20b3c0348635006a100c38281210d0a19241c2841900e22dfc10f81a11da22ca220cc485046e0b3c006855900962c7c10f85831615104620185a0846f08dc0348635040a390c307423781ba036c338863b0a2210420c3c1c5031e061c7d5406985ee2bec11b82f715f60c0c5b2844d00d21064815406985ee0c343558afb0b9a01a421885d70802121400682cf046e156484e90af09b618ec5bd860f0afa2dd41dd8565134519c6201840101ae03741b9863a8c4316e426a45cd80d210d4347862105ee1732310c403080213cc27a863b1cda10422e6cafb039e2c4c347844900d210cc2188055090a1734310800d059e156431e84db0c762dd416186d30952089c594462195f61a3c2eb848504ce19c430745cd8db618fc22482370b9a07840218b650892015418386ab0aba12422e6c2630c1d08de101860e80d301a411b8afa8927099481a4237846e1044242849308321882249c2370822183c03485d7090a124c5b285cd0d1e19c62bc90348b9b175c18384650afa3eca249c60f04061134815441b81ba412a11bc0691626) (q (ReplayFast.packedGroup 6 0xabc1284aa58c9a29f240ec1cb1039168e01181730b452a8e08e8f3c953b04741394a9b87b60f540bd8ebc84eb178c0e582749523179420744078bca101a545c563190d19ae713851e84eb09d41d2866a95130e84523481d8bca20742074a87874a2732542cf7b02a117a601a838500b217a2541c13705052a06232834894ff415431f46058c0a17ca53ec47320fd253e4a7893093a303cc4e8463182d618c47ce4a7b93a60f6a315c5df0c5529c675a8f6f1ca9299e03781f28d1b025c3464a6587520ab471d4a63855a3e9a51ec3ef0b7d28ee0c082aa940f145c7e3840e93a706040bb82b493a30a8c12849a583960e9429b811d0bc6103c36486230cd21c34139815104be15aa2acc3a50ab1268e2f181cb074a103a4cfc011218922ee45f839f1175267614b8952929f0e941d189d09263230c4eb83a113a51a360ce80ba8c9b193434685f291f70a9c10d48f98abe381247bc9b5139e145c4e646bf804602ea05ac0f106e502c635f840e800302d400080b0907b39a416948279dbe103a40ec6cb0dea139240dc0ef049d204e27a8e48901b4214748480b81b603ea404c1c70fe520162258f7090070e8c81c415583960552032c1c500c91c9622887248fe70f847e2477b84c23faa2dec4750b790ff60e383fc8ec31164812431b87c60c6a350c44d0d411d7e01d9050865f00fc197462188c21882393c44b1ded1c2623890828e0f00f4748464f88a2193a382c3e31fa11bf622c85528d1f08843474385806a0e12376c1ff20c51bae0218bb68dbf0fc47de46d7857a3a8a361c1d30d8519e60e786788d73112c16946b3893e0842358c4551d211abe07381168d57011c0ae81148c6f112c02186368d3f15347c6468988ea11dc2ec42738a6e09ca2d7c5af1f3d17f6130826517bd171e2c985c68beb06d40d445c782ee0d941f883d8896b12d419245bd895a116c22145a3822a06a22d0c49f2091158e2b18dbd04ce32a22b1c25d04b6333a27dc47f03e604a477a44119ea60942205c1d7058e120c2c643fd87c6102a1f4c75f0ec2110a090c39f02410f2640d83a1104d0f1e1fc83fd14cd0efe26485dd09d50d4e06084d906a50ea604c821a86af136484a431b82d6064a183c1c70329068e0e68fdc8327071c0cb4187815605b60608f2b1e3504862f18fc081f713d4120405f84ce097c579405d82da017484f805f01f62b245c78339090a00345cc85bd064e2e1207dc05d213e03ec09083391721048607d805f00ba121409080f9001a0ce4565412180d201741bb8339090a0b3c0b6805d01f60b34201812106362c0a090c1bd08060584555814711c503ee034805f00ba1214090837707be100c0dc8187127206a407c800d01f60eec1938ac4830f0ddc20180fb07c62912090c3df00be017484f816d03721214563800d01f206a418180f9037a05845538147217503ee201840106ee290a02fc33d00bb05b403482bf00aa1214183844b00ba00341678121213a017c07d8ac916022e745c78b43039e010c27f81870da617f20c3c49b093a136c5c240fb80be121402e82cf213a0034183844b00d203ec55d8ac7156a13fc07283770086414a07dc05f090a0174167909d00d20484183844b057e015419680fb039e010c748867b0cfa17ac1df820316b22d5c59c8b61093a405a07dc2bf15e62bfc5838afd03aa0ddc27f80e5093a1682062c3771ff9017e242805d059e05b40348121001a0c1c02f82dd21aa0c4c06281870d1203ea0c3c44b00aa2ad455f8043040615947b840fb80d205b4183848500ba003409082cf21aa4274062844b00aa100c19680fb15ee2d645b08b5700860ddc24e8e910cf61a043438e310d6e0b9475883a9000e158c18f83bb078e2d740c981a3127103ee034848502da0c1c02e82cf0242427486a80c50bae15f4201856501f6404457f40fb8aca112c02a804304063dc2062c44b16022e745ad804304063a4434286491c1a087c1508b2e80bb01740628307089605b407d8b4301b60b5412d8b0081f70314183816d089643045c78b0101ba0b541308b5a80bb031402f835700ce01cc183816d00d2112c0208e910d021adc342861f0cf61a1c07c83e906ee01741d68565037a058c5ac807f002a03ea02ec307008201a42258e910d0a187c0628377030e0dfc1cf805c830f042408080d701f62bfc1308b5880bb0c1c0b6806908960104748867d0bd6015424685e5018a0d5c33d868701f210040e38187035e017434f834d01820f241f188768793103420886c50d720f220c3c1c700e603e41fb8187081a1b1436586b90c22034c208816b0796171c2fa4411837a10040b1883c830f0f8c1fb8401213e21dc545818687d303e403480550806100417283ab0752002402e85630202071c1f483e3133a122c53143e9837a100c20686cb0c22034c0b1883a877f01542018eb505c326441cf899481f7100c200850506e5031602f83570806100409d80c50a0a0dcc00a82fa818b04ec1ab830702da01a422580411d2219f42f5867b0d461a1c717805f00aa03145c782e101f60b942d180071602160c5648227165e087410842e180aa1234247829916b503ee0b680c5171e037409d8357060e03ec034844b00823a4433d805f057e2e6406e8a8d027601cc07c81b90802160c56481a9031e1dec497893b127a212406183bf0bca) (ReplayFast.packedGroup 6 0xd8a176c3010115090e8658b870582179c1138b1b00c2015c17840fb974a3bb41338f4f21962e1c1608f5908ae026407d82ef168a156417682430789156622b8267007e0d8e31f81e106c60f161138b1a86c707e40fb808b06122aaa177c09904ce00fc8658b8705823d6422b81cf21820a845c8821b0936089c58d82430da6185c31f8e4d03c206140fb8f8084870154239808b05de2dea07dc09901522e947768267007e3d3c8658b8705823d6422b81cf151e0fdc5b680fb168a43041508b91031a086c5d1849b05ae089c33d86850d022c6c35186d30c3e1924380847106c20d8c726869303c2147c28e811f07460f142ac81f50bb61af451940fb9dda2e94133803f1e9e3d6422b824317460b5c33d86850cb6187c32480fb0d2607841468b5c8487099c01f8457031a0a6c32e82429ddb2e947cd808b1f1a12cc57384571ede167c1a18acb06762db4776826316b93bb6776909d17213bb63838eed174d3e365738ba304463e327cdcae7090a00347c6c58915953e067d38aaa9ef72b2c1a18ba29edf116c26a4f4f81ba036c7a74f698116080c5ae4f5989ea13cc7a7cb4521822e427a6c44d040a0e147a7906094ff29fc7064f458a820e4a26fc4df0bb105fe0bf8f449e9703f44fc4f4582f600b2798c1811e613d062c9859708853cfe2a88e7e821f004c0874f3987fe0fe451943a79d221ad41d34f2b84060cba78fc68720013c4e24e831e80ef00c403b4ef588e2015c33d903b1c423e8a778c3b31cd9195e0e986569ddf150c2ec4eb583ba132468c4c47984e09746234ead85523e82751cf5304992a961bb8aa48a1b143428485d89d0b11ec0f947198e3216aa280c5030a0217620cbc1c50156065a73ec1c51f012d6e5ad81c09cef14fc29e84429ceb17947ec45678bc23f6436486cb0e1a1bd42b385c909d908960ee82249cdb15041cc4409881226620b9c10d021603240e081731e8539a6095815e9ccf1a0c37e4e5788c240cc26a4e538a0a0daa722c427086213526b0c1dd09160a5468b4631838a02ac3184109895e1352081c05d0115000e08480030205356e5368a7507ca2522699c0331d2133a622c8d3296ff13045bf4a9d85222a72350c0350d411d7e229875e9507153454146df8b2e1b7a2d0c2210b41281e5038eac88fb281c23e4b7796ee2a424a7cde31a2607e46ac49319262080c0fe8cda926334d40fa8d66917724c44a788ba99bb088c6734a4983fa080c66e48199ac207e468d47679ab637a40fc8d148ec719d45248a5687930fa41e4876687d30fa43b183a310310fa61d2839f07d131c645c89c90742271261ccc39044608846744c399872087c60e4b9b9a822e6c6384a8995122952721c459205538f60c78107001602b20f6c06103d9319e22a80411dde14825c9cb9318cd38d62f08802930f05ac0b4898695132a244744151823a05447cd8f868caf12a432b86c29c4f179478984ea9c3715944cc4e05914e26641d289949b1f127424f8d7899df00f43924be797ce34646778bdc97cf363c67781f517cd363e5fd81f71abd33be10081fb19c12f3e68c8c5b043a360a5cecbcf17392e4e5c98cef044230925e7c22104462f3a633cd8f18ce087469b4e0181263d326ffcc2903ee30ca5dccbb103f22ee26edcc2903fe305a6cac4551a852f9606e82d4902700dc4094bdb99be2f845ed8bcd03fa2f4a5f0cbe1040607d45f24be197c22fe266fcd95040e07ec1008cde9b2b357466b81ff1a2d357610281f71ab934ce228844b1a8130f6226845308b237da5f0c1f917c12fb60fc8f50977700dc7244bb79abe087c6a34bb389ea147a5d4c67b1c620c7a5d3c4f30a3d064e0e3819297432fd468981f71ab12e765d9821f175d2e6e10e8d9497332eec5f68bdc9727087c61e4b89990605146894b859c2e05925c1c0411c912d1e2888b4696ff11447384b7d97d2087c5e94b799aea087c6854b778bca424255bc291156d2dd622c8ff0880f101c5b7cf1109d12c5e2f28f3e949329241d088ea8ceb19d458b88e6962b2c546ff4b5f843a34ca503c2c7058a0c4a413c5e3140d04862f1839f104e04825abc1b50376029c70b4b5580c207aa371c61f0dc502c62f18535073e02c25a3c0f706e12cf680c8078966b12742f74acd87ce2b32088c0ed02212cce644825f1a0d2c2e283824e8bdb00d42f646639616198a23ecead08fa0c4a597c0eb1c152cb629a89de9653114481f4b21812e02540e04b1f81e60a8c1254b1d84723e1a58cce0504c634da58bc39f11c52c562af8e00962703f40e185db0a2e2ada588c0eb20052ade08e8537156d108e2118fd6950f2a1c4e44b0f895a1352586c1d703b609fa23ac475093118be7ef81690c5d2c2e16582c707252a2e0ed82cb0a22110a543ca8711711d3e3a7875108851ed63d987b508851c2e12f8d008ccf2a2c45c4663826a0e62330c177035115a61f783da84e708e429b82690ad219840d682728ad309a433086630cda1c2c14e85c10ad109ce33382728813145c4cd419383261022582c51711952ba628b896a959b3da42d64ab982ee0fc41ed4ab79c7a15aa337c3fb0cdd0a162f1840e826f04dc14245af87ce16ba559c93f01fa27ea545c91b01fa26d2337c2b90cdd1b46368840c90b7072c0e4885a8ac7158c5458ab31a85064e73381929567097c1338d04955b))) (q (q (ReplayFast.packedGroup 6 0x3cf20b6c73f015607141ef82c9059605b43fe80c101a2183473181971e3605ac3f68f31104105b639f80ab038a0f7c1e583cd100205b43f843cd815607142ee84c90e461a6c3f343cb85960b24798873f01560f7c1e58f21104220b43bf831a87972094415881f0bba1bca0c3c18700310aee6ed82051bfd061e39f859f07be0abc0c383ef05761edc41087fd01563f6c782831a85770fe40e282bb0bca3c8478087330f561ec43d4878f0d8a030426c835702d6162c15b86d51c4e122424383cd079613dc59a4187838a10fc216843b086a1ed43fd81870fd5089626485ac80331cfc00c8b87087e00ac21d82b3055a1674128822507fa1e6e216843b09aa1ebc3cd87c310221f6c40b82871d69089611e87af0f361f0c4088d61102900660138019017608923bfc1c50c5a398c30886c71f3e3d843fd4225844a2dec216843b09a908965bd8c39098210fc01582c9059616e455682250eda1dac3bf877103ba19643cf8d110776343a3cfc29505260a1c3c4874b1dca1dd232ccd3f1a06096468a42258f5e02ac32c8225188e31ba32cc7c90f7e3d743e3422581560b2416582250f4220840ee8c2307763082112c0ab038a1fdc0608f5d01a21e7c306865904491fde3fd83e30fed30e616482cb20e12e9626c8b168d37030426c8f82879b3c9434d83cc974704b41ca4b918d9618447ed4b8782ee3e225bdc2c505920d225b6d0d30e5a03cc08c43fd8a860a0413f81bd045e17620cac169038e178c1cf83fd0d921b14363870d0cda398c715819504ae097c7e04b5d9a4e37341308cbe968b071c1f186d0895f0f9c0e38ec8895b12b425785d89663331c641825d194d03de07b8396965314141b84b1b8baa15f2581cc3d19d234942238d2295d3148c292844295cf34d42af8d3891f323e47014acb82e6058a406c44b08e22032349cd170aba346a06cc13f01b21a4a1a5c04106963a42555c72d1cc9169e02484991bc50a160e6828489cf169c74184e6812313d412c8090826f153409b441d883a1ae2372c2391f261b947c34a9b829640da547c05703f64052476ceb9092123ae06b837506e52396286837091c3141446fc3cf06e11aee2a18f288797071c1f18e810d760f2a46ac429087214ba2f4c2050bd11d767af8e968eb710e41b8471f820614022f8c4031ea9159e0738115022e056477c41ab88b21c1a067c0cf0356035228fc0c11efa0d4a139c8e9117220e428f889304e623b479988e684e7239c13988eb0a3e224c3ad875d0ace0f7c1f188e5080216442f885bf0a4a148c75985d90a8239dc1908a9a8be3147c4498839015613042f845679072147c790889284e720e447488e7114e122c139835711c109ce47488a7091620e445c851f1126239c79988ed01560f7c1f188e50be2164426085bf0a260abc2b388df11960e7433a829503ba09cc46a869f05ba23840608e5a8de7132431846bd83f607fc2b6465d9c8a39fa317c71f0dea0efa30dcad300be2c2228fc8e9056623b428f88eb055a237c2c382b7117220e447384c90bba0fe40e688e109b23f4c58b86f10de60e7436a86ef0a6616a4289857a8be33d74470455996de3c0228fc8b9056623b44658b050aa214ac45381dd052a346a1e2c5430af905361498075039203f40a68064869f17948488e7486672ba44ba42f1968e3f22104c48b041102b67b980ac85df11642268dc88563114422584551c11090e2258d94848310c42148498847b10d42168498842710dc2178498827b30e46c38d25043a317a07dc4530c361d7a072c49f099d0246238826f03fa124436d8e210cb607ac0048240811b2c0c0468b6d067a0392046c08d01222aaa046c459008602341878f691fdd03960728aab01f60c3c7b440fb81ca2aac07d830316d903ee565803b011a11647f740e5959600ec04680e5174a115c07d8b87027a38343238683064e3a445b6413d9ed204f41808b6c827b432c598808708ae00ec046813d1eea0b4a09ec40303ee2c6c0388b7b057e00ec04690cb1662021c22b813d039e033419582d3174619ec24f85a10e4a38bc2f382130cf20ccc18c823d0c5d03ee0728ba508ae2b2c2ac8089058204f401d808d039e3834121863f16da179c7a780fa81cb04f40724243811a2dd209ec40300ae01641a740e5959604f45c390cb1662021c0488b6d08ca427c5c882c30486035c7a780e505622b9a09ecacb058202240488b6d04863d3c09e42b1968a013c86a8507022e0ac42974243807602340e785f10c8e0e14176413d959603ee180800c8123023422c85591fe102360e782ef16da0af4021845901f62aac28f8b870486023456582f1001a02247a782d3078a3c62046c2430a3e2e1c07d8aab05de2db422c8043057a073c54783f701520d0c5d182d30cf61a1430183c50cba01e4594813b039205045738f4f027a179c048808d1f55197607d8aab0ab308045ae43c580ae0f1228fd0cb1662087c10e8ba3066e2b2a07dc0fb05ee2dea07dc0fb061e040c04581f905de2db41b1c6fd0cf6388453e42f181f61174111821d1746156c59842ef867a2b2c111833b174503ee07d82439662087c10e8f7a81f72e947ac845721962e1c776803f04ce03ec565822301122e8c259824316da1c1c34286810c921c040f0851f044e167c58d8f6f03f2022a121c267007e3d3c22b81cf0486) (ReplayFast.packedGroup 6 0x99c57f405f80be2bb4569825d15b1017e02f8b4f04b62c223ddc05700b201a23dcc9ab0a2e26a23dbc4f309ea2da48608b3a8f6b31d410e8d988f67134426987888f6301147b5454581ba0d82098c54502620e5238ec55d1caa1a0433e87010bd61c723d7c0ab1e8d1eb660d8c5d04ba31123d5c26719411ea62c88a3c8f4f15042bd47a599ca088468347a3844235123d0c5e509d91e7e08c8324832f398c0cb479d8eea05823cdc45d0a5d1e5e24b8495088518c61f286308f2b073474c454587261a7c2a2824e8c9b013c7fd416d8c9a05b23c9c03320ad1e3e71b8a7c80330064565478d80322ba23c5c0191e8105fe00c817e82e300640b84789803239da0b9c01902e51e1e00c8f348f0b00645c2478380322d5a2dec0190b791e0600c8f428eff006472c477d80323aca3bcc0191ed91c3e00c870e8def006437b4777803239e22c6c0190b1904ce00c81328eeb006470b4135803204d2016c0190059110e00c84428ee732dc0fc8c7c8ee3087c1118c2e8edb305c3b68ce08edf305c3b6c22119a51da66a5821d18691d560fe8cf28e9f00f416847499a8e07e46c04747986207e462c4739838e1ce23a2c1fb1de9132e2658be0847b010c11e45698b2215a23a1c4550e0d090e22c82428e831134795473d81323ab2064c019003e032202dc3fb00b51cee01c8e3c8da3071c36847398bbe2b3239bc28b162516be2ef85ae8e6b136440e44cb8402357221ec29713490ffe10f8bea879311442654017802e045a012c1c71d01007e01287f90e8203043d9879d07fe076c0eb801f05660abc3c087c50fd202ac0b481c5056e1d3c7d587dd023609f200fc0250ff21d0406087b30f3a208c26c81db003e10bc21e81d7002e20a426a84c91f062f9c3c0807f055a3b843f487c50e9e1f72012c799004a075c1e4830d061e0fa6498894e8793075c1e4830b07d22f8c5eb81f517410fa60eb83e91a2610de0fd8cda87d3075c1008ba08793075c5ed413783b6075c09b8441085e10f421b8ee104fe0f2206ac12d1de1009640787ad0f321cd41ce842f087a075c0ec80d509aa009405480ab0e7611040ed842f087a075c21b878b055a1fbc3e6874f0fc204dc770827f07d220ba012c42f087a135439b87ff1fb618443658f0107be009239bc1db003e075c00b8f3309922f9c7ae807f0ef23b84156873c804b10bc21e84d5003e00940eb81d9002e1ffc0608fdb0576182c242848b0d322f6c4178f2500fe0c0c58d8315046a0d240dd80bb0342058a15dc5e509b23c247ed40d585661cdc3cc8735039a076c012843d002e02ec157873901560aec18a83250b22035418782130eaa0ff43e082870fb103560ed801f03ae005c5ed8cdf00fe0354770860b0d323c7439ec7e50f7a1d3c3ea47398882076c217843d03ae10dc3bb876f0e9e1dcc09b8ee104fe0fa43c342bb81563c841ef834906060c0415d47378f321cd42f281cd073a1fd426080c109b23f4c73e86f90c263d8c397807305661d2470782af0ed21dcc3a787768e6b1d0c39b8735085e10f40eb81d90eda1ce43a384d50e7713245f38bcf061e2e6c0fe820319c11ce639a87370882076c217843d03ae10dc157873d0e721d3c39d81371dc209fc1f487448edb1cdc39a8025002e02ec1a181db056606843a3873903ba1d0c2648eb50ed7322412b8d068ed31dbc39c87c50f7a02ac7ae47659abe37b40fc8d188eb335640fc8de28eaf178473e42bb83ae0aec5dc8bae8eab075c3a8cc31183607dc5da45a98bba13242d4474f8472076c14381dd19ed1d3626e8234800b13d4002851c8e97234426488d28e7f15c42ec473388e211340fc84908843074423884210da51c8e02090ab1d211bce6898de5043e35f235acb7d17f51a6e5ce8b988c6700dc112462f88961c9c2378e88832b0f8c0ca44f785260a644fe44e7839a3a2a244c1b502c510fe1d6843b8d6a0b4221ac16b168910b62a1857a87f3346c6c2821d18b90fce0dc85d88797010c22c83ca879b088c62a43cba0ba18ca13fc54304fd0b2e5c88e74858f368412e8de6858b3974347423d88b23832112c83d00f1067e2e7857a830f0eec807416d88e62d52068c09309522ea2015c1cd01a100860e68faf0819006600c816d00421df413683f30f35009e2f080c109b2122c7854021803205b439f8027044a08f4216843b09aa0f7c21f802b086a067c0d282ad04a2061c162874f0eb21da43ab875500421d343b281dd0992161c5ee85dd09b23ad4599820709cd061e3eb87e30fbe1e9c0c387d2858b04ac7718ee10bae08b40e0423d8f0a1e341ef876d0b861e0a112c027044a0b141f987710ed61e1411e8d610ed90b1611282b30f11089621f802b05661d2c3ba8aad1dc9009e01383f30ef9009e162813b0e7e008401387bb0f46077403a829317a5009e162813b0e7e0f7c010802700ea1e5c3b5878f055a1e843ca81878bba13643178224804f10b4013843b058e1dac3c781a7055a13540c387a0858f0a4c163843f00561db45e981a5055a2f0c128825b17dd0b1e0ee8bd2858b10b409d873f004e10ec3b887d10f4a00843c98075034e0ab426a87c9030f086c2648b9882db00640c3873f02da1eec1ef843f085a10ec21a87b50f1e1eac06081c5058a0b1c7cf86cb0c22034c03a87510f6e0d5c2458f7f076a1ee2164c11f0742)) (q (ReplayFast.packedGroup 6 0x23425085bb08023a6c2ba83f5059e06140d3826104ae2ad457980390a0e14bc82c824d08ca2c1c1508af915e20c66110831889431284584826515a51286130826315d90b0e2eb81bd03ca0a0c0e8805f011a100484e868b0a721bc4250857905f20c142fc8263172e2d3c5c08b73058603ac7c7847308b206940f4824f05420fd45d584f1166e167c24f821f0bdd17e6345853900be02345798af901d63e3c801829b054207a455a8af11cde2c1a250c05f011a1bc42eb81bd03ca0a0c345853908023b14250813b0bf22bcc7c781a5055e0fd22fcc5d7037a0794141805f011a098c5a78ab101d63e3c02b803503d2400c14d82a100f22eac5688b370bf238bc75746f18bae1a2c33b857b0bae06f40f282830d1614e402f808d0de21d145848af30ac203ac0d289630df61ef23e2c047022d1ef6345853915e63e3c1508af101d6093c21c84cd055e2ad47b787c48e8b017c04681bd0806098c5a780eb034a1c0e3b186fb822e011c0b246f18d1614e402f808d01f20034378826315a22c445a746f181f2003402f808d156a2c44579468b80be42bc0464677973e098c580466b8d2207ca31ec25f1dd5173671886a30b99186e148828f206d09be10f80e4800b09bc00245f382920b522e9c26315e514e612c82551611145623c82e8869b0ddc1a6868b1ff913ae580826115c9136e02a906c8987063c1a543c18082041c74982d0869b0ddc2f9434588ae09745d940d189e613d40688afe853b100c2008b4921362e52071c4f109e618f457f40d1a1822bca02fc05f053a0c3406880e280bf0a74068810301160d3402f83c10aca0d140fc8af687830a740688103037a022c0df81b916b607f41a2434d81a2175c2be40e38206022c1a6834481a303441a2405f80be038a068c30f00be06fc0de81b901a20c2c0b281130782130c1498b5a89870fdc56d814b15290fde0a38149153d0f0602f90ba868b017c2008344870f100c170c2e113310dfe49e837b92720e7c4a0434d83ca14540ff8a96868b243c4ca83e313250b8e045810305bf1d1435c429d8ba60f7c16f85bf06560a7216fc05f05c6436214ec4c100be100417190d905be0d1449d893f07820f0c157892d056e24bc26c893d0bca100c49c81bd07ee175c2758efd0de214e433689291eee0a721a2c05f05c64364260840307ee10041a283e3038e290c5188a4f0bca13641578a23056e05a41bd834d1f221b340d9837f081d0dee2008a3106f61be433b835310ed0dee2008a3109b2179427543458802293406883bb139226540ee861b15fd0b8e02f840105c61c0c49e42e388020dea16fc05f171a03441718ac505be24f44e480ab10f10b8e57e826704ba2b845978b3e85bf130420082df07c628c452781d510ed0b7e260805f127e24bc42481d589b217947ab8f1c81a3017c20089f913ee0f8c490405f87be174c0dc840105c606a416f805f0f9227e202fc0d105be07545c6805f04ce2bf216fc3df03720b8c0d4834307be06e417181a9213e034405c87d1068a0b7c26184db065a0e1a26dc21f0566235426d8a651655130e1ef81b905c606a4068832d15f90d161ef81b905c606a406887d10b3e235426d8afd17160d1410f89f91656130c3e640d180be0f7c0dc82e3035202e433587bd0df60b7c2cf88d5067a0d0c57c8b0714ca01042288e9101a22bc23dec7bd0cd60f7c0dc82e30352174c20087c70c361f264fb83e1216627fa3e3c66b062a0f7c0dc82e303522c243e382df0b4a0d0c58347bd8cd6017c20089f9149a0eec37d861b0f791bee3358315213e1f1a335c66b05be19ac02f83df03720b8c0d480a907820f0c37d82ad056627fc51c887f1452096c14e86730c263f6a37dc2b314b119ae3e883450faa27e21a2c7d108020f841a243178182136426486fa80bf0f7c0dc82e303521f44200805f15c62b4c18b8ae107760d164fb81dd13250c5e865833715ae087c57542df88020acc52941d585c60f7c0dc832d0351017e1ef81b905c606a420184012182394c1b5834515b22bb4278843915be075426d82bf15c2017c56989f513f227dc4f6845707c20b7c18b866a8d3b00fc5f64311837a15d4762831102bd154e22a8ef30aa5139603d802c86b313c427984f51d822d02198c57b0ec50b8e3e8909d034203e4272800d156a0d6434e833105c51a7684e8ac70806100452182ff15920ddc1758ac286b30f7c1ac83490d3a2b3a272c7d10f9242740d084e507c20b8c3eb86f10cda0acc0de85d713fe3dbc21c82ad0c3a28a41408f9314391f5e3e881a1213a139417184c10f920f8424282b3147229742f28efa89cb0acc2008a310806290c24287c9037a0fdc2eb8a530bbe1f5c2608f6f0872293c26c84e50de20ab4511861d1fe60a0429c8a148faf1f442008a5313ee293c4c984c903ba2c1a3e4c9f9056603e40d0909d080229343e882e306623dbc25887d50f8d0cc600687c907be00341ac833115891f560ee89948fa310044e387d10566273a3e9c39f14bd1f461f089c88957273c1f089c685c712ac3e890cb05c62c1c1108af08fa30e1c11187c68f9b2cfc0d0825b15c112ae5678ab5158e087c1dd84aa8f930eec56347c795fa0eec57f461b8806100484e90c11ca6186a3e2c221160d0d660dc81a906b21f0e07c800c8f7f097457b412183960a5c09047bd972e) (ReplayFast.packedGroup 6 0x384c26d81bd81821e520dcc12316d501560f480550d162b720d1c30f00b9015602981e902462dac201909f16d2017402a82fd16ca0ddc4fa405583d22dac045810300aa0e1c0fc8af880ab07a404580550206014c2a8869d15f1048e186805d8346017455481bd02ca06e202ec1a303be0cc404581a306222a84176812304de2ac422b82e300ba014c19c81f5153211ec73f875d155d0ce60d183111542048c0298e4286630bb40d1826f1562048c02e805300aa157c1018f5086230b8c0d1805f011a0d1c7628a93060a1f0c76642ed8346048c02f808d008600ec5508347152509be0d1831101f20c2c13742e380be023417190af06210b8e2a881a300a6175c5588579060a2a84171909d21822a541ac8b8285c7068c5588aa709e60bb2137c00d03bf16ac54941a380ba048c10080531c86068c01a805f011a10040f48b7308ae0784323860706820cfc1948ac116e22d9c111826f01120fac05941a380ba048c1008053034607a40ef8e4316d5077e02f808d068201740ef81e901f20c2c171800d1581077e02f808d0672077a188c1bd02be048c02983111d8a022c08182cf0aa2015434e41df80ba048c10080531c86068c091805d16d62b74188814508bd068e1ce805d029606f40b281a28247017c046812315a642bc2508b01037a059420185d70661048e54b803309422c0402e814b037a059402984030c1e2bfc20d861903be2a3c09188e289432a5c02e85390bfe051417f855100a62be4250808b0aea2c24068c0d1170517fe29c8551152e014c569863d011615d41828b090bfe2be229cc539037a100c31e815f076d18f654b805d040e0154242805f011a03e40068ab5068e2be420e82e30abe2c222ffc0d1177509be0298e970c861ba4229826f1e462c9c24e90cb16cd16ae02f8341011912860298af908962f9457f909f21822c242fc8af287ef19042f5904485db2a5c55080430b5508de4fc839f13e906fe21584988373014c20189f913ea0e840d1405d837a18f407c815f153e2bdc02981bf080606e420082ed07ee2d6c17f8b5300ba0c445b18ec50aa2128202ec0f90116017411b42ed806a014c0df81bd037219d45a982ed0bfe077c72086410d42022c1828b5b0c1e2d6406e81048c1f100c2eb909f06610bb601a80e30c1e40dc10282ec8ceb014c22c8be516b2427c8608b630bf22ce231ecaf7153e06fc0de81b915b618f45ad86770cea2d4a22fc0530116040c22f86a08cef017c0468305068e003455f467580a6390c10285388c7b017c04681bd0806175c1ce81650ec642bc2bd45f988aa18f22f7c30b0af512865c184f109e60dac5ac41a380a6232a02ec1bd02be017402a909f0806010422581a3153e17bc0fe84a1076d068e22581bd02be0154242840303fe068c2fc83b70aa210722fcc1bf037a06e416f8b5a8bdf01040298a9f154e2aa438486e30835174e219852c8b57014c5508e49156114e6185808a89d7088c5ba445f88be038a250c5511ee107a602f83390119068e045839d0f7601540de8403059e05843c9867511d9038e01a805703ee01e2029c0e300a62d8c57b826715b6017c04685d703462ce40de84a105063e3c14d81e90af6069407581b9037e13aa250c0e30942017c046805316c62bdc1338adb034a068c59c80eb037e06f40dc85d70a720a6c0f4857b09d71bc45ad41e981c613ac59281a31672014c5b18af704ce2b6c07584a100be023418281e920062d4c5b08e6f157d14e602f808d034a175c30e842b1dba15ec1da811289d7038c0298b6315ee099c56d81a3167206f42eb82a11f1e089c14144a181c6014c5b181a31672017c0468af704ce2b6c00680eb20062afa029c0e303462ce402f808d037a175c28380530116040c0f28283049a2bdc2dd82a103f22c9485c846508c22d4c5b0821f16e9014e07181a316721174283805f00a602320d1c1a304b6038c57b41a381c6068c56d42c380223e120d1c05f011a42bc07187bf16c5038e16180e30346022c0fe81028347038c250831109d6038c34580e3213e0e740d182c30a72048c13084030bde01c4571837715bd14e60fe81fb03ea022c57f8a9706ee0bf457d41a381c6144c161829300be02340de8403080212840b185bb11e223bc47985850bbe16ac39086cd034620ea250c68b01c7128429c80eb01c6011c2e9412395fe0ddc09145d380be0d7404640e3894214e407582c3052a017c04685d3034a017c046840107ea045c2cf802f009e038a2e9c26304022ac2071cb0915f2038c7dd42c380be023416185f9094214e407585d30246069433b86ab0226045c54b813b005e013c02c8fe915f119de2fc84a100be02340d2853901d6175c33b45d38bf2128429c80eb04c6174a33bc6770af61bc60de84030e05174e02f808d034a07a4801811717562b44027822316ea2dca29cc5390ba62d3a2fcc2c3020617e434583108bf3175c0de86f10502141c2fc805f0b760232378c2c30206427c0de84030d16058c2f780711e1a1bc45728ae315be2a541bb814b11511bc616181030d1617bc78681bd02c6427c201826116022bfc09183f706ee22a22f7cad504c22bba161c05f011a0b0c25085bb0bde098412a82cf15b2117485c45ef8bae06f40f28283058617bc02f808d094216ec569825715e6141c2fcc5d70a561e6c2be45ef80be))))) (q (q (q (ReplayFast.packedGroup 6 0x1352476ce8d02a522a60a984428cbf152c3c34483802a3b1a02ec4d300b901b6241806c863300f418c450f8a1e22a22edc5e10bb5016e32f805a8843111c21047e98bc23c5207dc22301f5195e160865683e339940f88a8a84fb1fa40eb827c91cb3afc1ee48e384fa0a0c0ed854a8f0f2c343c3446b9a262dd46e343b38f1a15ea0bec02302fa11aa1c3c0f1070d035606a812d07660bf40b245f18be202d2454c2a5049920b64e6882d1391159e2b389d11dc121de7398bf290d3344c6f1820517e920f65438048907708040fa8be2905f3f841b787d0905b0e7c4e2482b82fe0f5a414ceab121d209e0da80a7026502b601e80ad0e9d20965fb8de9040a345206fc44b01be3952411c041181120866c58b5f18c5207e6a98d0b03f2372240ec1fd0406336240bc1f51ad91d1e3a38c1a86d30da408c48159aea313410e8d0a9023012c16747698ed23382407c2e11725202e10f822318811f963f287848a4f16d429348018eea00b406881628fff1fbc34d820103f61dbc5f347fd9802080469b47fb976a2f4c1118bfa8ff3088c6e547f7840e08045cd87f59852088467947f19a6a081c5eb47ef979e1fbc1108cdc8fdf306c10f8c36879b37941e68d1288ef11dc2a747ed8392212a3f5c3311cf5043e0878e7a8fd3152c14040a1814223ea3ebc3a513f1196e3eb8a0c8b33196c32e45958b3216543cb47e788b61f6a32dc65b1cfd1f9602581668adb17842b645db8bc6176c53a47e388aa11645bf8d448ab712cc2ad87890af51f8626487f284d709ac1f383e112891f7e2ea857a81ef03dc73247d98b9e1f623eec5b908c21f6e1f584d48fb312fc2a547d791fa03f44a447d581de175a3e8c59b14751f3602287c98d1a10423e3c79305c504e600d81388f870c4475e47bf956623a23decaab072d189608e86248f7731942af8c688f6f0bb429684270a9d1ec62a580b48f27173c15282808eff01ac0f9425f9a3633dc12f8c7c8dff346437f8cb88ef3054c0f94777816a054c2a581f28263194c09845f18be21524221470b8516209a048cdf51b8e36ac6f980911ac5186659886190e1634e23aec87707c221fa124c2490556166422146fb843610c437d474598c61594635473f8d562f240a48c008e533f3c47c4727862203c475e472198aa157462c454b8a96151c2214715803e0854153877501191c0e0bf83da8dff096c6d346fb8872153a37bc4b3088504e601181388de316dc05a46e382b20232048c55f08920242357c09701751aae0a5814519891a860f4827907d6110a0b8c1f302e204cc04645798b9e15e20a3c1471a661c8c34280090c061e4a34ec15b01191a2e0b8808c8d1303ac01646779072219c07e88488ceb1dd40b143d982fe0f6232dc5b70465192e13082651a7118f622b803f2125028e09a8394813f028c04f829c8baf07a412744b98bae12e4630821d1b1112e610f822318750fce25c832487a70f4c1f945cd81ba063c01c85cd0c2e041a31bc72d09de426a30ccb3104ce096c6dc460f983634540c78c7c8bff340412b8c828bb3096c1308da08baf307c695822119d516ae6788c27044234f22bbc21f1a1915d60be81790059159e095808c8a8b150c1da857d0af6125424b85398f1a1374081450d819208d2280c06f00d6023227dc4f30a8900ce02c8207006501e62248e1e806705140198078822b008c08a44df8a820ecc2bd44db81420232256c5430af1042622d86f70211128623088d509a911fe23085b91ede042458780e70481117e2a083af0af90e6617b830d0731106e20d84238846052c0a38c7c88472f4c0a48bbc88372e245eb400d801a3daa208c00d0f61100e006873e8803003475143eb801a12b21c3c00d11c90066006801886b300342b34355801a38e21a3c00d09bd0ce6006841082e700340b94331801a2c82188c00d0a190bb6006850085c7003477742cf801a1aba14ec00d1ca109be00684fa8467003434441e9801a3d4a0efc00d0efd03c600680f0838300343bc4063801a018a0dcc00d0465068e006872882a7003423f4123801a1c52081c00d0eed039e0068e3e81a3003407340b5801a1762046c00d0381022e2fa816280d3003428680b480bf229c4ca83a11321017600681d70b62134423f844280ab00ec01c8c7c80a7141c834400d80d20174091830f0116014c5c7800d00aa040c0ef8b0080ab01545cf400d80be023400683411591015602a844b0e4e1a14340861f0e02068a029c05d00d2048c187808b151a01540398053080610041aa909f213a43045cf8ae51686010439380d109ea19ec34286811706196c30f87010abe016c405864b01ea04740e18a610846054a0d1c0550082014c02f808d080239341f58ba681a3015484f90c1173e17e45a14069834616ac03481b906ee0344167800d2141034602a806903720ddc137808b00a61c9c340870103d20a74584855d01a10a7602a87270d0a192402986371d2e2d8c02a80690e4e1a0438081b906ee017c0468ee9067e0a72137c08b213e040c0ef8afe83d32b1c84f90c115a23ba455d40698346017417b808b00d22bec0efc05500a607e472141b9a14e014c2018a0110d2077c501405583d201540dc41df80ba01cc02f81bc80ab01541ce8b730f6e0174039805300be100c2eb81a3011615dc224855d0a3a295c51b86ff0bd6) (q (ReplayFast.packedGroup 6 0x4de4b888ad026e0acc48980fd03df044c65a4137934e25c43dc89ab1bce132472b8de48207039c70240f781ee22c414588a281ef0a5c4a440e7826e25ac0738ea7163604dc07b8a75114d03de07b80e71d4e2c6c689810305c60acc0898cb50bb20abc20041e19d4e2c6c2be82e30a7e1e2453382170e99040e2bf804916360bb429740f781ce04dc4a740e7826e25ac07380f703de04dc08181e10566044c453856f092a106c1308255178a329c3ee86ab03b6156410f878d096e32620f0c13703de03dc07381030a261214124856f092e1f6c24a81e1161a221c2b78b0d092e17443c541e194c234dc39f82551c2236da081c497090a067c3ef82e302060acc157840102261862081ca61163213542588103115a22bc459840707be0f8453d88aa82070a244be897f0e6a25da073c0f703de125424b813717ea344c01a810312e2228408187911a2612140f0856f01ce0e5c3ed85230b7907863c885511bce15ec22b878903c218fc3228e310e0207c42cf852083e325cc4ba84c91bca1cd41de84b11afa38046ea41039a26040c2b780e70b721f6a073cd130e7a3794073821f045635f2081c19f0fbe2a5207bc13712d6040c09b81f100be03dc453828912f1092645688af116613242d485af0b0e223a081c13712d604dc45382490ade07bc24a8497026e0c4c15987990226243c3c68103083603f41f584b7051a325a189c249026e150402f428d843e32e2124c13703e32a3c2bd41ef92b604de09b81ef0afe2c6c753886917b628f400f81e5078a385418984650afa1c7c3c482270a5e134419e8b9283df04dc2428497092a092429c843703ae07bc7428a6700360074035822f044e175c0f8856f01ce040c2d8828d0ffa2e4c1ff874b034617fa0f8c137049214e421b81ef1d0a08bc11381d7092e067c2bd878903e20acc4cf84d1172507c6242828d03e2233c41a88d10e962dbc73a41f1850e07c446c428d85260a3443289e113c6279473a8f1109d107be09b82490a7210dc0eb8495092e150c2bd81ef045e089c11688ff02060bb42ca85b10ffa2e4c1ff8bd7028228a46418b891a02095c3a543ff84020ffa29cc495092e2e8468985391d0a299c03582271afa087462a8967133d14e60eb8543085a08bc1cbc10301ce1f6c39e4249849218ec1248495092e04dc5fa8ba103ae3a14117801d110e344c2eb82c7116a01d442f4249892a125c09b8543161a09242bd83970a72160221bc83b086d160624b85130d2a231441981cd0b02039c3c5c3fd0a0e1df234ac2931372217c2f280750d2e26ca1cbc9b7052622fa124c543161a125424b8ba1085a08bc4434137826e0e5c1248c708c77299451d88b4872f0e5c2b78495092e007c29c81370c760e5a2c0c8c1092a125c2c0878b117a0f847528fdc872f04dc1cb463b98e215063cd850505ea3d121cbc57b0a8231c209bc1370afe2c6c753801f078a15f41768bdb1c2a0c4c11384650f1214bc2688327097d0c863fb869a826f0e5c09b83210c76232a190c39711960c8407b83970d291d4e0fa8bbe8ab3125424b8886872f23f409b4321826e067c3ef857b05c6150447e88cb051a27841d089de83e30a1c171829311b6121446e84c9106e07342ac87f307be235c1908a7a826f21d4465875310ea22941d081370a46149415987c113ea044c22f854101ee106c24a879702062a341f584b717ce087c7544137914a0e8443a813708be27d209bc8a507421d4c43a84970ade12543ed89f501ee2a344fd8be7099227fa07bc497026e2a0c73280f7072e07c486984dd0b2a039a452c87513f11d4e43a857f090a125c2bd85411402229446787530f1223341598891106a02ac15d88c8919b234c3a588351e66156444883e10dbe2332546ce1514ce39b2452c57b0a821a5243ac87504e5221e2b78a8c90eb0774443819f0fbe2f4c03a80b50a8222941d08874914b01d443c488187ca2202443c1dd0846221c58d8ea717b640c447f488783ba007c5e980750846125c2b78495114a14e444387db1d6a222a452c3a105ea21d40898f45056614143cd488f914a0ab44474a959bce0b1c171826703d2093c0758cb4872b0e5c70a8393072a1204533473d9a261cf46f24a938e66015c23890550db52a3e2a0805e8e7b088c10f8c550e7a35f2546c10305da1e6a274c4c909d129d614482e312f116a626485a91d0613a249dc93b09ee230c14a88b4947b0b8c51e8a6594ca0a4c14388b694cb227c1448954886f10dc5eb4a6194860a247ea4a4392fe13244c14a3d916a254c51dc28d136128a607982509447036c06e8db491df10e44774a1f9be61d8469a465181fa10fa104c20909161944388856c886310c4761874c849315042be417982f209224b3c19d01191f662ea87d8918f27f446389fd12ce0a4445042f185e20eda50ac28d1441231e14c88c6940732dc68b825b1b4916c623083eb0b621352500ca0d11a20e8450149a5823e23f479e43d38b6a14ba1c3c3d3070d267658580f381e603bc046494f88be017a4a4c4f7051226024a2c72f0c2a3f4a49dc963133a227a3adc75b064912d61f984b505c50f3e1e7836c91ff0b8c3bc48fd852609ca463c28f118d23c602188f091f70a641468a1a91f323fc1468a1e904700f441148f1807600fc60841bf886606fa449c93d12720e8444948ef8856) (ReplayFast.packedGroup 6 0x231a052cce71a8e07dc5f4401d803a060a002c005014a068c15980e7094215fa073c0e703460acc73081650252383c00280a511de39142a7827d08c61f6a0d1c0e702ca04a47308e0f000a029476b8167034616dc1578779059e004c027818d08fa08d20d1c0e702ca04a47308005014a3b5c0b3827d009e0b3a002c1a30566039c0b38ed71d3e38a405280050342069415681df0afe2c6c75382d905da08d42978eb71501077e29582e112b6077c4cc41a381ce02941098b1b1dae3a7c7078ea704de08d40d1857f02ce03440f082af0b763adc08b804f06910786073801f014a084c76b857d0a7e0594094857f1cc20ad40f08465140d084e00280e71c1e3984109895f12c62584483895512ba214c1cf8e750d9219a410b8965055e254c4ab828b1639085e29b81c70e16254a109c21301ce3984002880f01ce059c76b8810842700144ad80e70346059408d8e611c1e0294002822b042626a448b89ad13020f1c42e898f038e02ac79982b9018226bc7d582af02d2262a109c2e103be14ac2da87b70169077e1e684230e51068e76b81a302cd067e0278e1c814b067c05280e708b63b5c00f8e0f02ca11fc2ad81290fbe3a1411a419f833e039c0b380051cc2059409485150552256c1808b930fde1a6c25c813d006e3f9c54d419f81ce059409480a50456089c0ef820b03b2121476b800502ce03e474f8495092e084c0cf857b0a7a1e247698219042e23943c082b50b7e0f7c4ca885906ae261c18386d10c5217042f2866d053e26221abc91506ae2432109c497092a076444341df9cc2039a0d1c1d9009602643ba81a282fb258c1ae8954814b077c07384d7014a16647308485000a05f41708b9312be258c4298961050a1784848417d83be11d40738165025211740528e0f1d0a166410981bf02ce3b5c0d0817d0fc9077e05280e71c1e05940948e851dae08d2052c22b0602039c0b3816502523b5c0ef8e0f037e398423b859901a202921aec28b12a5029605a8ead002602941ae8348880f25b44fe839f12e10b6674f8e0f04dd090623c8bb4826f33b461182211a6100160738e0f02ca04a400281371d0a10da002c0e702ca04a4120800516363a9c47f8bda800b0c04120849701ce05940948e0f1d0a007c0dd84b701ce383c00282d913760a1c4da42d981ce05940948e0f1d0a2f9c1208005003e21dc16c875108a200f4748867b1c5e125c0b281290376059c34784070fbe15ec11a8789042e126c10c87250f02167c15a440782ce125424b8e611c1e38447ad888705ea08ac6bd8d471ade0d346bb42d981ce05940b382a98342049c705400585520c04120849701ce125424c81650252383c742801f024e06ec0b384b71d0a007c2a88be705b21ffc203822b110e175c5bf840b17aa2f7c5e6800517a1102e0fd840b19c6096466a44998482125c07381650252383c742801f0376126425bc47f0ab61f7c11a449982ca04a47078e8517ce05940938e611c1e059c17a82d90ffe1d4411582230f86175c66b8cf71a1a0d346884219843208d2120c0e71cc20904416447998b2081460d417d846a17441a085bf02f910ee14a82871379090612082a981ce383c0b2812917b6089c38d833b067a0c82002c2590009090607381650252383c74281670b3239840df84770482049c74f8ebf05b21ffc11580b51d5a0aa400980a508760acc08b443b8b3a0ad40d283d6846f08dc4fe417d82fa0ad21c3c387011910de21b8ba088472b9c11187ba826f21a43f88203026d0c8619087ee883723ec13941838036060c280441388760eaa205c1fb1ce633544098ce2880f07d410082231761100661687a319e90ffe22584511bd90fae2778b4686271324482428d83b2156a129c0f304a509f67228a0684930a3c46c41f194ee0e8c53441ef8a42104c28d416d9fa6163c1a941518992177431841038e423172073c0e7020624ec0a8889f11862304245816d009207bc6f1415182a2039c081893b02da21a44ad415181ce040c49d815103e205b60738103150d0546242896312a6257c0e583a50092169c76e84791ab2373c21e80b102d904de1008bfe820704dc46580e7026e27f408184f702a228341d2804903de21a20a8c0e7026e27f4081848b09ee05446f18bf9074a01d443541518206039c27b815103e301240f7cedd1741054607381370fae27f209bc10311fa040c0ee8d1304e6040c0ee8423026e0acc089413781ce14ac0818137074a077468d851714b104de08181dd01ce3b545e94103820625aa090c55f1be5040e45380e702060a5c4cc41038206039c09b896b114e265c0a8804903e204842a68a830d3e08bc20580b482430acc4cc82490a2607bc07e8121122109261598d131bce099c0f741f18092344c0f88de7058e099c65a84cd18aa08741118d7d077a37920f8c5e50092408c294827d0bb2046c7f14151932e344c5fa815103e20acc14683970bb207ba0f8c5e50396012468981f11bc60c4c124851704ba099c4c1862515390c4e68989af152613246ac8de5072a395c32982c682a317940e58d1302a226641468513062617641cbc2af20110c4e4018ab712f50a366898de7058e099c1578f8f196905462f281cb0092344c4cc81510493379c72b85291bca176455b8a4282a3145c12e8267130605444d041f18092126432e873d0465))) (q (q (ReplayFast.packedGroup 6 0x35cc6848463008a0d6c6df821f06121d846d74351809636f41138d731a120d445f883091b5e118c6df868f1cce1952231c04b1b7a3c3423d8e7f02120ff21a8c04b1b7a0cde0398498809736a4684835117e211341138d73066e087c24f83850c7e38bc23182111896001c025877b19590cde1138d731a1236fc19b821d09230d0c625448f82820e660d082b8866f0d445f882271ae634241c2863f1c5e1b0c6d986410bd636fc6d48205089a2d345a58337189615a41088415094e128c2488557091d0d6e6d4822d1a1209842bb8cac86a3342422682271ae608b46d4820306b60d441308cad0aee312c2b4821d0c8a18fc3208e2f0bd6084420a84910aa215941cc893a8aaf17842ab8efc8aef160c346829c86a3089c6b98d091b52080c1ad8485045a254c10e8c4b0b061a3434e8db90afe0d421adcda91a1201140238c4b195a08741ad43f7889a08141fb83848177113410280590c75026e08580148097012c0d08d09070a18fc71780bb1da2026c6b986c31b65118e11384628ad3021c1138d728a2b0c046d7449986160012231c68f1ae510be384830d1b710e660ae8db8871f35dc2bb8dd086d70ea405081a8842f1aac74841e18076404c322404989a60122045c2f700090126230845b0afe022c1a184c1067e0cac02489fd056a13bc0f0821706d6246c427894d12a2170c4a5436b86d62224446880911050dae0e280ab13aa275c3f989da842f315c6378263184d084e4a08a5f02a229420b9c1c501563c1a090c7671492085a024c00500920bdc34f846108b610ac217846301160cfc1958121084e19ac34a869f0afe130431780e704260e3c3b34121825a001417b807b00fa0e645d185cf0e063b2c0b1404980920cac19f808b0686118422d842f0856001403d807d024205cc1b54121800a01cc2ed882b0afe04844e18861139220b434b41218afe0e3c28a8745162a384c055837e8093118422d808b08c613040248120872b08746c040498afe084c3b18049053209ca090c57f11760124573812104060a5450f412195ce12645ba812082ff1a4c2b285611a8505ce195833f011610bc0bf8568811700141ca8343067e118422d857f085e05cc045893b10790e5622d846105660d0c19f80050afe10bc215842902e6022c0d48483036e05dc05089d105ee0dc41ca87631042186421d4173871a011c03f815702e51c8665a8cc7198615fc81a471d8ca63f847cc471b8bca3c5c3f440ad815a30aa385cd0b0ff23132291cead0a451bde31a874d0c410e561ca8f4907251b7e3d9845c8d7f302c609821f18111aae47888228d430a4c7e143b38f6613441d945698ad21a5627782b48d13386406746458076383231dc035167918c62f185e513b118be5438273139a273c4dd891b0e6e26d22dfc5b709a217c21f9c7a907e616fa314c2ff0009189614589788bff3b7c2b645dd81123c4a2e0c49f0b81174e3f785a703fa080c3b645c78fc639c20cac96b132226144cc8995121e06544c9459b97920814644436986d220922b3c22f0de1142e21385d287bb166c7f0832907b9113e7708f290a16159a158c2b10b8e37e42278df68b8f111c2248dfa8b83113c2678e871c9d16f60fa8d6487ab0f542db89d28b63115473545af8b9e16c210bc2170ecd1676224859c8b5316a46a0844f1a8516a62268449088e35122d3cb9b0fea202c5cd459d8aba146210bcd3b03ea35a20e1c1c3042d166610f8c428b2b08a438a41318d3e04c22c7c3e11461160650283a1141d15ee03d879c868f1e343c4834684fb150c13e43c7876a14aa1b4c3c71806080c5ec4317861e059a06ec0dd0d5105e62ee831680f307f403c4029805205e20bdc17b06d1086606382188adf076c344456b83b21bda02dc04100b505c60eb81708ab70714796455983b61a8215fc2bf0c5d0e3e1c786710e0a02ac5188a531f62293221dc43b13f1152e38081ee8a8313bc2c88323031907860f0894b12a20f844a3453d87ce2722053c1b50376029a29cc54b04f9148e11580b483c307841f383e314e509f613e82808a4326a44be82911159146e224871c842726344878859132e266406084d90ead072e0e5821280f3157c03c44e580fa139228acdeb1bc215746f444e98f06059226dc0f30495115e2ee8efc87d70fac396438f8eba21e2051c0ed01450e360cd80628487115c1218d270892348a1c3c38f071a0e1a266c471089629c225bc5371659126669c8b751be907860f08a7688ff071c207447d8bc615aa23cc5db0bbe179453c4477839a2e9208ac013022904d60e48e34814f029c09a447588e229fa22ec2331cfd115e1218457089a37e221dc9ff07c227da1bdc3e507ce0dea21bc8291329108e0bb83d68163122c058441b8b9e17542f8440b81e6093a1f2ca4b0fa629621e6ca17148a28943728a4c878f08041038d3a8667102419989fc844b00dc02b822486bb217442b828b10a90d5e0e687ae86631b7c2e38442813b027426d4015802a1afa0bec17d087627f414789b0860f0a541438a1a85b302e405b8774857305641988f78855303ac19c429f8f1e201a13ec1bb104d09be03a85e30d2d085e0e2883e842707340e3883081cf106c07341e187ca29ba0efcb791b95068e4798901073e24120c1cbfd04ce2f0a07bc0f704c609645e840f797e209545ef40e781ee) (ReplayFast.packedGroup 6 0xb8e1158339045203ca0d6c0991f4d05560e685e300ea0e9414c8b771f7e05542e581b1035a3ea2105c20b0982087c2d5417b8b7205ea0dcc279037105ee1cb85bb064a0b8c1a482af0b76141c1288b6d02f50b8e28382af049a16d4232842905c614b2214c50708ca076c3be4325855e141c159801504a105ee0118325096a10a40bd45a38026168a361c15702b2001235ecf391df91aee79c8a848d573ce47d546399e7218e20d9cf3903651a9679c86d88d3b3ce436a46958a0207ca345c12b0d151a4e6f58d1504ba368a341c21f0709101628284048ce32c3c2018e568cdf16e4250459d8b3e167232ec07d00f61e0433a46418aca1fba2bdc011003615ea31dcc051a7e02ec6fe456384be18642b183071c3518ce37d85228c5f05ac2ad43d991ce3d2c49e4367805a0d9c1ec46298a021de230dc4c91c4d18562da80b48c0b1afc110822318f118066878d11077634522fbc21d0d85097e12f85f70246096c02545f784ba1eaa2f8c38519cd118e1fc8267192e087460741b5836a1d1a1fbc81f08c60fda2f7c5ef03ea080c6b541b5836a07d41018c328bdf35040fe8ce0836b30a40fe8c1682b706d40ad800c8bdb0c0c31443358ce21c1419a8a528bd309541308ca882f7008c7b2852d02f60c922edc263024516f60098e2c8b63011c71145738d7615dc0958ee50ba215cc1da8f668aef08bc17145738f8e0aa223ac44d08e915ae04e88008ad304ac00c455788a23974361436383f20d8a2a5c0730009000e0c782670c3e1824324873b000601d431e454182fe2b9c689447d8a6e11f229ec3b91d951476119857c8a2b1bf4748844b1a2d13763b98c8c860b171c18285a884eb010413a44bd897a0d2225fc479081909d62d886b081eb268c364870d074a178c13a85370d7a03d2253c67b1c5e1a3a251c2270b4d11ee16686aa8387071c0e1421989ba086222bc3ef0a8105960398164888f134c2c685f0872b0e5468b443f923614f44e7441d81a618543d043f78b7a348a1c0c21f1b0907ae7538b1b097d048e0f5812303ff0c3c0024123999e07ac6638cbb0aca322c10183f7197e07fc0918cd1100a2dd42388381192507fe1fb8cbf0086322a02bc057006e114435c81ff08e219ec406903f0c66107471084e303922adc37643fb94fa17dc16941eb99160c345e583f7197e048c668845106160bcc37e8ccf198219f4102846f00b217ac72186a519760a5c319413588f61972091c1351796048c24c8cce82470d0c60a8c8b07ee32fc091820516ea08740f543f786020fdc1fd833b19a10fee65d8ccf067a3054223803105d6330421f82070aca052c75d43f786062f2a01ac20500b200d431d8e0d0bda3d341fb81c90c7e17844018f1e8703087c0f5c227193d04d60f5830d191604d473386e0826b322c1878ccf1976080c66385651ffe04d20f5c303197d04d617b8cc08247324c1fd8123026a0bac65f413583fe2dd2091c1ff08e2015c01a83810c7e38840f586470c021a1c0398cc102463d341fb82e50bd2186c09a443f85fe331a1fdcc93087e30541118cd106760fea21fcc93067a0fee65f82df19750f3612a804a86a3365c639821d1a850c5e0db81a885231bc415a426b84d6356a0dec3e71101059e0b388b313060a444d7416782ce2854482416785320a3c46e412d8fb23b8a094c13106dd048e5e580bb198102b618b83b51ece0ab40c2801f0aa2058c0b38b1b0afe3a9c0dd8129025a049c039807d0a261dd4040830305ee0acc2be87d5024614cc37b82350432082c1d4836b07be410c7e583cd037a0d441fd8b03087e128c22b84c90b8602b4692445792b60a1c4dd4351949e0d44513443f8dfe10fc50141bd94ba21fc0de8a38887f177c21f84c909c227044e3866f137510fe5278a19148e1b9451343cd8566007c0b1816700fa1dd4040812d030a04ec52c83fb087e0f321fdc9b513ee27b44f389fb07f6161426c82b70992115a21fcb03094610fc12b8cd51a0233fc67d8d0503fa2a9221fcc0918fe320c01e843e8947098412a8cab181a328c1118378862f0ed418b4491803e0b620e0c01f03821e1223dc5730fcd118e40e881e885f13d412e855d0aa5106e0fc8d468727243c07e896a86b704e404e43518b0e177c1f087191e5d0cbe279851c85733a9c58d88fe821f0ae4087430988360e4a10ac1bb02c507de0118013042a1432071ce4f04ca152c340404b8096354468480e303ee07e41848bf081c734240718daf00860d446df84531ebe0cba071c0e305d636c2071c04b1aa20c046de84711a120d446df8453065e19042f586470c0218fc34382ff1b720c0c5f8860501c50d4619d84911b5e0cbc323868303563422197c3511b7a3424197823d0a290cbe00f83511b7a34241978c4b0ebe36fc22d821d1ae60ef42db82330ad606fc36f85ee865f0d446de8d09060236bc22c823d068636fc10f8d73013239ec656832f1b510d5604a829c86a30d441aa8daf1a12010c0258d51089a3a4433e85eb06b62fc42178da886b7012c6a882df1b510d56684833d1896088c19d8dbe86a3342411e83851b5e0c0c5f8407780b201da184c30f1b79012e0258dbd08f6089c6b9822f06a2312c1848bf1000a0d6c6df8e7f02120d521adcd091b52080401a8453043e383431f8e2f0d860cb46d9430986a2312c0258dbd044e)) (q (ReplayFast.packedGroup 6 0x339c0e9908d020633dc27a86d308d21e9c73f410385ea04c2045c2c51a1e339c3a1867b1c62403c1dc86810e02115401e83950a8203648468375074e0f8428c84f5011633da06cc4f10b3a23ba02ac09319ce021c3f7832b1a1e12a40618d15000617b440a80a51a2210141fc87430cf611540e982bd00aa13c447785090da6159c1858cd708e20e52052c1871c6219ec3a7405581da10141fc83710e860ee45d4400380060cec3f74003806a1fbc0618093102a029402a8459043a35fc383868501b20fe436780031ade2fa41178067061a117411680491c8a13542ac843081b300d410e8d7f031e11840eb8d6f01b6096c1e040558fde19bc40a8093018634546738055006a1fbc1fc86b10d9e19ec67b8e310656343c80783b9168e1802052c7ef065620540498055006a030c06c83f91c9e19ec3428e310c920414231863d043a040c052830f072904166738d151a1e061c3678d1119ee065431b4103843a106c2fd40d98cde1fba061c33f0fdd024e3f7833f0fde30dc19d8c4d0186317422a81d318ae03641958c51012612a4082867b0d021c04718831f0206061c1dc8c532136022e04581308207313462e8455057a311427a86d308d21eb46268c5d08aa3fdc2a88e7f0205041672a8c4c81b31fbc61b833b01860cac62b8c5d189a30dc62880d9006a306c25480930dfa19ec3408e310e020c7c0c383b918a603b45a38371188a23bc2cf834481b30c346268c5d1c9e1a143248c1b04ce18f412081350ea1030e60d8461065631442548093067e0cec62b85af189a074c55e8459008616e458783cb058a3a4433d8e31063e0c740c383b90786314c7fa80350186075c62240c38086116474886850c3e19ec15e825b01b604141a580d90186050c35581bc8797100c2948e9d188a0f2c6294311939a27244da89bb087a22e20ebc50702f614ba00ec1d709a200720ebc22f09021bc200ec22f03ae134c221858d0eee08bc18882b3067e0abc00e832b20e10176176805c826b1cc42a88c670b3e04d40024453818a3c0c37e444d8256206a20ecf67042a267220ac07b00fa15d21edc0ab0d550f361808658858b152c5fa830307b637946e383cd1a26010c1138d7d0de60b1419685571ba90b161ed83cd044e35f46f28dc71a26116402182c518a90f6e1e68dc71a261164021832b044e0d0c6ea8d7d18aa39742fb43cd9a26152c5fa830f0eb20f6c6f283031b8e13ac62a83cd08d50f6e2a58bf50606344c03483431afa315410e830f1a261d6423543cd9a261bcc2c480351c860b542ec43a98af2165c2c987968723066c046434d9a42347c68e8cf9069a33620afc5f502bd0cf630286bf1912087464e40b5816a0a9419c433788f2103a180c26307990bae25589c8847b326c642821f1995079600a8e3b0a1907860e6841c82131dc43b4405788a6088c0f04037861e126201ac0351972015c5e18c7d006e303c002830b05fe01a465b8caf192e08141ed403580ae2f0c63e8037181e088c229810906020bac17f8cb7196232d41c88034821331f46078caf09d6081419b8cb680af00dc607805506060c3c1d48caf0a2a19ec7178109197200dc607868f00ad00de19e8caf068632e463e8043006e0c3c1d4832d1966089c64b821f0aad00de19e8caf068632e463e86fd0d0a19245e181e5196e081401b823c81bf105406f41e5866e2f0a084c109061e13741818457195d0426084844d045e042423981e50e3e017472b44738b5e019c47f41099e1a1cc4084857688bb16dc3bc82790acd11361138c97089a0d0c607444d80aa048c63e8cb7089a11cc33d86b108b911ce63e806703ae38bc1818caf08e6134c26885b7045e1dda239c21d010e0de40c282b50536083222ec303195d115e63e80690686325c60783db843a2dd21d4c2f719620c0c6578c8d196e0d8c63e43558542097a02bc227192d00de2898073195e00dc64b8227000a32341ce863500ae32e201bcc7d00e600dc65c800505af40142b887dc806f00dc16b8f3b0d0508f663e8caf047a390c10f8355192d0e462ae8f4c86ab097c16ac2a1075210e41148a28851b143c58f8628848700f401b8043175d060e12183250305090e5e985fd1779035606a845e841320646f741d9808e050473d868d06a906ee6a681f91b490656541865282b707f46714139922a2434422847712250276484895310aa25cc4ba815112dd01a6034822709660cfc04e8f6f065604e415684ef061a2f6c42c895b132e243c4cd8151132504e62598069067e027405082290686063400982b506b206a204ec4b3014208a404682af031a004c0ad822b1d6e16dc1ed86f10722134c1598227096607643c4845d17b60652034c22b044e12cc19d822903b2012400284d50656115c15785b90b6e16fc146818d05c6027403487b1027211740ab813b0486158c11b87210122288c16a40198032058c0dd8f670e2e3b0c21984811e1a01cc0f2840b0afa142c239857d0a1618644fe84b713ba27ec4b5828f04110066033815d02ae007c00c8067008e057400f85db045a20022edc0471c59172e6c98c6f043a34fa239c39d1ece3b0c219822d1e1a1c5c1ce8f67046e102c2b141ed88e607b2296c9af13060a2c4ba44b5864a32141328d3e88cb1a2414244298726229a1cbc33506d106f60de888507c6222a192c2610bb5) (ReplayFast.packedGroup 6 0x5b426485c30fe612841ef899307523c9c4c6831503a905b606a85e512b626144cd82b70b0e13242e183df131a13640ea8ba51eba05b435e8315073a017c05482dd0a66168c1a482db0cc5066615989f913920354017899511fa296475a8161868601a402a402f815a03540b085731092246c494893d0bca07344878199055e248449681dd050e082c364840f073a00ba105c2390cca19a41348b1d0a26137c49c4199927a246c4a184c90b860f7c19a82b5032713bc18a81d5125d05ae18781b482c30ed40c2802f800a0064187802f070d043606a895b0332265206ac161021a27ec4cb80d502d50586086893f10f629740b08a5482d71efc08988fd006905860cb89ca81ab043406a893e821b0bd443d816111d229540e6810d07be177c20686c50d8e1b2c33686ef0c22272c1f88a4f055a289c2d68f2f04423f6c51a416194aa28d443d81c90276007c4cb80750e5e184436589a314b605841ce8a8905661e9c22f88d50f36125c002850505fa0c220b0c87b00ea0ccc34b412591fa0b22086c10d14aa0acc52e810b055a289c4e5887b039a19845278fdd07c21fcc362866d04163cba086ca55056629742ef810b10f6073400f80a9033a0b6404680bd00561844365840f073a058a06ac16b10f6035405589ca81ab0abc513887b146a030406a8a5b02d20adc52a81c5003e1aac2ad802b02360f8c3068611149e398c365859103220a1419180f9073a0e7c0b0810d06ce291a06ac169056e21ec0e2801f0a8a035450c8a47139604941ed416b9396295443d80ab07de293c18d862d0c2205ac1ef8193019e0e742a5436780fa0d9a199c5df05eb0acc52e42e98216388a0cfc64d0216067a091c3330852048a0e5c1c303961fb210cc1130cee00d20fbc297058906de1c08df0801b06dc10a800c83c3030426c81e083d7042c3e2419787ce065a061c0d30c2218e2045c4d90bca3e5a021c3b5000a01f402183b503fd010e1da80050ae601ec021801f163615fc28680230cba00ba021cf0d057100be03e83b51636079475382f508be01ec1878b1b0606007c174807d015a010c3ba802d02c603a40174043843207dc06182b4805f3a9c2b9801f0aa2384414e81c104520ad42cf878d0b72126c0f5838b011604f4021802e8717256c13d83f719de06d2056c10b01590e1e186857e846b007c2b5823487071004111859886bf35141af830f1c110d7e6f8848504060c3419c857f13310b0e3b182c484bf0e44161420987620dba08bc0eb1f6e042c08b41db84be076c13182088627240c18988c286af16cc1fa419b8fde089c13d40a38046028a086c01f0af5042e361810b021a066c064808c869b0c0406c840104b21e92183c34d060e26621a6c28b052a25e2081c5ab0206087c1118c3e85073e547944105820a0a0a1a3c63b1c0d0ce67e78729058905c6116850102e10b1e18082c682ab122c0aa42f58a7e1472049c47b01250aae2688446842f0b3410b42a987aa0f5a140c18107b909ee2f7876484f307e423a4243870e1c9a120c5d704f202d2119c2b3055a087619c825108562c3a104c25904ca31ea0ebc27b0119056e10481d70406056a0f7c03503de080c0fe8c7683df321c0fa8c9083b7048c025825704bd03663d6830101b230b20ebc8171a85070600f841500fa1654155419786ae3e7c0d781970d8d06f67878fda8357105474f4199838e0f9c264861b0b8a12ba0cac26504c6322209ac0b70cea066404d81c082233ca4082cee10a8e1872081cc6d043a364206cc2591831030e2da8525068d02962e7879305520a02017c0d9005e0294061815d00fd030e082810301b20294017855105ee01fc04f856f01863b940f98111069a00f40da4111869a00f461484cd182d041608280a501da0364017875b07a204440ae81c08223029406c802f02220e3403f410581b20294017801b013e01fa081c30301b30c9c01840cd89e60ddc1b0403184861bac5ea80311839030e29f857c814b11ec04983031759024e4788c1d007231fa045c13d0b4e12e42e9807788de2012031c3cd0d250166008868d00c501563f780c3012617b440a8055043a35fc02c83f90c421014195849b1af635e40d58e5f209d01663f780030bda205404980c300aa08746bf8459007a1d0c33d86810d0e38c4380808b072a016424d8439096235e4044904f063e35ec1dc80a5211a0b141ba855d074e0f8428d81dd03dd01663a1867d0bd61a04380821d00b20b14024842f0aba036426a8d6f0e6616dc0ed88a91a8d01663a186810e021a14301867b0d0e0874081807711de167c1a28d6f0a22016203bc687043a029402ccd7b00b20bcc6bb4059873a1a8c343821d1646073c01e80f908de41d41c1805920d60c345f4820500ee032c81b80cd0d75016602c830d17d1040e27884f31af6029675f838b06ea35dc186900117d1022e185832b1af202243a186810e0219ec35182c5011635ec1dd84f306be0ddc17a8d7681170cac6bc8e31014a126c21c831f01160ee427a908d020635ba052c45b1ede167c2db834504662a2c6b7408b865635e47188459039e0af418f86d3077211a479f855304ba35bc081909a80ab1fbc00185ed102a0af4061809319ce34541958d0f09520294688840507f211543a1867b1c62403c1dc805501160414219844111de0ecc73f4105880a)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c18885d50a92000c155818c802f00ac00b804900360d0c186830b06560cfc00e806302be0ad4277833500b9018e1a1801b076e3994034806300aa0c42031c01b076e3994073405d80c60da404e404980360474117805c802f006c16b801b061a0cec00d830b17b6265c1ce84c10686081c034805500520c0407b801704b20d4469382df19c500a64b4885508ee25c200dc1ff000a01a41958343067e0cec337857f003601240238187083e00a403d82e71c8a00742db82dd00fe018c007854106020b1c02a882c80ff15fc07140298cde15fc19d8049008e0bdc00d80291cca19ac20f80a30a1a17547c5404980e619bc00d8048805301cc337857f003600a4024c1db01aa27f44f689f910ce25ac24581e080530d0c024833f067619bc2bf801b098203e40238187083e1f14167872b003200a4118812f056a0a442cf854f09e201fc04883e901de018c06c8189027101fe2bf882d00aa01fc0da815b07ee00f42b08fba80ff15fc203838700fd03be039866f0afe130416283e902fa0d740b981388037006c077824f04960abc47741ab9d863a7c34a40ef81de03ac0b184830009063619a84b50701006e0d584c1000a004c1c48a83003610cc21c842b11de09140f482e905b2063426b81dd008a09cc3b180d500aa13dc42d8b171329006e0d5800509060944157801b006e0f147d2401b83560014241825107122a0c009842d03ba08cc53181b104e6006c27b8054871306ac0028483043b08bc12041ab9c1e04ac0b1807d01d60324046844f0356007410e4387860215021c1c4e71ce90e064ff80d5124227e4799886686cf0f842e1435b864a2d741328c7e8697140c1e9411f8e92339a083c1070d52185c66c8d0b1a4633e4710811e86670c0c1a44331856600ac295431f99ca088460c401f803e13920d7c01f035d06ae00f81aa8637007c27440a3803e028a09ac01f02690c2600f868a85eb007c2b442ab803e0aaa096c01f02590ba600f83b2814f007c05342dd803e1c0a16dc01f0a7109f600f827c85b3007c32f42c9803e1f62161c01f10010a8600f86748403007c3c14133803e04ca016c01f005907ee15081fb040231da150c753177906de0db8d1a8513346c1028dee84d3342c1338dcc821b00dc5ed40cb8dfe032c086423981da011c0f58ffa846f02248068185093a19ec33f8e310dd20c7c32783b9219108d615e838883bb24ec0ee421988020e0c3da420b9c960012103c85312b211dc4af41f1943a27fc1458a5e83cf076c201902283bb22ec16241c987fe3bda0d8c2a105c506be023856a80ff011c4cc807f16360ae40ab8043045208d208bc04f022d061e085841e82bf042c0af414781d60902071c237012302441f489991c86150203cc3b70585005e00b80371a09005e0c383430896051c26984d10b3e33dc60c85b90b6e012c2af80e30e8631ec340867d05661c042f5851909e213cc67f80ed00f2005c221407982a601e466a4147835e23bc0a3804b08920cec19f832b068601a467c8d0319fa30646728707095219ec718904f201e14f467f41af91de051c025844919ee121463d81db092615e419d833f06560d0c67c8d0319fa30642e6818f19fe0d2c06b8a7b06e1061e19d8cf8828f118467b833b067e0cac1a18cf91a0633f460c844b007a23bc74883bd0cf61a143408ce51c62180c35b900f030e0ee467f8ff518f6063c0a38cfb00662f441868d010aca05241d588eb0e45051e22582f705e62f446808207028d068e1a084ee8333044c1ec803483271b5c1698bb483230d6c291414f8b3633320a6c1a314d607c20a5c0370af904263b481090edd049617490bc82471604469411f88e2079a08ec5af08c219c2086c76b1a31032e13082551955006e08981228027006c009807e80cb1a6c5c9814b0fdd00be26c802e80bf13647198f24805f1784276402b833200bc139812501aa043408e802b124224e4449811f1cea1b24311890f00ea1a82015c02f024a09cc0e58199021a047406a8113005603f44fa83a11cea1b2c308839300ca199a015c0d504e600d401583a100be23f44fa402b84e639d436486c70d96188c731861101963d8c01580ab12b5032e0d781b1029e032c0c8411d82260474139410d824a00bc0898273021a047649e89f901fa00d447e8994821b066406a85e5005e09cc09281cb023a0abc0a68193087e199c4e78f010da21b2c0d786111ec604320c9c0d5024a0664017827303960474157814d1e663c841348436829b250c48d85c309920f7c0c98334823b044c08e80d504e6243c03a814d03c224ba0a6c48508bd04760e4827303ba279c509811d138205344c241dd84e605a40ee80fd041626ec0b9807512f1082e13980fd051200d20eec169056e277408e89b501561aac06089ec83930ebc3de4199824a00bc433821902db23f442c4125824a2164092886110ce00bc06a88fd03ba0ab4159887f1d6a1284477816d0a8612b424b87da82db21cc433886f049a08e467b4125805e09cc00f819901aa05b403a85e50566082c13482c9024a13244da8c71134a2712092c07501aa17940e48945145e04944f642c9803e117c2428497092a0784198858e84d300bc139807501aa17944ff88fd0592292c22f848503c228e2105c0750f2a03044e185c3147105b606a827303920ab4159895b1336) (ReplayFast.packedGroup 6 0x16940598ce680b701cc0168483058a00d422880411d2219ec35186810e02346c0628d111c621a14076805b11be03a41b8405b9a22346c57a803509e214441b28b8304ea33dc4fb805b160903b60768d10818b2f9419783a309f50276186801b00e600b42418023006a010468c84511d2219ec3518e31058a04bc09a8d1100a633dc062809c80a7434c029829b1cde339a09ac8e101d22ca2097c035008234642288e910d0a182468a80390986339c06d805319ed03b61b683cf01d30ee42ee8d0e80db30c41b18c4e8047107c186801b004601cc016807b1a3208e46ee86fd0cf61a8c0748b750216011c16285b1059e369c0628ffd1ba20dd417e806d04f5008e186810b058a01cc01684510046395433d86a305ee34342d88cf7018a08e468840e982ae1fac09787ee8047042c02380ed03d616f416780e90046012c09a802b1d3504d6186801b066600ac066cf650f3e14aa025c0730075008e18681eb01ae011c09280ed01aa008c039802d0dfa19ec351830d058a04d406c84eb019a377c02584531ffa374c1ba82fd00da056a066c073005a1bf433d86a3061a0b1412e8d9f09e603341b08d9d06ea0bf403681ba826b1bf434087010d0a19243b08e97099231141a28c5c81db03b40f541218aa2148414c8248820f17840f085650d2d03ee43e80d514ae28dc2f2869681e7334c3aa811e81e31fbc130833c81df042c0d440a59396230c45f848b039a029206ec0dd142101a606a8a3914b20b2c43f4023804601a400a40dd90da283c16589f2817f02fc05580d3913a132444c40bf9086132442040b387da0ee425e40af8216058a04cc0990e261b34142885881333f0423e897a811318944cc408781823d8a02cc0bf0d65015e19281951a89012619681a2807f127c107403b814e01143e480a700760c34047403b86820cb405382f700760c3401f8fa7014d00fe1628003005a029c04080230132025c04a829d006a072433d8e31007e015c6c18dd71c0201248074057805a029c14e80350006072433d8e2f1b1e015c6bc821f0421015e0168003014e0a7401a81c90cf638c41628f13063a01261dc80431c5203541708e1300320dfc09081c5004e003a01fcd191a2e34346878ce71b1e3c4c0e982bf077218042788e2906e500ee18780a6805b029c18780ef014e01640438dc3007631340168d0b1b92076417b80351b8200fc0248d5300c209e2024c1d90b06089c1868d75006a106420e8dcc8077016407780a70006372c0168d0b05de00ec02b8227009235d202bc087014e03bc0018dcb1b8612740168d0b05de354c1fb864500ae214c07d863f038a3884718906714fa147a043c05901de029c0448d750006372c24f832d189a021c685803b005a0bbc1088e2f0c7e1d7c1fb8049893e021c1088e2f0dce195430380b301ca06142cf82b5054a0a8c024828c811341dc02cc0ef014e000c6e58d0b1b3602241968c4d00b2011c01a825b1d2e18fc71080d31a160cb462680031b96366c02c8047006a096c36e4059865a31340018dcb015e18fc717805907ee089c06e40599c4238bc1968c4d00b203763478d7480b3089c02c8d5281a735d41138d5307ee016653e8058815f366c0018dcb1a161d7c74b83f704b6019c17d8035061a027c11682c2811303bc6cd80a7005a342c1778dc3011231340578d7501a603c401f80dc81a7034c31f40f183c6096c06ec1d90069034e0778dc9014e000c6e5802d1396138427180dd093a0b0468582ef039e2d4471786d31d4213f427c823f0d3a182c067885e815f366c68582ef0b1206b401a8185007e036c12d822707ee041a044c0ef014e000c6e58dc3093a0b046cd802d1a160bbc6e481cf16a200ec04480f11aea03cc31f86470c8638c430386e920ce177405980af1d2a133c0608585038a034c27184e10a3e182c34e846f09f21b4a079cd0b0ebe089c1fb40f181de342c6cd80a70006372c01682ef1b92168474b825b006a08e406e8dc509fe195a06ec46f00b30bdc6e0402d82c2342c177870b03be01142c48099035a00d40c28059044e00b41fb822901e203cc6e28d9b04b60372097c229035d03be18180a7814e17b45f94039831e00e435340a7814e000c5fd40a7859a029c07781a1021e0012053c0a7176a04d45e940ef859a130409786b5044e130409780ef0ff504be5e98bf3025e2ed40538135821a13aa097cbd317e600d4077876104b62fbc08ec22d01ef03cc10e40ef89322f6c0548005073a00ac42c899908ca2652071c5871c8d02d625386d6814f2ed45f9803d08a23a4433d8e2f0d1e089c5f440a5869e2a442e485fe814706f41a9409d85ee3432048c12b0505023e05c813480ff12440d6406982160a82031c35f180d017609d81ca80a3189c0ed404984ee06e2014c5d1014900760e381c510c5005e0688531016a27440eb4003802e023c00b801b073a13040348343067e0cac185830d000603ac1f582a90466007408983b502b208745ed89970052012426984d1055e238c7c74049866a10242e5401d9396005c00180eb00360c34185839d0982081c10e8bda8007006c18682f3002e00ac19f832b07d60aa41a1801b00060acc0af831711de0bc4205400386760cfc19583eb0686014403480031e6e3b3c100808c80070cac034801b076e029c00d83b706560cfc03482a91f92)) (q (ReplayFast.packedGroup 6 0x4c15682af00a200540ed821d0006171c0c18059004604342e3805b03be06dc72782670cf6335c71083fb0d5a0e3c17c8d1680b70514192835b04ca08946714023830600d4192835b03f631dc16f83fb00460be46404059855a004c00a81db043a04344ad405380a605d404b8fa70009014e0028053055e0ab47258a63012a023414e852b0026076c00381bf0899014e1568005041606b4021404b81a6225441c8f211202054447a403f806e3a9a009c0131369008629b828f0041009e29b826d0aa2044c073856d006a122c2144021891615b2009c021002602ac433401390ce27e400986cb0c223f6c4f6401393f2008406a802b038e39d41ce800513da01cc4fe8f5d0576009c08380128043219c010892113da035401f80a9018227e42f281770566000c1f880ef0352012c18a808b03aa017c24284c913f2234c09183a508be27f2025c3d7033e0d2201fc0d5056627e40e68fdb057605e406e860b0c2612141ce86990df23c7418a8ab912ea3a9c3f489fc804327e40e6803f00960acc02989e913e22824508858702de03042ef8fdd07c21fcc362802104423ed2029c9f900a627cc1b389ee80a7136402c86f900a60efc505405993f217940e686cd08761032029c0c109b227e42f281cd0ce61be41df8fd309da1f2c3e789eb098e131415b816f0b163cbc71586a5044213e423680dd01461aac212855506fa09c429d404b93f2073401f8925123e248c48e816f056e242402586f90fd200ac4fe404b818224942f281cd0d9a184c0d9840f1ec61cbc08d839d02ca224201fc2ad055e249449187e1124d00ee2a1814a80730004053402d806212e419085a700ee04f2012c34d00a9003e7708f2902f63b62005c0091d22342c05d8dc080131a1433f86490dd200240728ded070a3462004c5f11b01001e181830d0016150400d85a90002001c69a8d23190e350c0118e4f0be62e0c0a48be505ee19ec00480d7082e13c46978d290d0e40f2003c303061a002c2a0801b0b5215fc003830d00020bdc0ed801b00ae0d6c0398025005a003c0e386cb0c2221f43978a36804b0c3417b813100e6250407d8763055a01f403d82150612136a007c35b1caa19fc37481db005a3e7c00780df0791003e0c2813109c6009423f83df02520dec3b1800f09120462016ce550cfa17ac34086b7005a320c64083ad09ee4182016c0ff0ca2192a003c30d001615040034023990e09946a1400b80020c3400d800b06720c0c19280230ac215946fc87611c86087c0ad82271b2d008e19280230406157c7218df480470c946f987611c86087c49882271b19002e000830d064a001e2bf89fc8003012c000800b00460c3400d830f00e600b437e867b1c5e00d401c8267000e018a01cc073005a1d840cd8e42800f032c01c841d000d00e662d81b11b061fbc10640078536120c86940018002012c039802d00161bf43428649004619ec717830f18b23a5c3478a0303623602000c0d5001601cc01680130916121c17b803b0002088c029806c8003002c00981f9090a01cc01686fd004600d434086b70cf61a1c22c830d058a1d8412d803f00020164003803900b6089c0dd405b861a04a202cc2271aa9001e758837701fa0b9400383788073089c6ab400180e600b4011803500161bf433f867b1c5e1a1430486490cf200e43b0825b0d021adc18682c5164635dc6b78001026203f4758836f1af500fe0118035001601cc016876104b61bf434286490cf219ec717806d18ba31141138507186e01642418251053600fa02cc023061a1072009c023006a002c039802d1c86096c1868b75043e13ac00d82f700a601b400983631aee0b546ce405380e6089c01d8054802701b45db82d51a99002e011803500e600b4020830d003634642288e910d0a1824005803b18360c3c68b82f71a1a004c289821500f601f433d8e2f0cfe0af401c8ce7044e335c7b3822b03a20184161871505da020412985e701b633da009c30f004600d4039802d001604ec020830d003634642288e910d021adc162817f0756008c01a8073005a002c09d8d1b0bf233dc18682c505ee34341bb81291a21002e039800b0076306a005c483002601cc0168023006a0c3400d8d19058a02a402d809d00b2002c0c280fd0c1e16ec05f88c4801701cc0168023006a0c3400d8d1900821144748867f0cf638bc3428609058a004c241805b013a144c01b8d170072339c33e85eb0c3e388457a8001044e014c1988cd719ee074423880db0202002c26282f7046a343411d81ec80b301cc0168023006a0c3400d8d1900821144748867f0cf638bc3428609058a004c241805b013a144c01b8d170072339c33e85eb15ea016400084c9044e0cc466b889908e2002e24683a50cb5000602084511d221a14304861f00e60de4000800b010a020c0808143027e030a02cc59f006e345c054848300e600b401a804108a23a4433e85eb0cf638c415e818501fa183c05f813500a6089c6888cf7113e272c66b84ff0916108201cc6e908a2010424f8e6f1d1e00e418c8221204e133c271818b00b2038a04ec0a9006a010468c84511d221a0435b8d1b013a339c3f78e6f0632170431580fd0a2e0eb204ec1db06aa41e202dc30d003601cc01682cd0152008c01a80411a32114474886810d821a14304809d1a36016c68a860f0072) (ReplayFast.packedGroup 6 0xed41cc815d01f20c2c17f800906523a6c158800b002e23dc1f7802513ae27543188434804b272c2f089c9086a271a00bc0031be2373462e8dd9004a064a005ce9b0006256c0be846717b6089c116822f002e04b2004c2f305fe0c2c013810b0b7a000c00783b507620e640ae813b00260e740278315005a167c0178f651eb6033401880a10012002c14a89cc8017272c4af885301162562004cb03014e002400582d31b9100be18582f3005a009c0018399009e042c2de83f2805b009c1da800f02ba042c09d83c7087e23dc1a340098012029a013c1130566003c01588f70a560c34185893b014e0a244ad401783d2005a012c6850c1200f411b4007861e001a007c02700ae003c0118041055e004c1e3802500a20152012c00f004e008c001802503621fba013c057001e0104157802707ea060401686e3005e08a43e8402f805a003c02b82af078e04ec011800300220c340d881170ffe1a6c084813d0b8e0892016c041001e015c157802707ea0f1c02c82090501009e0078057055e0f1c00983b5005e010418680271cd2076c009871d066a03540f8802d0b86017a013c00f055e008c0138041000600940d8882f009500960078057055e0f1c02d86e304520094009405b80260a9c01240338006086419e82650fdd003e015805d00b60ed40198013005e03542f280270006004418685bb001e144c008839d021a2664044809880bf0a2c4374033876a009c186805f1cd200ca02fc013008200442de8159020a3e3c319802580060164024802480bb009c1db405b81aa00bc02b83b500b6017443f839d015601a202ec041073a21444a881cd12321c6c49b405b80820e7406a84c900b621240e68ba5125d016e2648f330e7221ca02bc02700560eda017c02f0056295a017c0d5132a009c1ce8013148a0a5424585350ada1c4437a802f1465009e02083af0762009c139805b1096244c02b80750071016e1ce8041075e009c1d8827300ba016c4cb894d126609bc426405b80b6243449a8155108d016e4878a910d96184438d8087109d009e1d882730762070c1d78041073a016c030805f01aa2a44364870d00c6009c4bc406381aa055407a886e80bf017c06a406180222a0a02fc9990bca286c76a88fb1545016e1d8805b0082066202dc3b1075e0044541812111f21482020c2ad00b608ac17180130566017c25d81e700b60ab475b804100060694027405f855a016c10d805f0216045202fc2e300260acc00881db06d60f1c74d83af0ae209fc0c8405b861a016c0098041000600443ff87ef0212009410c869b04ca098c19e830505e6045c25c83fb0279016e01b80410566000c008830d021a1a6c08485a70d5a388436d82f30a5612e42a885ed1ffe04f2029c29f18c1013e17f8348807f000c32085a68077000c6558c7b04463032019c0591e6e136a016c0d5042621f2008c0130022089c001803300761fbc19e825704ca00b410c822d133900ee0098011044e000c01987ef067a095c132802d0432141c13b89d1045a0232016c0f1063e032a008c011005a011c002402d8022089c0018033005a00ec029850b007e013a029c033044e000c3f78013024a0d3201fcf651d36049454082da807700fc0a9803b009f07cc761877f00de0c6c12f4011844e00cc016801100a6013c092827d03e6109c0a9834b1dcd013e0298003006600b40278349076a3bfa029c003006600b4113805b009e0d2474d822f00a5016e116835880230044035835880970cd408140338682016c011804b091e00b4117822d048600cc0ce82b3016e02e421188ed02e100ce011899f061a0ad401585b50c2a1de42a68032809b087c12a82611929012e025805b006e1a440248005057208bc022858305da1a347b381ab0c52109c293404b85fe013434680050032012a02dc049045a03dc02cc1db0025015e44b8299129500ce73483b6805b0cac196802d044e1fbc19e80570d362eb4193813d000a0bcc25c82d10d0a180c019830b0945015e18682270fde00b419e830f0b4e0c9c581813d042e1a143248741012608b41178b930aca0524209837500e212e41bb8727026d00b601680671db60c3400c402d80260cac113832d006e169c3f78327027a00c4016807105e60dd40328b930aca104a016c13d0b4e1a6c35c86850c0600c419084b9005a0a5c81b401f80ce3b6c04f801e80a701243f7801300a603ac1a640538fde004c120834c80830cc40d380130092008c0ed872d00820164029800300ad0166196842280a7012400982b3034e010425a839d01aa02a417584c900d1010605b80b90046004c02481db00a604cc4b3822d002601240ed802305fe00d402980b9016e04cc4b3805904a2035c134804100560614541805b088a3a44342861f020204ec03c405b816e02e43c38023002601240ed82e300060cb41644059887210ac123870f05b1014e12684db046207a2024c0490281012e20880048093042c04d8e0a8047014c01182ad021d008e02982ad061a008c1858013002a0abc1e3866f00b200d4024805b03f6053c1498295050e035444a804b062622dc10e836906ae0ff202dc30b05fe10dc1fa8cbd199232145e382df16ea323c113823c80b3014c156830d00460abc185801500b2016c113821d0fa20d041cb405b878e10a202cc3c7021a10a2011c05305fe))) (q (q (ReplayFast.packedGroup 5 0xc3401783b11cd205f44e48e750d921c3401082b3001a256a010c9cb13b600844b240198056167c00c8005000224ec0be807b1ece04ac17a80230052070415a4019873a0024186802f078e39a447b817d003100be00a893b007201d40524021804226fa005c5650015006e712801a8017002c6a0402d80163462013c00b19c100760058c248037002c69640198016346a00bc00b1a6d003606a891b139a27144e4801d0161002e0058019002a04ec0098009001a009c01682f3001e02ec00d400b8016005c002800d8026002400640178016080c10280a6801b003401b8016805b009c006800b014e09845e0402784aa096c01a401b801a32941308d9c801b003400cc00b00090036006800b06160474265400d801e256a005c07300720c34005802b0036003401180190026266414589971dc225dc1ae810712f9008e0238124803700ac00980730072098412a830d00360c940068f67083a058c0be80cb007601fc02640178bd2280a006c0150017004c0068073061a00e4101825504c2002c1928037083a32a2005c00b001a0c0c00980730072080c0fa825500fa005c0928255006e353a00bc003045e089c18781471ae236b462480b51b75003620f801300e600341308038801b004c24180730072080c12a803703de0874654400b80e600e43e68045061a023c71d8017061e07d410181d90d5e0034714830d0036006413d8d670016087c4164017808a02b471d8042802b26544ad88a7001e00541d28016802b00ac4cc4007805e02ac0088003038a009c01182f7061e001c2648179036a014c61a4007802a001c4d580ab0062008e013801500e6001c05581c5030a008c0228fa70d5e02540168a2d14820adc0b480c10d56046c046402d8156033c30986f9002206141df84d703c9009e03980ab019e18347318015000e00440e28185147e0304013802d004601147d38a2b1e360f7c0f285d1064500b618781b5132d005603980070156071406781970c221b2c0168337097e003c0c2843705ee00540a6869f02ce000200ac18500fa00c400a86af019238a41f24031802205aa016c007030a00b403e80430b2a0ad2016c03700e602ac0038011030a392c0da8997086e1292003c02d0156061401782af000e004c024804701b206c47c7802501c100be0078004805b004401b800f000a02ac01681b5000616ec01582af005e3adc199402f806e003c5c9803f133100b600781850416003c00280130056003c0ec8f67060e0002013c0ab030a09ac3178a6c804b004c0088ee102560244082817b002a00ca00bc1f70025002e08f80f3040607d46a44009804e000c085800f1236) (ReplayFast.packedGroup 3 0xb8c770401792a20bd4510400d8012001c001800f0026001400a8001052600ac48282b31135002e0008004800703542cf8009001e000c00884c9001a001403d8017004e006c00580188037000c009810b015e0ab417a80cb024e092a00cc009001e001403e800100e6001c15a8595008626644a5893503fa0782006c0090992000c0088015006e09ea005c003005a00dc005400990c200ac00c8003002600240028001127605f400686310036007415787bd105900764ed829512c9006e4e58f67009200140398017003a0e0c34b80bd0bda0c3c22780d11606007c00d400d93ae0a544af4009805600644e5839d0012)) (q (ReplayFast.packedGroup 2 0x4c001802b000a266403e807b050e21c47b38ee1089e001e063856e800700040b68012800300240038003001e0044009800d0aa20014000828b052a005403d801705660abc48581111ecd005e00a852d05ea2462006c009000e000c007801100260034002800100f600ac4cc8287002e0acc157892b004a) (ReplayFast.packedGroup 1 0x12003c001800b0012003c000801100260a5c14582951072215c0028f671dc2113c03e807b000d000e004800f0016002400780010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26463 : (runProg 6 (evenMask 217) (s26463,get4 s26463 0) p26463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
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
  have u87 := (R (R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88) u120 120)
  have u96 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u120 120)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s26463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4648 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z984,(R (R Z5573 u90 90) u112 112),Z984,Z984⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6876,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7845,Z3357,Z3357⟩⟩,⟨⟨Z194,(R (R Z4894 u72 72) u112 112),Z194,Z194⟩,⟨(R (R Z1390 u92 92) u95 95),Z5890,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2635 113),(R Z7044 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3637⟩,⟨⟨(R Z481 u42 42),(R Z5053 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6216 u82 82),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2940 113),(R Z7222 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3847⟩,⟨⟨(R u79 Z660 79),(R Z5245 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2203,Z6600,Z2203,Z2203⟩,⟨Z3124,(R Z7431 u92 92),Z3124,Z3124⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4700 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1086,Z5652,Z1086,Z1086⟩,⟨(R u49 Z2521 49),(R Z6909 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3432⟩,⟨⟨(R u65 Z237 65),(R (R Z4923 u84 84) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1478 94),Z5992,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2712 49),(R Z7095 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3688⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1905 102),Z6292,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2991 u42 42),(R Z7252 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3878⟩,⟨⟨(R u94 Z714 94),(R Z5302 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2249,Z6692,Z2249,Z2249⟩,⟨Z3183,(R Z7573 u92 92),Z3183,Z3183⟩,(R (R Z4244 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4748 u72 72) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R (R Z5834 u103 103) u112 112),Z1259,Z1259⟩,⟨(R u113 Z2538 113),Z6943,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3489⟩,⟨⟨(R u15 Z309 15),(R (R Z4949 u86 86) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6064,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z7144,Z2753,Z2753⟩,Z3746⟩,⟨⟨Z573,(R (R Z5176 u42 42) u106 106),Z573,Z573⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6428,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3050 127),(R Z7290 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R Z5356 u42 42) u86 86) u106 106),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2303,Z6735,Z2303,Z2303⟩,⟨(R u63 Z3232 63),(R Z7643 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R (R Z4394 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4792 u42 42) u72 72) u86 86) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1302,(R Z5853 u112 112),Z1302,Z1302⟩,⟨(R u113 Z2572 113),Z7007,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3563⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5029 u42 42) u103 103) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1783,Z6140,Z1783,Z1783⟩,⟨Z2860,(R Z7186 u82 82),Z2860,Z2860⟩,Z3799⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5205 u84 84) u86 86) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z2107 u42 42),(R Z6488 u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R Z7342 u92 92),Z3087,Z3087⟩,Z4100⟩,⟨⟨Z888,(R (R Z5517 u90 90) u112 112),Z888,Z888⟩,⟨Z2351,(R Z6767 u92 92),Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R Z7678 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4652 u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z995 u24 24),(R (R Z5578 u90 90) u120 120),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2476 u40 40),(R Z6884 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3380,Z7852,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4899 u72 72) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1397,Z5922,Z1397,Z1397⟩,⟨Z2660,(R Z7051 u82 82),Z2660,Z2660⟩,Z3645⟩,⟨⟨(R Z485 u42 42),(R (R Z5059 u84 84) u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u100 Z1860 100),(R Z6232 u82 82),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2952 113),(R Z7226 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3858⟩,⟨⟨Z680,(R (R Z5255 u84 84) u120 120),Z680,Z680⟩,⟨Z2214,Z6620,Z2214,Z2214⟩,⟨(R u63 Z3138 63),Z7459,(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4718 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R (R Z5692 u42 42) u106 106),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨(R u113 Z2526 113),(R Z6914 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3451⟩,⟨⟨Z247,(R Z4931 u84 84),Z247,Z247⟩,⟨(R u94 Z1482 94),Z6012,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2719 49),Z7104,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩,⟨⟨(R u79 Z543 79),(R (R Z5120 u42 42) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6316,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z3013 u90 90),(R Z7262 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3882⟩,⟨⟨(R Z719 u80 80),(R (R Z5308 u84 84) u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6708,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3199 u30 30),(R Z7577 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4268 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1280,(R (R Z5841 u42 42) u106 106),Z1280,Z1280⟩,⟨(R u49 Z2543 49),Z6968,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3496⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4971 u90 90) u103 103),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6084,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,Z7167,Z2768,Z2768⟩,Z3760⟩,⟨⟨Z581,(R (R Z5187 u112 112) u120 120),Z581,Z581⟩,⟨(R u102 Z1975 102),Z6444,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3061 127),Z7304,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4050⟩,⟨⟨(R u15 Z763 15),(R (R (R (R Z5399 u42 42) u86 86) u106 106) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2317,Z6746,Z2317,Z2317⟩,⟨(R u63 Z3241 63),(R Z7649 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4412 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4820 u72 72) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1310 u30 30),(R Z5859 u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2594,Z7030,Z2594,Z2594⟩,Z3575⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1817 u103 103),Z6160,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7192 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3813⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5227 u84 84) u90 90) u103 103),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2128,Z6548,Z2128,Z2128⟩,⟨Z3093,Z7392,Z3093,Z3093⟩,Z4120⟩,⟨⟨(R Z940 u23 23),(R (R Z5529 u90 90) u120 120),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6781 u92 92),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3318,(R Z7682 u92 92),Z3318,Z3318⟩,(R Z4498 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u23 23),(R (R Z5585 u90 90) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u49 Z2509 49),Z6891,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3395⟩,⟨⟨(R u1 Z212 1),(R Z4907 u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1404,Z5942,Z1404,Z1404⟩,⟨(R Z2671 u36 36),Z7065,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3661⟩,⟨⟨(R Z507 u106 106),(R Z5067 u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u100 Z1864 100),Z6256,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2958 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3862⟩,⟨⟨(R Z692 u30 30),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2225,Z6660,Z2225,Z2225⟩,⟨(R u127 Z3153 127),Z7484,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4198 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4733 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1165 87) 88),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨(R u113 Z2530 113),(R Z6920 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3458⟩,⟨⟨(R Z271 u38 38),(R Z4935 u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u94 Z1536 94),Z6028,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2732 113),(R Z7109 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3722⟩,⟨⟨(R u79 Z551 79),(R Z5166 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1956 102),Z6336,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7281 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3886⟩,⟨⟨(R u15 Z735 15),(R (R Z5327 u86 86) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z2277 100),Z6715,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3208,Z7604,Z3208,Z3208⟩,(R Z4296 u86 86)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4767 u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1286 u90 90),(R (R Z5845 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2547 49),(R Z6974 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3512⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4976 u90 90) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6100,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u102 Z2787 102),Z7172,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3764⟩,⟨⟨Z588,Z5192,Z588,Z588⟩,⟨(R Z2001 u40 40),(R Z6453 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,Z7331,Z3071,Z3071⟩,(R Z4060 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5404 u86 86) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2339,(R Z6751 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z7658 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4836 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,(R Z5867 u120 120),Z1357,Z1357⟩,⟨(R u49 Z2598 49),Z7034,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3593⟩,⟨⟨(R u65 Z447 65),(R Z5043 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u100 Z1848 100),(R Z6176 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2912,(R Z7198 u82 82),Z2912,Z2912⟩,Z3826⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2134 u106 106),Z6564,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,Z7420,Z3100,Z3100⟩,(R Z4136 u90 90)⟩,⟨⟨(R u87 Z961 87),(R (R (R Z5563 u90 90) u103 103) u120 120),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u102 Z2383 102),Z6817,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3325,(R Z7687 u92 92),Z3325,Z3325⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4678 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1065 87),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u49 Z2516 49),(R Z6904 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3413⟩,⟨⟨(R u65 Z226 65),(R Z4918 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1414,Z5968,Z1414,Z1414⟩,⟨(R (R Z2695 u84 84) u120 120),Z7077,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3680⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5072 u84 84),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1886,Z6276,Z1886,Z1886⟩,⟨(R Z2986 u42 42),(R (R Z7236 u82 82) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3873⟩,⟨⟨Z702,(R (R (R Z5296 u42 42) u84 84) u106 106),Z702,Z702⟩,⟨Z2240,Z6676,Z2240,Z2240⟩,⟨(R u127 Z3165 127),Z7488,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R (R Z4226 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1236,(R (R (R Z5822 u42 42) u103 103) u106 106),Z1236,Z1236⟩,⟨(R u113 Z2534 113),Z6936,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3464⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4945 u42 42) u86 86) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6044,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),(R Z7116 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733⟩,⟨⟨Z562,(R (R Z5172 u42 42) u106 106),Z562,Z562⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6404 u92 92),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z3037 63),(R Z7286 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5337 u86 86) u90 90) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2295,Z6728,Z2295,Z2295⟩,⟨(R u94 Z3221 94),Z7626,(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z4777 u42 42) u72 72) u84 84) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1292,(R (R (R Z5849 u42 42) u106 106) u112 112),Z1292,Z1292⟩,⟨(R u49 Z2551 49),(R Z6979 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3528⟩,⟨⟨(R u1 Z408 1),(R Z4987 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6120,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u63 Z2814 63),(R Z7178 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3774⟩,⟨⟨Z595,(R (R (R Z5200 u84 84) u86 86) u103 103),Z595,Z595⟩,⟨Z2096,(R Z6472 u92 92),Z2096,Z2096⟩,⟨Z3082,(R Z7338 u92 92),Z3082,Z3082⟩,(R Z4092 u103 103)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5415 u86 86) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2344,(R Z6760 u82 82),Z2344,Z2344⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7666 u92 92),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,(R (R Z4442 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1382,(R Z5872 u120 120),Z1382,Z1382⟩,⟨(R u113 Z2623 113),(R Z7038 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3620⟩,⟨⟨Z459,Z5049,Z459,Z459⟩,⟨(R u100 Z1852 100),(R Z6196 u82 82),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2927 49),(R Z7217 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3831⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2192,Z6584,Z2192,Z2192⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7426 u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4158 u103 103)⟩,⟨⟨Z974,(R (R (R (R Z5568 u42 42) u90 90) u106 106) u112 112),Z974,Z974⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6826 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,Z7767,Z3351,Z3351⟩,(R (R Z4634 u103 103) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4649 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,(R (R Z5574 u90 90) u120 120),Z985,Z985⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6878,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,Z7846,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z195 1),(R Z4896 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5902,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2636 113),(R Z7048 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩,⟨⟨(R Z482 u42 42),(R Z5054 u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6220 u82 82),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2943 113),(R Z7223 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3848⟩,⟨⟨Z669,(R Z5246 u84 84),Z669,Z669⟩,⟨Z2204,Z6608,Z2204,Z2204⟩,⟨(R u63 Z3125 63),(R Z7432 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4710 u112 112) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5688 u42 42) u106 106),Z1095,Z1095⟩,⟨(R u49 Z2522 49),(R Z6911 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3434⟩,⟨⟨(R u65 Z238 65),(R Z4924 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1479 94),Z5996,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2713 49),Z7097,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3697⟩,⟨⟨(R u15 Z525 15),(R Z5110 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u102 Z1906 102),(R Z6301 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2992,(R Z7254 u82 82),Z2992,Z2992⟩,Z3879⟩,⟨⟨Z715,(R Z5305 u84 84),Z715,Z715⟩,⟨Z2252,Z6696,Z2252,Z2252⟩,⟨Z3189,(R Z7574 u92 92),Z3189,Z3189⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4750 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1260,(R (R Z5838 u42 42) u106 106),Z1260,Z1260⟩,⟨(R u113 Z2540 113),Z6945,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3491⟩,⟨⟨(R u15 Z315 15),(R Z4950 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6068,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2755,Z7164,Z2755,Z2755⟩,Z3756⟩,⟨⟨Z578,(R (R Z5177 u42 42) u106 106),Z578,Z578⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6432,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3051 127),(R Z7291 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u15 Z759 15),(R (R (R (R Z5390 u42 42) u86 86) u103 103) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2304,(R Z6736 u92 92),Z2304,Z2304⟩,⟨(R u63 Z3234 63),(R Z7644 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R (R Z4396 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4795 u72 72) u86 86) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1303,(R Z5854 u120 120),Z1303,Z1303⟩,⟨(R u113 Z2573 113),Z7027,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3564⟩,⟨⟨(R u1 Z424 1),(R (R Z5036 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1788 u36 36),Z6148,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2870,(R Z7187 u82 82),Z2870,Z2870⟩,Z3800⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5206 u84 84) u86 86),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z2108 u42 42),(R Z6492 u92 92),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3088,Z7357,Z3088,Z3088⟩,(R Z4106 u112 112)⟩,⟨⟨Z889,(R (R Z5518 u90 90) u120 120),Z889,Z889⟩,⟨Z2352,Z6774,Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R Z7679 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4653 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5580 u90 90),Z1023,Z1023⟩,⟨Z2477,Z6886,Z2477,Z2477⟩,Z3392⟩,⟨⟨(R u1 Z206 1),(R (R Z4900 u72 72) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1398,Z5930,Z1398,Z1398⟩,⟨Z2665,(R Z7052 u82 82),Z2665,Z2665⟩,Z3647⟩,⟨⟨Z486,(R Z5060 u84 84),Z486,Z486⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6236,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2953 113),(R (R Z7228 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3859⟩,⟨⟨Z682,(R Z5256 u84 84),Z682,Z682⟩,⟨Z2217,Z6624,Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z7479,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4720 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R (R Z5702 u112 112) u120 120),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨(R u113 Z2527 113),(R Z6915 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩,⟨⟨Z261,(R Z4932 u84 84),Z261,Z261⟩,⟨(R Z1499 u95 95),Z6016,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2724,Z7105,Z2724,Z2724⟩,Z3706⟩,⟨⟨(R u79 Z544 79),Z5125,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6320,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7263 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3883⟩,⟨⟨(R u15 Z728 15),(R (R Z5309 u84 84) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6712,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3200 u30 30),Z7592,(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R (R Z4284 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4764 u72 72) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1282 u90 90),(R (R Z5842 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2544 49),Z6970,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨Z354,(R (R (R Z4972 u42 42) u90 90) u106 106),Z354,Z354⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6088,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),Z7168,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3761⟩,⟨⟨Z585,(R Z5188 u112 112),Z585,Z585⟩,⟨Z1989,Z6445,Z1989,Z1989⟩,⟨(R u127 Z3062 127),Z7305,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4052⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z5400 u42 42) u86 86) u106 106) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2318,Z6747,Z2318,Z2318⟩,⟨(R u63 Z3245 63),(R Z7650 u92 92),(R u63 Z3245 63),(R u63 Z3245 63)⟩,(R Z4417 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4822 u72 72) u90 90) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1311 u30 30),Z5862,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2595 49),Z7031,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3578⟩,⟨⟨(R u65 Z440 65),(R (R Z5040 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6164,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7193 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3816⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2130 u106 106),Z6552,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3094,Z7395,Z3094,Z3094⟩,(R Z4124 u84 84)⟩,⟨⟨Z941,(R Z5531 u90 90),Z941,Z941⟩,⟨(R (R Z2370 u38 38) u42 42),Z6788,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3320,(R Z7684 u92 92),Z3320,Z3320⟩,(R Z4500 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4665 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1048,(R (R Z5591 u42 42) u106 106),Z1048,Z1048⟩,⟨(R u49 Z2511 49),Z6899,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3397⟩,⟨⟨(R u1 Z213 1),(R (R Z4914 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1408,Z5956,Z1408,Z1408⟩,⟨(R Z2673 u36 36),Z7067,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3665⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5069 u84 84) u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u100 Z1868 100),Z6260,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2965,(R (R Z7233 u82 82) u92 92),Z2965,Z2965⟩,Z3863⟩,⟨⟨Z693,(R (R (R Z5293 u42 42) u84 84) u106 106),Z693,Z693⟩,⟨Z2236,Z6664,Z2236,Z2236⟩,⟨(R u127 Z3162 127),Z7485,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4200 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4735 u72 72) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1174 87),(R (R (R (R Z5819 u42 42) u103 103) u106 106) u112 112),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u113 Z2531 113),Z6929,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3460⟩,⟨⟨(R Z272 u38 38),(R Z4936 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6032,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2733 113),(R Z7110 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3724⟩,⟨⟨(R u79 Z555 79),(R (R Z5169 u103 103) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1958 102),Z6340,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3018,(R Z7283 u82 82),Z3018,Z3018⟩,(R Z3910 u86 86)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5332 u86 86) u90 90) u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2278,Z6716,Z2278,Z2278⟩,⟨Z3209,Z7611,Z3209,Z3209⟩,(R (R Z4298 u86 86) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4768 u72 72) u84 84) u86 86),Z88,Z88⟩,⟨Z1287,(R (R Z5846 u42 42) u106 106),Z1287,Z1287⟩,⟨(R u49 Z2548 49),(R Z6976 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3517⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4978 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6104 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),(R Z7173 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3765⟩,⟨⟨Z590,(R (R (R Z5194 u84 84) u86 86) u90 90),Z590,Z590⟩,⟨(R Z2002 u40 40),(R Z6456 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3073,(R Z7333 u92 92),Z3073,Z3073⟩,(R Z4066 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5406 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2340,(R (R Z6752 u82 82) u92 92),Z2340,Z2340⟩,⟨(R u127 Z3255 127),(R Z7659 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4424⟩⟩,⟨⟨⟨Z141,(R (R (R Z4842 u42 42) u72 72) u106 106),Z141,Z141⟩,⟨Z1364,Z5868,Z1364,Z1364⟩,⟨(R u49 Z2610 49),Z7035,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨(R u65 Z449 65),Z5046,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6184 u82 82),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2920 49),(R Z7199 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3827⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5232 u84 84) u90 90) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2135,Z6568,Z2135,Z2135⟩,⟨Z3105,Z7422,Z3105,Z3105⟩,Z4138⟩,⟨⟨(R Z967 u84 84),(R (R Z5565 u90 90) u103 103),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z2394 102),(R Z6819 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3326,Z7760,Z3326,Z3326⟩,(R (R (R Z4621 u42 42) u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1074 u86 86),(R (R Z5636 u42 42) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u49 Z2517 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3417⟩,⟨⟨(R u65 Z227 65),Z4919,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1447,Z5972,Z1447,Z1447⟩,⟨Z2700,Z7078,Z2700,Z2700⟩,Z3682⟩,⟨⟨Z512,(R (R (R Z5081 u42 42) u86 86) u106 106),Z512,Z512⟩,⟨(R Z1893 u38 38),Z6280,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2988 u42 42),(R (R Z7237 u82 82) u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3874⟩,⟨⟨(R u94 Z703 94),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z7568 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4228 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4745 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1239,(R (R Z5824 u103 103) u112 112),Z1239,Z1239⟩,⟨(R u113 Z2535 113),Z6937,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3465⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4946 u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1659,Z6052,Z1659,Z1659⟩,⟨(R u113 Z2744 113),(R Z7117 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩,⟨⟨Z565,(R (R Z5173 u42 42) u106 106),Z565,Z565⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6412,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3042,(R Z7287 u82 82),Z3042,Z3042⟩,(R Z3998 u72 72)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5345 u42 42) u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2300,Z6729,Z2300,Z2300⟩,⟨(R u94 Z3222 94),Z7630,(R u94 Z3222 94),(R u94 Z3222 94)⟩,(R Z4312 u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4780 u72 72) u84 84) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1296,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1296,Z1296⟩,⟨(R u113 Z2568 113),(R Z6980 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3553⟩,⟨⟨(R u1 Z414 1),(R Z4988 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6124 u92 92),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 Z2820 63),(R Z7183 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3793⟩,⟨⟨Z600,(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),Z600,Z600⟩,⟨Z2099,(R Z6476 u92 92),Z2099,Z2099⟩,⟨Z3084,(R Z7339 u92 92),Z3084,Z3084⟩,(R (R Z4094 u42 42) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5417 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2345,(R Z6761 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R Z7673 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4444 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1383,Z5874,Z1383,Z1383⟩,⟨(R u113 Z2624 113),(R Z7040 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩,⟨⟨Z462,Z5050,Z462,Z462⟩,⟨(R u100 Z1853 100),(R Z6200 u82 82),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2929 49),(R Z7218 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3832⟩,⟨⟨(R u79 Z657 79),(R Z5241 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2193,Z6588,Z2193,Z2193⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7428 u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4161 u42 42) u106 106)⟩,⟨⟨Z978,(R (R (R (R Z5569 u42 42) u90 90) u106 106) u120 120),Z978,Z978⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6827 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,Z7768,Z3352,Z3352⟩,(R (R Z4636 u103 103) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4650 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,(R Z5576 u90 90),Z986,Z986⟩,⟨Z2470,Z6880,Z2470,Z2470⟩,⟨Z3375,Z7848,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z199 1),(R Z4897 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1393 u95 95),Z5914,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2647,(R Z7049 u82 82),Z2647,Z2647⟩,Z3641⟩,⟨⟨(R Z483 u42 42),Z5056,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u100 Z1858 100),(R Z6224 u82 82),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2946 113),(R Z7224 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩,⟨⟨Z671,(R (R (R Z5251 u42 42) u84 84) u106 106),Z671,Z671⟩,⟨Z2210,Z6612,Z2210,Z2210⟩,⟨(R u63 Z3127 63),(R Z7433 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4712 u112 112) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R Z5689 u42 42) u106 106) u112 112),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u49 Z2524 49),(R Z6912 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨(R u65 Z239 65),(R Z4925 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1480 94),Z6000,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2717 49),Z7098,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3699⟩,⟨⟨(R u15 Z531 15),(R (R Z5112 u90 90) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1923 u103 103),(R Z6304 u92 92),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3002,(R Z7255 u82 82),Z3002,Z3002⟩,Z3880⟩,⟨⟨(R u94 Z716 94),(R Z5306 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2261,Z6700,Z2261,Z2261⟩,⟨Z3194,(R Z7575 u92 92),Z3194,Z3194⟩,(R (R Z4260 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4751 u72 72) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1274,(R (R (R Z5839 u42 42) u106 106) u112 112),Z1274,Z1274⟩,⟨Z2541,(R Z6959 u92 92),Z2541,Z2541⟩,Z3493⟩,⟨⟨(R u15 Z318 15),(R Z4951 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6072,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2757,Z7165,Z2757,Z2757⟩,Z3758⟩,⟨⟨Z579,(R Z5184 u120 120),Z579,Z579⟩,⟨(R u102 Z1967 102),Z6436,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3056 127),(R Z7292 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4042 u72 72)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2312,Z6743,Z2312,Z2312⟩,⟨(R u63 Z3238 63),(R Z7646 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4406 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4813 u72 72) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,Z5855,Z1304,Z1304⟩,⟨(R u113 Z2575 113),Z7028,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3566⟩,⟨⟨(R u1 Z426 1),(R (R Z5037 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1789 u36 36),Z6152,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2880 u40 40),(R Z7189 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3808⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5207 u84 84) u86 86),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z2121,Z6536,Z2121,Z2121⟩,⟨Z3091,Z7359,Z3091,Z3091⟩,(R Z4112 u120 120)⟩,⟨⟨Z917,(R Z5520 u90 90),Z917,Z917⟩,⟨Z2358,Z6776,Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R Z7680 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4482 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4657 u42 42) u106 106) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1044 u23 23),(R (R (R Z5581 u90 90) u112 112) u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2478 u40 40),Z6888,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3393⟩,⟨⟨(R u1 Z207 1),(R Z4903 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1402,Z5934,Z1402,Z1402⟩,⟨(R Z2668 u36 36),(R Z7056 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3649⟩,⟨⟨Z496,(R (R Z5065 u84 84) u103 103),Z496,Z496⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6244,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2955 113),(R (R Z7229 u82 82) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩,⟨⟨Z686,(R (R (R (R Z5285 u42 42) u84 84) u103 103) u106 106),Z686,Z686⟩,⟨Z2218,Z6628,Z2218,Z2218⟩,⟨(R u127 Z3151 127),Z7480,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4728 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1161 87) 88),(R Z5704 u112 112),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨(R u113 Z2528 113),(R Z6916 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3455⟩,⟨⟨(R Z269 u38 38),(R (R Z4933 u84 84) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z6020,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2727 113),Z7106,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3716⟩,⟨⟨(R u79 Z545 79),(R (R Z5131 u42 42) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6328,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7267 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3884⟩,⟨⟨(R u15 Z731 15),(R (R Z5310 u84 84) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6713,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R Z3201 u30 30),Z7594,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R (R (R Z4286 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4765 u72 72) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z5843 u42 42) u106 106) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2545 49),(R Z6972 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3505⟩,⟨⟨Z364,(R Z4974 u90 90),Z364,Z364⟩,⟨Z1712,Z6092,Z1712,Z1712⟩,⟨(R Z2776 u38 38),Z7170,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3762⟩,⟨⟨Z586,(R Z5190 u120 120),Z586,Z586⟩,⟨Z1990,Z6447,Z1990,Z1990⟩,⟨(R u127 Z3063 127),(R Z7320 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4056 u84 84)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2319,(R Z6748 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R Z7651 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4418 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4825 u72 72) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R (R Z5863 u112 112) u120 120),Z1341,Z1341⟩,⟨(R u49 Z2596 49),Z7032,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3589⟩,⟨⟨(R u65 Z441 65),(R (R Z5041 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u100 Z1846 100),Z6168,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7196 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3817⟩,⟨⟨(R u15 Z633 15),(R (R Z5229 u84 84) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z2131 u106 106),Z6556,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3096,Z7396,Z3096,Z3096⟩,(R Z4128 u86 86)⟩,⟨⟨(R Z943 u23 23),(R (R (R (R Z5559 u42 42) u90 90) u103 103) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6791,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3322,(R Z7685 u92 92),Z3322,Z3322⟩,(R Z4504 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4668 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1063 87),(R (R Z5633 u42 42) u106 106),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u49 Z2514 49),Z6900,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3399⟩,⟨⟨(R u65 Z221 65),Z4916,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,Z5960,Z1409,Z1409⟩,⟨(R u100 Z2681 100),Z7069,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3666⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5070 u84 84) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1871,Z6264,Z1871,Z1871⟩,⟨Z2972,(R (R Z7234 u82 82) u92 92),Z2972,Z2972⟩,Z3866⟩,⟨⟨(R Z694 u30 30),(R (R (R (R Z5294 u42 42) u84 84) u106 106) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2237,Z6668,Z2237,Z2237⟩,⟨(R u127 Z3163 127),Z7486,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4737 u72 72) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R (R (R Z5820 u42 42) u103 103) u106 106) u120 120),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u113 Z2532 113),Z6930,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3462⟩,⟨⟨(R Z273 u38 38),(R (R Z4938 u86 86) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z6036 u82 82),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2738 113),(R Z7113 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3726⟩,⟨⟨(R u79 Z556 79),(R Z5170 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1959 102),Z6344,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3024 63),(R Z7284 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5333 u42 42) u86 86) u90 90) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z2288 100),(R Z6719 u92 92),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u94 Z3210 94),Z7618,(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R (R Z4300 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4770 u72 72) u84 84) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1290,(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),Z1290,Z1290⟩,⟨(R u49 Z2549 49),(R Z6977 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4984 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6108,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7175 u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3771⟩,⟨⟨Z591,(R (R Z5195 u84 84) u86 86),Z591,Z591⟩,⟨Z2083,(R Z6460 u92 92),Z2083,Z2083⟩,⟨Z3079,(R Z7334 u92 92),Z3079,Z3079⟩,(R Z4068 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5410 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2342,(R Z6754 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R Z7662 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4883 u42 42) u72 72) u106 106),Z158,Z158⟩,⟨Z1366,(R (R Z5870 u112 112) u120 120),Z1366,Z1366⟩,⟨(R u113 Z2621 113),Z7036,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3596⟩,⟨⟨(R u65 Z450 65),(R Z5047 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z6185 u82 82) u92 92),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2921 49),(R Z7201 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩,⟨⟨(R u79 Z647 79),(R (R Z5234 u84 84) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,⟨Z3111,(R Z7424 u92 92),Z3111,Z3111⟩,Z4140⟩,⟨⟨Z972,(R (R (R Z5566 u42 42) u90 90) u106 106),Z972,Z972⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6824 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3327,Z7762,Z3327,Z3327⟩,(R (R (R Z4622 u42 42) u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4695 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5637 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u49 Z2518 49),(R Z6907 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3418⟩,⟨⟨(R u65 Z232 65),Z4920,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1470 u30 30),Z5980,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2706 49),Z7080,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩,⟨⟨(R u15 Z518 15),(R Z5103 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1894 u38 38),Z6284,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2989 u42 42),(R Z7248 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3875⟩,⟨⟨(R u94 Z705 94),(R Z5298 u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2242,Z6684,Z2242,Z2242⟩,⟨Z3175,(R Z7569 u92 92),Z3175,Z3175⟩,(R (R Z4238 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4746 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1241,(R (R Z5828 u103 103) u112 112),Z1241,Z1241⟩,⟨(R u113 Z2536 113),Z6941,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3467⟩,⟨⟨Z300,(R Z4947 u86 86),Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6053 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),Z7133,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3737⟩,⟨⟨Z567,(R (R (R Z5174 u42 42) u106 106) u112 112),Z567,Z567⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6416,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z3045 127),(R Z7288 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u79 Z753 79),(R Z5350 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2301,(R Z6731 u82 82),Z2301,Z2301⟩,⟨(R u94 Z3223 94),Z7631,(R u94 Z3223 94),(R u94 Z3223 94)⟩,(R (R Z4390 u90 90) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4782 u72 72) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1297,(R (R (R Z5851 u42 42) u106 106) u120 120),Z1297,Z1297⟩,⟨(R u113 Z2569 113),(R Z6981 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3560⟩,⟨⟨(R u1 Z415 1),Z4990,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1765,Z6132,Z1765,Z1765⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7184 u82 82),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3794⟩,⟨⟨Z606,(R (R Z5202 u84 84) u86 86),Z606,Z606⟩,⟨Z2102,(R Z6480 u92 92),Z2102,Z2102⟩,⟨Z3085,(R Z7340 u92 92),Z3085,Z3085⟩,(R (R Z4096 u42 42) u106 106)⟩,⟨⟨Z875,(R (R (R Z5514 u42 42) u90 90) u106 106),Z875,Z875⟩,⟨Z2347,(R Z6762 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z7676 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5882,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2632 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩,⟨⟨Z471,(R (R Z5051 u112 112) u120 120),Z471,Z471⟩,⟨(R u100 Z1854 100),(R Z6204 u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2930 49),(R Z7219 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3842⟩,⟨⟨(R u79 Z658 79),(R (R Z5243 u84 84) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2197,Z6592,Z2197,Z2197⟩,⟨(R (R Z3122 u92 92) u128 128),(R Z7429 u92 92),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩,(R (R Z4164 u42 42) u106 106)⟩,⟨⟨Z979,(R (R (R Z5570 u42 42) u90 90) u106 106),Z979,Z979⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6828 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3353,Z7793,Z3353,Z3353⟩,(R (R Z4640 u103 103) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4651 u42 42) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R (R Z5577 u90 90) u112 112),Z990,Z990⟩,⟨(R Z2475 u40 40),Z6883,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3378,Z7850,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1396,Z5918,Z1396,Z1396⟩,⟨Z2654,(R Z7050 u82 82),Z2654,Z2654⟩,Z3642⟩,⟨⟨(R Z484 u42 42),(R (R Z5057 u84 84) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u100 Z1859 100),(R Z6228 u82 82),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2947 113),(R Z7225 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3855⟩,⟨⟨Z678,(R Z5253 u84 84),Z678,Z678⟩,⟨Z2212,Z6616,Z2212,Z2212⟩,⟨(R u63 Z3128 63),Z7451,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4714 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R u113 Z2525 113),(R Z6913 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3439⟩,⟨⟨Z244,(R (R (R Z4930 u42 42) u84 84) u106 106),Z244,Z244⟩,⟨(R u94 Z1481 94),Z6008,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2718 49),Z7102,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3701⟩,⟨⟨(R u79 Z539 79),(R Z5114 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6312,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z3012 u106 106),(R Z7256 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3881⟩,⟨⟨(R u94 Z717 94),(R (R (R Z5307 u84 84) u112 112) u120 120),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6704,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3198,(R Z7576 u92 92),Z3198,Z3198⟩,(R Z4264 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4760 u72 72) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1277,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1277,Z1277⟩,⟨(R u49 Z2542 49),Z6967,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3495⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4966 u90 90),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6080,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2766,Z7166,Z2766,Z2766⟩,Z3759⟩,⟨⟨Z580,Z5185,Z580,Z580⟩,⟨(R u102 Z1968 102),Z6440,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3057 127),(R Z7295 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5398 u42 42) u86 86) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2313,Z6744,Z2313,Z2313⟩,⟨(R u63 Z3240 63),(R Z7647 u92 92),(R u63 Z3240 63),(R u63 Z3240 63)⟩,(R (R Z4408 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1308,(R Z5858 u112 112),Z1308,Z1308⟩,⟨(R Z2593 u82 82),Z7029,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3572⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5038 u42 42) u106 106) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u100 Z1799 100),Z6156,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2881 u24 24),(R (R Z7190 u82 82) u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3810⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5222 u84 84) u90 90),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z2122,Z6540,Z2122,Z2122⟩,⟨Z3092,Z7389,Z3092,Z3092⟩,Z4114⟩,⟨⟨(R Z939 u23 23),(R (R (R Z5525 u42 42) u90 90) u106 106),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2364,Z6777,Z2364,Z2364⟩,⟨Z3317,(R Z7681 u92 92),Z3317,Z3317⟩,(R Z4484 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1045 u23 23),(R (R Z5583 u90 90) u112 112),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R Z2479 u40 40),(R Z6889 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3394⟩,⟨⟨(R u1 Z211 1),(R Z4904 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1403,Z5938,Z1403,Z1403⟩,⟨(R Z2670 u36 36),Z7064,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3651⟩,⟨⟨(R Z506 u90 90),(R (R (R Z5066 u42 42) u84 84) u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6248 u92 92),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2956 113),(R (R Z7230 u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩,⟨⟨Z689,(R (R Z5290 u84 84) u103 103),Z689,Z689⟩,⟨Z2219,Z6656,Z2219,Z2219⟩,⟨(R u127 Z3152 127),Z7481,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4192 u84 84) u86 86)⟩⟩,⟨⟨⟨Z35,Z4730,Z35,Z35⟩,⟨(R u88 (R u87 Z1162 87) 88),(R (R (R Z5817 u42 42) u103 103) u106 106),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R u113 Z2529 113),Z6917,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3456⟩,⟨⟨(R Z270 u38 38),(R (R Z4934 u84 84) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6024,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2731 113),(R Z7108 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3719⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5165 u42 42) u103 103) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1955 102),Z6332,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7280 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3885⟩,⟨⟨(R u15 Z732 15),(R Z5312 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z2276 100),(R Z6714 u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3203 u30 30),Z7596,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R (R (R Z4288 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4766 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5844 u42 42) u106 106) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2546 49),(R Z6973 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3506⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4975 u90 90) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6096,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2778 u38 38),Z7171,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3763⟩,⟨⟨Z587,(R Z5191 u120 120),Z587,Z587⟩,⟨(R Z1999 u40 40),Z6448,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3068,Z7329,Z3068,Z3068⟩,(R Z4058 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5402 u42 42) u86 86) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2326,(R Z6749 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R Z7655 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4419 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z5864 u112 112),Z1343,Z1343⟩,⟨(R u49 Z2597 49),Z7033,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3591⟩,⟨⟨(R u65 Z446 65),Z5042,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u100 Z1847 100),(R Z6172 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7197 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3823⟩,⟨⟨(R u15 Z634 15),(R (R Z5230 u84 84) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2133 u106 106),Z6560,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3099,(R Z7411 u92 92),Z3099,Z3099⟩,(R Z4134 u90 90)⟩,⟨⟨(R u87 Z960 87),(R (R Z5561 u90 90) u103 103),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u102 Z2382 102),(R Z6806 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3324,(R Z7686 u92 92),Z3324,Z3324⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4672 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1064 87),(R (R (R Z5634 u42 42) u106 106) u112 112),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u49 Z2515 49),(R Z6901 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3412⟩,⟨⟨(R u65 Z225 65),(R Z4917 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1410,(R Z5964 u82 82),Z1410,Z1410⟩,⟨(R u100 Z2687 100),(R Z7070 u92 92),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3668⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5071 u84 84),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1885,Z6272,Z1885,Z1885⟩,⟨Z2978,(R (R Z7235 u82 82) u92 92),Z2978,Z2978⟩,Z3868⟩,⟨⟨(R Z695 u30 30),(R (R (R (R Z5295 u42 42) u84 84) u106 106) u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2238,Z6672,Z2238,Z2238⟩,⟨(R u127 Z3164 127),Z7487,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4224 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4738 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R (R (R Z5821 u42 42) u103 103) u106 106),Z1235,Z1235⟩,⟨(R u113 Z2533 113),(R Z6934 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3463⟩,⟨⟨(R u102 Z282 102),(R Z4939 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6040,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),(R Z7115 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3729⟩,⟨⟨(R u79 Z557 79),(R Z5171 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1960 102),Z6348,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3025 63),(R Z7285 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z3986 u72 72) u86 86)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5336 u86 86) u90 90) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6721,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u94 Z3212 94),Z7625,(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R (R Z4304 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4771 u72 72) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1291,(R (R (R Z5848 u42 42) u106 106) u112 112),Z1291,Z1291⟩,⟨(R u49 Z2550 49),(R Z6978 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3525⟩,⟨⟨Z406,Z4986,Z406,Z406⟩,⟨(R (R Z1737 u38 38) u42 42),Z6112,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2806,(R (R Z7176 u82 82) u92 92),Z2806,Z2806⟩,Z3773⟩,⟨⟨Z593,(R (R Z5196 u84 84) u86 86),Z593,Z593⟩,⟨Z2095,(R Z6464 u92 92),Z2095,Z2095⟩,⟨Z3080,(R Z7337 u92 92),Z3080,Z3080⟩,Z4076⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5413 u86 86) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2343,(R Z6759 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3258 127),(R Z7665 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4884 u42 42) u72 72) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1381,(R Z5871 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2622 113),(R Z7037 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩,⟨⟨(R u65 Z452 65),(R Z5048 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6188 u82 82) u92 92),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2926 49),(R (R Z7215 u82 82) u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3830⟩,⟨⟨(R u79 Z648 79),(R (R Z5239 u84 84) u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2191,Z6580,Z2191,Z2191⟩,⟨(R Z3118 u128 128),(R Z7425 u92 92),(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4142⟩,⟨⟨Z973,(R (R (R Z5567 u42 42) u90 90) u106 106),Z973,Z973⟩,⟨Z2401,(R Z6825 u92 92),Z2401,Z2401⟩,⟨Z3328,Z7766,Z3328,Z3328⟩,(R Z4632 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4696 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1083,(R Z5648 u112 112),Z1083,Z1083⟩,⟨(R u49 Z2520 49),(R Z6908 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3420⟩,⟨⟨(R u65 Z233 65),(R (R Z4921 u84 84) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1471 u30 30),(R Z5984 u92 92),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2707 49),Z7081,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩,⟨⟨(R u15 Z519 15),(R (R Z5107 u90 90) u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1896 u38 38),Z6288,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2990 u42 42),(R Z7251 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3877⟩,⟨⟨(R u94 Z707 94),(R Z5301 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2248,Z6688,Z2248,Z2248⟩,⟨Z3177,(R Z7572 u92 92),Z3177,Z3177⟩,(R (R Z4240 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4747 u72 72) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1242,(R (R (R Z5832 u103 103) u112 112) u120 120),Z1242,Z1242⟩,⟨(R u113 Z2537 113),Z6942,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3488⟩,⟨⟨(R u15 Z302 15),(R (R Z4948 u86 86) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6056 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,Z7136,Z2750,Z2750⟩,Z3741⟩,⟨⟨Z569,(R (R (R Z5175 u42 42) u106 106) u120 120),Z569,Z569⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6420,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z3049 127),(R Z7289 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩,⟨⟨(R u79 Z755 79),(R Z5351 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2302,Z6732,Z2302,Z2302⟩,⟨(R Z3224 u128 128),Z7632,(R Z3224 u128 128),(R Z3224 u128 128)⟩,(R (R Z4392 u90 90) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4785 u72 72) u86 86) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1298,(R (R Z5852 u42 42) u106 106),Z1298,Z1298⟩,⟨(R u113 Z2570 113),Z6999,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3561⟩,⟨⟨(R u1 Z421 1),(R (R Z4995 u42 42) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1782,Z6136,Z1782,Z1782⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7185 u82 82),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3795⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z5204 u84 84) u86 86) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z2104 u42 42),(R Z6484 u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,(R Z7341 u92 92),Z3086,Z3086⟩,Z4098⟩,⟨⟨Z887,(R Z5515 u90 90),Z887,Z887⟩,⟨Z2348,(R Z6763 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R Z7677 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z4888 u42 42) u72 72) u106 106),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5886 u82 82),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2633 113),(R Z7043 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨Z476,(R Z5052 u112 112),Z476,Z476⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6212 u82 82),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2932 49),(R Z7221 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3843⟩,⟨⟨(R u79 Z659 79),(R (R Z5244 u84 84) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2198,Z6596,Z2198,Z2198⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7430 u92 92),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z4172⟩,⟨⟨Z980,(R (R (R Z5571 u42 42) u90 90) u106 106),Z980,Z980⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6875,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3355,Z7843,Z3355,Z3355⟩,(R Z4646 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26463 ok26463)
