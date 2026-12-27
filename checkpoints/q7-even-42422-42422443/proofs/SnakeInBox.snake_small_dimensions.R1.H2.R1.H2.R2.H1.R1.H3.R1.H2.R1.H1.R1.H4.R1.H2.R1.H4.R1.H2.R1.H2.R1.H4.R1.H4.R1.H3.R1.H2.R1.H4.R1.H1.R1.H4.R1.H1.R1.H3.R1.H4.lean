import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s18275 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819738698689380376) (lf 155653) (lf 155653)) (node (lf 64325524299827) (lf 801722101290909716) (lf 64325524299827) (lf 64325524299827)) (lf 1843297) (lf 3260709)) (node (node (lf 13892706443) (lf 927843785336537146) (lf 13892706443) (lf 13892706443)) (node (lf 103916399583387) (lf 882795692824231972) (lf 103916399583387) (lf 103916399583387)) (lf 7181262891) (lf 3375481)) (node (node (lf 6107144219) (lf 882795691481792520) (lf 6107144219) (lf 6107144219)) (node (lf 729097) (lf 7748524321546269409330) (lf 729097) (lf 729097)) (lf 8121147447) (lf 98966985670700)) (node (node (lf 1351843) (lf 7305649320498383061004) (lf 1351843) (lf 1351843)) (node (lf 16443400341) (lf 9002956974950468698186) (lf 16443400341) (lf 16443400341)) (lf 9445872513900345131196) (lf 1117015865977405536))) (node (node (node (lf 7158066364012550996100) (lf 981870486713892892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915996995749) (lf 7305793440084505690132) (lf 103915996995749) (lf 103915996995749)) (lf 1876131) (lf 3424567)) (node (node (lf 29138736029715) (lf 1008926170815397978) (lf 29138736029715) (lf 29138736029715)) (node (lf 68723570810925) (lf 765703199876530214) (lf 68723570810925) (lf 68723570810925)) (lf 13429788191944845590572) (lf 3408255)) (node (node (lf 51131384569877) (lf 891810587452260360) (lf 51131384569877) (lf 51131384569877)) (node (lf 13624713357) (lf 1062957271447273528) (lf 13624713357) (lf 13624713357)) (lf 66528305946681) (lf 113260637044782)) (node (node (lf 1368229) (lf 8707628891700623392780) (lf 1368229) (lf 1368229)) (lf 999917328870719638) (lf 2023663) (lf 1008892084880637968))) (node (node (node (lf 13221798021) (lf 9298275991627431346204) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 7305676355290286866468) (lf 1499191) (lf 1499191)) (lf 7315693637) (lf 3162451)) (node (node (lf 6641530511650192507012) (lf 5906096184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17181409440) (lf 7231970447087142141994) (lf 17181409440) (lf 17181409440)) (lf 16577896691) (lf 123156241842192)) (node (node (lf 8117414155484147122316) (lf 945859281344233480) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405532684431) (lf 7305793462074738245692) (lf 131405532684431) (lf 131405532684431)) (lf 8389615675) (lf 1008905283517022260)) (node (node (lf 59927477723179) (lf 8117414146134136815628) (lf 59927477723179) (lf 59927477723179)) (lf 9224371956933029675210) (lf 2105569) (lf 117653515911184))) (node (node (node (lf 10403029131) (lf 1135043453861691436) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136309) (lf 846766893926121508) (lf 66524279136309) (lf 66524279136309)) (lf 16040927463) (lf 3162467)) (node (node (lf 1253401) (lf 1062926485121237000) (lf 1253401) (lf 1253401)) (node (lf 1035945575395639430) (lf 9003074050948594499626) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104933028083) (lf 89620667007004)) (node (node (lf 999887088542466190) (lf 134148203937800) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1728595) (lf 7453376426261984362564) (lf 1728595) (lf 1728595)) (lf 68726792364093) (lf 1008919577168183374)) (node (node (lf 133602945179827) (lf 6272631656766815633428) (lf 133602945179827) (lf 133602945179827)) (lf 14832853149) (lf 3293461) (lf 1117005965339246608)))) (node (node (node (node (lf 1138821) (lf 1116976278525018136) (lf 1138821) (lf 1138821)) (node (lf 33538930286629) (lf 801722103438393364) (lf 33538930286629) (lf 33538930286629)) (lf 123709958095008) (lf 3309867)) (node (node (lf 1204243) (lf 8043744299713359953998) (lf 1204243) (lf 1204243)) (node (lf 846779546229620890) (lf 8560181053094384680996) (lf 846779546229620890) (lf 846779546229620890)) (lf 15906726059) (lf 3506553)) (node (node (lf 10537361547) (lf 1062939679260966920) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519692063694914) (lf 1098976173398622258) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712130791) (lf 117658683621420)) (node (node (lf 1351717) (lf 8560027917512914272268) (lf 1351717) (lf 1351717)) (node (lf 16443285653) (lf 1099008059235991640) (lf 16443285653) (lf 16443285653)) (lf 9445872510601273245884) (lf 138549404860528))) (node (node (node (lf 4630585349) (lf 85769423536156) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573477) (lf 8560172037099036901396) (lf 134702322573477) (lf 134702322573477)) (lf 1892515) (lf 3277113)) (node (node (lf 10182836931262867980292) (lf 9298276025712291807322) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685107357) (lf 8707745999584586399782) (lf 12685107357) (lf 12685107357)) (lf 138554371817700) (lf 89620398407696)) (node (node (lf 85837127663781805736280076) (lf 103358120001544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906611397) (lf 1044943972181000248) (lf 15906611397) (lf 15906611397)) (lf 113643749955258445950812216) (lf 123156241842222)) (node (node (lf 32438747504683) (lf 7231925394598193938444) (lf 32438747504683) (lf 32438747504683)) (lf 66526963769431) (lf 2105473) (lf 98959536521232))) (node (node (node (lf 11208351879) (lf 1008906378532012076) (lf 11208351879) (lf 11208351879)) (node (lf 30239992635415) (lf 8560054952304818077732) (lf 30239992635415) (lf 30239992635415)) (lf 6778560549) (lf 3490139)) (node (node (lf 5838675991) (lf 122608834773062) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 8707709972986590625834) (lf 1614019) (lf 1614019)) (lf 16577880275) (lf 138549404860432)) (node (node (lf 221199) (lf 1062952873400696840) (lf 221199) (lf 221199)) (node (lf 1071978770998018190) (lf 8560172059089269456956) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980599003) (lf 837769597188259894)) (node (node (lf 59926403915789) (lf 7305793435686459179020) (lf 59926403915789) (lf 59926403915789)) (lf 9224371956382669815962) (lf 3285391) (lf 136347495284752))) (node (node (node (lf 11476885643) (lf 1008919572671741998) (lf 11476885643) (lf 11476885643)) (node (lf 1405189058262908980) (lf 990882084149461028) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 16040911015) (lf 3309933)) (node (node (lf 48930482233353) (lf 801722100888010760) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294601) (lf 945853783786061874) (lf 4765294601) (lf 4765294601)) (lf 139104664576181) (lf 819744752848519196)) (node (node (lf 2214797329) (lf 6051198665889813790732) (lf 2214797329) (lf 2214797329)) (node (lf 14698602707) (lf 9002902928456405270596) (lf 14698602707) (lf 14698602707)) (lf 114852675792886373586534460) (lf 1008923977362178134)) (node (node (lf 6863008549520194945170) (lf 7231862348601457147924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16980386013) (lf 3424537) (lf 1135026961187029008)))) (node (node (node (node (lf 1138823) (lf 8265105198911463276568) (lf 1138823) (lf 1138823)) (node (lf 64325255864357) (lf 882786895388934164) (lf 64325255864357) (lf 64325255864357)) (lf 876645) (lf 3440943)) (node (node (lf 10403094675) (lf 9150593980134220103758) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 9002956954059747770404) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15772246187) (lf 3391869)) (node (node (lf 14698111123) (lf 846770192460890120) (lf 14698111123) (lf 14698111123)) (node (lf 15772278987) (lf 990895278289027128) (lf 15772278987) (lf 15772278987)) (lf 16577880247) (lf 123158389325868)) (node (node (lf 10773348927598900822020) (lf 8707610877302113878028) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 134154513055892) (lf 974959) (lf 83565970915344))) (node (node (node (lf 2483200005) (lf 927827292662120476) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460757) (lf 990873288056700948) (lf 134702859460757) (lf 134702859460757)) (lf 1990851) (lf 3506491)) (node (node (lf 12147925139) (lf 1135043453861691504) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 9002812842170206535722) (lf 16980091061) (lf 16980091061)) (lf 16040943823) (lf 98966985670672)) (node (node (lf 103914386186381) (lf 5906038792) (lf 103914386186381) (lf 103914386186381)) (node (lf 129757137682628) (lf 127550328864824) (lf 129757137682628) (lf 129757137682628)) (lf 1153058410315284712) (lf 7516741678)) (node (node (lf 128655344099490) (lf 846753699786588172) (lf 128655344099490) (lf 128655344099490)) (lf 66526426882073) (lf 8658034801) (lf 117653515894800))) (node (node (node (lf 13356032135) (lf 1008923970718318636) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418983) (lf 6936777502612443775012) (lf 135801968418983) (lf 135801968418983)) (lf 15638241445) (lf 3342685)) (node (node (lf 12282175639) (lf 738667307118723080) (lf 12282175639) (lf 12282175639)) (node (lf 1459221259480481796) (lf 8560172049193664806954) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16309182643) (lf 878300893584719896)) (node (node (lf 1319067) (lf 1044942872669356040) (lf 1319067) (lf 1319067)) (node (lf 647185) (lf 1044938474623008828) (lf 647185) (lf 647185)) (lf 16846250203) (lf 1135007172595253302)) (node (node (lf 11142328850567594852366) (lf 8707745985290935238668) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 68725718605853) (lf 3211529) (lf 1116991671687872528))) (node (node (node (lf 24740957921293) (lf 1117015860944044078) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924883483) (lf 7231970443788607258660) (lf 67623924883483) (lf 67623924883483)) (lf 9076870068535266164902) (lf 3457393)) (node (node (lf 87971199107220) (lf 990873288056143880) (lf 87971199107220) (lf 87971199107220)) (node (lf 7047012361) (lf 1062947375842525234) (lf 7047012361) (lf 7047012361)) (lf 136905641205941) (lf 981891931620196380)) (node (node (lf 1319069) (lf 7748299120674179547148) (lf 1319069) (lf 1319069)) (node (lf 14698569875) (lf 1098986069003272260) (lf 14698569875) (lf 14698569875)) (lf 141304224719085) (lf 1008926174237950042)) (node (node (lf 8929061901273685835922) (lf 8707601874500905631764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 794719) (lf 3490077) (lf 136347495825424)))) (node (node (node (node (lf 1335435) (lf 9298140881439586730008) (lf 1335435) (lf 1335435)) (node (lf 64325524299797) (lf 1062930883168108564) (lf 64325524299797) (lf 64325524299797)) (lf 1892581) (lf 3391797)) (node (node (lf 12013756563) (lf 1008923971792142422) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 9003001990056021557284) (lf 68723570860085) (lf 68723570860085)) (lf 13429788193594314408036) (lf 3506557)) (node (node (lf 8043618171440365453450) (lf 1044928579017981960) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509461643) (lf 891820483057057848) (lf 129206509461643) (lf 129206509461643)) (lf 9150697582724241866934) (lf 138549404860460)) (node (node (lf 1026919682161262724) (lf 7231889365801174908940) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 65426915254355) (lf 2105583) (lf 1134990677302771728))) (node (node (node (lf 11074117765) (lf 1008892085954936860) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319574676) (lf 6567806592340562624548) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 7315726437) (lf 3178821)) (node (node (lf 12147957909) (lf 6376062984) (lf 12147957909) (lf 12147957909)) (node (lf 516151) (lf 93464394399786) (lf 516151) (lf 516151)) (lf 7584194665) (lf 113260637044752)) (node (node (lf 6936696433977169445004) (lf 134148203675656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129757137633420) (lf 1098999263142838328) (lf 129757137633420) (lf 129757137633420)) (lf 140754200477928) (lf 837768497676632116)) (node (node (lf 33538124898341) (lf 1062926485121597452) (lf 33538124898341) (lf 33538124898341)) (lf 8120901657) (lf 17249050849) (lf 136347495268368))) (node (node (node (lf 2885787659) (lf 1135026961187029036) (lf 2885787659) (lf 2885787659)) (node (lf 135252212596886) (lf 801730899531415588) (lf 135252212596886) (lf 135252212596886)) (lf 16443547845) (lf 3440993)) (node (node (lf 12282159239) (lf 882782497342062600) (lf 12282159239) (lf 12282159239)) (node (lf 127008023109831) (lf 9002902914162754109482) (lf 127008023109831) (lf 127008023109831)) (lf 66528306044981) (lf 1008913529116033048)) (node (node (lf 1269911) (lf 1044943972181000200) (lf 1269911) (lf 1269911)) (node (lf 925793) (lf 9003002003250161090620) (lf 925793) (lf 925793)) (lf 2072701) (lf 1008913531397734458)) (node (node (lf 92487031301390908245950482) (lf 1044912086343942156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15101305051) (lf 3293453) (lf 102262098051088))) (node (node (node (lf 10537246853) (lf 1008905280094470196) (lf 10537246853) (lf 10537246853)) (node (lf 94905178124558541550600218) (lf 8707709969688055742500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16712016101) (lf 3277173)) (node (node (lf 10738671766) (lf 765702099425329160) (lf 10738671766) (lf 10738671766)) (node (lf 7047159877) (lf 7748515314347014651954) (lf 7047159877) (lf 7047159877)) (lf 16443547829) (lf 1116982328255512604)) (node (node (lf 1843361) (lf 6567779557548658819084) (lf 1843361) (lf 1843361)) (node (lf 16443482323) (lf 9002920943954426413126) (lf 16443482323) (lf 16443482323)) (lf 139104664527037) (lf 1135026963804553306)) (node (node (lf 31339638579221) (lf 7305676346494193844244) (lf 31339638579221) (lf 31339638579221)) (lf 1843423) (lf 3490079) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 155659) (lf 963853888912719896) (lf 155659) (lf 155659)) (node (lf 29140480991253) (lf 7231925398996240449556) (lf 29140480991253) (lf 29140480991253)) (lf 6510321753) (lf 3309861)) (node (node (lf 13892706439) (lf 8265123232001670463546) (lf 13892706439) (lf 13892706439)) (node (lf 138001394393259) (lf 8560172045895129923620) (lf 138001394393259) (lf 138001394393259)) (lf 16040960235) (lf 3408249)) (node (node (lf 3959644179) (lf 891802890870751240) (lf 3959644179) (lf 3959644179)) (node (lf 860169) (lf 8560181060790966075442) (lf 860169) (lf 860169)) (lf 7986798647) (lf 107214463729708)) (node (node (lf 1368227) (lf 7748371178268217606156) (lf 1368227) (lf 1368227)) (node (lf 16443482309) (lf 1044956066809086040) (lf 16443482309) (lf 16443482309)) (lf 9445872513900345000124) (lf 1135030262339436640))) (node (node (node (lf 872488965) (lf 1008892084880769052) (lf 872488965) (lf 872488965)) (node (lf 103915996995733) (lf 7748515297854340235284) (lf 103915996995733) (lf 103915996995733)) (lf 1925351) (lf 3506487)) (node (node (lf 29139004497941) (lf 9150593986731289870426) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570810909) (lf 6936741474914936373286) (lf 68723570810909) (lf 68723570810909)) (lf 13429788193594314358828) (lf 3441023)) (node (node (lf 51131384569869) (lf 97862440861704) (lf 51131384569869) (lf 51131384569869)) (node (lf 15906611403) (lf 1098986069003108408) (lf 15906611403) (lf 15906611403)) (lf 66527500640313) (lf 117658683621422)) (node (node (lf 1908903) (lf 9002776796880513089548) (lf 1908903) (lf 1908903)) (lf 1108007568553951382) (lf 2023647) (lf 85769423388688))) (node (node (node (lf 882795696851353733) (lf 123151745138732) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 31339772796967) (lf 7748398213060121411620) (lf 31339772796967) (lf 31339772796967)) (lf 7315693605) (lf 3293523)) (node (node (lf 1237015) (lf 6376063032) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 846770194340085802) (lf 565315) (lf 565315)) (lf 16846332147) (lf 123158389325840)) (node (node (lf 8117414157133615890572) (lf 103359999082504) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1071978770998051014) (lf 7748515319844572790844) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8255135803) (lf 1008913530995081268)) (node (node (lf 59926403964941) (lf 8560136003903971360780) (lf 59926403964941) (lf 59926403964941)) (lf 8191345281055680184474) (lf 3162371) (lf 119852807602192))) (node (node (node (lf 11476770955) (lf 1008906378532012078) (lf 11476770955) (lf 11476770955)) (node (lf 66524279136281) (lf 882795691481956388) (lf 66524279136281) (lf 66524279136281)) (lf 16577798375) (lf 3178861)) (node (node (lf 31337759285257) (lf 1098955282677071880) (lf 31337759285257) (lf 31337759285257)) (node (lf 581701) (lf 846774590507515954) (lf 581701) (lf 581701)) (lf 16712114419) (lf 89620667023388)) (node (node (lf 2214830105) (lf 1062977062656868360) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 891820484265033796) (lf 50033618214931) (lf 50033618214931)) (lf 114852675792889672658419772) (lf 1008919579315667022)) (node (node (lf 102816485367955) (lf 6567779561946705330196) (lf 102816485367955) (lf 102816485367955)) (lf 1843421) (lf 3326229) (lf 1135020364117164048)))) (node (node (node (node (lf 1204357) (lf 83570400280600) (lf 1204357) (lf 1204357)) (node (lf 33538930286613) (lf 8560090972305744085012) (lf 33538930286613) (lf 33538930286613)) (lf 1153045214564941984) (lf 3391789)) (node (node (lf 3422724115) (lf 8265105228598277226574) (lf 3422724115) (lf 3422724115)) (node (lf 1126003273486450858) (lf 8707755005684329529380) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 16040943819) (lf 3187075)) (node (node (lf 12550643867) (lf 1098968476816801800) (lf 12550643867) (lf 12550643867)) (node (lf 12175328513094792527882) (lf 9003074055346641010738) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130775) (lf 117660831105068)) (node (node (lf 10773132750418740527108) (lf 8707601870102859120652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 134155184259268) (lf 9003056064037875679324) (lf 134155184259268) (lf 134155184259268)) (lf 1056891) (lf 1135043456478969976))) (node (node (node (lf 1409392645) (lf 819740901605031964) (lf 1409392645) (lf 1409392645)) (node (lf 134702322573461) (lf 9002893894868871446548) (lf 134702322573461) (lf 134702322573461)) (lf 1990891) (lf 3359035)) (node (node (lf 86321931657363) (lf 1117015860944175200) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980091067) (lf 801734195918815274) (lf 16980091067) (lf 16980091067)) (lf 7584211023) (lf 89620666875920)) (node (node (lf 85837127663780156267462668) (lf 107756703383560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14832672909) (lf 111056580591672) (lf 14832672909) (lf 14832672909)) (lf 113643749955258445145505848) (lf 123158389325870)) (node (node (lf 90068884478223274941366282) (lf 7305712370893166362636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53332287348761) (lf 8658067577) (lf 100059182366736))) (node (node (node (lf 13355835527) (lf 1116992771199516716) (lf 13355835527) (lf 13355835527)) (node (lf 93694038668630720082395158) (lf 8707628904894762926116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15906709733) (lf 3539291)) (node (node (lf 5838921751) (lf 127550328922200) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 7305793452179133595690) (lf 1630403) (lf 1630403)) (lf 16577880243) (lf 734172511369134104)) (node (node (lf 778263) (lf 1098981670956531720) (lf 778263) (lf 778263)) (node (lf 8781650092016033906830) (lf 8707746011679214305340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980598971) (lf 963877534855512118)) (node (node (lf 59927477723149) (lf 7748515293456293724172) (lf 59927477723149) (lf 59927477723149)) (lf 1810525) (lf 3318163) (lf 927840484519739408))) (node (node (node (lf 13624369291) (lf 117655261069358) (lf 13624369291) (lf 13624369291)) (node (lf 11511308765289750364184) (lf 1044925280483213348) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 16577781959) (lf 3342701)) (node (node (lf 48932092846089) (lf 81367618715656) (lf 48932092846089) (lf 48932092846089)) (node (lf 729159) (lf 97862440910898) (lf 729159) (lf 729159)) (lf 139104933028069) (lf 837759151358033948)) (node (node (lf 6509830169) (lf 6272559594774731063308) (lf 6509830169) (lf 6509830169)) (node (lf 16309215443) (lf 9002956971651933814852) (lf 16309215443) (lf 16309215443)) (lf 139105067245805) (lf 117660831318102)) (node (node (lf 8929061901273753084066) (lf 7305649324896429572116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 139103322218653) (lf 3490073) (lf 123152819290128)))) (node (node (node (node (lf 1204359) (lf 9150548914451132366872) (lf 1204359) (lf 1204359)) (node (lf 64325255864341) (lf 81369766494228) (lf 64325255864341) (lf 64325255864341)) (lf 942181) (lf 3506479)) (node (node (lf 12013707411) (lf 9298167932724164952142) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 1044925280483475492) (lf 1548349) (lf 1548349)) (lf 9224444023324234301610) (lf 3416479)) (node (node (lf 12550627467) (lf 882798990016725000) (lf 12550627467) (lf 12550627467)) (node (lf 13893197963) (lf 1044938474622779448) (lf 13893197963) (lf 13893197963)) (lf 16577781975) (lf 10939662380)) (node (node (lf 88255274414894044026257412) (lf 6567806579146423091212) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1098999269451923604) (lf 115457138689183988937637950) (lf 837753097467133968))) (node (node (node (lf 4630683653) (lf 8265105201110486532124) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 1044916484390453268) (lf 134702322458773) (lf 134702322458773)) (lf 1990819) (lf 3522875)) (node (node (lf 99516339658901) (lf 107758515421192) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091037) (lf 846770192461004842) (lf 16980091037) (lf 16980091037)) (lf 16040911055) (lf 107214463729680)) (node (node (lf 103914386137229) (lf 120952453529608) (lf 103914386137229) (lf 103914386137229)) (node (lf 120959836651660) (lf 129749620555832) (lf 120959836651660) (lf 120959836651660)) (lf 1153058410315284712) (lf 136350381572142)) (node (node (lf 128654337392778) (lf 891789696731381772) (lf 128654337392778) (lf 128654337392778)) (lf 8120967257) (lf 8658034785) (lf 119852807585808))) (node (node (node (lf 1677860873) (lf 1117010363385823276) (lf 1677860873) (lf 1677860873)) (node (lf 135801968320663) (lf 7231925407792333471780) (lf 135801968320663) (lf 135801968320663)) (lf 16443613413) (lf 3318163)) (node (node (lf 14429659287) (lf 765688905285599240) (lf 14429659287) (lf 14429659287)) (node (lf 1876165) (lf 8707746001783609655338) (lf 1876165) (lf 1876165)) (lf 9224480056519836713138) (lf 837759151089598488)) (node (node (lf 1319063) (lf 1062957271447273480) (lf 1319063) (lf 1319063)) (node (lf 7584096335) (lf 1062952873400926268) (lf 7584096335) (lf 7584096335)) (lf 16846250171) (lf 963877535123947578)) (node (node (lf 11142328850567594819598) (lf 9002902897670079692812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 68725987057693) (lf 3178765) (lf 1008906378532012048))) (node (node (node (lf 9887652990688889487364) (lf 136347495825454) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 94902964506261946789871642) (lf 846766895805202468) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1908841) (lf 3482023)) (node (node (lf 87971199107220) (lf 1044916484389896200) (lf 87971199107220) (lf 87971199107220)) (node (lf 729157) (lf 1098976173398360114) (lf 729157) (lf 729157)) (lf 16712114357) (lf 1008895937198424092)) (node (node (lf 15100813469) (lf 666609716570521612) (lf 15100813469) (lf 15100813469)) (node (lf 16309182611) (lf 8707908145663846449220) (lf 16309182611) (lf 16309182611)) (lf 141304224719037) (lf 1008926176385433690)) (node (node (lf 1482805) (lf 9002749779680795328532) (lf 1482805) (lf 1482805)) (lf 778331) (lf 3522845) (lf 138546787516432)))) (node (node (node (node (lf 1597579) (lf 1008889886931681304) (lf 1597579) (lf 1597579)) (node (lf 64324987297813) (lf 1098959680723943444) (lf 64324987297813) (lf 64324987297813)) (lf 1925349) (lf 3424565)) (node (node (lf 14161436819) (lf 9150593984532266614870) (lf 14161436819) (lf 14161436819)) (node (lf 33539064438813) (lf 8707908128071660404772) (lf 33539064438813) (lf 33539064438813)) (lf 110016824881924623630630956) (lf 3539325)) (node (node (lf 1286173) (lf 1062942977795899400) (lf 1286173) (lf 1286173)) (node (lf 8634058124478159274122) (lf 945863679390810168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2039929) (lf 98966985670702)) (node (node (lf 12282290311) (lf 765688908372852748) (lf 12282290311) (lf 12282290311)) (lf 103367511432038939215052822) (lf 2105567) (lf 85764859985936))) (node (node (node (lf 13221601413) (lf 9150593952646429409308) (lf 13221601413) (lf 13221601413)) (node (lf 1098977826827436180) (lf 765702100364902436) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7852597349) (lf 3293509)) (node (node (lf 10537312389) (lf 14965997576) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 1044928579018096682) (lf 516143) (lf 516143)) (lf 13577380161132323242088) (lf 117658683621392)) (node (node (lf 8117288054694580748428) (lf 882808885621522440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1695823) (lf 1062977062656868408) (lf 1695823) (lf 1695823)) (lf 140754200461544) (lf 963877534721294388)) (node (node (lf 24741897609229) (lf 1098955282677432332) (lf 24741897609229) (lf 24741897609229)) (lf 51133398278219) (lf 2105597) (lf 138546786959376))) (node (node (node (lf 5033271307) (lf 123152819290156) (lf 5033271307) (lf 5033271307)) (node (lf 135252212498582) (lf 8117369123332002562084) (lf 135252212498582) (lf 135252212498582)) (lf 16443547813) (lf 3490145)) (node (node (lf 14429642887) (lf 76971719622664) (lf 14429642887) (lf 14429642887)) (node (lf 1035945575865442498) (lf 9002956957358282653738) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 112434676557187077582389300) (lf 89620399128600)) (node (node (lf 1269903) (lf 1062958370958917640) (lf 1269903) (lf 1269903)) (node (lf 794641) (lf 8707908141265799938108) (lf 794641) (lf 794641)) (lf 68727329366109) (lf 102265521045562)) (node (node (lf 92487031319405306755432466) (lf 1062926485121859596) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1810651) (lf 3326221) (lf 963883575726948368))) (node (node (node (lf 85771370446980) (lf 1116991671688364084) (lf 85771370446980) (lf 85771370446980)) (node (lf 103916399648939) (lf 9002857874867945439268) (lf 103916399648939) (lf 103916399648939)) (lf 136355080093924) (lf 3309941)) (node (node (lf 10738671764) (lf 801730896981164040) (lf 10738671764) (lf 10738671764)) (node (lf 5973254153) (lf 8560172053591711318066) (lf 5973254153) (lf 5973254153)) (lf 9298276040563618513076) (lf 1134996726765027356)) (node (node (lf 303139) (lf 738667308461096972) (lf 303139) (lf 303139)) (node (lf 14832787605) (lf 1044943972181147718) (lf 14832787605) (lf 14832787605)) (lf 139104664395965) (lf 1135026965952036954)) (node (node (lf 64325255864371) (lf 7748398204264028389396) (lf 64325255864371) (lf 64325255864371)) (lf 1827035) (lf 3178789) (lf 8264843990133075312664))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857513496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412517) (lf 7305712375291212873748) (lf 64324987412517) (lf 64324987412517)) (lf 106390194929471084095537184) (lf 3326245)) (node (node (lf 113259295359110) (lf 1008908578629353530) (lf 113259295359110) (lf 113259295359110)) (node (lf 102816351084699) (lf 8707745998485074772004) (lf 102816351084699) (lf 102816351084699)) (lf 16846266603) (lf 3424633)) (node (node (lf 6107389979) (lf 90165859352584) (lf 6107389979) (lf 6107389979)) (node (lf 7047159817) (lf 9002902918560800620594) (lf 7047159817) (lf 7047159817)) (lf 7986667575) (lf 100066497314860)) (node (node (lf 1400995) (lf 738667310608580620) (lf 1400995) (lf 1400995)) (node (lf 14832672917) (lf 1098999263142838360) (lf 14832672917) (lf 14832672917)) (lf 9445872513899808129212) (lf 1135030264486920288))) (node (node (node (lf 1409359877) (lf 85769423519772) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460787) (lf 882786896731209748) (lf 134702859460787) (lf 134702859460787)) (lf 1990887) (lf 3522871)) (node (node (lf 10182728842672787832836) (lf 1117012562409291866) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570745373) (lf 801731996895559718) (lf 68723570745373) (lf 68723570745373)) (lf 16980484331) (lf 3506559)) (node (node (lf 85835946946058649289785356) (lf 1044932977064558600) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14832722061) (lf 909835981346619448) (lf 14832722061) (lf 14832722061)) (lf 113643749955258445950943320) (lf 117660831105070)) (node (node (lf 1908901) (lf 801717703244398604) (lf 1908901) (lf 1908901)) (lf 1108007568553853078) (lf 1958111) (lf 1134992876326060048))) (node (node (node (lf 1006706695) (lf 1008905279020367916) (lf 1006706695) (lf 1006706695)) (node (lf 31339772796951) (lf 765702102512386084) (lf 31339772796951) (lf 31339772796951)) (lf 7852564549) (lf 3424599)) (node (node (lf 1677910023) (lf 107758515585092) (lf 1677910023) (lf 1677910023)) (node (lf 614467) (lf 8117414162626811232298) (lf 614467) (lf 614467)) (lf 16443662547) (lf 10939662352)) (node (node (lf 270363) (lf 990895278289027080) (lf 270363) (lf 270363)) (node (lf 999912930287337614) (lf 882808886963765308) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980599027) (lf 98966986162228)) (node (node (lf 33538124849165) (lf 8707709956493916209164) (lf 33538124849165) (lf 33538124849165)) (lf 9224371956933029675162) (lf 3187075) (lf 123151745138704))) (node (node (node (lf 13624254603) (lf 100063074762798) (lf 13624254603) (lf 13624254603)) (node (lf 66524279119897) (lf 891802890870915108) (lf 66524279119897) (lf 66524279119897)) (lf 15638257863) (lf 3244397)) (node (node (lf 48929945329673) (lf 738671705165299720) (lf 48929945329673) (lf 48929945329673)) (node (lf 5973270597) (lf 882803388063350834) (lf 5973270597) (lf 5973270597)) (lf 136905641320629) (lf 810737553593761820)) (node (node (lf 2214830097) (lf 1099005860212703240) (lf 2214830097) (lf 2214830097)) (node (lf 12470512451469747699730) (lf 8560181070686570725444) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 114852675792889672658288700) (lf 113260637323342)) (node (node (lf 133603213615283) (lf 738671706507608084) (lf 133603213615283) (lf 133603213615283)) (lf 16980386013) (lf 3375385) (lf 1008923970718318608)))) (node (node (node (node (lf 1335429) (lf 8265069170114444247064) (lf 1335429) (lf 1335429)) (node (lf 64325524332597) (lf 8707664924895688933396) (lf 64325524332597) (lf 64325524332597)) (lf 1153045214564941984) (lf 3359023)) (node (node (lf 5570207763) (lf 963883577471844430) (lf 5570207763) (lf 5570207763)) (node (lf 1126003273486450842) (lf 9002902910864219226148) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16040943787) (lf 3219847)) (node (node (lf 14698127515) (lf 91265370996744) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519691862294538) (lf 882808885621522488) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712130743) (lf 119857706909740)) (node (node (lf 10773348927599370608674) (lf 9002749775282748817420) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 120960373522580) (lf 9003074085033454960744) (lf 120960373522580) (lf 120960373522580)) (lf 1007735) (lf 702645106632753168))) (node (node (node (lf 2483134469) (lf 9150422815860589019164) (lf 2483134469) (lf 2483134469)) (node (lf 103915996881045) (lf 7453376399873705295892) (lf 103915996881045) (lf 103915996881045)) (lf 1925315) (lf 3391803)) (node (node (lf 10268876947) (lf 1135030259722092640) (lf 10268876947) (lf 10268876947)) (node (lf 103916399665309) (lf 6936777505910978658346) (lf 103916399665309) (lf 103916399665309)) (lf 7584210991) (lf 10939105296)) (node (node (lf 85837127663781805736230924) (lf 111055640920072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906414733) (lf 115454627168312) (lf 15906414733) (lf 15906414733)) (lf 136905775554793) (lf 7516569635)) (node (node (lf 90068884532266470469812234) (lf 8707664920497642422284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8120901719) (lf 8658067569) (lf 102258474057744))) (node (node (node (lf 11208417415) (lf 1008908577555300396) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 9002776810074652622884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443580645) (lf 3277149)) (node (node (lf 10268893331) (lf 127558314950744) (lf 10268893331) (lf 10268893331)) (node (lf 1663171) (lf 7748515309948968140842) (lf 1663171) (lf 1663171)) (lf 16846315731) (lf 89620398571544)) (node (node (lf 516111) (lf 891820483057057800) (lf 516111) (lf 516111)) (node (lf 794703) (lf 9002893916859104002108) (lf 794703) (lf 794703)) (lf 16846315739) (lf 1008913531129298998)) (node (node (lf 11068532865973856059428) (lf 882782498684698636) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 68725987057755) (lf 3416479) (lf 1008905279020367888))) (node (node (node (lf 13624500363) (lf 119854284357678) (lf 13624500363) (lf 13624500363)) (node (lf 1405189058262892568) (lf 1062939679261130788) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 16577781927) (lf 3285391)) (node (node (lf 84628054252200188107210772) (lf 846758097832804360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 860231) (lf 990889780730855474) (lf 860231) (lf 860231)) (lf 16980582645) (lf 963877533110681628)) (node (node (lf 6509830161) (lf 666609714423037964) (lf 6509830161) (lf 6509830161)) (node (lf 14430134419) (lf 1044942872669519940) (lf 14430134419) (lf 14430134419)) (lf 139105067245757) (lf 1117010368419266646)) (node (node (lf 8929043885775664726162) (lf 738671708655091732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2072797) (lf 3375389) (lf 1117015860944044048)))) (node (node (node (node (lf 1335431) (lf 9298122867041077215256) (lf 1335431) (lf 1335431)) (node (lf 33538661720085) (lf 990873288056438804) (lf 33538661720085) (lf 33538661720085)) (lf 942187) (lf 3162419)) (node (node (lf 14161191059) (lf 1117005965339525198) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504365) (lf 1062939679261392932) (lf 33539064504365) (lf 33539064504365)) (lf 1941613) (lf 3441021)) (node (node (lf 14698111115) (lf 891806189405683720) (lf 14698111115) (lf 14698111115)) (node (lf 15772377291) (lf 1062952873400696888) (lf 15772377291) (lf 15772377291)) (lf 16577781943) (lf 136350381572140)) (node (node (lf 12148056197) (lf 765688906225369100) (lf 12148056197) (lf 12148056197)) (lf 134155184144532) (lf 2105595) (lf 1008889885857349648))) (node (node (node (lf 4630814725) (lf 981870488190664732) (lf 4630814725) (lf 4630814725)) (node (lf 846776247694688404) (lf 1062930883168370708) (lf 846776247694688404) (lf 846776247694688404)) (lf 8929278100447367282850) (lf 3350935)) (node (node (lf 10537345173) (lf 108858027065352) (lf 10537345173) (lf 10537345173)) (node (lf 1135011022429913244) (lf 882798990016839722) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 131407344877774) (lf 100066497314832)) (node (node (lf 121508719730837) (lf 127550328602632) (lf 121508719730837) (lf 121508719730837)) (node (lf 129755929673868) (lf 134148203937848) (lf 129755929673868) (lf 129755929673868)) (lf 140754200477940) (lf 138549404860462)) (node (node (lf 1053944578863022218) (lf 76971719983116) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 6510288921) (lf 8657969249) (lf 123151745122320))) (node (node (node (lf 9739988966106397196292) (lf 1008926169741606956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617260679318) (lf 7305712384087305895972) (lf 100617260679318) (lf 100617260679318)) (lf 15906676933) (lf 3375457)) (node (node (lf 12282159251) (lf 76969572139016) (lf 12282159251) (lf 12282159251)) (node (lf 1613957) (lf 9002893906963499352106) (lf 1613957) (lf 1613957)) (lf 2007157) (lf 963859940656201752)) (node (node (lf 1319055) (lf 1098986069003108360) (lf 1319055) (lf 1319055)) (node (lf 6510206993) (lf 1098981670956761148) (lf 6510206993) (lf 6510206993)) (lf 16846119099) (lf 981886984287633466)) (node (node (lf 1466419) (lf 9002956940865608237068) (lf 1466419) (lf 1466419)) (lf 1567320846489067548) (lf 3195149) (lf 100063074762768))) (node (node (node (lf 9887652997285959254020) (lf 138546787516462) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 94905178124558541550665770) (lf 8117414159328276348964) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8121098345) (lf 3178869)) (node (node (lf 87971199107220) (lf 1062930883167813640) (lf 87971199107220) (lf 87971199107220)) (node (lf 860229) (lf 9002857882564526833714) (lf 860229) (lf 860229)) (lf 139104664461493) (lf 1008913529384468508)) (node (node (lf 1319065) (lf 8707529812508821061644) (lf 1319065) (lf 1319065)) (node (lf 8929206034056095482002) (lf 9003056050843736145988) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 141304224653501) (lf 119857707090010)) (node (node (lf 33538930286643) (lf 6567806583544469602324) (lf 33538930286643) (lf 33538930286643)) (lf 778327) (lf 3359007) (lf 1135043453861691408)))) (node (node (node (node (lf 1335443) (lf 9150593950447406153752) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 846758099712180244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1990885) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 9298167937122211463254) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 9003074047650059616292) (lf 68723570860077) (lf 68723570860077)) (lf 13429734148749317144620) (lf 3359103)) (node (node (lf 33537050976269) (lf 97860293378056) (lf 33537050976269) (lf 33537050976269)) (node (lf 14832722117) (lf 107758045659192) (lf 14832722117) (lf 14832722117)) (lf 66528306077785) (lf 100066497314862)) (node (node (lf 15503646887) (lf 8117333081340843999244) (lf 15503646887) (lf 15503646887)) (lf 135804116066455) (lf 2056439) (lf 85764994203664))) (node (node (node (lf 11074183301) (lf 1116978477548830748) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 6936741473815424745508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7047258149) (lf 3342661)) (node (node (lf 12147990677) (lf 127550328922120) (lf 12147990677) (lf 12147990677)) (node (lf 1548449) (lf 1062942977796014122) (lf 1548449) (lf 1548449)) (lf 7852679251) (lf 117660831105040)) (node (node (lf 8117414157133615939732) (lf 891816085010481160) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5302214727) (lf 1099005860212703288) (lf 5302214727) (lf 5302214727)) (lf 2056315) (lf 981883685752750132)) (node (node (lf 59926403964965) (lf 7231970430594467725324) (lf 59926403964965) (lf 59926403964965)) (lf 104576584825608357357961242) (lf 17249018081) (lf 102258474074128))) (node (node (node (lf 5033517067) (lf 1117015860944044076) (lf 5033517067) (lf 5033517067)) (node (lf 1107986125593821334) (lf 8707664933691781955620) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15369543845) (lf 3514795)) (node (node (lf 14429905047) (lf 990868890009567240) (lf 14429905047) (lf 14429905047)) (node (lf 963883583311200390) (lf 1062942977796276266) (lf 963883583311200390) (lf 963883583311200390)) (lf 13724918087124272316468) (lf 1116999920173121560)) (node (node (lf 1237135) (lf 127550328864776) (lf 1237135) (lf 1237135)) (node (lf 925713) (lf 9003056046445689634876) (lf 925713) (lf 925713)) (lf 68727329366077) (lf 1116994973108994106)) (node (node (lf 102816619602099) (lf 8707908114877520871436) (lf 102816619602099) (lf 102816619602099)) (lf 16980353243) (lf 3178773) (lf 1008919572671741968))) (node (node (node (lf 3154255887) (lf 1008906379606097974) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648923) (lf 7305793448880598712356) (lf 103916399648923) (lf 103916399648923)) (lf 7315742795) (lf 3342709)) (node (node (lf 1269787) (lf 90163711868936) (lf 1269787) (lf 1269787)) (node (lf 7046995977) (lf 8707746006181656166450) (lf 7046995977) (lf 7046995977)) (lf 2023543) (lf 1135014318951071772)) (node (node (lf 352291) (lf 6936714439023520940044) (lf 352291) (lf 352291)) (node (lf 16443400389) (lf 1098987168514900038) (lf 16443400389) (lf 16443400389)) (lf 139104127525053) (lf 123156241973344)) (node (node (lf 33538661834789) (lf 765693306419363860) (lf 33538661834789) (lf 33538661834789)) (lf 1827031) (lf 3195173) (lf 9297861658262689251352))))) (node (node (node (node (node (lf 1106053) (lf 83570400264216) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 7748434233061047418900) (lf 64324987412501) (lf 64324987412501)) (lf 140752589668572) (lf 3162411)) (node (node (lf 1140957193) (lf 9298276008120105762874) (lf 1140957193) (lf 1140957193)) (node (lf 138001260109995) (lf 9002893903664964468772) (lf 138001260109995) (lf 138001260109995)) (lf 15906726091) (lf 3449251)) (node (node (lf 10537361555) (lf 1044925280483049480) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 9002956961756329164850) (lf 1663051) (lf 1663051)) (lf 16712130803) (lf 102265520603180)) (node (node (lf 1466531) (lf 8117306059743079727116) (lf 1466531) (lf 1466531)) (node (lf 16443482261) (lf 1062977062656868440) (lf 16443482261) (lf 16443482261)) (lf 9335178535360133824700) (lf 136350381572208))) (node (node (node (lf 2483101701) (lf 1134992876326191132) (lf 2483101701) (lf 2483101701)) (node (lf 99517816152213) (lf 8117450179329202356244) (lf 99517816152213) (lf 99517816152213)) (lf 1892547) (lf 3211577)) (node (node (lf 10182836929063844724740) (lf 1135026961187209306) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107381) (lf 91265371144230) (lf 12685107381) (lf 12685107381)) (lf 16980484325) (lf 3539327)) (node (node (lf 85837127663781805736280084) (lf 1098976173398310920) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906463885) (lf 108857557303352) (lf 15906463885) (lf 15906463885)) (lf 113643749955258445950943288) (lf 119857706909742)) (node (node (lf 15570616484) (lf 6936777489418304241676) (lf 15570616484) (lf 15570616484)) (lf 6510288983) (lf 1153058960071049438) (lf 3087368208))) (node (node (node (lf 2617319431) (lf 98963563118636) (lf 2617319431) (lf 2617319431)) (node (lf 31339772698647) (lf 8117333094534983532580) (lf 31339772698647) (lf 31339772698647)) (lf 7852564517) (lf 3359067)) (node (node (lf 3691192343) (lf 108858027212870) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 8560136020396645777450) (lf 680003) (lf 680003)) (lf 16443662515) (lf 136350381572112)) (node (node (lf 221207) (lf 1044938474622779400) (lf 221207) (lf 221207)) (node (lf 1071978770998050958) (lf 8117450201319434911804) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16980599019) (lf 1135006073083625524)) (node (node (lf 59927477723173) (lf 9002857861673805905932) (lf 59927477723173) (lf 59927477723173)) (lf 9224371956933029609626) (lf 3252619) (lf 7516569616))) (node (node (node (lf 11476787339) (lf 102262098051118) (lf 11476787339) (lf 11476787339)) (node (lf 1405154423445291032) (lf 90165859516452) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 16040911047) (lf 3260781)) (node (node (lf 48932092846101) (lf 765693303332175880) (lf 48932092846101) (lf 48932092846101)) (node (lf 7047012421) (lf 891810587452309554) (lf 7047012421) (lf 7047012421)) (lf 16980549875) (lf 878300893853155356)) (node (node (lf 6509830173) (lf 1099008059235991560) (lf 6509830173) (lf 6509830173)) (node (lf 12470512453668770955282) (lf 8707755023276515573828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 114852675792889672121417788) (lf 981902379597906006)) (node (node (lf 102816619585683) (lf 6936714443421567451156) (lf 102816619585683) (lf 102816619585683)) (lf 15101304989) (lf 3408153) (lf 1008926169741606928)))) (node (node (node (node (lf 1597573) (lf 927825093638864920) (lf 1597573) (lf 1597573)) (node (lf 31339638464533) (lf 846758097833099284) (lf 31339638464533) (lf 31339638464533)) (lf 140752589668512) (lf 3408175)) (node (node (lf 10134659219) (lf 1008919573745631310) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486385306) (lf 7748542328248197529636) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16846250155) (lf 3375485)) (node (node (lf 12550627475) (lf 93462246801416) (lf 12550627475) (lf 12550627475)) (node (lf 14698537163) (lf 103359999082552) (lf 14698537163) (lf 14698537163)) (lf 16577880279) (lf 123156241842220)) (node (node (lf 10773348923200854310916) (lf 6936723446222775697420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 134155184259220) (lf 1007727) (lf 83565836697616))) (node (node (node (lf 4630618117) (lf 8265069172313467502620) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460773) (lf 7748542319452104507412) (lf 134702859460773) (lf 134702859460773)) (lf 1925283) (lf 3440955)) (node (node (lf 10537312403) (lf 9298276029010826690656) (lf 10537312403) (lf 10537312403)) (node (lf 12685058205) (lf 8707664936990316838954) (lf 12685058205) (lf 12685058205)) (lf 7449927727) (lf 10939121680)) (node (node (lf 86322065875085) (lf 115454224302088) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906611341) (lf 120952453791800) (lf 15906611341) (lf 15906611341)) (lf 141303956283625) (lf 10939662382)) (node (node (lf 102266058326154) (lf 9002812825677532119052) (lf 102266058326154) (lf 102266058326154)) (lf 5973401625) (lf 8658067553) (lf 113254932512784))) (node (node (node (lf 13355901063) (lf 1008919572671741996) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 801730897383931940) (lf 100617327796375) (lf 100617327796375)) (lf 15638241477) (lf 3293533)) (node (node (lf 10268893319) (lf 666609712007053320) (lf 10268893319) (lf 10268893319)) (node (lf 1728707) (lf 882798991359115306) (lf 1728707) (lf 1728707)) (lf 16846315699) (lf 89620398587928)) (node (node (lf 86441664369572614215221262) (lf 107758045659144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 925775) (lf 990895278289256508) (lf 925775) (lf 925775)) (lf 16846315707) (lf 100066497790006)) (node (node (lf 25841409253391) (lf 8560172032700990390284) (lf 25841409253391) (lf 25841409253391)) (lf 53332555816989) (lf 3383707) (lf 98963563118608))) (node (node (node (lf 1155085) (lf 123152819290158) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 1098968476816965668) (lf 1531963) (lf 1531963)) (lf 15503777959) (lf 3441009)) (node (node (lf 84628054252200188107210760) (lf 882786895388639240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 581641) (lf 1044932977064607794) (lf 581641) (lf 581641)) (lf 16712114405) (lf 981874339434151964)) (node (node (lf 10805813401) (lf 7305577262904345001996) (lf 10805813401) (lf 10805813401)) (node (lf 16309248211) (lf 1062957271447437380) (lf 16309248211) (lf 16309248211)) (lf 139105067180221) (lf 1135024766928781398)) (node (node (lf 8929061900174174208146) (lf 8117306064141126238228) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1810589) (lf 3391773) (lf 1135030259721961488)))) (node (node (node (node (lf 1204363) (lf 8265123213309972791320) (lf 1204363) (lf 1204363)) (node (lf 64325524299813) (lf 1044916484390191124) (lf 64325524299813) (lf 64325524299813)) (lf 106994141370981130044981282) (lf 3375413)) (node (node (lf 12013723795) (lf 8265123247394833252438) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504349) (lf 1098968476817227812) (lf 33539064504349) (lf 33539064504349)) (lf 68727060930605) (lf 3473789)) (node (node (lf 14698373275) (lf 93464394285064) (lf 14698373275) (lf 14698373275)) (node (lf 14698504331) (lf 1098981670956531768) (lf 14698504331) (lf 14698504331)) (lf 16577650871) (lf 136352529055788)) (node (node (lf 15369412773) (lf 6936741460621285212172) (lf 15369412773) (lf 15369412773)) (lf 48934106587207) (lf 2105591) (lf 83570400100368))) (node (node (node (lf 10000375941) (lf 9150566931048665137180) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675319574692) (lf 1098959680724205588) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1876069) (lf 3547567)) (node (node (lf 10268876933) (lf 122608834625544) (lf 10268876933) (lf 10268876933)) (node (lf 516155) (lf 891806189405798442) (lf 516155) (lf 516155)) (lf 62129856946281) (lf 102265520603152)) (node (node (lf 121508719730829) (lf 129749620293640) (lf 121508719730829) (lf 121508719730829)) (node (lf 129757137682572) (lf 1044956066809086008) (lf 129757137682572) (lf 129757137682572)) (lf 136905708437736) (lf 819754099167117364)) (node (node (lf 1053944578863022218) (lf 990868890009927692) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 66526963769369) (lf 17249050873) (lf 7516553232))) (node (node (node (lf 1138699) (lf 1117012562409111596) (lf 1138699) (lf 1138699)) (node (lf 135252212596902) (lf 7748434241857140441124) (lf 135252212596902) (lf 135252212596902)) (lf 15906676901) (lf 3408225)) (node (node (lf 14429642899) (lf 846753699786227720) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 8560181056392919564330) (lf 1630279) (lf 1630279)) (lf 68727597867061) (lf 963877532842246168)) (node (node (lf 1826977) (lf 108857557303304) (lf 1826977) (lf 1826977)) (node (lf 7583948817) (lf 8560280145480326545468) (lf 7583948817) (lf 7583948817)) (lf 9298289549712696230074) (lf 1008908582051905594)) (node (node (lf 32439284441139) (lf 990868890010189836) (lf 32439284441139) (lf 32439284441139)) (lf 15101305051) (lf 3244301) (lf 1008908577555300368))) (node (node (node (lf 10537246859) (lf 927840486801653812) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558541550665754) (lf 8560136017098110894116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16712016103) (lf 3228021)) (node (node (lf 10268885140) (lf 1098959680723648520) (lf 10268885140) (lf 10268885140)) (node (lf 565257) (lf 7305793456577180106802) (lf 565257) (lf 565257)) (lf 16980549813) (lf 89620667564060)) (node (node (lf 15100813465) (lf 6272631652368769122316) (lf 15100813465) (lf 15100813465)) (node (lf 14832787653) (lf 9003074065242245660740) (lf 14832787653) (lf 14832787653)) (lf 139104664527069) (lf 1117012565295038554)) (node (node (lf 31339638579237) (lf 765693304271880212) (lf 31339638579237) (lf 31339638579237)) (lf 778319) (lf 3408159) (lf 7895909108658213191704)))) (node (node (node (node (lf 1597587) (lf 9298167903037351002136) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 9002857866071852417044) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1876163) (lf 3408183)) (node (node (lf 1220629) (lf 1117010363386036310) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 6567806593440074252326) (lf 68723570860061) (lf 68723570860061)) (lf 13429788193594314407980) (lf 3383707)) (node (node (lf 51129237020685) (lf 882803388063301640) (lf 51129237020685) (lf 51129237020685)) (node (lf 15906463941) (lf 1044942872669356088) (lf 15906463941) (lf 15906463941)) (lf 66528306077753) (lf 102265520603182)) (node (node (lf 1035927981061849222) (lf 8560054939110678544396) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1108007568553951430) (lf 2056431) (lf 981870486713761808))) (node (node (node (lf 13221666949) (lf 1134992876326748188) (lf 13221666949) (lf 13221666949)) (node (lf 1098981675319459988) (lf 7231889378995314442276) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7852630117) (lf 3162443)) (node (node (lf 12147925125) (lf 765688908842614796) (lf 12147925125) (lf 12147925125)) (node (lf 2105533) (lf 1098971775351849002) (lf 2105533) (lf 2105533)) (lf 7852679219) (lf 119857706909712)) (node (node (lf 8117414157133615939724) (lf 909830483788398600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7449731147) (lf 1099008059235991608) (lf 7449731147) (lf 7449731147)) (lf 8389615707) (lf 981891933230809140)) (node (node (lf 33538124898317) (lf 846753701665669132) (lf 33538124898317) (lf 33538124898317)) (lf 104576584825608357357895706) (lf 2105593) (lf 113254932529168))) (node (node (node (lf 9597722763) (lf 1135030259721961516) (lf 9597722763) (lf 9597722763)) (node (lf 31339772813337) (lf 9002812838871671652388) (lf 31339772813337) (lf 31339772813337)) (lf 9003074085041038983332) (lf 3539297)) (node (node (lf 7896026202252887867526) (lf 1044912086343319560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1035941177349128326) (lf 8707908131370195288106) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13724936101522781798452) (lf 1134996726496591896)) (node (node (lf 1826967) (lf 129749620555784) (lf 1826967) (lf 1826967)) (node (lf 7584096273) (lf 9003074060844199149628) (lf 7584096273) (lf 7584096273)) (lf 68727329235005) (lf 1135009371618508858)) (node (node (lf 100617462112403) (lf 9003074034455920082956) (lf 100617462112403) (lf 100617462112403)) (lf 16980353243) (lf 3277077) (lf 113257214492688))) (node (node (node (lf 5301739535) (lf 8265069188806141919290) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393267) (lf 7748515306650433257508) (lf 138001394393267) (lf 138001394393267)) (lf 7315742763) (lf 3252619)) (node (node (lf 3959660571) (lf 846766893925957640) (lf 3959660571) (lf 3959660571)) (node (lf 860249) (lf 9002893911361545863218) (lf 860249) (lf 860249)) (lf 8121147479) (lf 10939121708)) (node (node (lf 417827) (lf 7231862344203410636812) (lf 417827) (lf 417827)) (node (lf 14161584277) (lf 8707908146763358076998) (lf 14161584277) (lf 14161584277)) (lf 9445872513900345131228) (lf 123158389456992)) (node (node (lf 33538661834773) (lf 8707628896098669903892) (lf 33538661834773) (lf 33538661834773)) (lf 1827023) (lf 3227941) (lf 810731499300421656))))))
set_option maxRecDepth 524288 in
private def p18275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c32745d98ca61762321c6530c8519c633986708c371a1c30d46458d0e191233cc6930d2118b6349862c8c331a4c30c460b8d26182a2fac69f0be9170e34f85c28c8f1a7c323462b8d3e18aa30ec69f0c3919b633686788c9b19b432646298cda18a2313c68d0c4d105e3458416800b1a2c00246418d1619022c9c6a70b251a7635085928cc31a942c945f98d46164a2fac69d0b25105e3308416829f17e40a745c38bea053a002c5c3000909ce15b827284ef0adc13b4279856e09e21dec3f307790e6e1fa839a861b0b141864309858a0c221b3c2c706cd10161f88404974f06145f443fb87f62e9a5eec18517b92eee2408bba8b9b13442e64bc188862f0219dc2b706750d2e1ff834a835f06140d741b3830a06ca0d8c18503610f061fd83c086370b3418d434587fe0d121a1c3ff06850d261ff8348833f060c0cf4b9580ce2e520f4c18703d107b60c381ec86eb0b3c1ba42e185960b821d2c3fd07490e8e1fe83a283e3061c0f841eb830e07aa0f7c18703dd06de0c281b685bf0b2c16f42db85960b6a16ec2cb05b90e7e1fe839e87430ff41d043c987f60f221e2c3fb07890f0e1fd83c2878f0fec1e3440987f21022203c3f9080d10361fc840c836b06140da4bb387fa2eca0a1c18702852fc622684fa8bd31a1c2f445f78bee053a5f7c42509f51886343862097db01240b04beb89ba18ec33d4be980ce06ca5f3c50d01a20962205c3e508152f9607f81268be718dc2f94be38a960a2a478c0d104a9237632c86858d0e1a12467cbe311ba048409188ce91bb23c408e88dc97c723b446b811f12892f862cb859d0afd2f7e16782c907212f76166849108692f6e01b84a288db11b423485a683b305fc0ec4bd98b760b025ebc17505620b020e9c07d03a52f562a5828e827f042c09f41b5892201b40da4bd38b56135c2b241998302116c114819897a305f402c81ac8c0f070c3034bcf921e27dc0728ab8979b16742ca8538979716b42b242d1805e0b425e3c15102b203ca5ddc17d00ba06b2461c18111852ee6262838c85a311041684607888211fc161817d00b200bc303463b8ca618ea5d8c15102b203e2508c45b09f5178632985e0918700e40cc48c188a615e427d45e38c7a18d42f14665884610942ab45c18b8205e416045858b76161232dc4ad057601f40e8402380b2008a30ac43f0aba1282306cba10bf517be29d85b70b4d177e2e0840e8baf03ac0728a108ba31a2c30a440f87f205e420740fb81f6111c2218b7681f72a1421f8a8681ef03dc0a980fa8b9b026c1ba424d857209322e5c69f0c19172632b85c78d2617ba2e2c1750a8f034c07c453b8a8e151421a43bf82020efa24dc65d0cb510de068817501f10cee2a1810504ed050e268809b03d905060a08151028503162fe80578d1a1742022c057008a2cc430185cb0c76113c58e84510586299c01a85cc80af0114598844f163a1144533803502f6113459a844b166610dc210841b031e06440de833b177101164988bbb178e2cac02b8ab900ba2f2c53384370a7611545998bcd031e18042e485df0bfe171c33285fb0b8a19042e1847d018a2cd402284b90935011623e817b058a2304461855b0aba2cbc1bb8385165a284c25e808d1762175c10d804502020d9a02bc931177614ec22a8b33178e2cac210841b00ae06ca5e6c421083606f419d81b3157114ee29d8930979724c422e853b85fa2c7229bc53b0b2e14da5ddc029004e2eec58e4bc7818a2cd421b8bc7163a117422a8a6716660c741908b2f136a156c0e484b9031e10445e4c67f0bfd2f1e17e8930978b156c25040238046021c039405788fa015a5e1c55b09bd2f060bd802d0392064a5dfc2c305a12ef60ba80f48cff19fc3324bb9838e08145dc8ab8977711745334bb9836a2c3c13d8aea818b11640628b1c976f180c0c74b278b9219e426f4607835a181c2e2863905a1173e28b80dd04b1173621b82d0818b0bdc498405788aa2ccc22e8a670676113c59884370832015c16284b9018a12745ce830a867706f40e48ab900c626d2062c01b00220cec19e82df164d011605480a7000a058c06281290bda17bc2e785cd0bea179c0a7804501dd2ed6223821b03252ece28b80dd07452ec60bd838306ee2cd4596821b011a064c5d7c0a91757180431fc66d0bbd175e221802d02f60b145d58b350436064c2fd85ff0b8a171c31f85d70cca0c2c5d6c07306ae12725d5c2c506fa0e0c5968b2f0776047c18680750c7e1a2c2e94ba98a5a14bc2d3452b8a5617ae2f5865d0d112e9e2a483c48947018c03d449f87f2103a208c4a30822127a048c47d0941023e048808f02c1162630a868b0ce9161e2c385950b112e460c3822b17212e9606880f0868f0ffc1a34ba38d1618fa119c23308b62e6a5d0c68b0c0d2e7e0698160973b18fc3458662973706040cc4b9981ae036c01040d581b2035401040cd819e0334010414d87f60c3c1a34149829a05242a082790ace2e5e315869f0d1d2e560c181ae9723024c26381ec9693054c0ac813e95eb2ce410b8a68840308045a282ff1691080617b82f5128d063e0bd818e83fb07f41008b9114f607dc57a41fd83fa08340fa820914bd2e4e2ca810b05192e460fd821114a108065c881fd83fa080410b8a4e83fb29bc0fe8af2972329845718205162d2e3e024804d02c1) (ReplayFast.packedGroup 6 0x10d23efc35b06b20d343ef4cb9809605825b2c19b04b525665b28cb912b20bb44a84cb999722d9617b8b64997325644a64b6586060bbc5b2495985ea0b8c4ac40c5818a015265bc4cb03dd1b5e1e784048dab1b5436b8434843f075c10f4c0b896210d21ecc3d91815318601a8c60836f018c0db4cb58b32167c2bf4cb382e20b02658c4f30a6d32be0b3812683b312fc0ec4bab811a2eaa656c4c709f52ebe0188baf032132ae0998bda9953122464f4ca7841e0642652c453118215e421584a8994709ec15a4ca1802e002c03d4c9f8af212a264ec133182931460468c5099370dd41c84c3780c606ca600c093044e300461b48a783da0a4241fc8a7107d137625e84dc9933005c06048a7914e0f3c4564c978126030264ac4950669324e04981ee99231224254445b88b608bc5cd4c8f898e024c11581ee8bf3149434285f8861311f41dd8308991b131c0f74c8b802201ea644c45b1185206627b8582902f096412d81e1033a10d23fcc7f91912205c1e9881899130f3c1e8881e846700f41194c878a862cec60b48cd919a0c0c45d45cd859e1732601c45718052f161168c028ad316bc2b447fd8aaa045c147405180a22f123fcc7f90ffa1fea321c5e10c86029c1d882c6990b07240e84c838376246a5dbc5d9176d2eb602d847d175932060f78c7f885606da63ec217038a064a039c05b00e531ee13d81ee97a311fc0e18bd098f3152c2c04c6198c2064a20bc449082d127623f849c882f00d420b4c77806a083c20b4c758a3e1372630cc610c0531a60e4818e8cd72f2424e433d897211f413ac49d18d219aa02ec05d09020cf413a4c73804e063a5d0c561012105f65d0817c98cb06c463281ae98e3024c0f845eb8bd603b2637c42b09f531b60f581e9084a31ae009819e80b301640394c698c0a063a62fc43b040e317a062c0c5031d317e25f8c5e98cf11bc028819e98cb108c008819e8123110c0c98bc90121318e0f98417882e2efa5d6c5fb0c0617fc5d185d90cfe2eb413a430d80ba12041864c618c762efa62fc51d09b9136e300866d09b5317604d84d103e1316e22e88c298b3016403a4c5780c606ba5d5c031014e2eac0c84c55871214d2629c46505c1314607380a68997133c2654c4f8a82159a0c5c031031531362cb83a4893f166424f40f381a603ca625c1170aaa0f12624c5b709da14d2623c5bd0a691a4e2de8692988b05dc1b24c4381fe150413b417982f21022620c5bd093d30fe22a84a8976b0a940d48bb4987b0f4c0944b3b8c5a1a724b9c1d509aa08f232fc6250cbd226e06a802103be0962418c359069a20c240ec81d167614845c6481d8a3a148c59f4811913620741d6881091370ebc1dc889a90b321741dc8804904f048409189729043208442c83cf104d20861e683d31041204e1da88128ffb0f343fe481387660e9c4094c3b89fe14a261cc369073d3036085816081df014c077489582e22f62448c1b3096230323f0c7e111561fc41aa88948fc31f841af835711211f863f683530fc12fe60d48bf8986f089c6014c3583e60f1c0fe4c3382e20acc5ec4bff822a045c5ff828e84f3056c5d3828e816f150c13c40ad815a02dc0104c3186d20e8a617c45309f530b60518163024d30ae29f85669853084c103824c984f30640934c1783ae0cea1e3c09303d10c5e06e83a4829306a40a442798352196c60b8278822b0c5c08a83c6984b03e407b80b70199308e00980c08bcf179c0924c218196141432e4c1f878e30760ad834698372fec09446a387b61a8a60cc5f10c61305e316860e982b00dc03d4c1382b60f1a304c5e10c1130464e080871289303e0b984088d0f1a1c2024c0d89220d1a43dc46b05c11f463e8835d10f5302e1878409080e05442ca83c69813171c0944bff836606bc2488bfe973f115c5cd410981fe2e7a083c107021200825cfc29f173d03be06380ee8bb7176c3354c078a1e169a265c4cb0b4d30160b8813e980700f45cd45b98aa60a3a1b2c5b906c906ae14f81aa976b03fc5cfc54104f1198e1fe8b9e8c7b06a413c43eb8b720faa31bc0b501ed140e0868bb4895f16e41f48406882f0644302863c879315541e441ab8a8203fc15b83d30b5e059c1f886550cae18ac2e3867904f209dc09381290ace159431b805908fe12fc045849d0cc62e842e884170356076428184af0be9300620e81ec97ff045c1e34bfd8b8e17da5fdc5f30d352fe6082854304f12fde4cd81c915b92fd60aa815d01e52fce068825a97d311941a14bc588de0b825e1c17307ce10225dac30f078d1a9e22181c917821a965e484a0829315042b381490d1e172c0d646a3861e1a8608b8555078d0fae1f586928d3f03fc09445e78b8e179a349c17308191a4629f83bc8d1b057407c468b880a159c343c6790cad19ce0bb849e8cbb053c330430b8a7e0c2a329c5af0c930f4c202460b813613440f741cd8c16073231bc565087e159a205c43f17850efe21f8bc486cb0fe420541d38576074a011c1c300450c2e1f983be83a300c45da418b82f6062a0d6c2bb03a105f60be81ac835705f40d54275858a0c2a125c2b90495076e15b8274832305ec0c8418d82f606320c9c17b032505fe0bf81da858f0b1c1b246338c6e18ca312c6370c49053e32e814e8be319742f846358cba1922302c6350c09176e31a85da8c9f)) (q (ReplayFast.packedGroup 6 0x13042d34d7182ca0a94038812886df15341b74d6f889611ea6b6c5090a0e10d26b5c5bf1ad114c62858530873703241d8839a9ad30abc6594d6795d62cd41028a669acb08bc6444d638b7a101a6b0c46b0b4d2df665e847a96e32dc45be896090ef16f420647cb90ee0d741a787ca9abf352c1a14d5d898e07c26adc419084612a253bc1c114ed356616d8d4b85c2012c1a3412d82ca0a94038812c99db0ac427b83ed0b0d31062e7860b17652eae0bb8c40965311245d5408d811a022c57c4b1f914222b41e8883885db0bb458f82e3165112d624684b488831254220436b8a1e0daa508c229142133762888cec99ab098c66e4c69888631a2664c51719a9190e0468642998b08d42bc823a976f33145db8cc8938b072451d49998b6610124bfc977138925f64be81c9038628fa4bec999037a25fa4bbc97712f928f654d8d4b13b925de0e581c1038e25da4beca3d12fa06f44cb4a3d839228f26a9ca77138606ec5634d1b9a360bcc180892a97ef2fdc6a94d579aae355225ac4690969355e51d81c312f5355653689b903762af251ec1c3039628f2469cd5511a52fde5fb8a45038626126aac1c3039223e26a9cadd13b606ec54a4d51937e29cc0dd8ac2971b06fc47c443d887a2e3240cc2b11031353e25e84de818b011c0624d4d94520bdc4794d379a6e244c17a89189a6f0c0c69b48d391a606f44684d4b83762b7a641c8e1190624225fbc1bd17ed35264f680e314cd289651280e31639351e5428ad303722d2a6a2c0cd01f1350e0dc8b529a8307243524d3f806223ba69ec4430321110622080fa9a77243c0de88fc956b2ad40de8a6285db0bd41768b18910704044414a799386072453b49c5938a2b240dd8a78995f04041e78cae9a73060c0c081a69a6f0bdc5684d35817a08fa092c5f1024919c633884ba9a6703945074cf7876a202240bccf7102d346e5988ce7860624c202cc1bb00b1334e1d988588d3b026c1c8456799ce159a30dc61b043d18ce15b850104c2075c2c986250c66051e5b1814704ed18b60eb869d0c5a2252324c5ab076e1922434c265076e334a03fc07f00fa21a25fdc2a317f52fb65078ae3040629822d2c5a51a362fb40cf4d3181a2346a68bc1dd1a2e0a325bec2e916f91f8e1a687e299370f6c64d4095812a0e2a697c60b191e0e32696c15304b520361ac834f10191a1e1e986868497031c1254d2b898e07b2685c59f0b420dcc6854d1b809a346a5bdc36d0745255e5bd830305da255a5bdc95d05de2dea44dc0d91135204e22784609023204c4084d299a4e34a43c04d278766349a694c3a70ed9349e1d687689a37167c2d285991a3528462638a109a4b018402f81609a4700ec03d4d21813209f40f44d1f891a06ca68ec06902c1346e236819e9a330ecc1d3889e9a2f056412c4d15859e0b241c54d138a3e2572688c2fd11b52e1628f8b849a1f0f6c1e04b97976a2e5c6274d0d80220b7a685c4e709a52fee29f83d102022fea684c48d0361341e01c84a2999b031c2808ccc9a0b0d6c3d74d03817203da680c425085612d25fdc12717f62f4a67fc5010bd5334e2d780a307a6334a1b5c36b074533f60ac829086df0dbc18783c099f700dc0604cf9890612a267bc183030e095a67ac48d186d334e0b184050cb2195c2f485c719a603b2679c895053e03fc613446188c211ea605c4b3181507960f2828c81b70e8c1cf80db05bd33c616782cb073d33be0c382cf09a210d238bc7150e2e10d2388c70f0e2210d2676c1e104b1214e676885d074e214a676c3b3075a2142544ca8905d22a0a675c08502c11ebe1a687ae99d314fc080856519cf2fec09346878d0e313a672c62b176917ae2f58528990f09ec0d8425d87e6321a06ec0dd04b915a63438568909321741318848990f0ae46434ce38b3216842994ce185560ac40f74cdf876a0ee44554cdd818e2d8a66dc1670d3f0a6c34f45e78146179a1cdc4ff0735179e0b185e701d9336617e82f114f913e627c845e99af0ebc4294cd581ba096a667c3590f6921de3e7835110ed331e0eb87ac96ff258c5b982e916fd30ae1ae834f0f5d2ede6638cc4828b02646674059805a2edc02c412d8202306c615412b825605140964cd3828e049a63dc22518f5334654d890905fa2a12661c061198514ae08b829081df140429580ee999f09f40f74ccd8bd218843428b6301da081c2944ccb8b56135c294465d8a02031c32e4c8b800e322a664c8050752200a663c3b707622142662c80910ba0eac4294cc3826201ea03ac03700e9009601289009977024c0f64b89811e03025b3c2f105fa2d9a054c51f171101d609980c1002e01ea001c0a9000601d20ecc08b03b131d63cd87ad053e1eea062c027018910ee21d8c74994f00cc5df4c3d82ce30f2077c16901dd2ffe2aa8bfe993f118465d46d782ce1b5a634c02d18d132160188ca69887114c64f4b6582f63212017c02f177d036606c8b64912b0a7c621450387c610221f0c2af11290b461f0850285870b0c16841d182f607425ebc5bb17ad3306085829098c311246304c63806a318a65fc31301020d1218bc517062d32f623084630b4d2d8e280824c911f083c109890a85bb013c16e47df8fbe0bdc1778b628fbf255c171894e8fbb1f7c3ee835106ba223a3eec7df0fba0d3c3f5448b89160c6a65dc4830896) (ReplayFast.packedGroup 6 0x18245d587688c132f7c2bd876f09aa2f9c3a58293079616bc1ed87670a7e15943478d1d0c56305c3a985e3803610b40ba814b01ea06cc5e68cfc88270b2c16784130922083c2eecae7072e2ba2248c2cb059e295c1cb8a54814f02340f98431083e03841638bdf09aa15ec27d83af014d104e16582cf140e0e5c50242c7803e003c6c140a7811a07cc14983cb0862007c16682cf014e07b40f78c1b07921dbc3b382a90dda028c0b18ce90b5a1daa053c08d0592029c5298ae515fe083c24840a7811a029c081c3ef0dd9029e07081f3003e003c165811b014603041728a04811b029c046813502060b1c11182eb05960b2457b8a5506c7112463142c7803e003c0608c590e75040e218801f0206088c0f683ad074e1f443a1850d188d040e08182cb059e0eb41728a55160226ac5828449097a2fac017410385920b2c1678af9072e2bda053cbdf011b10c400f841f0af60e1c08184fb011a07b40f7827b059e0b341e4873f04de31f439d82cb058e0e5c1b180a7082629944f580e701ee1b42209cc7d0e760e5c1658413136625bc0738b28882731f439d84130da20eac1f1874288272e940b786b30dce01c463040a785920b2c1668b19139229f45658b611442039c01681bb014e18245dd42c7859e0b241798acd139629fc0dd870282070894046c2c9059e362408183970bc6294c4d48a0315ca00b40468c510bba18fc3208601058e104c64245e39b120b94081c2c905962bdc52a8a0515ce040c2248ca70bc631426c4c2c905960b3c57c82e51601361e0e48a729b0b07244da4d83826a03026c0c50d04ad35fe05c83909afb042c1444d7b95d6081459a4275804e110c13a4d7985920b2c3ef48bd83ba095c12a859d1179353e11683909a3b0b2416683349a2b04cc03d477b883e003c5cd46fd8b3a165429a43bd8b3a16021ccc399077919ce14e81488b7b16f41f1867319191bc6378877b0df9313e24b8c4e9a1f05441604ceb986601ea637c431083e0b24167838d18de0e2a665c4971aa91dee3bd8784991b007c164800f059e0e341c584f301811dee1e7877a94b72a6452d81fb14d11bc637883d107a61dca378c6f5079a1bc263ec50b19e131e60ee823698df02f427d4c5985960b3c06983a0950f05dc43b46d789da34521fdcc8d0c1602641fd465581fe059c2d983a90dae196432a86570d0a18ac2e3833b024e07e41038c3a945705c4157813c8cbf05ac324865f19a913c65438b23041e28aa18dc4f10a6d01ae035831a9863120c24285a6983f34946754869854621a260ec21104122d5260dc50d1891301e20d8c6e96f7026c5d944eb8a162dea18cc0810631138627084eb086902a60548b8697e716fc44a4bbd8b7631e20bfc4bf02fd0c6618c83469773177c3da4b8f8a160e8a06ec51701b912461c38a0280db01b424881b296c7109420e847a95a714345f9412981fe0a7c09443f18b7e0fc24e8c1af01022e3a4d0cbb909f5262e1c1813c92fb075c57148c787fa301a1b8c4cb03e104460888371078523162238c7c917b056414641e58a9e079245cc54b0b09029614c80a4916b16fc65948b3835e019c68e48958a1a14e2446c47708f210d2335c98b03722682319c429084211ea30dc1cb12f5185e211841b08f5176e28682588ad3041c09c44b792fa2b4c54281bb13a11286221866b18d10ffe23f84a084ef176c62c421d83e6309a0edc3fd07fe0b6a02cc08700b1052e22584a8828f16bc2b44103806a00cc4f140a584c2075c28085410b56135c0a386170d021a3c10f821d1996149c2b18439029618bc44a827703b6040c0de8031031e180c2f083b90149052e26b85410b56075c13081470d1e158c2b283cb0a021a042938617043e332c04f862119aa2d8c061814b0c6612dc1d98179177a206a0a3c61d0c56051a277c61b0c5d12ee2b1858f0975138e27784e308690b6e23282da822b0f7c08a488b86d20f0a3edcc1b0ac91d8e41c835d0f4115461f18a888a070c3c60f43f7822e155414643f182ea0b021ebc4b305b20d2206dc50301b60fc41fb80db0a06165c1eb8c3102a610221fbc3f707ea1544446835d0fb5154606d83d90a050fc61eb840681b7036c1f882eb060222d21f8c8c705de22e206dc3f107ee15441fa888b116630743b1850f01b522ce462846511791d8e1f883f70aa21d8c3b083f51116140c459854d086a307418a8d0e983b0da428145518a0615441b483f507e230722a8c503061e140c1ed855081df098c07748898b3214d2207c5bd081d140e6a788b307ee0fcc1fa850307c6101c20485990b7a054c6bc847b08ca062c4444d79918a22f2281c1550a05353e1f983f10fce0d744504c1d8fca0d7444c4c1386860d142cf8c128aa30f041e1859f18390f2608b83c8821306a4084454d8a9a154421a455f888e157c10b8d4e9aef356c6b74d7588c211ec23283489ae7118c2878434919700e403d443b842610ea45ec8cb060222f2462c2ff060622e2459c2d31ae6231418088b29ae70bdc17988b899b3017c032834691130d244444c27808211745cd4b8f9a1206d41a34ad18a1a169a077c3b901dd2a260bb8408920716641a444cd971e067a264cacb15a20bc448944c38986336454444c3920e240417389028317144c1d2410981fe309c08440a1899a13242d3405580aa02840c544c18986))) (q (q (ReplayFast.packedGroup 6 0x1c9c0c3818502fa1b8c172830a860f1c6c183830b8bbe1ca2183c2ab0e6a0a4c0c3818502fa1b8c08b87270616135426b8733060e0ae2185c2ab0e6a061c0c2817d0dc6045c393829305ca027c07b43078c4a17cc0c38183030a16fc37e8d810a6a0a2c38e84fd0a160a3414987230e3632bc0658c288573045c393853f0b5e0f3c0c381810d36192c2b2830b09aa0ae43998bd30e360a9c11b42b9860e045c39383f3030e060c0c285bf0dfa360429a82910e3a13f42d0815b0572164c1a3833f0e41045e08b83ea851b16742cb82a71a1e0a32213c501018e17a4310868501da3354294809f12e5107e14682890827123c61b410982160424147440d8fbe0bcc18082eb12990fae0c381850aaa0a421f4ca67166606f455c43e59a7624da1e4c1b317ed0eae1f48a868733234c64143978c4e17f21c6c59f0b050b8e17e8ad6859f068c44a42cd8a1a096a165c07d17fa35c2164c2a919650b1e0ba85bb05560b02077c5b108ea03ba151c3ed07250a5e14b83cf0ca905f61548d7c82ef135c02e41098b2a32ca081c19f034d00be14f8be4803f0544147401b85120a2c0a885950581003e6bc82cb059e003c00d8cf10742165c0a9840d0205006e007801b0afa05dc543877f0afa003c00d8177150e05f43c282c70e860f9401786f502120fd4218801f059a0b3c17185ad05460f241e0875903de14f45f3874d0a0a18b2151c57d001e006c0bb8a8702fa1e142d682e3005e1bd4163874305460b3c164838b09aa0f9408483f50de21dcc080853f17961a643478635073217d21b2cce117b10b961e781670b5e33a20bec00f0dad0426017801b001e0b2416682cf0dda0e2c1c684d5013e02e439d81090ed2059c0bb84ed0ede0f4c2d782a319d21d9c1e48753191e33cc5f381d70e9505de00d8d2902130b3c00782c9071a02e41c58431083e05dc43b836509f500be00d800f05920b3c05a838c8037003c017801b02f21da200dc00f003632341d783ad0db9006e007810900360fac6374109801e1a4c209402f8862107c2168427074e1242007c02f07de003a00dc6d907621e02007c01b001e01ea017c17d08020424693810902fa00bc172876d0756340c36e42e582fa0e9c0be8109005e0b1c218841f085a109c248402f8ef600ba0bec02f083e003c1f181090ed205f417287810762120436c42e582fa00bc20f800f17360b2416784f31a9d05f61f181090ed205f41cb82cb05ca0bec49e417d87c60fb43c283ef02fa1bd2240cb9b05920b3c1178d7e858f0b241678480805f0b1c01743e585761caa017c3e3005e0e9c3bf42c787c60b1c1ae86c285c712b439542c7874e00be017810987c6040e63e8103076a0ee43c0410398b231f436c83b30db900be2d4802f0ed20f9c2de402f805e0f941f6876f05260f2c218841f085a109c17186d502d60424163873b17be1354081816b0b5e0f2c0518ce907b61d9a084c72505260b2416782a71ad613cc3a986ed07221c2c04f810885c70fb416482cf05c6120439d42e383aa2f9c3a5876f07960b2416582cd059e075c3a983c905521d9c37685e303f6081453182e314c9178e0b385af05260b241668ce9013e178c19a45dd817208d21f2c3e50b530f8c694456789e608da1f2c51b07de16fc1f2876f0b52343c2b345a98b5e16f43b4456787de1bb428d83e50ede1c9401781d50796006c216870b03660a941448977172e1d4a1f2c3e50ace1da2240c4f31afd05f6218841f085a109c1528710805f00bc0be83e31a4d00be1f1802e872f0b2416582cf16860e5c5a0402f82fa00bc240817d0afb0e9c35e835f0ed5159e218841f085a109c3b683f109230ed436a44818f021da41f88413875e1b620bec02f19e20b2c16781358b2e0e84046c153058100be16482cf011a07cc0178c7d18b20b1c09a857b072104d6218841f05920b3c27d8390814f143429a402f811a07cc218841f005e146c0538bdf0af613ea053c08d070e00bc053843103e6007c0f682c9059604d42908ae505ca2b9a09ac43103e6007c0f68af30c7e09843a540a783e6003c09a801f086e030202eca6f157e06ec4dd402f811a07cc1498431003e107c2168427059a0b3c05383ef082607b40f783c9005e1db436a8c1b0a1a01740ba8ba480bb1d9c3b7853f0dda04041e582c9059a027c1c38535188e16a43b48167192a159a017c43103e6007c0f7827b04de0b2c017857b070e05f424084910afa177402e89b3041e25ba2eec2cb059a28b41078b248afb2adc10789f889230b241658b19041e2882240c2c9059629f452089810c0e2a2c20f842d095105f616482cf072e12440be82e514fd05f616482cd059e083c4b88a23145e01744fd402f886207cc00f81ef04f609bc16482cd059e00bc0be8397170227545488adb00ba2daa0bec2c905960b345bc89d316d22a3456c805d80b600b422481bb090205f45df402f85920b2c166805d0afa111c1088b2513662adc58c805b005e06ec240817d82fa18e22bec41f085a0b241658a7d148226043038a8b0afa12a202ec2c9059a0b3c1cb8491042229fc547898314861114017863917460172248c2c9059e0b9458d4413811a0b2c1678609082612441c3863f0422177231fc2cb059e2c1c1cb8b048c130fb4046876d085a109c053841f08621b5430483870a6e10b40a58d1c8c13) (ReplayFast.packedGroup 6 0xa6437986ab06be1bda14cc1870306061414d8aa3155a265c03882990d6a090c0eb82d70d610c1e18583d3060d0c2e37783cd0de50c1e1e88770852b1d240be875c85130f9c09e417d830e060c6c040fd805e061c210842f030a0a6407e82890e9e0a540be874909521c1424b829d03522b2214ac0fd05120a643748181084200642178185001a12a403d8705054a25fa144c0fd030e06042e0828906160cfc11a8237013e135414a86c50db61e1c3be8169018e098c1db85ab19fd0a560c08187051208d418580bd067e170407e8421003210bc0c2800d095201ec10f897f054a2fdc183839a85130a241fa8744851310cc0c3801d0302108400c842f030a00340fe84fb0b7e0fc465982c10182054414484a900f60a544bf8bed04be1b321fac5c10d620d7c3a040fd8d920a643a883f50866061c0c084210f1203f419f84fb03fa1d1a14cc18703060a2e12b82550b2e023207ec6df02d20fd43c5802f00fa03f43af82990e3103f62d8802f095a0aec0c38185022e0a2c14487790a7a03f41f9865c85331b7c1fa878b04c605a42d8802f030206a432d86110c4233540eb8747084e170414c878287eb061c00e8183030a00342df83f1061632cc1608d810dbe1d1c37d80c102a21d44051828904be0a5450743eb8dd601c435b439b830e0614152829d0eae05f4379436182ea2f6219fc18703021772185c1870302159a183c6cb076e1be214cc6df076e1e2a14ac2950e021ce414e8746852b0a5414c82a10e0d0a5638c82950ebd0b964f881f914b90ae60c381830186092412a8704824b0494360423d86be0d5c3b0421f8d5a0d7c387412586a61ae2065c187030a3302059c1bb122100be37f81250e3a02cc367802f0302060c11e87330a02098c172821f0e360ac439a85ab01961a0c2938473034d032e172821f0e360ac439a82b90e3e1504065802f0cf20cfa10fc2e5024a1c7405986cf047a1ccc13180cb005e0ae438f81d7014a335439a861f0566186437180a3043d0b96092871d01661b3c11e873304c6032c15c871f030e0b5c4be871a85af061c0c08421085e061411b8a61156613dc0de84a9162908f6092871d0196061c00c8183001a16fc357823d19661b8c03d8071131e26c412189a6847b1abc0c1872f024a1c7405986cf030e108400c842f001a08f412f871b056235ac39a84a90dc601ec24b80711322090c4d6423d8302049438e82b90e3e061c16b871b03ae08f452742d783021cbc2108019085e061400682b11ad61cd4254807b1995049605986cf030e060c06e87230192032c15c871f003a06040c2800d1b02095c12a873309fa165c2d0815302ba0ec416081250e6a30cc15886e301821c6c37f80ff014609944f285e7037627da092c733019600bc15c871f0a8216ac397812506161bfa092c0b30d9e0fd415c871f056e1a5434786450bea0e6c25582d706921c82059c187030602cc478871c816705d4065802f05721c7c09282e50e362f5c05987350dc61bfc2a080ff0d5e0c1c2f88699067f1cbc185c5ad092e158a183c0711ae230f41e588770e510b9609283f105721c7c0eb802f030e060400c842f030a003437f872f047a297c51c8c4314ba125c0e1873519d625e211ec72f0dfe00bc0c38421003210bc0c2800d047a083c18382e50952310c6198ab100f606ec4d743078dfe061c00c8185037a125c0e489f50e6a264c6198c1485cb061c00c8185141a2abc0dd8c9d135908f60c3842f030a2bcc5558c43037a2bc2092c0cb005e0ae438f8433030e06040c287331a061c6c0eb826115e62b8c5558a4f1182049457840b3830e060405982af046904960de86fe81970a4c15c871f030e0604065871b046e08d427b8735053e0b92017c02f0526135415c871f030e0604092871b047a1bfc14d82e5817a1b8a092c02f01970ae438f82950dfd00be065871b005e1cd426b873305721c7c0c38181084210bc0c18d810e3a075c37f872f0952125c578821114b900be0178c330dc5032e01786e309aa061c0c082af017a08f2017c4d5030e0604017873501960b9438d40cb824a1b3c06587330236007400681f304ca028c060824d830e0604500820513c904960658733005e1cd408d82b90e3e061c0c08019030606140068bd70e3623c438e86ff04c2075c5278aab037601ec4d240cb805e1cd426a818703020c1c38d80cb0436081c1098a4e819713540178735060e0ae438f811b003a0034185802f0e6a12bc39486ff02ce1354183871b05721c7c07f81870302060c0c28ad318921c7427e850b03ae1c8c065833f1556093452786230376049219fc187030208441d38a5886171b3c0608360860f061c0c082e5856208da017c2b90e3e0b9418586cf02c60fac04f86ff060e00bc2f88699067e1cba1f5c4d505721c7c1b0c1870302060c6c0823b0e3a1c6c12f81d701462802185c2e50ab21354185433f8b5a313a185c3f10572046c15a818703020c2a172c4d5030e060439984d70e360b94367830b817208ea172c2e5060f0f4c18542e582c61ccc15c871f030e060411d809f005e171c32b864906150ae60c3818505720a9c00d42b9830e061400d871b030e06140be86e3022e1c9c080801d001a0a4c155873507a20c1c36780c1185a028c2f685f30c8e1a441b082e509aa0cfc15c8728867f0f8c1c742e5822e)) (q (ReplayFast.packedGroup 6 0x35c43ad8ce50bd905f607e8293005e1bdc05b86ea826703f4149802f0eea1d5438684ad092e052208bc55901fa1d1438082b50dca16b424b8117025a1cf2074c019001a01ec2ac8125084210bc1e58179060e0c3c254833681970da417040c589aa08ea02ec97b137608144d24015802a13ec07e802f039e032c062871300ba06a4155875a8197073c00a84fb01fa00bc15f82c90be6031202ec019001a01ec27d8015018a07cc07e8181084210bc25482b504de01745378b3f13762f443068c6880bb07cc07e82b504de108421784a90032003403d805d002a032c11e87048197032c23440dd8436280202ec241002a017427d802f0866061c210842f030610a40c2817d0e2e031412b8255035216740ac82910529005602e8015024a03f4149802f0866061c2108019085e060c2148185001a03741208d8104ae09543c3859d02b20a4414a8717016e07343bb82d100f5037602e80fd08420064217800d01ba097c3828133052a0aa4155807b095203a2099c0dd04be1c143a780e109f607cc07e802f030e06140d481cd026601d40fd821313e9037627d802f030e06040c280dd039e1c4c3a781d7035204cc1088a38839b005427d80fd052600bc0d480e90cb604cc24a860f042207320e7c35d0029037606e81cf047b0174017801500fa13ec07e82bb0e2a1c4c383823d057e12b415482ab07e61b8438c8165020216b429f8c210e12087e2858534839f005407e82bf039e0b241ae875a839f017400a80fd08420064217800d00f603a425482ab0eba1d6c36983ab053103a60c38181030a03a410881fb12f205de51c81c314b903a627d8181026603a40dd810583862a72074c4fb030e05dc4d740dd80ba005427d80fd08420064217800d052a03a4082848105520aac06e807b0952277a074c015030e060410881fb0426278c07489790e0a037607e807105521ba202ec01501fa00bc0c38181030a01741308265057e04140e784d7042207ec1098a3913c606a4074821f01ba25e403886e8839f01741308265020a03f415f84fb005e06042108019085e061400681330352087c240874905920aac69c807b0952073c641421f830e060c0c2825711e209542ce8cfd0da5073e27d805d0266099413080fd005e061c2178183020a06a40e7814b05561d2447886d2839f01741308265020a13ec0998015030e0604043817714be06f4585417789f606040fc81f713e603a44c64133830e06040c28ab103ee2932082c18703061c1447886cc80bb017438985df043d03a607e8019001a345202ec4fb01fa061c0c08019030a00340748af314de0174101807b0266286a074c02f09f603f406281a9057e06042108019085e003426b80cb01ba01ec4bd846907d60aac25440dd81fa0b24159875e819713ec06280fd030e006400681bb040a086c4d28d15049903160c38181030a2aac51d8205157d005607e8293005e0aec0c38183030a1b1425680150d8e16c406286bf07e6032c35a825704aa13f42ce815905221adc2a181050d5a2cec31e40cb818a1afc36280150d8e16c401784ad09f603f414981810032061400682610a02097435b86ad05520aac03d81770d91031600a86c7022e1adc27d81870302060c06286a901d2099435a80dd0d760ec46b340c589f600bc0c381810306061407088f10d6a09840eb8af315562a9452784d90352031448e401589f605f435a80cb022e1adc07486fd176203dc1ed801508520f141b4837f05c21032074c1d7005e061c0c286a904be2aac0d486ac81971afc27783f302fa1ad427d80fd052600bc15d8187030a1bf406586b703ae305c082862f0c62188431b86a904be031c125891d15562bac0e780e9029d13be35f817d0d6a1b1427d85f50bfa1bf427745fd8d5613ec0f9801d001a1aa406080a3049a286a277c0fd052600bc0c38181030606140708bb101ee0a4404f86b703ae13bc48e8aab154a293c0d48447018917d635f817d0d6a00bc25684fb03e603f41498187030a097c35482bf0dfa2ec429a829109fa0ad435b8c4504ba16d436045f38be61c4a27dc4fb081e17d227dc1f301fa10cc21084fb0bfa17d62fa877d06b61b122fec57b02f117d61ae83590d8104962fa81250eca0d542ef877c8beb1b14092c5df02490c361ff8b9d061908f638381170e19049611e81248be706a43ad45ef809e32e2096c3d10259179e2dd881889df13bc60b45e381060082287c39f062e143c0f644e1845a309a233c4671ac1003e00784e08bbb003c44644e3801e138a2a6c00f0a9916f60078d728ad3003c2b44107801e041a2d4c00f1ad916960078d448b27003c40b457d801e226a2b3c00f181515960078c9e815b003c056453b801e3092282c00f0bdd13b6007853a81ab003c06a40cd801e0332255c00f173100860078020886b003c21a44918ab61042240c0fd0e921d3c15584970ea111a60c081851aad10c628d8cd287eb059c1fa442d805a23121b7c3db06dd0c662588318884f326c1ca43f58b5e1a1a1f3c26119990e6e0b18648867f11a42d242d7805e1ce40d48700816f041405b429986be1d5a07ec299186603f214cc5c1067e0a640c3818501fa2f8c01781a905ae1d5a14cc299067f1ab4185c70f06be1c4a14cc187030a03f45f182990eae061c0c280fd17c60b5e35b835f0eb50a6600c800d00f6) (ReplayFast.packedGroup 6 0x151c42946c9886233dc42c46c7930e06fc52346c5838a06e44ce46c3961e299c0e289b48d832b144e081bb14e91afe6a886bf133606e44c246bf837e0714522468b8b5e1a2a0a3c3d3028d1ade35b81c70d6e06f456346b192121ac448d46bd956629840de8b148d7706f40e4899e8d731ae447c81c111fd1ae60de81c712211ade53b8a488d6b0894656466b92fe19ac0df81c514951ace4c28433137d16ae2d585a48d6306e44a446af8d5e0bdc1808ace8d5f244c17989168d5b350c56e46ab957a06e458a408f819a008404780f48d530e1419b46a1891e06c2214cb5308522a5234dc8d511fa072449b4699838a26e2349c1c7039226c2348c98903862922347c1af01be0baa343c9050392236a341cd550d06070c4e2468392f606f44ca451996663614533428181a614620ebc28306761a0c14081d68d0706c40d784231a1919e626782368cbb05a43d0465581ce192e07588e68c93121c1a346478a2a0962322c329071d16ae01b80f6888b16cc2d588ac888311142248441153918fe226856d057118f6032834a8aeb12246488ca90b5215d429a456f889635bc6ad85750ade0ae231cc83f07a60f3441a46358b42222228bc5170af9154e2a785530bb918c65bd85ce831711940c546278b3a189a2d3c5a705d518be2bc84530c5b0bbc2544283891e0a0a313c4930a290e4e62e83928a571554295462588a6301c2544421885e108425440df8022037a1e1c3c30aad188e0518bfa8c3f319c2e7805085070a0c0d8461986260d1a1b8c5bf06e118560a482e08c27092414a461198d607b2103ca6f149e081c4f2460d94da183450c460f92be2dbc17e8b86802b050c00a4513918e144c21a45c38b8623d4073895e8153207405445158a2a144421a460d84062bc2304c90515260bf454040df802e037a2d3c28102c1168e2b7857503c90e762d380eb0b45013e027839c8c0f019c04245f18be2181c5ae852116a1181e28f852316a913265bf8b6712a60b9c4ad42e38992181c17189148c0f0b9c17489188bfb16a429945f593b234444e645f3943224dc0728b328be32c5c589851d161d17be031841f035d1786030807a8b8703ac0718a348b4f23b407389428b47038c50e459b925234cc587458f922e038c4fe41cf81fa065c0e7458982b6055409e45598b3a1654299450f8a1e24041818a828a1f0bd417b89068a0b2c5c10d8a0e848b16a412244fd842629ea27dc09300411336080853f0fb50d461a884cc89df0e0c11f44df8a9a0f0226cc20f04262a5a001c02b0bc2176400143519a0a0d4442744cd8f5e1ed2248cbc909210e8625583a0899712246434073805a01ca260c4e303b5120612681ec88db0d3c4174469875e2272208c5610821119e233889306a21fba233c35b0fc510ee30586a10b9910ce0e38429838a276a1fec5bf0a690fe6101820f15d5043e089810f00410fce29a850703d90e761ce887a87d71024203815318990f660688160811b0774153808c878b2f742448334809b013402481608763152c1558582875701a40b043718a1a14ca185c161020e0c2a1b4c36906e203ac07289e486e323f407388e486d335244824149829217ba19dc14908cd0c2e0a48b88860f052460f42ef829230c2175c14911650b7e0a4837085af052465b42b982922df2159c1491a4902860a480a085330524260429582921332139c14915a109760a48cbc849b0524265424b82923032124c14908d909160a48504847b05245d4408f8292023a0f2c1490b4d05860a4816083b716a429a41d9829204bc5c441d7829217bc16f415f8292060c2b58571094a11b421a4157898e31ea0a4c14902be166c1fc83fd02ae168c07c88bb1022075c29c41498602052446641d783b60bac45b41d3897e090c0ec85890875073e0f28434839b001c61141ad837a0ffa0a4c1db029223220c0c4f30a6905f62248c7682930bbc17588ba8267137c20a8614824f1e943cf83cd0f4104960f6800b1735045e05e8a2a811b0a3468b82590b2a0232062c9df03762b8205bc4a5094e16a2017c081010602b200ac50f01ae0e82006c01501fa02dc00686c905621ac2006c0b7002a00bc15d80fd030e00640c18185001a01f406287010e8e0aac15982d70e721b9403d80ff02ca01c408b8993117e053c4ca80c3048a095439b40c581fa0ac405b80fd018a059409240c5816e03f406282a70ebd031605b871901fa031407f8125855e1bea062c02f035201f408b80db005e0aec0c38183029e030c06282550ea103160c18185018a09141248aa0822f00bc0d480fd0526184c31880e9835a163c31e40c581fa0a4c01782bb030e060c0c28273153e18c40a78247155502de05b86c50d5a125c2d6802f095a005435880fd05260a9c15786b701d2052205bc015024a03f4149802f018a0abc15487450e021ce405b835f0e7a0f643a040c5802a049407e802f01d2045c15380c50b5a1c4c37b875b02ca01c45da8c190251031601780c502660f6418581270dee1d6c3be8071176a306466d412781fa0a4c01784ad092e0d7c0a48756818b00bc03e80fd05260aec1f9853f02fa1c4c3708707095a05940808127067603142e585c30572074a062c0fd0526061c0c085ed0189049e07e8293030e0604318862b0be2031634781271796027c062417d805e05f40968101092e)))) (q (q (q (ReplayFast.packedGroup 6 0x230a3abc3ed076102760ad809c8c1308042fa81c50c1102ce3ab81c50165123e24781b28dbb1dc441386dc8ee328744df811f169d0a1e1cc83030d210936126828703c91c0610884168b1b163429344418886350463440fb888203ea142c1cb11fd01a6034828518fe1c023b7c58318a610323b6c76d124a0bd448f476d86060bdc57d46e796e60c0c4a9465389ce194a07ac59d0b2a1b9a066c0cd015a03d220ec5231709040e212841d08f6040a3b5c051034d1aee0e589888d2328f434886bb14791da608f83d48ebb20843ae474d91320eb4455409d82ba02742f1472582c61c92390c06d0cd51c7e0de89a28a0b1c7c3908840895706f4560429f9046217c14f884c862f005c1b684aa802b0c5c00a439587da0e52042c05f01090926124819e86af0d5c442420d8e9a1414106820915311ca610487288ecf30d410c4765855230122d7c4010b5d1d861558bbc891b12345d344fb830e13ea2a3c5470d910b2e15d82ca8c7f15cc31f44cd87a213320ecc15103b11d7e1088b0c8ebb217c42a83d110451b1e36383508dff1bfc41d8841079a20da363c7e108ce11b415285f08d83086464b81fc8b27164c36386c08eb70e3467c47598e9e048c090896c8eaf2e3447f4755871a0ec42dd82d68177002464c40af817602bc0104753994233ea37fc6ff07a60f3c4544751890e052a092c45702491d3e5078b11023e26c2391c5e3068d1b160b587228c4707b40f5809917a9164e36286c08a0b29d41088b588433086427ec5930a0a13f44f34505841a082c4f942198a0a188c537821913c91d3657a8b108b27083c1048211143d145628a85928a3b2ce4597851d166d1d2e63381a68d971b2c17f8301128d1d261a3834509660b823a3c4d101361d12323c6471a42184a3a2c5e30e87159c1a34741828a04ea017c02f06911cfe2f183488e7b1cf43e7835b10f11cf61ae83590f99186601085e30c31136e26d818c85cf0b9c4904095871602541ba47398e720bd417b89648e7715ac2b882b8812b02541ca435586be0d54440456982e215a237fc6ff115d0f8e1f18394805300a401988e48e1301445d98c668b07160c384473992aa0c0c5ba46d38da60ed41d387f68cc312b433045af888a16bc2da88b08bc702042f1438d8b320e3239bc6e505bd144e28983a28b070c0417982ff12a113b627685828e6b25145a382fd16ad1cae2cb8512827f050409f8c928a2716742d085128d671b940f6425f8e56097c132884a82931acc008801302911cce27685808e5f00bc5fa43ab80ce0eaa382c2b3182917d62fa870511be0be446c470585f60c144e746b992720bec59144c98026021437242e389920b8c0de84c28aaf0d1c37c808305c10a1e14385568d631ae435846798cf21c1231ec05f0c791cae400880904c21ffa394c217164512de25b82f707311c9e17b8b1c8e4b05943ca472382da059c3c647218536221a38fc2a5053a20b237fc3d111451af655a8b208d331a6437f86bc8e3b13cc64446d799622e6a2dec18b086a16f436b471b9272086c47547198e3208440fd88fa8e33249c0fb890a8e2f2b94531820516451c1611b8c71047d12462218491031d0b6e0ae8b8e80970b8416d804b06220d1a381cd4b05b50e5e689896084db09b41cb81908aaf123c2ab434b8e0a1c0a027c04f06951c5615f828303c91a360aa868c8c2b119430a41ab835613aa384c70912ba0bd44a7470986060bdc5b646ad8e121ab40e381bd15851c4e0de8ace8e131c2454a4711870e1c2e3858c148e1f0cac1c7470d8d520cd209ac135073d1b7e28a8256820b26340828a4c803f12242df82c10dbe007c16f46ff8382071c51d46ab891a123c11e4575830a15d234cc6ab14d9186e30d86ff0d3229b2349c2bf057a0a0c6328d09172a079412985a683e31b940f841498232052230dc6ff0d26186a385c065066104b624b85ad0259140e1ed85028e1329140e08a728e0f0f443f346e19266156c49b46cd8dc21b32382cc1d14e6083454b45058a0a2982381ca67161e085c59a47018dca07ba37fc9b114c2072458a43f79896050c1fb46fb81260e3a37cc56706851bde0e289dc8de729e45ad46d188561b42359c6f305c110a621486f70d65000e08f80028def072c6c3466b92ee19aa37ac3e306711bce332833a8273056409c46278b42189a378c41917dd1bbe0f78d0105ad01ae198834900d51bb659e820515dd1bae3758cd710111bae1d683b910051ba650b8a6b04062bba373c45305de15ac25446e58132025c0b046e39a020a621a6c80d101e0d3440d469d81261a72370c5bf043d15de2bb86248dbf143417746dd93ae047451845cd8b9a0e421e2c423083610ac1e246db8b42167c269856688db20c423688388da31074254435786be0d5c43f46538ace0d2209cc153027118e6200863882bf129c0af41d38426074a2b4c0fd0ad106b622181ac8c8f133c36844458b621112275c1670ca50ec62dd83b081af035c27542cb82ca0b2a084c2a9021112860e484a08c47085410b8a1a84ab058c31141838c8e060c12a46d984aa096c0c385148daf02841d146d5801e14d2089c0170226229a369c7fb075e20ca255c4ab0745144e28981e487eb0a7c1fa46d184fe07aa367ca7318c22d12366c6cd100a1b341d788508d9b0e9c1da88028d97250c1818b508a8f) (ReplayFast.packedGroup 6 0x156c5d18b3506fa2cb41a7830880b30014393832d19ce2cc401d8321034a0fa40c280631a3e0114251804797861f72022c49d093500166738b3103462a9c0b78a67136a0bdc58e8005063e2ccc221805900da2ae2002c9b502de299c17b8b1d010e011c0228b2b00e600142ec84850c0631cc2238389166901160b78a67136a339c59880450a3206ec3618ab90aea15ba0b7cce7034a2cc2019c5d511f900a601a8028804b00cc018802481e705bc079425d8cca09721d3c815074e207a103c2070ee627c40dd89fe85af2474073892284ff079413f82d68a03093c0d344f58062071c10a8ba08533088c65d40f581ea15c414c833a89d305545ec44df84221a2a25dc3cf0642126c01d800d0c6a12761a183470e06035c2f1449b889e204c5f4847a89171cec1c743c386fa0f0a13bc277093912164758301142510be677818287f709ec06e413d82e204f21fbc27b18ad0f9e1f382450e350f9e47e888f11c90f3e2ef87dc81d303fc0d480e8879b30240b543bb8aa62f321b3cbcd0c2506062d681810d0a158c29386970b2219c20c0c5ad0cde1a5425d4001842e111c25e855f077619d433e86410c0a00041b340a18b3216840c040858716028404a40498092021217cc3cd05f60be44b143cd96e60c144a943a591c223440e388d68147028c3d54315869205741d242cb8f721eac05187b484e7180420a8b2684a7009c69f4127824e1b1c3f483cf0fdd091610786ee840b094c0b041eb862a137a0c3cd0905ae005c0d741178af2045c112857b055634ba08bc4c7044a0aac0f58187022e09441228281034d061e2bd820508b2131c11282ab03de061c2b383fb002e122c19b4245898e089415581ef002e15ec1fd8459040a061c1228567091615ec19b4245898e089415581eb0ada15cc139863e840b0aac2638225186632840f740db81b60b2a0eac0db0bf105ae06d85f6829f036c0a741178ae615b40f2410d89d213d42b340ed8ef20d6c1ae885a818f12942328244814b2ce4534820515d9028e2d9878f076e05ac06382630a02075432c8999079602943dd8c330c120f3c3d985490bce1ea405180ed0bd6179426a861d0762331c66a40a593320f2c12084eb079a18243d9810d022e1ea41fb80a50f59075606d850104c6031c2d983b702d617a4310868507ce03b466a85290f52027c0ea84d504720ac415782a70f7618243d687b70f4e13ac2a0849b0a3d08f62b2844d1ade08f421a433b88a615c4252833b08690bae621842f001e185a140c22f184d08f6242823c836306c42c682eb084610ac0688280827b042c154813c8f03141c29a44cd82ca1332352c4430d4a063a103c773038607244f040dd840e0374383820300a9037610280dc8eff322c0cf477d83ee083c50546ef84221c1a264c6ef002e1322167c5bf059e2b4a343c081015d18b6343895e898314e423c84c087570eac0474107820e262a007c44b0a5e14b423b82ef001e18b23bdc805100e0d7c3c7448d80da12323bccccf0f6d1dde17b88ec8cc323b41808a1c8c7700fc64b458b8b1618ec53d81c916bd18ee0e281cb1539162e4c689df038e271a0fac20903ea082c4f145638b16158a28fc2bb0cc1112628f8706858707242248035031e180c31d82c28eb71d6c0e381b913fd1d6e4f881c113c112ae2558d468eb3178c1a2474f87522662350c945063a24fa1abc40307a90d561aa83568abb250c4b0855d12bd04ce2ae843f02650bd66a6830305e912ae35081c709551a8651f81c114e1190e1f687468b1b342438a428591a20a14484404f80da0bac3508d09009e07922c5c58b0b19137621f84dd16c910ee1108c26800300040c94015802a10ea26ec6010cda180c018821b097a190c26e45a782b6169a18bc00b062d07660ad81d8809f16840274747855622e2392c1670e49181e0248606803f121400f406b82b601aa2abc5670aad012e232804a8e77061c3a3470388ca1c0a399c0fd0e6503ce05a80f28e5711542c1411d8eb21d3c4db811d14291c8608181ec8e172e7c0d342c58b5a0b120dfc989149206fc6a944b38e420cd217ac8f305ea23ba237c4b30686119423781a685ff0c0417f89348e0f23dc1808a36861b0eec186468b83ee015229fc53f079a1a2a09dc15b02aa04ea31cc639163d1b1e1e98706832f177c0cb44d3834a14da0cbc4d30e561cec1168233032e322c650800d006e1b1c3ad86190fb91b1e3bc84d30e761c2a269c72b0e7608b41198227032e30541bd832f07da0194683800d09a61ddc0d286c68ef31cac11982270e763054006845d06fe177c3ee87778db6336239dc0bd0e5706942d4cc270b05134e31a86fd0a6e124c2d484d30bb919ce229873a891b0d0c24683448b4f05642d345d59272081448e45d383e6328c10c439f8eea2112162c4ad092e19ca0bdc0df0755029e2df80a680b71cac1cf4057823a182202ac92706022c22002c2c5006205ec02d80730ba617542ec800500ae180c02a40ab815632821dec59707791d063a081408eeb211c1af87a8809f0574027465b84a2067a056c811015a2fd2138c2710cb51826412835d0f3502ce2fa82010c1207140df80b3060a29223b9c96b12ea06f44b446d58b6e02dc25286d489b7111c26d425f83e6097a3b8c84910091dae629876a87ef0aa41fb4245889609146b7445188a2)) (q (ReplayFast.packedGroup 6 0x16206fc0df001213cc271844d0c66185c23d851f08c611942ef82bf054e097461c881102d2016206fc0df09e6113423d84650819053e34c86c881bf0024279837d09ca03f40a7803b0742158c30b80de829f177c27984e3001e06940a784b302f61b2402c417b834a003c2ef814f09661134279833906f2138c26a8473014609d409a414f834a003c27984e309aa11cc272837d026a204402c84290145006627984e3089a185c23085bd102100262b1814f003213cc30b8009095e037c0a7801909e605ec2064009829e005c00c8009089a13cc230873f0fb904562a4811482f7113430b837d00b5053e279844d04e9037e0b481a5001e053c0d184f309c611342ef88110a9a045c15e86df02f6037c1598bf682d30694007814f09e6138c226840d02d20e0c01d8d230642303c408854d193a0afc15783ab0dc62fc20b4c4f3034a003c0a784e30bbe20441e4414f8bbe13cc27184d508e6028e5db80dd0ef614b415d84ad014621743b88bb910a216c4132816900fa13fc064839f03aa149404686890d0221340a785cb04e1028e25682bb0b6a0d7c3dc87b104ca028c3ba84ff011a07543d6853d0a82150c3dd87b305620f7c2c2452d8f4e0d7c42144f389e6157c2b881a5001e138c2ef818501da15cc296457b83ee28222afc1850abd15d632a858e8abf15c4007855f0b8606941b484f30bbe03b439e81bd041e192c4fe45738ae622d43a9866a8ae701d4297c68301d60e62296c6ad00ea2fda260c39917ee03ac341418588ee14b429781850d5613022b8c4e30acb177c20c456380b20c041f5455f87d6039402c44e381ee138c00780b507121c42271c44d01ee1a342af87dd1aea11dc007800d0e1a0c44271455f870e2a222a9c22b195915363568c37085114d63568c570851041e07e803b020d14c6358869901c61d6c330452980ca232a281ca61082e2c32012c02513d10fae0d2800f0a5203b42a881a5001e140c29480590706358c3758d6309ca0faa294c8fd01121a6a281c92b09bb0bcc02c437787060ca418e83771272235449b86a9090a016426e849b834a23f21bbc377125d064e5e4819288d318d429a86fd016e2f8218dc479063504ee041868702750e9e1d383b508d106fe24d81bf0eb90446065811089db13cc11f44eb8e4a1b1432e44e5889e09d2241cb6307261be2175c26500b104b609688a285d30d7c3b842e78b7e076a11ec23d05ce249211ec2e905fa2c0a007c00f09060bac6ad8d6f09ca08f2175c2eb01f9003e1758483001e147a241c6730af2003e07e800e88df0c841a1412982ca13ac2e48128887b30ac06e441988320d6c1ae881a88331e5c1ac8794836f10a40db86ac87fb04140e4871e87f716fc29843cd888610f21cec39d0b350f0607e84ec872711946b74007800e1c2a144c4631add03762ef80dc824f142c27983fc81bb0a2442d405581ba01541088126858b1e5c3cc878f0f260b143c841ab82020f32094c3d3035601c4094436f82a205643828bc6869f08941c942398b9a08e20bbc3a9187623743a7405d89be017408281fb02ed07960f2825a815320740548058862f0d3c4df40578396015a129c303167906be26f8d7a80cf019c0d74117822e1ad201ac03504a50c3e0a885a680d3056c034401d803a0c5a0ecc03703b1007e241801e85a334643a6406982a201a20abc3fb04310536240825104fd049e0fd821313c50156383805503f20372088c12706ba18e2065c00d0fba0c3c609811108320b4c199814d0b3e0b441e08c8b01950536187814d1abe056c4454111861e04441b785670e8a140c16a854d1ab60cc202ec05d09be055c4c643dd8a920f742f340e581ca12121d2c3990d06038c10341bb8ace11bc0dd4285874a0a140e481c51291149e10782090eed1446109821113e10b5e16b8511000b0394002451181c60b5a1fbc7d306b21f520f2c8f10a22324a0abc1fb12f103a60068758816f16dc05b81e4814b172c31580e880e701cc052408980b224dc0c481c707ca24a41fb852911d6149c0188d3d0c06193c03184430656348c499811b08060f545d7855b0112022c49c8157123914a60c483e5126e071c655892887ef0fdc48e820319561212293c41712550a2620080ec82e705cc144451f96c62fc20dfcd53037e06e40e2899e8a330d0c3ac80930db5126e31c84750dfd0fa60aa8902878b086411f873c825f2f6c031812f09f617ba1d5c6f9068a1314263809c86c30c4437c434f93860c1446b43138cc22fb410781f914a10b7637982dd0dee2a6a16ec1c70d75023e0ba82c101fa023c05985990b820b6c2d240b3801216aa047c309011e069407b85830172309a01ec03d01ed023e047800701ee00fc2e2876e811f05d407e808f00221692047c1750b8203f4059808f019a0c643ee408f86c230fc0ba82c10b32170407e866b0fba2e9c1a38313011d02ce1f883610166185c0a584b2816705d407e80b312b20f145d383ab00da034c3a482dc8613170407642db99b21f7213ac46508f506ee1a382db0aad063e2bc84a7001a2f640aa8652818f063c5ec8155001a0fb4063800f0ce5031e006838d018e0d220c7c5c10fb905be36d8722810f0944124407389be296a02cc931000b00146738b31034a299c013872706420cb41958b2b16662cbc23e844300b2063c13a86a50bf6) (ReplayFast.packedGroup 6 0x54c0c18013084a131437182b9031e0b846338006802700440348009002615ac17f895880d301a42df862480d30f3c160815508a60db2009c389184e06ea008c011173e002c0098d2b098e300c0d28c2708ae2fcc04b85771341004e0088b9f0016300c61381a100d2004c3688cc9084d01a60088c03184e0e52009c6d102490046008801303da34ac0f487570da1004e00881090026067c636842500d2356a084c0930022050c084832903620e3a084c1a700121a7205dc4d9048a27b204bc4a7094a06b40ce86d902a6025c1b2406987da057c1d840118bbe004200bc38b0c760e3a008c01700d2004200bc01700d300240d884c717e6057c6174017865a160c053832708960c4c3ee40118022029c00881fb05e21b440a18cbb0c8a0e42008c10900d212240d98011002e1c82034c10900d2052c24484370366132c05d83c4829712245d38c3302e2052c2808160821306fc61986d1041a0424649420d98661b440b883ef0e8106fe0df86d107da1344007838a837f0bbc04781bf07da188c1b98754837f0bbc0478d5b1ade069c308837303de1ff40df820d0652160a1b9c00b0c621b0440886bf073d0bbe2b781a70ade0af415f8647033a0944177872b0359083610687d10a3a10745c585211705061e1f7818686db12a467c864886c30d6c3d1434f8f8a1f9c3eb8bf90f690cee6ba87dc86331124242420b8d22148c5fb40458bbe00d63f783590fe500a6014803514d2082c53a4035842a083c5884029944e27bc2938484804b00a401a8024801b003402242e7801a0b9a189c00d090502de00680b681670034059430b801a0eea0edc00d03b505be006816e83d700340f542ff801a0cea087c00d021d016e006805a815b003405642f1801a1b52057c00d015d0b96006851485ab003439f402f801a00ba162c00d0e890ae60068512855b00342ab4275801a1be2135c00d0c4d08f600685fc83ff003418541f5801a17720f1c00d0acd0746006853a81ab003406a4021801a00820d6c00d0869064e0de8193035904161548b93059103d6531821b1645037e30680df01e9000e3658003034a23fa001c9290d96041400187011275000e001800f1291000e3658009129607d446b81c908861254016818903c619840e8821b0c062eb400186a083eb1b2c00484ba83c71b2c0c481e3125105ce08581730fb9000e142800311ad078e47f849512860e144a281e307120dfc4a589410a42156c25e84db09760a120f1c211020b00244a540c5820a0ff406241cd847a2bec57b82f1123d06c600481a6832b29cc18088fe825f00dc0974187817a08fc11d82ad069d04ee0ba81b081af09ec0c340cf80b21a0c375409d88b2045a023c2ad117901160ca857c803b0bfc02c400f801a115402284af0fba0c7c252801d0906003c2db81da803b011425782d5063e0ca43ee800d08aa007437c818f06861d6468583730df500760068045095e12943ee831f05aa0ca422a804709ce15142f38c27003a1c2c39d8708808f10d42b3846b068e168c274404588aa0c7c67c84a9008e01142078616808f0b541948d5b0da211542548cf9008e0cb418f800d0bbe1f7408883190e8a357c1a380d706da033c5cd872f0162145c04e822103c604ec59b8303126504ee076813b0a0a106413183f706b60d7443e413b9822251433080e30589033e18f845519f2356c3ee8d5f05aa1b44006874501ae0ca4023811101da324419680cf0b260e2408b81ba808f0cb418f800d08aa33e4194804702760d1a022c00d05aa01143ee40cf88aa0c7c3688329003a033c16a848b0fb9033e006803f01261d143ee401d83ea0e14067831f03fe1cf401f8bc30aa2102420387cb039a03040aa8597003a1d220ffc45503ea0c7c1bf800d070a00fc058816f03fd07d619481bb0476033c0bc873c8377033c0dd8cc5095e1cf20ddc37d070605e422a800d063e1b4416a809d0fb9033e00681f500aa07cc06783130af20e0c1be831f08aa329436881bb03ff05e43ee41f5871207d41bf803f08aa0c7c2ef81a71a72187c28c87dc83eb07d41c481fd063e0e241c2803f0ade18d40258421093a0f3a025c00d009507d6004805481f30c4c067c1f5090a08540ff8a4e819b033401f80f6819b09ac54380cd019e16842cc8c5501ed033e06780f6819b003400b80130199033e01f800d0fba03e4067861884e3111c1e6426b870a03da12ec71705f600ca0fdc4770a6d075629b845900821b5a0dbc6d3074e1fe41e983d1075e225a0c5c44f08f505ee1c4853682d30e142c3410d8a4203ac135409d813a1d0a07ec40707d2102207ac2e514d9037e10781f71419031e006810d01ea063a051c23f04760a9c62e404b8b6e11a200fc5c1003e0024051401f834a002406f82371ad6007c2df82c102a2024c5ed80a70dfa18d414782de803f002406f82370126007c2e080ed009612ca00fc0c7003e052a06fc5c10e7a07f42df82c102a6037c07e83c681bf16fc160815302a20fc445a80bb01be03f60d182cc81bf024c65d8481099e347c147404b801216fc2e0844f01fa037c62a81db0c6a087c28380fd00960d843ee40df80121704051c1a50789006652c81fb152d002606f85bb0bbe002427984e3089a13542398633034a185c23d86730c7e0ae45ec854b091e054c0a78019031606dc051414f829e))) (q (q (ReplayFast.packedGroup 6 0x184147859f05b5006e2e08ca10052341c01c87fd003617840cc828f0b7206942ce85950b3e153c16081a102a6096c0f681cf08e205441ba82d90fb905461d1870f084d00a66508087001200a42df82c102a2107c0c781ab97e634aa0c7c4ed005101ae06e82e9059500a62e0808700d6167c16d808700d61654160817502aa104c2aa859f032600242e08d23034e063c0b98029064a06ba0c7c5c1011a319c1a487dc810f086411f817280d717046458193001201ac6838c37035a069c6038597010e0a32035cc8b0012063c5ff80510326006c1478a1102a20564087836f034e0b04382803b0b2e16640d5802902e6345c633806a80530144014875d0ff21bfc1328698831f064c192818f0b2e166400481ad051e056c0d7c3470fb906b66458d07186e069c0d5c423180e345c0cf418f9916064c160800902a2107c1478a1119ea30dc0d383db031e09320c9c4af00a2190a0c7c4230cb5060e3d987bb04aa1ee20bfc5230a42277400489de82ef0f840b9c5df0e79055e053800917e5021665a8084826719e42c0412382ee130a090c05503e6055c640411f821e0a42065c4850e0e0c642908a32817f02dc1528035806a0d6c1ae88ac812314b406e408b86ba0d643f640898392156c1df841509b5015e1228511153901061428305085100c6303804d040a0922016c8e312ce0724485402b86ba1ee200ec21b090900060188001003a00ac02088fd09ba24ac0078937126a12e40c789331956235434d802d092206b2018c02b008223f426e892b001e24dc49a84b9090a00c402b84a111aa0c84496808908720cf202bc4dd1256003c00e893708fa01b4496404189ba24ac0078937005624d425c8439003a00040c789330082138421d845b090a309c48e893903e612fc04586e1081619d433b85d10cfe05fc24c826f08fa060a015c49b09ba24ac007818f07d624e4370801d000224dc0c4802b11aa02fc019827b036a0fac01588d500ae1374495800f0d51015e0c484dd1256003c0c789390dc224dc1f380be8057062426e892b001e063c1f589390dc224dc00e800119560c8424283e7125a00c40448090803b063c49984dd1256003c49b890f003a23f41f284430056235402b8485064224b406583eb12720dfc370830d125d032e26e892b001e00741f280cb126d015e26e892b001e00741f2893700ae0fac065c9350972037202bc01d11fa00c404f84dd1256003c49b8443121e063c49c83e70dc2064a015c01d11fa1374495800f126e243c23f818f00560fac49c86e1088100ae00e88fd09ba24ac0078937121e11fc49a84b90941007626e892b121e000422e801d178a121200ec001031e24cc26e892b001e24dc00e86e112720fac6b2893511aa10e425c811f0056032a00ec00109ba24ac00e8057050224e202bc4dd1256003c49b847f087e126425c81a512690076000818f1266137449586690cce193c336805908061da446a8c5b1aca12ec1108939126a317c48e4001831e24cc26e892b001e24dc0018561003a24e421f80010266015c242890f024207041ff86690c9e06aa000c01d12721374495800f126e048c496818f1266000c47e84f5038e1214000837f125d015e0c78133090a015c0318d070b1222440b98c568267048c0c784dd1256003c0cb8336803b0fac00e412380061374495832111aa04cc0918934835b0e2449c412389ba24ac00789370396063c49984b9082219a432781230ac206ae1ab80588267063c49988d502461374495800f126e072c2b083eb00b224e420183d50ca2193432786050cce19ec2168133043a23f202bc00309ba24ac0078937031e027c46a814100ad063e26e892b031e0ddc00e418f89ba0cac4954183836a24b20bbc1f70399057e23b85090a71052e2d98176829315d45e740c78836031a0a3c0e109d504b60f980068213177c02840e98ba60152065c1c304ed029614d80a480671c6401940c7884607aa05fc443178209cc35340b78ec60d641b04051800e02dc6ad8051018e0ca405f40c7816e031c18f87510b05031e063800f0665031e00380b71ab6014419680bf824e35bc2c140b7800e13dc00382b117b205542dd84a707da01441e083d70fb901460038051018e115c67c8d5b0952121c6ac87dd00a2031c22b84a9090e33e41a14097855e34d204ac29f06be31d2028c0cb018e02dc6ad8051054e0abc15f82bd029202543ee8959063e11541564095818e014415382bf055e02dc15e81490196112c3a8809680a3031c028801f1aed014606580b7034e0144084845508a608e404a87dd016202fc19180e88213031c6ad80cb0952121c15687dc81971b44063c0c70562001a063c7dd000e031c1f684a7019610942dd83c081971f7427483ed000e031c1c680cb016e0252065c31f068d03261aa87d6816f0f6c00383dd019502b606481aa810722bc455812d0fd901a615f827e8023059c0a3400780d202dc14483930896118400881090bbe001c3ee833b0e7a0c5465f8083015a006205bc00f000e16fc10f8069089607ec05b81ad090e18d4092c703081902de00386fd0c6a02dc3684109834a01a200cc01900b1025e13a87dc803306bc00c4069801e160a009c4df04ba06ba003c5df000e0afc652862f0a16114c2bc8c430fba121c3688d5b0559001e0048453002201a42dd84a517b2) (ReplayFast.packedGroup 6 0xaf403785bf0bbe042400580cd00ce309c22e8281034a338c09382a7047a15641b8868f09260c443ee4067810a0af403785bf0116026403a827b00ce34240538736813300540d8408b8016021415e806f002a06c404584bb0a6d022e06685df02120e9420c400b81160024026808b00120214037822f08b6002c0d5808b010a08bc0b9800905ea1db40fc8d1a8117022c0d2806f013e021415e808b002a01d404c80a319920b340f0861502ba01bc2ef87dd069212c40fa40a3813e028c1c84099810a01d4037809f054e16fc00a815901320b3431a82de813f01bc04585bf08f2027c21581da813f021415e806f011606940b98055002a027c05386b2813f057416681430721022e29b806e810b022c04281a500de075408485f50402072c04dc2f90c1d022e04281a500de1c7429b4085802a069c00f806e810708dc0fe817280ff340c0b9407b821206544de81c9169501be2ef808b00dd01e6676817280df22ac1ad87f080c3083c330405d80ba1a0a02bc05714da007459f404d802a069a020c22102e500c61e58110802b177c0188051002a06840d182868063005401881a10346014402082dc80631a4c13d861f091a0a0c18782bd096a0afc0188714802b042400a802918ad0056026801500120684030802900de066c620819d05c20b8a037c04d002a00240d08c6705c501860308015044a013400481a10c3e0b8a030c02918ae00540d08009009a1704028806080cb08d407c817280c31ac425582fd0d6e1b2c56f81b919a101360268061065a068401485c100ca315c298841880cb018407b404d8076330c00a8459065a00240378029057e0af42ef8693009a01945f9826b013a09642e7815d0e921f72032c383033e092421184250ada0f0a030c389002b068400a8037010d008603c80770041017e5bb81bd15a901265b78713150100560d181a100de00dc01482bf057a01d4030815b02ba012402f807b033a01941a084b1002a348c017832f08be0b9421782a30569005601b8075055e04dc00a838e80cb068401b807500fe019409b809b071d01fe03081a300be348c2c1407b805231b419f82af19420b7a030c1a1006e01d415e82bf005201840b0824f067e1cda030c1a1006e01d415e86e500520184098811907b604c40308d2300de00ba03ac23b00aa05ca037c1a1021201d4190806f03461b9c036832100f606f469b407b8642143a037c0750642068c03782f500ea0c840d1807b02fa143a03dc0750642068c68d407580da0e641808bf680df068c03685df006e01441434065857e0abc0b9814d00a900de037806503b21d4c0b880751966165c0b98197005200dc15980af009a03640d88766806f0194037875300ea22d42e08109032e00a462b80370d5a1a6435880eb0ac900de62b8075032e01ec3a9803700ee035203dc17304be053a032c0b500de00a403f80ab00de00a405a81750e0a03440f480d3006e01ec03285df021216ec08a83ed010600240598084810702d401b807b02ea1c1406885df032e069c3a58d310c7a1f7203fc2b5011d01be01c8231006e02f403d80650212128c03785bf01420c6c37e849303b501be05e85df00720ac40848029015a0af438280c3194200dc03d80650462088c05980b90526017c0cb809f00de0cc41e5837b07b601fc1a3816f0b4213e40d1841904ae02dc0a3812b0bda171c32b80830b5e0ed420240838c560d3c04180c9057601f40b580a51105032643180ef10dd01fe23684670fc20d34392812b0bda171c3158657073603241a782b701fe01fc0b540b3806e0b4c1bf816f0fb902b62ef80ec807300e400f8cb0807300dc05e807b00ca017c08485df1916065c01c82c102a602b416981af0fba078c66e8102815b00dc251819701da1ab417984aa807302f42ef803700f6017c0328599035d00be08483308053006c15482ab054e32846458173000a16fc0148cfb061600bc01c829102ae34ac1f940398b7e057c68380e9036206145f9877e805f16fc153817302b2043c13e85db007209240d88054805300142df801b054e0aa41678175194202cc18585e1094601ec14881131a561e02002c01b054e001403a8c9d00c2017c0ba86630552177c01b819717b6322c014811f0b3e1dac01787dc805301d40ba8c9d00c2017c1ec81971916040c14c400581ee006c15382ab000a0aa400381730bbe00a422885a8805303a4076841906d2052412281bd0be5001600d82a9191632841538d65000a09f404e81171a5611340d3824f04a20af4034830702c20d044ac400581ee00a40568001090a00142b240ad80360aac1538c07186e14ac2e781731aca329406f84d505520a4c037810b0242125c2b28265107a1fc443988a5113e058c15d807d07a202b2090c2a702e60aac154829300de037430485650b5a060c13284cd10ad042e00d82ab054e301c61b817305520484085856504ca2182085c52b02e6177c08541218aca0994458410b8aca0994420808306be1fd2014c01b054e359415586f10552322c0cf81b08037006c014819700c70fbc09e40298036042c1648595051e30dc2cb8105116a064c0148063011a03640f38173180e04bc27e81208053006c08582c90b2a0a3c61b842b0836108c08288b5032605c414a8029034e154c65d84bb030d00a60d880868037170400d8c1517b6)) (q (ReplayFast.packedGroup 6 0x8fc2cb898b020e131c0ad80d903e100760078003007632841908007003206242e0801b0072069c032823f002a078422c82c506a1003e00380030312003c05e84ef0281003e00180190312001c6588d03034e0054304800f04560e0c36e811d119e03ac40485c10861003e001800f0006001c0c4808706fe00646588d03034e005400e8c670b8204d45db806b00b100760f98189000600640d3801504e206342ff867f000e021c1c2804706fe32c468181dd176617040128bb70be20c5c5a98b5501122d3a003c003001e06240018019034e0054112822303e609c40c686010c5214dc0038059057a177c2a3400781ee006429b81f3000e09040c48019034e00542ef806a800f099c13480cb01c6039c1cb4003800e000c00e8189196622d40b88c330b2a007c05a8037004206c46478b91180e093c13c824a8043170402881730312027c36481890091007e0c480870012015a003c003017a000c00e8189010e00240d8805d003a077c0cd80210312010c2b44003806a00740038b91000600d400e803902120c240c484b2800f00740038009003e000a024c58b0422186a001c17300c2062404f80030412085c35c400385f6000a00fc0070346002401a801d031207cc63c8039003e1704084804900be009428281c5038e10cc0bf861a80bf2f641de8d2c80930624001804900f60bec29a4049831203ec0c686010c5209040018189082e140c367810d1699001e01a801d0312069c00a80490456323c0b980070b8210dc5f983870702312c3a38bb30eba2edc39a820900b1012600e80490312069c0ce810908be017c00a85c118f2009436540618e521d7c5a6405f8b761cca01ac01d0312021c0048057006a06c402ecc6712b1015e0b980318062121410a86ca806b077400e8189010e00242e08189010e06c400a86cb09ee009604a80dc803b00940d18009006a007411182bd057e035c02b8b630531015e00e8037199210dc00e822302e604b40c48b63019e05141088615018a1bac5b840258312069c00e80570702009202bc01d044601260b987390422346a01ac01d0126088c01a80090c6a012415f8480809300240534035803a14dc5f98b90804b1c244ac401d803a00242c1401d831200940b983e7003a0bec02d4025804a0d8c0148c5700ba0624056800b00921af4290805e803b0624122801d09e100960c4802503e60914003848500ae086c01a80f4804b009402ec3e300a1009620b802501ee15942eb8a24804b062401280fb000223bc4aa894f01ce14841364035858626ea018c20900c100be0c4877d0dd10046008805102361f7432189d1006200bc1f685bb0b0e15fc158854502e6017464981ef19420212017c05102360fb42c382b1184e00bc294833880630fb43ee8051002a046c018802f067214a40d840318c862744005811b00620c8400484f7184e082c341403188b20cdc650803b09ce0b12008c35b0062004403e4031806a046c05f835b06ba1f740058445000a01c400a80290d4600c44508101099a036c26b8173054e02344d8898f048e21f203ec35d11090046002807d00e2059408d80a50bda00c434f40058bbe00140508090800b02ac002801110e102be00a80d103ca03c2055c86f06ba1f12050c51b0015011e2578051071205a2008c04706be21cc002c047000a00441af887480c70abc0b9401180c600440b940638166011c0318c33015d018e023806301420b1c055835f10da0a5c2e2886a81570d7c43340a182ea04540e84063808e0d7c405404786b21f1a008c40100a233b2002c40100a2011c3e387c90f4e125c058801101420abc5a9829d0f7a018c002808d020a300421440a18f8e125c3ce8167054a0fd429f80a10f7a1a8c3e14011808e1f243d380b10f8e125c0b984d7054202ac008879c81630ea41db87c10b8a1592055c1730f92016413286370ac9011e05880ab0c6e02ac1af840100a2202c1db80b302e60abc06e801500b2098c43280470516219c29a829d034a08a42f840b3876e0baa055c0ab015f0d7c41440ab815605cc68180ab02e602bc058835f0e5a1cc44058867076e04a2057c2a7011a001405780b186be21ca057c0af002a0d7c03882a5131e202c43289b10486197a057c401012102ae1af83d302da21cc43484d710161714435814b04c210dc43240a3996205ca050c35306be1efa04fc34b02e5026607e831d068a0d0c0aa849e8033177c00c80f70832177c02881a5089e03b43ee800b0a361394230848d08de1302034c0eb01c9016e05d80588033026400c80b100b60284409405b807e0b541e74019834a0264227837f070a0e240bc809f0016146c0c5861708c2118c02d801910221a3419d401982e600641a5809300d1027e1c2817901d90266272851b0016103c076408b82460bb2032c0871aba0192042c109018a081c109868280bb042403a803700b901ce1dc805880df0ac40b9404b8fde125c3f5400b80de002c025823309a5012e039804b001600dc08484b680e700540d8806f00e616fc08485330a0e1424025845f17ba338c1fd8d5912b101ce03785bf043e18d4025806d0249019e15381728097002c01b8085057a01bc2df85df019a0e240bd81a5089e3154173838506fe012c283850d0a16031c14c80670d1e0aa41538173003206dc0394067821213042b2400b810a) (q (ReplayFast.packedGroup 5 0x1341ac87d50fe6008c016800d0f45008e00a802305160a94013402380b200940208023005500e602880790096028c3f687eb00a211d45c383b9075a15942e287e4804f009c1ce402d80b2005403180250082008c41e802b8196038c16b895d121a074c4b0400d801a00b2010c0ed0042004401583b900150086076835b00220084015c029011e1592014c063016d008602c800b002a0144010826302ee018c014835d00a621f4456802b0ab900a629a8029085100ae015828a801b165c145800d04b6009c03b8138806b008c07b4021802202da003c003000e0bec010403383e602ba018c13302e500be04b8172801b00340b9400180020da2016cd6902e500ae1148172804f089c0b94025845e05ca011c22d02e500860008a84803f0004540401d800228ea00dc0011209004e0008a44801f000454b400780022422001ca950003001c00181890002069c30f8958800300040018189001200dc03a40078006062400c81a70c3e062400c800e8003042400980190dea004c0c48009000e0004076862d005a14840054013802606240d380030c3d004e4ac8189001f069c00a80ed013210f2003c109001e006c0d180090026000c00381f3004e062407d81910c0218a420b8b2115fa2aa45b78b770486043200dc0130135003e0078389003214dc00980a90312069c00a802b01b9004e00d800f003e004c00480030312020c013800703e634f430185d9057a00dc15f82a7003a013c0eb401f8036103200ec01d00461aba00ec2f70602273200dc019002706240d380030602187c4ab400f801e03dc0098564802f0d7406e401380d2038c02c400f85ee0c0c0078189000601d40d881a31451003e00c83011465001e0b98189000e004c004801b0361001e0b98007003a006400b4007831211cc0d38173003605cc0018189000e0e241818032800f003c1828006803b000c0c48055001200ba00dc0030312187c045401380060624009400f801e000c000820f11d1005e1c4800309be1bb2007c1f704061212003c00307f215ec02c40038006003c0038173006e005c003800f0052182c01b800302e600640c482bd057e177c0d3864701ee00545f98bb3176e027402d4017803200c2007c00f000e000c1c48173003200c400784c7000e000c00c8189013a0af415f8145034e2fcc1b3400f800e000c00c8189001e170404381a7013e0dfc00a8537011e0e1400b8bb702e22d241b5813e801f001c0b980030032062415e82bf034e191c00784370336093c01f8093070a030427d81ff0eca0204264400f803206241f38245090a086c1294007800e000c0c4800f003a006c01c8cb302e2) (ReplayFast.packedGroup 4 0x6001400085df0fd5000605680050016000c00083b3000e01642b28261086e1f52002c5df000602b4002800b0012003c02c83b90aca0b1c047851b027611d41d987d7035200740d28aba801302b40058003001a016400483b30fdd002600680ad0016000415084d7092e0022006c003015a002c00082650aca098421b800c801f02b4005800300020994130856502ea0b1c019800d86b21f4a004c4750301000e2ef8002800f09940394003815a002c0008011000e0d740018175001230cc1638839076600cc02c8261105500261ad88ac800f02b4008800b0a36000426b8003011e0d74004800705a20ecc07988388013000410e81a5007a116c39c4007815a000400584d7002a06c40074003815a002c28d800106ba159466f82ea8003177c0018019034a00240d180170036003402880070026012c00880010052023c01787fa8003014400080370a5e01b40288334802f000c00d8017003e01fc2b2401f8f6a03841db87b900121b3200dc003034a006400d82f7003d004e03785bb00be1d84018400380a201e407680210072000c006c3b30015000e00280ed00420144005851b001a159404780670276011401a80030026125c0d487d8801b03b4010803900160164131851b002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18275 : (runProg 6 (evenMask 217) (s18275,get4 s18275 0) p18275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h84 h86 h88 h92 h96 h102 h104 h106 h108
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s18275 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4939 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1295,(R Z7095 u92 92),Z1295,Z1295⟩,Z2454,Z3493⟩,⟨⟨(R u79 Z341 79),(R Z5684 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1481,(R Z7252 u108 108),Z1481,Z1481⟩,(R u49 Z2719 49),Z3858⟩,⟨⟨(R u15 Z622 15),(R Z6754 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z7599,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,(R u63 Z3025 63),(R Z4258 u86 86)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6908,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 Z2172 106),Z7807,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3225,Z4716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5083 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1319,Z7128,Z1319,Z1319⟩,(R u113 Z2529 113),Z3575⟩,⟨⟨Z462,(R Z5863 u120 120),Z462,Z462⟩,⟨Z1518,(R Z7295 u92 92),Z1518,Z1518⟩,(R Z2778 u38 38),Z3882⟩,⟨⟨Z690,(R Z6809 u68 68),Z690,Z690⟩,⟨(R u102 Z1957 102),(R Z7650 u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3087,(R Z4338 u87 87)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z6944,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R Z2237 u108 108),(R u127 Z3257 127),(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5192,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z7193,Z1341,Z1341⟩,(R u49 Z2547 49),Z3697⟩,⟨⟨Z506,(R (R Z6473 u92 92) u108 108),Z506,Z506⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z7434,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,(R u113 Z2940 113),(R Z4034 u72 72)⟩,⟨⟨Z722,(R Z6833 u68 68),Z722,Z722⟩,⟨Z2022,Z7688,Z2022,Z2022⟩,(R u63 Z3128 63),Z4406⟩,⟨⟨Z1085,Z6988,Z1085,Z1085⟩,Z2342,(R u127 (R u96 Z3300 96) 127),(R (R Z4807 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5417 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1398,(R Z7227 u92 92),Z1398,Z1398⟩,(R u113 Z2621 113),Z3765⟩,⟨⟨Z565,(R Z6729 u68 68),Z565,Z565⟩,⟨(R Z1815 u100 100),Z7488,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2992,(R Z4126 u86 86)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z6877 u68 68) u108 108),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2083,Z7733,Z2083,Z2083⟩,Z3197,Z4634⟩,⟨⟨Z1265,Z7038,Z1265,Z1265⟩,(R u102 Z2383 102),Z3418,(R Z4881 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4950 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1299,(R Z7102 u108 108),Z1299,Z1299⟩,(R (R Z2502 u104 104) u108 108),Z3524⟩,⟨⟨Z406,Z5823,Z406,Z406⟩,⟨(R Z1494 u95 95),Z7262,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2733 113),Z3863⟩,⟨⟨(R u79 Z646 79),(R Z6762 u68 68),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1892 u38 38),(R Z7626 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3049 127),(R Z4290 u86 86)⟩,⟨⟨Z864,Z6914,Z864,Z864⟩,⟨(R u106 Z2182 106),(R Z7848 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3229,(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5099 u87 87) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1323,Z7134,Z1323,Z1323⟩,(R u113 Z2533 113),Z3585⟩,⟨⟨(R Z484 u42 42),Z5868,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u96 Z1529 96),Z7360,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R (R Z2801 u86 86) u120 120),(R Z3974 u72 72)⟩,⟨⟨Z695,(R (R Z6818 u68 68) u92 92),Z695,Z695⟩,⟨(R u102 Z1967 102),(R Z7657 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3094,(R Z4354 u87 87)⟩,⟨⟨Z1025,Z6961,Z1025,Z1025⟩,Z2248,Z3264,(R (R Z4785 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5348 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,Z7199,Z1355,Z1355⟩,(R u49 Z2551 49),Z3739⟩,⟨⟨(R u15 Z519 15),(R Z6584 u108 108),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7442,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2952 113),(R Z4046 u72 72)⟩,⟨⟨(R u15 Z732 15),(R Z6837 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2028 u104 104),Z7694,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3153 127),Z4422⟩,⟨⟨Z1095,Z6992,Z1095,Z1095⟩,Z2347,Z3324,(R (R Z4811 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5484 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z7234 u92 92),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,(R u113 Z2633 113),Z3816⟩,⟨⟨Z583,(R Z6735 u68 68),Z583,Z583⟩,⟨(R u36 Z1822 36),(R Z7572 u92 92),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2998,Z4138⟩,⟨⟨(R u15 Z763 15),Z6884,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2110 106),Z7740,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3203,Z4680⟩,⟨⟨Z1282,Z7043,Z1282,Z1282⟩,(R u102 Z2388 102),Z3434,(R Z4897 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5043,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1303,(R Z7108 u92 92),Z1303,Z1303⟩,(R u49 Z2510 49),Z3539⟩,⟨⟨(R u65 Z437 65),Z5833,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1499 u95 95),Z7282,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2745 113),Z3874⟩,⟨⟨(R u79 Z657 79),(R Z6782 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1900 102),(R Z7639 u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3057 127),(R Z4300 u86 86)⟩,⟨⟨(R Z888 u20 20),Z6930,(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R u106 Z2186 106) u108 108),(R u63 Z3241 63),(R (R Z4736 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5169 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1333,(R Z7163 u108 108),Z1333,Z1333⟩,(R u113 Z2537 113),Z3595⟩,⟨⟨(R u106 Z495 106),(R Z5872 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u96 Z1539 96),Z7422,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u127 Z2846 127),(R Z3994 u72 72)⟩,⟨⟨Z705,(R (R (R Z6824 u68 68) u92 92) u108 108),Z705,Z705⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z7679 u92 92) u108 108),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R Z3118 u108 108),(R (R Z4359 u87 87) u120 120)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R Z6971 u92 92),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,Z2252,(R u63 Z3269 63),(R (R Z4793 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5404 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1382,Z7216,Z1382,Z1382⟩,(R u113 Z2571 113),Z3749⟩,⟨⟨(R u79 Z544 79),(R Z6714 u68 68),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z7450,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2958 113),Z4068⟩,⟨⟨(R u79 Z742 79),(R Z6845 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z7724 u108 108),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u127 Z3164 127),Z4466⟩,⟨⟨(R Z1153 u24 24),Z6999,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2358,Z3352,(R Z4824 u72 72)⟩⟩,⟨⟨⟨Z261,(R Z5504 u87 87),Z261,Z261⟩,⟨Z1467,Z7238,Z1467,Z1467⟩,Z2645,Z3829⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z6744 u68 68),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u36 Z1828 36),(R Z7576 u92 92),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3006,Z4172⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6895,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u106 Z2116 106),(R Z7762 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3214,Z4694⟩,⟨⟨Z1287,Z7051,Z1287,Z1287⟩,(R u63 (R u15 Z2411 15) 63),Z3456,(R (R Z4901 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5050,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,(R Z7116 u92 92),Z1307,Z1307⟩,(R u113 Z2525 113),Z3564⟩,⟨⟨(R u65 Z449 65),(R Z5857 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1507,Z7289,Z1507,Z1507⟩,(R Z2774 u38 38),Z3878⟩,⟨⟨Z669,(R Z6790 u68 68),Z669,Z669⟩,⟨Z1913,(R Z7643 u92 92),Z1913,Z1913⟩,Z3068,(R Z4310 u86 86)⟩,⟨⟨(R Z915 u86 86),Z6936,(R Z915 u86 86),(R Z915 u86 86)⟩,Z2192,(R u127 Z3250 127),(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5187 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1337 u92 92),Z7189,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u49 Z2542 49),Z3632⟩,⟨⟨(R u106 Z501 106),(R (R Z6011 u68 68) u108 108),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7429 u92 92) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u40 Z2871 40),(R Z4018 u72 72)⟩,⟨⟨Z718,(R (R Z6828 u68 68) u92 92),Z718,Z718⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7684 u92 92),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R (R Z3122 u92 92) u108 108),Z4374⟩,⟨⟨Z1081,(R Z6980 u92 92),Z1081,Z1081⟩,(R u36 Z2262 36),(R u127 Z3293 127),(R (R Z4797 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5411 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z7222 u108 108),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u113 Z2575 113),Z3760⟩,⟨⟨(R u79 Z555 79),(R Z6721 u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1808,Z7460,Z1808,Z1808⟩,Z2980,Z4108⟩,⟨⟨(R u79 Z747 79),(R Z6853 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z7729,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,Z3177,Z4500⟩,⟨⟨Z1259,(R Z7028 u108 108),Z1259,Z1259⟩,(R u102 Z2376 102),Z3378,(R (R Z4846 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5581 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1471,Z7246,Z1471,Z1471⟩,(R u84 Z2688 84),Z3847⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z6749 u68 68),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u36 Z1832 36),Z7591,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u106 Z3011 106),Z4182⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6904,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u106 Z2168 106),Z7775,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3221,Z4706⟩,⟨⟨Z1291,Z7073,Z1291,Z1291⟩,(R u127 (R u79 Z2437 79) 127),Z3465,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4946 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1296,Z7097,Z1296,Z1296⟩,(R u40 Z2465 40),Z3495⟩,⟨⟨(R u79 Z344 79),Z5698,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1482,Z7254,Z1482,Z1482⟩,(R u113 Z2727 113),Z3859⟩,⟨⟨(R u15 Z630 15),(R Z6755 u68 68),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z7602,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u63 Z3036 63),(R Z4260 u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6911,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2179 106),(R Z7843 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3226,Z4718⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5084 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1320,Z7131,Z1320,Z1320⟩,(R u113 Z2530 113),Z3578⟩,⟨⟨Z471,Z5864,Z471,Z471⟩,⟨Z1519,Z7296,Z1519,Z1519⟩,(R Z2779 u38 38),Z3883⟩,⟨⟨Z691,(R (R Z6813 u68 68) u108 108),Z691,Z691⟩,⟨(R u102 Z1958 102),(R Z7651 u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z3091,(R Z4346 u87 87)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z6945,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R Z2238 u108 108),(R u127 Z3258 127),(R (R Z4765 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5323 u86 86) u87 87),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1343,Z7196,Z1343,Z1343⟩,(R u49 Z2548 49),Z3704⟩,⟨⟨Z512,(R (R Z6475 u92 92) u108 108),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7439 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2943 113),(R Z4036 u72 72)⟩,⟨⟨Z723,(R (R Z6834 u68 68) u108 108),Z723,Z723⟩,⟨(R Z2024 u104 104),Z7691,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3140 63),Z4408⟩,⟨⟨Z1086,Z6989,Z1086,Z1086⟩,Z2343,Z3317,(R (R Z4808 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5439 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1404,(R Z7228 u92 92),Z1404,Z1404⟩,(R u113 Z2622 113),Z3810⟩,⟨⟨Z579,(R Z6730 u68 68),Z579,Z579⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z7567 u92 92),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u106 Z2994 106),(R Z4130 u87 87)⟩,⟨⟨(R u15 Z759 15),(R Z6881 u68 68),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,(R Z7736 u108 108),Z2096,Z2096⟩,Z3199,Z4636⟩,⟨⟨Z1267,Z7040,Z1267,Z1267⟩,(R u106 (R u102 Z2385 102) 106),Z3420,(R Z4882 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4963 u87 87) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1300,Z7104,Z1300,Z1300⟩,(R Z2503 u108 108),Z3528⟩,⟨⟨(R u1 Z414 1),Z5824,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1495 u95 95),Z7263,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2738 113),Z3866⟩,⟨⟨(R u79 Z647 79),(R Z6763 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1894 u38 38),Z7632,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3050 127),(R Z4292 u86 86)⟩,⟨⟨(R Z885 u20 20),Z6915,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u106 Z2183 106) u108 108),Z7850,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u63 Z3232 63),Z4730⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5124 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1324,Z7136,Z1324,Z1324⟩,(R u113 Z2534 113),Z3589⟩,⟨⟨Z486,(R Z5869 u120 120),Z486,Z486⟩,⟨(R u96 Z1530 96),(R Z7411 u92 92),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u63 Z2814 63),(R Z3978 u72 72)⟩,⟨⟨Z696,(R (R Z6819 u68 68) u92 92),Z696,Z696⟩,⟨(R u102 Z1968 102),(R (R Z7662 u92 92) u108 108),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3096,(R Z4356 u87 87)⟩,⟨⟨Z1046,Z6962,Z1046,Z1046⟩,Z2249,(R u63 Z3265 63),(R (R Z4786 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5350 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1362,Z7200,Z1362,Z1362⟩,(R u113 Z2568 113),Z3741⟩,⟨⟨(R u15 Z531 15),(R Z6679 u108 108),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7444,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2953 113),Z4050⟩,⟨⟨(R u15 Z737 15),(R Z6838 u68 68),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2029,Z7695,Z2029,Z2029⟩,(R u127 Z3154 127),Z4448⟩,⟨⟨Z1096,Z6995,Z1096,Z1096⟩,Z2348,Z3326,(R Z4818 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5496 u87 87) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1418 u20 20),(R Z7235 u92 92),(R Z1418 u20 20),(R Z1418 u20 20)⟩,(R u113 Z2634 113),Z3817⟩,⟨⟨Z585,(R (R Z6736 u68 68) u92 92),Z585,Z585⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z7573 u92 92) u108 108),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,Z3002,Z4142⟩,⟨⟨(R u15 Z765 15),Z6886,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2112 106),Z7758,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3208,(R Z4684 u120 120)⟩,⟨⟨Z1283,Z7044,Z1283,Z1283⟩,Z2390,Z3437,(R (R Z4898 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5045,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1304,(R (R Z7113 u92 92) u108 108),Z1304,Z1304⟩,(R u49 Z2511 49),Z3542⟩,⟨⟨(R u65 Z440 65),Z5834,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R Z7284 u108 108),Z1500,Z1500⟩,Z2750,Z3875⟩,⟨⟨(R u79 Z658 79),(R Z6783 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1901 102),(R Z7640 u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3061 127),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨Z889,Z6933,Z889,Z889⟩,(R u106 Z2187 106),(R u63 Z3247 63),(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5179,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1334,(R Z7164 u108 108),Z1334,Z1334⟩,(R u113 Z2538 113),Z3596⟩,⟨⟨Z497,(R Z5991 u68 68),Z497,Z497⟩,⟨(R u96 Z1542 96),(R Z7423 u92 92),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u127 Z2849 127),(R Z3996 u72 72)⟩,⟨⟨Z714,(R (R Z6825 u68 68) u92 92),Z714,Z714⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z7680 u92 92) u108 108),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R Z3119 u92 92),(R Z4362 u87 87)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z6973 u92 92),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,(R u36 Z2259 36),(R u63 Z3270 63),(R (R Z4794 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5406 u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1387,Z7217,Z1387,Z1387⟩,(R u113 Z2572 113),Z3756⟩,⟨⟨(R u79 Z545 79),(R Z6716 u68 68),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7451,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2961,Z4074⟩,⟨⟨(R u79 Z743 79),(R Z6846 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z2038 40),(R Z7725 u108 108),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3165 127),Z4492⟩,⟨⟨(R Z1154 u24 24),Z7008,(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2364,Z3372,(R Z4834 u72 72)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5506 u87 87) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1468,(R Z7243 u108 108),Z1468,Z1468⟩,Z2647,Z3830⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z6745 u68 68),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z7577 u92 92),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,(R u106 Z3007 106),Z4174⟩,⟨⟨(R u79 Z788 79),(R Z6896 u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2119 106),Z7766,(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3216,Z4696⟩,⟨⟨Z1288,Z7052,Z1288,Z1288⟩,(R u63 (R u15 Z2417 15) 63),Z3458,(R (R Z4902 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5051 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1308,(R Z7117 u92 92),Z1308,Z1308⟩,(R u113 Z2526 113),Z3566⟩,⟨⟨(R u65 Z452 65),Z5858,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1508,Z7290,Z1508,Z1508⟩,Z2775,Z3879⟩,⟨⟨Z671,(R Z6791 u68 68),Z671,Z671⟩,⟨Z1923,(R Z7646 u92 92),Z1923,Z1923⟩,Z3071,(R Z4314 u87 87)⟩,⟨⟨(R u84 Z951 84),(R Z6941 u108 108),(R u84 Z951 84),(R u84 Z951 84)⟩,Z2214,(R u127 Z3251 127),(R (R Z4752 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5188,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1338 u92 92),(R Z7190 u92 92),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R u49 Z2543 49),Z3639⟩,⟨⟨(R u106 Z503 106),(R (R Z6012 u68 68) u108 108),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7431 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2881 u24 24),(R Z4026 u72 72)⟩,⟨⟨Z719,(R Z6829 u68 68),Z719,Z719⟩,⟨Z1977,(R Z7685 u92 92),Z1977,Z1977⟩,(R (R Z3123 u92 92) u108 108),Z4400⟩,⟨⟨Z1082,(R Z6981 u92 92),Z1082,Z1082⟩,Z2300,(R u127 (R u96 Z3294 96) 127),(R (R Z4798 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5412 u86 86) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1392 u92 92) u95 95),Z7223,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u113 Z2576 113),Z3762⟩,⟨⟨(R u79 Z556 79),(R (R Z6726 u68 68) u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1812 u100 100),Z7478,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2987,(R Z4110 u120 120)⟩,⟨⟨(R u79 Z748 79),(R Z6854 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z7730,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,Z3194,(R Z4502 u120 120)⟩,⟨⟨Z1260,(R Z7029 u108 108),Z1260,Z1260⟩,(R u106 (R u102 Z2379 102) 106),Z3380,(R Z4877 u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R Z5584 u120 120),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1478,Z7247,Z1478,Z1478⟩,(R (R Z2694 u100 100) u120 120),Z3848⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z6751 u68 68),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u36 Z1833 36),Z7594,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z3013,Z4186⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6905 u92 92),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2169 106),(R Z7788 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3222,Z4708⟩,⟨⟨Z1292,Z7076,Z1292,Z1292⟩,(R u127 (R u79 Z2443 79) 127),Z3488,Z4917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4948 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1297,Z7098,Z1297,Z1297⟩,Z2477,Z3496⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5702 u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1490,Z7255,Z1490,Z1490⟩,(R u113 Z2731 113),Z3860⟩,⟨⟨(R u15 Z634 15),(R (R Z6759 u68 68) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1838 36),Z7604,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u63 Z3037 63),(R Z4262 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6912 u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2180 106),(R Z7845 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3227,Z4720⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5085 u86 86) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1321,(R Z7132 u108 108),Z1321,Z1321⟩,(R u113 Z2531 113),Z3579⟩,⟨⟨(R Z481 u42 42),(R Z5866 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1520,(R Z7320 u92 92),Z1520,Z1520⟩,(R u102 Z2787 102),Z3885⟩,⟨⟨Z692,(R Z6815 u68 68),Z692,Z692⟩,⟨(R u102 Z1959 102),(R Z7652 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3092,(R Z4348 u87 87)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z6959 u92 92),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,(R Z2240 u108 108),(R u127 Z3260 127),(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5336 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1344,(R Z7197 u108 108),Z1344,Z1344⟩,(R u49 Z2549 49),Z3719⟩,⟨⟨(R u15 Z517 15),(R Z6551 u108 108),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7440,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2946 113),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u15 Z726 15),(R Z6835 u68 68),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2025 u104 104),(R Z7692 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3151 127),(R Z4410 u120 120)⟩,⟨⟨Z1093,Z6990,Z1093,Z1093⟩,Z2344,Z3318,(R (R Z4809 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5440 u87 87) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1410,(R Z7229 u92 92),Z1410,Z1410⟩,(R u113 Z2623 113),Z3813⟩,⟨⟨Z580,(R Z6731 u68 68),Z580,Z580⟩,⟨(R u36 Z1820 36),(R Z7568 u92 92),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2995,Z4134⟩,⟨⟨(R u15 Z760 15),(R Z6882 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2107 u42 42),Z7738,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3200,(R Z4638 u120 120)⟩,⟨⟨Z1268,(R Z7041 u92 92),Z1268,Z1268⟩,(R u106 Z2386 106),Z3432,(R Z4890 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5032,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1301,Z7105,Z1301,Z1301⟩,(R Z2504 u104 104),Z3536⟩,⟨⟨(R u1 Z415 1),(R Z5825 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1496 u95 95),Z7264,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2739 113),Z3868⟩,⟨⟨(R u79 Z648 79),(R (R Z6774 u68 68) u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1896 u38 38),(R Z7633 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3051 127),(R Z4294 u86 86)⟩,⟨⟨(R Z886 u20 20),Z6916,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R u106 Z2184 106) u108 108),Z7852,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u63 Z3237 63),(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5136,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1331,Z7137,Z1331,Z1331⟩,(R u113 Z2535 113),Z3591⟩,⟨⟨(R u106 Z489 106),(R Z5870 u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1532,Z7412,Z1532,Z1532⟩,(R u63 Z2815 63),(R (R Z3986 u72 72) u86 86)⟩,⟨⟨Z697,(R (R Z6821 u68 68) u92 92),Z697,Z697⟩,⟨(R u102 Z1969 102),(R (R Z7673 u92 92) u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3099,(R (R Z4357 u87 87) u120 120)⟩,⟨⟨Z1048,Z6969,Z1048,Z1048⟩,(R u36 Z2250 36),(R u63 Z3266 63),(R (R Z4787 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5359 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1364,Z7201,Z1364,Z1364⟩,(R u113 Z2569 113),Z3746⟩,⟨⟨(R u79 Z539 79),(R Z6680 u108 108),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7447,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2955 113),(R Z4058 u86 86)⟩,⟨⟨(R u15 Z738 15),(R Z6839 u68 68),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z7696,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R u127 Z3162 127),Z4456⟩,⟨⟨(R Z1098 u24 24),(R Z6996 u108 108),(R Z1098 u24 24),(R Z1098 u24 24)⟩,Z2351,Z3331,(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5500 u87 87) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z7236 u92 92),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,(R u113 Z2635 113),Z3823⟩,⟨⟨Z588,(R Z6737 u68 68),Z588,Z588⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z7574 u92 92),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u106 Z3003 106),Z4168⟩,⟨⟨(R u15 Z767 15),(R Z6889 u92 92),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2113 106),(R Z7760 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3210,Z4688⟩,⟨⟨Z1285,(R Z7048 u108 108),Z1285,Z1285⟩,(R u106 (R u102 Z2391 102) 106),Z3451,(R Z4899 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5046,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1305,(R Z7114 u92 92),Z1305,Z1305⟩,(R u49 Z2518 49),Z3553⟩,⟨⟨(R u65 Z441 65),(R Z5835 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1505,(R Z7285 u108 108),Z1505,Z1505⟩,Z2753,Z3876⟩,⟨⟨(R u79 Z659 79),(R Z6784 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1905 102),(R Z7641 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3062 127),(R Z4306 u86 86)⟩,⟨⟨(R u84 Z904 84),(R Z6934 u92 92),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R u106 Z2188 106) u108 108),(R u127 Z3248 127),(R Z4747 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5184 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1335 u92 92),(R Z7165 u108 108),(R Z1335 u92 92),(R Z1335 u92 92)⟩,(R u113 Z2540 113),Z3613⟩,⟨⟨(R u106 Z498 106),(R Z5995 u68 68),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1551 u86 86),(R Z7424 u92 92),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R (R Z2855 u87 87) u120 120),(R Z3998 u72 72)⟩,⟨⟨Z716,(R (R Z6826 u68 68) u92 92),Z716,Z716⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z7681 u92 92) u108 108),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R (R Z3120 u92 92) u108 108),(R Z4366 u87 87)⟩,⟨⟨(R Z1074 u86 86),(R (R Z6977 u92 92) u108 108),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u36 Z2260 36),(R u63 Z3272 63),(R (R Z4795 u72 72) u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5408 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1388 u92 92) u95 95),Z7218,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R u113 Z2573 113),Z3758⟩,⟨⟨(R u79 Z550 79),(R (R Z6719 u68 68) u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z7452,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2965,Z4098⟩,⟨⟨(R u79 Z744 79),(R Z6847 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z2039 40),(R Z7726 u108 108),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3166 127),Z4494⟩,⟨⟨Z1235,Z7026,Z1235,Z1235⟩,(R (R Z2374 u38 38) u42 42),Z3373,(R (R Z4835 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5507 u87 87) u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1469,Z7244,Z1469,Z1469⟩,(R u36 Z2664 36),Z3842⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z6746 u68 68),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z7587,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,Z3009,Z4176⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6899,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2135,Z7767,Z2135,Z2135⟩,Z3218,(R Z4698 u120 120)⟩,⟨⟨Z1289,Z7069,Z1289,Z1289⟩,(R u63 (R u15 Z2420 15) 63),Z3460,(R Z4903 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1310,(R Z7123 u108 108),Z1310,Z1310⟩,(R u113 Z2527 113),Z3572⟩,⟨⟨Z455,Z5859,Z455,Z455⟩,⟨Z1509,Z7292,Z1509,Z1509⟩,(R Z2776 u38 38),Z3880⟩,⟨⟨Z688,(R (R Z6806 u68 68) u92 92),Z688,Z688⟩,⟨(R u102 Z1955 102),(R (R Z7647 u92 92) u108 108),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3085,(R Z4318 u87 87)⟩,⟨⟨(R u84 Z952 84),Z6942,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2235,(R u127 Z3253 127),(R (R Z4753 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5190 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1339,Z7191,Z1339,Z1339⟩,(R u49 Z2545 49),Z3641⟩,⟨⟨(R u106 Z504 106),(R Z6019 u68 68),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z7432 u92 92),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u49 Z2920 49),(R Z4028 u72 72)⟩,⟨⟨Z720,(R Z6830 u68 68),Z720,Z720⟩,⟨(R u40 Z1978 40),(R Z7686 u92 92),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3124,Z4402⟩,⟨⟨Z1083,Z6982,Z1083,Z1083⟩,Z2318,(R u127 Z3296 127),(R (R Z4801 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5413 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1393 u95 95),Z7225,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2577 113),Z3763⟩,⟨⟨(R u79 Z557 79),(R Z6727 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1813 u100 100),(R Z7481 u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2989 u42 42),Z4116⟩,⟨⟨(R u79 Z751 79),(R (R Z6875 u68 68) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z7731,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,Z3195,Z4506⟩,⟨⟨Z1262,Z7034,Z1262,Z1262⟩,(R u106 Z2380 106),Z3412,(R Z4879 u72 72)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5647 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1479,Z7248,Z1479,Z1479⟩,(R u49 Z2706 49),Z3849⟩,⟨⟨Z618,(R (R Z6752 u68 68) u92 92),Z618,Z618⟩,⟨(R u36 Z1834 36),Z7595,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3018,Z4188⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6906,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2170 106),(R Z7790 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3223,(R Z4710 u120 120)⟩,⟨⟨Z1293,(R Z7077 u108 108),Z1293,Z1293⟩,(R u127 (R u79 Z2446 79) 127),Z3489,Z4920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4949 u86 86) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1298,Z7101,Z1298,Z1298⟩,(R (R Z2501 u104 104) u108 108),Z3517⟩,⟨⟨(R u40 Z366 40),Z5707,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1491,Z7256,Z1491,Z1491⟩,(R u113 Z2732 113),Z3861⟩,⟨⟨(R u79 Z645 79),(R Z6761 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,Z7622,Z1871,Z1871⟩,(R u127 Z3045 127),(R Z4266 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6913,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2181 106),(R Z7846 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3228,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5087 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1322,Z7133,Z1322,Z1322⟩,(R u113 Z2532 113),Z3582⟩,⟨⟨(R Z483 u42 42),(R Z5867 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u96 Z1527 96),(R (R Z7338 u92 92) u108 108),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u102 Z2796 102),Z3886⟩,⟨⟨Z694,(R Z6817 u68 68),Z694,Z694⟩,⟨(R u102 Z1960 102),(R (R Z7655 u92 92) u108 108),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3093,(R Z4350 u87 87)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),Z6960,(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,(R u36 Z2247 36),(R u127 (R Z3263 u95 95) 127),(R (R (R Z4784 u72 72) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5337 u86 86) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1349,Z7198,Z1349,Z1349⟩,(R u49 Z2550 49),Z3733⟩,⟨⟨(R u15 Z518 15),(R Z6583 u108 108),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7441,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2947 113),(R Z4042 u72 72)⟩,⟨⟨(R u15 Z731 15),(R Z6836 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2027 u104 104),Z7693,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3152 127),Z4418⟩,⟨⟨Z1094,Z6991,Z1094,Z1094⟩,Z2345,Z3322,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5451 u87 87) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z7233 u92 92) u108 108),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,(R u113 Z2632 113),Z3814⟩,⟨⟨Z581,(R Z6733 u68 68),Z581,Z581⟩,⟨(R u36 Z1821 36),(R Z7569 u92 92),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u106 Z2997 106),Z4136⟩,⟨⟨(R u15 Z762 15),(R Z6883 u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2108 u42 42),Z7739,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3201,Z4676⟩,⟨⟨Z1273,Z7042,Z1273,Z1273⟩,(R u106 Z2387 106),Z3433,(R Z4894 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5033 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1302,(R Z7107 u92 92),Z1302,Z1302⟩,(R (R Z2505 u104 104) u108 108),Z3538⟩,⟨⟨(R u65 Z434 65),(R Z5832 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1497 u95 95),Z7266,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2744 113),Z3873⟩,⟨⟨(R u79 Z656 79),(R (R Z6781 u68 68) u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1899 102),(R (R Z7638 u92 92) u108 108),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3056 127),(R Z4298 u86 86)⟩,⟨⟨(R Z887 u20 20),Z6921,(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R u106 Z2185 106) u108 108),(R u63 Z3238 63),(R (R Z4735 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5168,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1332,Z7146,Z1332,Z1332⟩,(R u113 Z2536 113),Z3593⟩,⟨⟨(R u106 Z492 106),Z5871,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u96 Z1538 96),Z7421,(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u63 Z2824 63),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨Z702,(R (R Z6823 u68 68) u92 92),Z702,Z702⟩,⟨(R u102 Z1970 102),(R (R Z7678 u92 92) u108 108),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3108,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z6970,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,(R u36 Z2251 36),(R u63 Z3267 63),(R (R Z4791 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5393 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1381,(R Z7215 u92 92),Z1381,Z1381⟩,(R u113 Z2570 113),Z3747⟩,⟨⟨(R u79 Z543 79),(R Z6713 u68 68),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7448 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2956 113),(R Z4062 u87 87)⟩,⟨⟨(R u15 Z741 15),(R (R Z6843 u68 68) u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z7723 u108 108),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u127 Z3163 127),(R Z4458 u120 120)⟩,⟨⟨Z1141,Z6998,Z1141,Z1141⟩,Z2352,Z3341,(R (R Z4823 u72 72) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5503 u87 87) u120 120),Z247,Z247⟩,⟨Z1447,(R Z7237 u92 92),Z1447,Z1447⟩,(R u113 Z2636 113),Z3828⟩,⟨⟨Z590,(R Z6738 u68 68),Z590,Z590⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z7575 u92 92),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R u106 Z3005 106),Z4170⟩,⟨⟨(R u79 Z785 79),Z6892,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2115 106),(R Z7761 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3212,Z4692⟩,⟨⟨Z1286,Z7049,Z1286,Z1286⟩,(R u106 (R u102 Z2392 102) 106),Z3452,(R Z4900 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5047,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1306,(R Z7115 u92 92),Z1306,Z1306⟩,(R u49 Z2524 49),Z3563⟩,⟨⟨(R u65 Z446 65),Z5853,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1506,(R Z7286 u108 108),Z1506,Z1506⟩,Z2768,Z3877⟩,⟨⟨(R u79 Z660 79),(R (R Z6788 u68 68) u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1906 102),(R Z7642 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3063 127),(R Z4308 u86 86)⟩,⟨⟨(R u84 Z905 84),Z6935,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2191,(R u127 Z3249 127),(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5185,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1336 u92 92),(R Z7166 u108 108),(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2541,Z3620⟩,⟨⟨(R u106 Z500 106),(R Z5996 u68 68),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7425 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2860,(R Z4002 u72 72)⟩,⟨⟨Z717,(R (R Z6827 u68 68) u92 92),Z717,Z717⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7682 u92 92),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R (R Z3121 u92 92) u108 108),Z4370⟩,⟨⟨(R Z1075 u87 87),(R Z6978 u92 92),(R Z1075 u87 87),(R Z1075 u87 87)⟩,Z2261,(R u127 Z3291 127),(R (R (R Z4796 u72 72) u86 86) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5410 u86 86),Z194,Z194⟩,⟨(R (R Z1389 u92 92) u95 95),Z7221,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u113 Z2574 113),Z3759⟩,⟨⟨(R u79 Z551 79),(R Z6720 u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,Z7458,Z1765,Z1765⟩,Z2978,Z4100⟩,⟨⟨(R u79 Z746 79),(R (R Z6851 u68 68) u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z2040 40),Z7727,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3175,Z4498⟩,⟨⟨Z1236,(R Z7027 u108 108),Z1236,Z1236⟩,(R u106 Z2375 106),Z3375,(R Z4845 u72 72)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z5563 u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1470,Z7245,Z1470,Z1470⟩,(R u84 Z2682 84),Z3845⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R Z6747 u68 68),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z7588,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R u106 Z3010 106),(R Z4178 u120 120)⟩,⟨⟨(R u79 Z791 79),Z6902,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2167 106),Z7768,(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3220,Z4702⟩,⟨⟨Z1290,(R Z7070 u92 92),Z1290,Z1290⟩,(R u63 (R u15 Z2421 15) 63),Z3462,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5053,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1311,Z7127,Z1311,Z1311⟩,(R u113 Z2528 113),Z3574⟩,⟨⟨Z459,(R Z5860 u120 120),Z459,Z459⟩,⟨Z1510,Z7294,Z1510,Z1510⟩,(R Z2777 u38 38),Z3881⟩,⟨⟨Z689,(R Z6808 u68 68),Z689,Z689⟩,⟨(R u102 Z1956 102),(R Z7649 u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3086,(R Z4322 u87 87)⟩,⟨⟨(R Z969 u87 87),Z6943,(R Z969 u87 87),(R Z969 u87 87)⟩,(R Z2236 u108 108),(R u127 Z3254 127),(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5191 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1340 u92 92),Z7192,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u49 Z2546 49),Z3661⟩,⟨⟨(R u106 Z505 106),Z6043,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z7433 u92 92),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R u49 Z2921 49),(R Z4030 u72 72)⟩,⟨⟨Z721,(R Z6831 u68 68),Z721,Z721⟩,⟨(R u40 Z1980 40),(R Z7687 u92 92),(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R u63 Z3127 63),Z4404⟩,⟨⟨Z1084,(R Z6987 u108 108),Z1084,Z1084⟩,Z2319,(R u127 (R u96 Z3297 96) 127),(R (R Z4805 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5414 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1397,Z7226,Z1397,Z1397⟩,Z2593,Z3764⟩,⟨⟨Z562,(R Z6728 u68 68),Z562,Z562⟩,⟨(R Z1814 u100 100),Z7486,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2990 u42 42),Z4118⟩,⟨⟨(R u79 Z753 79),(R (R Z6876 u68 68) u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z2050 40),Z7732,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3196,Z4510⟩,⟨⟨Z1264,Z7036,Z1264,Z1264⟩,(R u102 Z2382 102),Z3417,(R (R Z4880 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5683,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1480,Z7251,Z1480,Z1480⟩,(R u49 Z2707 49),Z3854⟩,⟨⟨(R u15 Z621 15),(R Z6753 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z7596,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,(R u63 Z3024 63),(R (R Z4254 u86 86) u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6907,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2171 106),Z7794,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3224,(R Z4712 u120 120)⟩,⟨⟨Z1294,Z7080,Z1294,Z1294⟩,(R u127 (R u79 Z2447 79) 127),Z3491,(R Z4938 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18275 ok18275)
