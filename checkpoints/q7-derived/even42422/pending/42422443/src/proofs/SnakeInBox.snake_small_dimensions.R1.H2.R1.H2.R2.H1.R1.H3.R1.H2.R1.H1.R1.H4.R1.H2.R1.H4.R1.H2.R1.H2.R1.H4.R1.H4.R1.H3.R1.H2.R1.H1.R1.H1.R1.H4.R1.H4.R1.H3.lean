import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s31490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 765703202024013862) (lf 57349)) (node (lf 1062944631225090188) (lf 105557411659816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102158438020456222141603906) (lf 1044912086343999500) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991730552880) (lf 990907373118521426) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403094675) (lf 116559171977256) (lf 882803388063301680) (lf 10403094675)) (node (lf 64325255864341) (lf 102266124582956) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 909817291058266148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 990868890009862156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572181645) (lf 954865386523361338) (lf 9002857882564526833714) (lf 121506572181645)) (node (lf 35738222026781) (lf 12214255668) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 122607894986800) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 801722100888240148) (lf 2023663) (lf 2023663))) (node (node (lf 57727649128485) (lf 10469310492) (lf 8707755023276515573828) (lf 57727649128485)) (node (lf 6107553867) (lf 119861129461846) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266164902) (lf 1004418178241675324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 8707610890496253411364) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 7231952430489609371686) (lf 2483200005)) (node (lf 1071961176664260774) (lf 981890277923356712) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076883) (lf 122605479002132) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679219) (lf 134148203995224) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 13087637548) (lf 882808885621522480) (lf 10537312403)) (node (lf 135802102669491) (lf 123156845821996) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825607806998102042) (lf 1062954526426628132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410180968632) (lf 7453331359479384997900) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1826971) (lf 13825761358) (lf 7748515317645549535288) (lf 1826971)) (node (lf 12953559213) (lf 15033172020) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 122610311200816) (lf 1876163) (lf 1876163)) (node (lf 2105537) (lf 6936804515414115024916) (lf 2105537) (lf 2105537))) (node (node (lf 129204361732267) (lf 864776894657495068) (lf 990899676335767620) (lf 129204361732267)) (node (lf 6241738821) (lf 9150548947436481200212) (lf 6241738821) (lf 6241738821)) (node (lf 1925227) (lf 1004417079266902084) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 90165859450916) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476787339) (lf 3219847) (lf 8707908129171172032550) (lf 11476787339)) (node (lf 11216124835161333678120) (lf 981902372551442472) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327672045637) (lf 1004418175557320724) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 666609713886167052) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 13087653934) (lf 936859778536783920) (lf 1269787)) (node (lf 35737953542185) (lf 837765192095268910) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555816989) (lf 1004413778718703654) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846266589) (lf 8707754992490189996044) (lf 16846266589) (lf 16846266589))) (node (node (lf 1400995) (lf 981897981551394894) (lf 990893079266000952) (lf 1400995)) (node (lf 96718788228421268288241712) (lf 9150449851752004452406) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 1004417078058942514) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 8707745989688981749780) (lf 3178773) (lf 3178773))) (node (node (lf 26941055131661) (lf 136349911810076) (lf 1062960569982320714) (lf 26941055131661)) (node (lf 12249052440094292082700) (lf 860277698176778252) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7584194605) (lf 1098986074036666436) (lf 7584194605) (lf 7584194605)) (node (lf 3211591) (lf 8560118002699601379364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5301985295) (lf 954870333855924252) (lf 7674674290458467172394) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 837764092583641132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653364884) (lf 860280998322323492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 9002749775282748817420) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521685) (lf 131952334995508) (lf 127550328864816) (lf 51129505521685)) (node (lf 94905178124558541550600218) (lf 7822284274044454305838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 860290894329774122) (lf 14832803997) (lf 14832803997)) (node (lf 1153058959399813308) (lf 8707854071681992327180) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 30239724199943) (lf 1117010363385823267) (lf 909830484728037436) (lf 30239724199943)) (node (lf 1728707) (lf 131954281152576) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1004417078461595704) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 1098959680724205588) (lf 3260709) (lf 3260709))) (node (node (lf 59926403915789) (lf 1008900880973791272) (lf 9003056064037875679324) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 1004406080392364044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 1004423676739420234) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 8560199067492894195748) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 846767993437683750) (lf 155655)) (node (lf 1433647) (lf 123151745187880) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 1062972117002059788) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 1062964968028889170) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 123158389325864) (lf 1062947375842476080) (lf 14161207443)) (node (lf 64324987297813) (lf 9150422824656682041388) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769429) (lf 945860936114782244) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554793) (lf 6936777489418304241676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990878240020267148) (lf 1008908582051905594) (lf 1044932977064869938) (lf 990878240020267148)) (node (lf 35738221977645) (lf 864793387331960884) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564942032) (lf 107758515421232) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1958079) (lf 909808493555744788) (lf 1958079) (lf 1958079))) (node (node (lf 1400875) (lf 6715389547731715719196) (lf 8117477227315245695044) (lf 1400875)) (node (lf 50033081278475) (lf 123159932829786) (lf 50033081278475) (lf 50033081278475)) (node (lf 108807751488355205487820840) (lf 1004423675799896124) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326259) (lf 6789167521225479897124) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617434119) (lf 3178869) (lf 8707691956389057855526) (lf 2617434119)) (node (lf 26941189365801) (lf 13825065000) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 1004403881905946644) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 1062970465587028060) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237015) (lf 954870334929666092) (lf 990895278289027120) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8265069181109560524844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 1098968476817285156) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056435) (lf 8707709956493916209164) (lf 2056435) (lf 2056435))) (node (node (lf 1564815) (lf 14362001443) (lf 8707746009480191049784) (lf 1564815)) (node (lf 1564735) (lf 981897974504865844) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 129749620613168) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 8117396136133673811988) (lf 17248952545) (lf 17248952545))) (node (node (lf 102816082649227) (lf 1080949679992504348) (lf 8707854102468317904964) (lf 102816082649227)) (node (lf 6241738765) (lf 9150566962934502342742) (lf 6241738765) (lf 6241738765)) (node (lf 7181262891) (lf 107764958036036) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 1098968476816900132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624500363) (lf 3408255) (lf 882798990016774186) (lf 13624500363)) (node (lf 63225878470707) (lf 1080987063388209192) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330785989) (lf 990873288258060308) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724918087123332661300) (lf 6125057699778824273932) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10537361555) (lf 1080971124630487086) (lf 1062960569982206000) (lf 10537361555)) (node (lf 11511308765289750364200) (lf 1080959575597154350) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510321749) (lf 122606687289382) (lf 6510321749) (lf 6510321749)) (node (lf 17248985309) (lf 8117477196528920117260) (lf 17248985309) (lf 17248985309))) (node (node (lf 88253503491431971867082756) (lf 1117005970372755534) (lf 8707854095871248138296) (lf 88253503491431971867082756)) (node (lf 141300197728441) (lf 131953610063926) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 122607492595762) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 9002920916466635718676) (lf 3375389) (lf 3375389))) (node (node (lf 59926403964965) (lf 8265123215508996046876) (lf 9003074068540780544074) (lf 59926403964965)) (node (lf 61028197556295) (lf 1004393985764278284) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177957) (lf 1004417079401119814) (lf 16175177957) (lf 16175177957)) (node (lf 3359055) (lf 7453331372673524531236) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11745222795) (lf 1080953531236483100) (lf 7453331375972059414570) (lf 11745222795)) (node (lf 64325255864371) (lf 954857684640104492) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 1004400584444756004) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 6789167508031340363788) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 13087719478) (lf 1062970465587003440) (lf 51131384569869)) (node (lf 103916399583387) (lf 116559910174766) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 1004411579963850794) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 6125057704176870785044) (lf 1056887) (lf 1056887))) (node (node (lf 100067236438178) (lf 1080983770423492698) (lf 8560226102284798001212) (lf 100067236438178)) (node (lf 14228693186) (lf 8855446067257749012544) (lf 14228693186) (lf 14228693186)) (node (lf 7047274567) (lf 122607895248952) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 9003056024455457079316) (lf 3211559) (lf 3211559))) (node (node (lf 103915460059301) (lf 819750793317302312) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965263) (lf 1004411577950584844) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 1062972121162809418) (lf 16040911023) (lf 16040911023)) (node (lf 3277145) (lf 8707800041680603316260) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 990883183661023270) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 954863182198259752) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361377491) (lf 860277698713649172) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445818464107210014928) (lf 120952655151192) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 136352529055784) (lf 909828284765110320) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8043645201829859950636) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297302) (lf 90166329540644) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956283577) (lf 7453313345080875483148) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270363) (lf 13087801408) (lf 9003001997752602951730) (lf 270363)) (node (lf 11658630518499585720364) (lf 12885426228) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 942181) (lf 111057050353712) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 1044916484390125588) (lf 8658034785) (lf 8658034785))) (node (node (lf 32438747488267) (lf 7822194192156302082076) (lf 936856480538820676) (lf 32438747488267)) (node (lf 981897982089117834) (lf 136354475212896) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803303) (lf 1098983325056270396) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 8560054952304818077732) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885787659) (lf 3252619) (lf 8707709970787567370278) (lf 2885787659)) (node (lf 62125695688745) (lf 15033172008) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 1004410478975811604) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 1062977062656868447) (lf 16443662515) (lf 16443662515))) (node (node (lf 1761431) (lf 1008900885470511148) (lf 909834881834975280) (lf 1761431)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 860285396503117862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 7674728317161321299980) (lf 16846315739) (lf 16846315739))) (node (node (lf 6509830173) (lf 15033720928) (lf 8117477220718175928376) (lf 6509830173)) (node (lf 516143) (lf 981902372551442484) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 860288695843356722) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 846758099712180244) (lf 3187075) (lf 3187075))) (node (node (lf 6862972516324592599178) (lf 105563585773596) (lf 9003074065242245660740) (lf 6862972516324592599178)) (node (lf 5436383245) (lf 122606687084582) (lf 5436383245) (lf 5436383245)) (node (lf 15906726059) (lf 990899676537126980) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 801730899531415588) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9887652997285959254020) (lf 774708756574732316) (lf 990885382684278826) (lf 9887652997285959254020)) (node (lf 102816619585683) (lf 7084333445201925619756) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 1062954525352886292) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 6936714439023520940044) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627475) (lf 1597492) (lf 990906273405468720) (lf 12550627475)) (node (lf 16711688377) (lf 7822239238048180518958) (lf 16711688377) (lf 16711688377)) (node (lf 123709890978005) (lf 1062954526560845862) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248788669) (lf 936825694213242892) (lf 17248788669) (lf 17248788669))) (node (node (lf 88255274414894044026257412) (lf 1008922875703066708) (lf 7453367414664683094076) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 105565599039546) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 1062954527366152242) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 9002947938064399990804) (lf 3490077) (lf 3490077))) (node (node (lf 33538393350181) (lf 819749693805658152) (lf 8707854109065387671632) (lf 33538393350181)) (node (lf 131405666967755) (lf 105012756086796) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080994218402152620) (lf 1044957722384859206) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3211601) (lf 8707709969688055742500) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1712271) (lf 13086654504) (lf 8707709972986590625834) (lf 1712271)) (node (lf 29140480991253) (lf 6863008545114027376684) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1004406082002976804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 8560054939110678544396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736230924) (lf 981891933365026870) (lf 6936804531906789441586) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 131953073193006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 990896932791222314) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 6936714443421567451156) (lf 2105591) (lf 2105591))) (node (node (lf 1035927981531652258) (lf 1117015863829921888) (lf 990895278289256508) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 123159127523406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1098983324787834936) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 6789149506826970382372) (lf 3195179) (lf 3195179))) (node (node (lf 130304812884139) (lf 927837185984806952) (lf 130304812884139) (lf 130304812884139)) (node (lf 132506252353743) (lf 945832893937762316) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 114362027802704) (lf 62129856913457) (lf 62129856913457)) (node (lf 3318163) (lf 1044925280483475492) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 106663500726410) (lf 3309933) (lf 6789203551122010554406) (lf 106663500726410)) (node (lf 131403384971431) (lf 12885426216) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 1004393986301149204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731804368) (lf 129755190755416) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10182981059645553156114) (lf 837764099630121004) (lf 990893079265738800) (lf 10182981059645553156114)) (node (lf 93696104730989123407855654) (lf 113261241024556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398212635) (lf 1004423674189283364) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360888) (lf 8560117989505461846028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614215221262) (lf 954870336271843392) (lf 8707709980683172020280) (lf 86441664369572614215221262)) (node (lf 12953559227) (lf 13825065012) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 122609640030256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 7674647256766074994708) (lf 8657838145) (lf 8657838145))) (node (node (lf 90068884478223274941366282) (lf 6862972507520915324956) (lf 945863679793578052) (lf 90068884478223274941366282)) (node (lf 5436432453) (lf 9150548944137946316878) (lf 5436432453) (lf 5436432453)) (node (lf 131957033582820) (lf 909834889686761540) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277113) (lf 846766893926055972) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 936839987864404006) (lf 9597722763)) (node (lf 62126769446957) (lf 963886874261880872) (lf 62126769446957) (lf 62126769446957)) (node (lf 51133264076821) (lf 1004413777510744084) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315699) (lf 1099008064269221996) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237141) (lf 1116999921515298860) (lf 1044942872669356080) (lf 1237141)) (node (lf 66524279136309) (lf 8855446056262632734764) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 1004406082137194534) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 8560172032700990390284) (lf 16846119099) (lf 16846119099))) (node (node (lf 352291) (lf 16644333688) (lf 8560226100085774745656) (lf 352291)) (node (lf 1564847) (lf 1080987063388209204) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 882810542271004722) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 7453367392674450538516) (lf 3293443) (lf 3293443))) (node (node (lf 8633913991695749628042) (lf 117658213859356) (lf 945866978328461386) (lf 8633913991695749628042)) (node (lf 7315628101) (lf 134153237332063) (lf 7315628101) (lf 7315628101)) (node (lf 16846250155) (lf 1044957722250641476) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 9002812838871671652388) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11611119757) (lf 837759151358033948) (lf 6936777505910978658346) (lf 11611119757)) (node (lf 837769598262853778) (lf 8264925065921484406828) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206549) (lf 1098959680724262932) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 738667310608580620) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 116561319460916) (lf 115454627168304) (lf 14698373275)) (node (lf 67624059232299) (lf 102266258800686) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853149) (lf 105014769352746) (lf 14832853149) (lf 14832853149)) (node (lf 15906611389) (lf 990868890010189836) (lf 15906611389) (lf 15906611389))) (node (node (lf 1368103) (lf 1117009268907638868) (lf 8707746011679214305340) (lf 1368103)) (node (lf 680003) (lf 8043735281518988918842) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 882810542673657912) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 9002956945263654748180) (lf 3522847) (lf 3522847))) (node (node (lf 59927477755949) (lf 927836086473162792) (lf 1098993765584666706) (lf 59927477755949)) (node (lf 113813078204559) (lf 860288693293219852) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 1004417079669555274) (lf 7449731119) (lf 7449731119)) (node (lf 3342673) (lf 8560172045895129923620) (lf 3342673) (lf 3342673)))) (node (node (node (lf 3422724115) (lf 105564055535656) (lf 1062942977796276266) (lf 3422724115)) (node (lf 33538930286613) (lf 8264961094718503436332) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951430) (lf 891817740586237988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305946681) (lf 882782497342357516) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186381) (lf 864793393975787578) (lf 7674692309255023198258) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 8855446057362144362542) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010313305) (lf 1099000916034355242) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056439) (lf 9002749779680795328532) (lf 2056439) (lf 2056439))) (node (node (lf 31339370061863) (lf 783712100156768284) (lf 8707854098070271393852) (lf 31339370061863)) (node (lf 126457663250626) (lf 119860995244116) (lf 126457663250626) (lf 126457663250626)) (node (lf 16040911015) (lf 1004410481660166204) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 7674593222366639472676) (lf 3408175) (lf 3408175))) (node (node (lf 130303739076749) (lf 1080959575597105192) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430990) (lf 122604942458892) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129454063665) (lf 1062972121565462608) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473761) (lf 9003001990056021557284) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 8707628905994274553894) (lf 90117)) (node (lf 1062952877763674252) (lf 426024) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102157552558725185994768402) (lf 1044957718492545036) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107241) (lf 1004423677276291154) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 116561319460904) (lf 936846584397054000) (lf 12013707411)) (node (lf 33538661720085) (lf 7822257251347178405932) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 1004413778584485924) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643491687329514818043960) (lf 1044912086343614476) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121508719730837) (lf 954870335869190202) (lf 936846584934170674) (lf 121508719730837)) (node (lf 33539064504365) (lf 954863182198259764) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471083827036192) (lf 105015977410608) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023647) (lf 828743699055116308) (lf 2023647) (lf 2023647))) (node (node (lf 57728185999397) (lf 1080949679992406044) (lf 7674755369545411149892) (lf 57728185999397)) (node (lf 7181295691) (lf 123159664394326) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 105015977639996) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 9002758795676143108132) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 7674674288259443916838) (lf 4630683653)) (node (lf 1071961176664260750) (lf 1008911876090232872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369477) (lf 860285395295158292) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986896979) (lf 134155384815704) (lf 7986896979) (lf 7986896979))) (node (node (lf 14295408787) (lf 927836092177694764) (lf 909830483788398640) (lf 14295408787)) (node (lf 101717107859607) (lf 131952938975276) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 1062939679261450276) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 7748479264659274694668) (lf 2056315) (lf 2056315))) (node (node (lf 1237135) (lf 13826023502) (lf 882806687940509752) (lf 1237135)) (node (lf 12953559197) (lf 16107044916) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 127556167467056) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 7231952420594004721684) (lf 17249018097) (lf 17249018097))) (node (node (lf 102815948431499) (lf 10469408796) (lf 1044942872669519940) (lf 102815948431499)) (node (lf 7315480645) (lf 8265123246295321624660) (lf 7315480645) (lf 7315480645)) (node (lf 7315742795) (lf 945863686705791044) (lf 7315742795) (lf 7315742795)) (node (lf 3277117) (lf 990882084149395492) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13624270987) (lf 3416479) (lf 9003056034351061729318) (lf 13624270987)) (node (lf 1466419) (lf 1008923970718318632) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 105013293285396) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 7231790286609372577804) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3959660571) (lf 927848737299611694) (lf 111056580591664) (lf 3959660571)) (node (lf 66524816023605) (lf 864786790262145070) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869909) (lf 945860936248999974) (lf 6241869909) (lf 6241869909)) (node (lf 16846266557) (lf 7674755338759085572108) (lf 16846266557) (lf 16846266557))) (node (node (lf 1466531) (lf 1008919577168183374) (lf 1044936275599753272) (lf 1466531)) (node (lf 96718788228421268288241696) (lf 116560447045686) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 945860937054306354) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 9002893894868871446548) (lf 3277077) (lf 3277077))) (node (node (lf 59926672416811) (lf 9150512887853136592924) (lf 1098989367538155594) (lf 59926672416811)) (node (lf 12249124504285802430476) (lf 738667311078342668) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13429734148749317144620) (lf 1098986069003329604) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260743) (lf 8707691955289546227748) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171595) (lf 981891931620196380) (lf 828755795830571050) (lf 1171595)) (node (lf 33538930286643) (lf 864785690750517292) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098995421161226388) (lf 105014366699556) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130775) (lf 8560036924712169029644) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 837769597188259894) (lf 129749620555824) (lf 33537050976269)) (node (lf 103916399648939) (lf 8265006131814288850990) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197329564) (lf 1004406082405629994) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1126034063100707004) (lf 9003001976861882023948) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 56628540203047) (lf 1008926174237950042) (lf 8117477222917199183932) (lf 56628540203047)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 945860937456959544) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 8560280123490093989908) (lf 3309861) (lf 3309861))) (node (node (lf 59927477723149) (lf 1080958476085461032) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 882810539720867852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1044946171204460618) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 8707773020082839044132) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 882796790993518630) (lf 155659)) (node (lf 26941189349415) (lf 131948911951912) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092925651) (lf 1098983321835044876) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507057856721) (lf 1098993765584724050) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 131952334995496) (lf 1098976173398310960) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 105564659515436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900407449987498068) (lf 945846088077295652) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775554745) (lf 8117369110137863028748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990895282651873428) (lf 1080966176089964602) (lf 1062947375842787378) (lf 990895282651873428)) (node (lf 35738221977629) (lf 12482723892) (lf 35738221977629) (lf 35738221977629)) (node (lf 140752589668560) (lf 122608700391472) (lf 140752589668560) (lf 140752589668560)) (node (lf 1827007) (lf 936830091722620948) (lf 1827007) (lf 1827007))) (node (node (lf 32438747504683) (lf 6862963500321660567580) (lf 8560199085085080240196) (lf 32438747504683)) (node (lf 129207314800843) (lf 131956025983066) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282160193960349040680) (lf 1044957721713770556) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375413) (lf 6936741473815424745508) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 9002839861568947552294) (lf 4764917767)) (node (lf 35737416622125) (lf 14227767336) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045651) (lf 860290892853379092) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 1062972122370768988) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 963864889196724268) (lf 1044938474622779440) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8855364991469339918380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 1099000915631702052) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056427) (lf 9002857861673805905932) (lf 2056427) (lf 2056427))) (node (node (lf 1826959) (lf 14362632278) (lf 9002893914660080746552) (lf 1826959)) (node (lf 532543) (lf 1080977167783411764) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 129757338239024) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 8560117993903508357140) (lf 17248952513) (lf 17248952513))) (node (node (lf 129205167055019) (lf 7084387479601361141788) (lf 9003002007648207601732) (lf 129205167055019)) (node (lf 7315480589) (lf 8855446079352376918102) (lf 7315480589) (lf 7315480589)) (node (lf 16040960235) (lf 107758515585092) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 6789203550022498926628) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7453250302387237781643) (lf 3506559) (lf 909820588183650346) (lf 7453250302387237781643)) (node (lf 92484965266054652776169490) (lf 783720896652492844) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134705007206611) (lf 1004423673115541524) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114419) (lf 6272631652368769122316) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361547) (lf 102265520603188) (lf 1098989367538040880) (lf 10537361547)) (node (lf 12953526455) (lf 6863008546213539004462) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 1004423674323501094) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248985277) (lf 8560199054298754662412) (lf 17248985277) (lf 17248985277))) (node (node (lf 88255274414894044227608610) (lf 963886881576763476) (lf 8707908139066776682552) (lf 88255274414894044227608610)) (node (lf 106115624304824) (lf 136351656640566) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 990896933328093234) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 936830092259754004) (lf 3391773) (lf 3391773))) (node (node (lf 33538124898317) (lf 8855419025868775440412) (lf 990906273405534288) (lf 33538124898317)) (node (lf 43435743043599) (lf 860280996711710732) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823917) (lf 1004418178912763974) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408207) (lf 7674692301558441803812) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13892968591) (lf 94568939094056) (lf 7748479281151949111338) (lf 13892968591)) (node (lf 33538661834789) (lf 963864884029063212) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587207) (lf 860288694903832612) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 6936741460621285212172) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 927848737836482614) (lf 1062977062656868400) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 117659421818926) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 1004413778987139114) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 738671705970737172) (lf 1007727) (lf 1007727))) (node (node (lf 1035927981531652258) (lf 1117012567442522202) (lf 8707800054874742849596) (lf 1035927981531652258)) (node (lf 15302435010) (lf 116562057658446) (lf 15302435010) (lf 15302435010)) (node (lf 7047274535) (lf 1004423675531460664) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 6272640672762163413028) (lf 3227943) (lf 3227943))) (node (node (lf 95119232770189) (lf 837765192095219752) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 909832137485139980) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 1098989367538212938) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 9002947946860493013028) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 1044926379994775590) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 1116992771199516712) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953375891) (lf 738671709124853780) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 122610311200856) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 94568939159596) (lf 936849882931986480) (lf 1220629)) (node (lf 31339772796967) (lf 8265006130714777223212) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 122606553071652) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 7674674273965792755724) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270359) (lf 927847087293972544) (lf 9003056040948131495986) (lf 270359)) (node (lf 11658617006051033448476) (lf 954868679756480564) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 876647) (lf 122609103093808) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 1062930883168043028) (lf 8658034753) (lf 8658034753))) (node (node (lf 58827831894059) (lf 8264916049926136627228) (lf 8117504248913009967172) (lf 58827831894059)) (node (lf 1053955576127045770) (lf 136355548954736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803301) (lf 1099000917242314812) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408183) (lf 8707628904894762926116) (lf 3408183) (lf 3408183)))) (node (node (node (lf 5033271307) (lf 3375481) (lf 882796792335859750) (lf 5033271307)) (node (lf 62126769446959) (lf 16107044904) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158293) (lf 891817739512496148) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 1062977070374420584) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 1008913530458210348) (lf 936856480001851440) (lf 12282159251)) (node (lf 1515577) (lf 8855392013067104190508) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 7748515293456293724172) (lf 16846315707) (lf 16846315707))) (node (node (lf 6510092321) (lf 15033983072) (lf 8707773031077955321912) (lf 6510092321)) (node (lf 1581247) (lf 1080981565829988404) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 1004403883919212594) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 8560136008302017871892) (lf 3195139) (lf 3195139))) (node (node (lf 8633913991695816810658) (lf 8855301932278463594524) (lf 8707773038774536716358) (lf 8633913991695816810658)) (node (lf 7315628113) (lf 122608700391487) (lf 7315628113) (lf 7315628113)) (node (lf 16040943819) (lf 1004423676336767044) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 8117369123332002562084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10537246859) (lf 89620667072540) (lf 1044928579018031146) (lf 10537246859)) (node (lf 133603213631667) (lf 95669054717996) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 1062930883168428052) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 7231862344203410636812) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698111123) (lf 113260637044788) (lf 1044949469739221040) (lf 14698111123)) (node (lf 136352328261814) (lf 8855256906177794457646) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 1062972118746890278) (lf 15101305051) (lf 15101305051)) (node (lf 16443613405) (lf 8117504218126684389388) (lf 16443613405) (lf 16443613405))) (node (node (lf 11544076450) (lf 1008922877850550356) (lf 7748515319844572790844) (lf 11544076450)) (node (lf 565315) (lf 7822284280641524072506) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1098983324385181746) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 945837291514511380) (lf 3522845) (lf 3522845))) (node (node (lf 26941055082509) (lf 837764092583575592) (lf 990907372917162066) (lf 26941055082509)) (node (lf 114912858300559) (lf 122604942131212) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1062958370959122502) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 9002857874867945439268) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1712269) (lf 100066497314856) (lf 9002857878166480322602) (lf 1712269)) (node (lf 64324987412517) (lf 7084369473998944649260) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 882810541331480612) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 8707628891700623392780) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 1008906383028650038) (lf 828760193877082162) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 136351119769646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 1004423674591936554) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 7674584206371291693076) (lf 2105583) (lf 2105583))) (node (node (lf 26940786663461) (lf 1117015865977405536) (lf 1044938474623008828) (lf 26940786663461)) (node (lf 127008023109831) (lf 131955220676686) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1099000916973879352) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 6936723459416915230756) (lf 3244331) (lf 3244331))) (node (node (lf 130303739125901) (lf 954858784151683112) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206735) (lf 1004418175020449804) (lf 15101206735) (lf 15101206735)) (node (lf 62129722695761) (lf 122609505861712) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375457) (lf 1062939679261392932) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1409392645) (lf 3342701) (lf 6936777503711955402790) (lf 1409392645)) (node (lf 131403384971407) (lf 927847081589604392) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206032956583854226) (lf 860280997248581652) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011597586640) (lf 129749620613208) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182981059645083369476) (lf 864785697394393132) (lf 1044936275599491120) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 116559775957036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 1044940127917113380) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284664) (lf 8707691942095406694412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269911) (lf 981890282822516800) (lf 9002857885863061717048) (lf 1269911)) (node (lf 12685107373) (lf 14227767348) (lf 12685107373) (lf 12685107373)) (node (lf 1892581) (lf 12818513968) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 801722103438393364) (lf 2105593) (lf 2105593))) (node (node (lf 90068884532266470469812234) (lf 8855220867485170778140) (lf 8117513256112264724548) (lf 90068884532266470469812234)) (node (lf 6241787979) (lf 9150593980134220103758) (lf 6241787979) (lf 6241787979)) (node (lf 136355080093924) (lf 909834883244310596) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359035) (lf 882795691481890852) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403029131) (lf 3506553) (lf 8560226090190170095654) (lf 10403029131)) (node (lf 62126769446953) (lf 1008922871206674472) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327403610181) (lf 936853735786283028) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 1099008059235991647) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515671) (lf 878304193596047406) (lf 1062957271447273520) (lf 1515671)) (node (lf 35737953558569) (lf 9150593961442522431532) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 882810541465698342) (lf 1810525) (lf 1810525)) (node (lf 16846332141) (lf 8707745985290935238668) (lf 16846332141) (lf 16846332141))) (node (node (lf 417827) (lf 16644595832) (lf 8707800052675719594040) (lf 417827)) (node (lf 1581121) (lf 7822257256844736544822) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1004410480989077554) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7748515297854340235284) (lf 3318163) (lf 3318163))) (node (node (lf 1417261) (lf 119857237147676) (lf 8707809069770579001418) (lf 1417261)) (node (lf 6241689613) (lf 860268902083624972) (lf 6241689613) (lf 6241689613)) (node (lf 15772246187) (lf 1062957277017636932) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 6936804524210208047140) (lf 3293509) (lf 3293509)))) (node (node (node (lf 94568470126730) (lf 864780749122306076) (lf 8707664936990316838954) (lf 94568470126730)) (node (lf 1089973376620322978) (lf 8855220876281263800364) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 1099000914557960212) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 8117306059743079727116) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 119857706909748) (lf 990907372917112880) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 7822257252446690033710) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 860285396771553322) (lf 15101305045) (lf 15101305045)) (node (lf 1153058959936815324) (lf 1044912086343942156) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 30239724216359) (lf 981902379597906006) (lf 7453376421863937851452) (lf 30239724216359)) (node (lf 1614019) (lf 113262583201856) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1004410481391730744) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 990873288056700948) (lf 3178789) (lf 3178789))) (node (node (lf 59926672416781) (lf 954857684640038952) (lf 9003002015344788996178) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 1004403881369075724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 1004418179181199434) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 8707745998485074772004) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5570207763) (lf 1335336) (lf 8707854088174666743850) (lf 5570207763)) (node (lf 64325524332597) (lf 8855256905078282829868) (lf 64325524332597) (lf 64325524332597)) (node (lf 999917328870719638) (lf 891802892548751396) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621024345) (lf 909804095509233676) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121506572230797) (lf 12483584058) (lf 846774592386596914) (lf 121506572230797)) (node (lf 1548349) (lf 9150593962542034059310) (lf 1548349) (lf 1548349)) (node (lf 53332555800609) (lf 105015306240048) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056431) (lf 747678905225494548) (lf 2056431) (lf 2056431))) (node (node (lf 57727649128487) (lf 85765396955164) (lf 8707908141265799938108) (lf 57727649128487)) (node (lf 126458200121538) (lf 123159530176596) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781959) (lf 1004411581171810364) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 747687704002871332) (lf 3440943) (lf 3440943))) (node (node (lf 130304812884109) (lf 1116988373152940072) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 990896930777956364) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 1099000918584492112) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3490145) (lf 8707908128071660404772) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 801731996492890150) (lf 155653)) (node (lf 8707709974640019669132) (lf 116553870114856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102158438002440724053245970) (lf 1062954524816015372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107217) (lf 1044950569250971730) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161191059) (lf 119859854393384) (lf 97862440861744) (lf 14161191059)) (node (lf 64325524299813) (lf 8264979109117012951084) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426882133) (lf 936853736860024868) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445145505848) (lf 1062926485121531916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730829) (lf 963872585778118714) (lf 9002947954557074407474) (lf 121508719730829)) (node (lf 33539064504349) (lf 981884780365135924) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709958095056) (lf 122608163455024) (lf 123709958095056) (lf 123709958095056)) (node (lf 2023615) (lf 846758097833033748) (lf 2023615) (lf 2023615))) (node (node (lf 57728186064937) (lf 6420241642551826022428) (lf 7748542345840383574084) (lf 57728186064937)) (node (lf 7181393995) (lf 131955757547606) (lf 7181393995) (lf 7181393995)) (node (lf 66528037642281) (lf 122608163684412) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 765702099828031524) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 828753596807315494) (lf 4630814725)) (node (lf 1071961176664227982) (lf 1080969471201902632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610195) (lf 1004400583371014164) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896947) (lf 1044956066809110620) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295474325) (lf 927848737165393964) (lf 936852081955274800) (lf 14295474325)) (node (lf 135802102669479) (lf 136350985551916) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 1062972118612672548) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 846753701665669132) (lf 8255332443) (lf 8255332443))) (node (node (lf 1564823) (lf 14228414548) (lf 8117450199120411656248) (lf 1564823)) (node (lf 12684992669) (lf 16643981364) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 127550328922160) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 7748461254658811691028) (lf 17249018081) (lf 17249018081))) (node (node (lf 129205167038635) (lf 954848888547082268) (lf 1062957271447437380) (lf 129205167038635)) (node (lf 5033730061) (lf 9150566961834990714964) (lf 5033730061) (lf 5033730061)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1044925280483147812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476885643) (lf 3359103) (lf 828755793683021866) (lf 11476885643)) (node (lf 32439284441139) (lf 1117010363385823272) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 122605479329812) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434528969722038816768052) (lf 7453151215494289850380) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 6107144219) (lf 954870335063883822) (lf 990902974870536240) (lf 6107144219)) (node (lf 66524279119913) (lf 11677368366) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398294557) (lf 1004418176765280294) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846135485) (lf 7748542315054057996300) (lf 16846135485) (lf 16846135485))) (node (node (lf 1351717) (lf 1008919579315667022) (lf 1062950674377670712) (lf 1351717)) (node (lf 96718788228421268288176160) (lf 117659958689846) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852630117) (lf 1004418177570586674) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 909808494495481876) (lf 3293461) (lf 3293461))) (node (node (lf 33538124898341) (lf 8043735265026314502172) (lf 8707854105766852788298) (lf 33538124898341)) (node (lf 44535523139655) (lf 1004392886252634124) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177963) (lf 1099000917779185732) (lf 16175177963) (lf 16175177963)) (node (lf 3391821) (lf 9002839860469435924516) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1433743) (lf 1008895937198424092) (lf 9002839863767970807850) (lf 1433743)) (node (lf 31339638579237) (lf 11543150636) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 122606552743972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 8707610877302113878028) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 134148203937840) (lf 51129237020685)) (node (lf 103916399648923) (lf 8855301942174068244526) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 882810541734133802) (lf 1826911) (lf 1826911)) (node (lf 1153055660864929980) (lf 8707908114877520871436) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 88859811120685952419553314) (lf 1008926176385433690) (lf 8707773033276978577468) (lf 88859811120685952419553314)) (node (lf 11953940565910645915652) (lf 8855392024062220468288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041038983332) (lf 1004418177973239864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326245) (lf 9003001981259928535060) (lf 3326245) (lf 3326245))) (node (node (lf 90671650296583557193433100) (lf 1116987273641295912) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712209) (lf 882782499154460684) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 1044957722653294666) (lf 16040943791) (lf 16040943791)) (node (lf 3178841) (lf 936838888352776228) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 936839987327270950) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 864791188308672552) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211795902611) (lf 1098955282677751820) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419347153) (lf 1099000918718709842) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161240211) (lf 131954482479144) (lf 846777889042399280) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 7600923344060025405484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549291054346977364) (lf 1004418176631062564) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775456441) (lf 6936804511016068513804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990895282651873420) (lf 1116994973108994106) (lf 1098976173398622258) (lf 990895282651873420)) (node (lf 35738221912093) (lf 954865381221548084) (lf 35738221912093) (lf 35738221912093)) (node (lf 843877) (lf 122608834625584) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 81369766428692) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 32438613270539) (lf 7084324429206577840156) (lf 8707773037675025088580) (lf 32438613270539)) (node (lf 120410416439435) (lf 136354072559706) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196222757368004648) (lf 1062954528037240892) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391797) (lf 7674611236765148987428) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 7453331373773036159014) (lf 4765048839)) (node (lf 62125695688749) (lf 14362001448) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995624981) (lf 1004406080929234964) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846332147) (lf 1098999263142862940) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237139) (lf 981879287706239020) (lf 1062952873400696880) (lf 1237139)) (node (lf 9076653869361651925142) (lf 9150512896649229615148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 860280998456541222) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056411) (lf 7305793435686459179020) (lf 2056411) (lf 2056411))) (node (node (lf 999903581216882830) (lf 14362894422) (lf 891813887195267128) (lf 999903581216882830)) (node (lf 516155) (lf 981901273039798324) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 134153237332016) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 9002839851673342902292) (lf 17248821441) (lf 17248821441))) (node (node (lf 129204361715851) (lf 102265050841116) (lf 8707908145663846449220) (lf 129204361715851)) (node (lf 6241787973) (lf 9150666047623862812768) (lf 6241787973) (lf 6241787973)) (node (lf 16846266603) (lf 122608700555332) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 6936777502612443775012) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155085) (lf 3539327) (lf 936842186350526506) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 6715398563727063498796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785941) (lf 1044916484390510612) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662549) (lf 738667307924226060) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550643867) (lf 105564055535668) (lf 945870276460675120) (lf 12550643867)) (node (lf 136902151184567) (lf 7084369475098456277038) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 1044940128051331110) (lf 6510321693) (lf 6510321693)) (node (lf 17248919773) (lf 8707773006888699510796) (lf 17248919773) (lf 17248919773))) (node (node (lf 88255274378863047984037892) (lf 981901277938794580) (lf 9003056044246666379320) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 9150539923744552026166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1004423675128807474) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 8560226080294565445652) (lf 3440925) (lf 3440925))) (node (node (lf 59927477723179) (lf 783720896249823272) (lf 1044949469739286608) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 765688908842614796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177901) (lf 122608834773062) (lf 16175177901) (lf 16175177901)) (node (lf 3457359) (lf 846766895805202468) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1171597) (lf 95668450738216) (lf 846770194340085802) (lf 1171597)) (node (lf 33538661834773) (lf 1008900880973856812) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426915254343) (lf 1004403882979688484) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 7674611223571009454092) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 954863187500105782) (lf 1099005860212703280) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 119858445107246) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 105014769680426) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 6567779561946705330196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 126455515504802) (lf 1080987066810892384) (lf 9002947960054632546364) (lf 126455515504802)) (node (lf 125358554259650) (lf 117661569302606) (lf 125358554259650) (lf 125358554259650)) (node (lf 6912794663) (lf 1044940129259290680) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 747687701318516772) (lf 3424553) (lf 3424553))) (node (node (lf 130303739125925) (lf 864786790262095912) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096337) (lf 1004413776973873164) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 1099000918181838922) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 945846087607533604) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335443) (lf 3195245) (lf 1062940778772693030) (lf 1335443)) (node (lf 91277957943849737030778894) (lf 12482723880) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056162730178) (lf 1004392886789505044) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1085498367919587536) (lf 127556167467096) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46732801187861) (lf 107213926858796) (lf 945857082320945200) (lf 46732801187861)) (node (lf 30239992635415) (lf 8855301941074556616748) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 990896932388569124) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 828739303156154380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270351) (lf 927848738507571264) (lf 846777890921480248) (lf 270351)) (node (lf 106115557187757) (lf 1008911876090232884) (lf 106115557187757) (lf 106115557187757)) (node (lf 942183) (lf 114362027737136) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 1098959680723877908) (lf 8657969249) (lf 8657969249))) (node (node (lf 90067113590792198824411146) (lf 8855211860285916020764) (lf 8560226106682844512324) (lf 90067113590792198824411146)) (node (lf 1053962173196812426) (lf 8265105228598277226574) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117024664621465828) (lf 891820491177246788) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 801730896981262372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885902347) (lf 3408249) (lf 8560172046994641551398) (lf 2885902347)) (node (lf 35737416605737) (lf 16643981352) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076869) (lf 1004411578487455764) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880243) (lf 1099005865245966440) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 1080958479508570156) (lf 107758045659184) (lf 14429642899)) (node (lf 35737953558581) (lf 8265123224305089069100) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 860288695038050342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 882782498684698636) (lf 16846250203) (lf 16846250203))) (node (node (lf 303139) (lf 16107462768) (lf 936849883469054008) (lf 303139)) (node (lf 1564859) (lf 1008926169741606964) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 860290894866645042) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 8707709960891962720276) (lf 3219847) (lf 3219847))) (node (node (lf 8633859947400709554314) (lf 113260167282716) (lf 936859779073704010) (lf 8633859947400709554314)) (node (lf 6241787917) (lf 107764958093380) (lf 6241787917) (lf 6241787917)) (node (lf 16040943787) (lf 1044942878508122180) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 8560090981101837107236) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11610988683) (lf 107212853116956) (lf 1062942977795948586) (lf 11610988683)) (node (lf 133602945163411) (lf 7600842279266732589100) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 1062972117538930708) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 7453223273088327909388) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550627467) (lf 116559171977268) (lf 1062963868517138480) (lf 12550627467)) (node (lf 1531963) (lf 9150404811357684154414) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1098983323579875366) (lf 14832853205) (lf 14832853205)) (node (lf 16443613373) (lf 8707800028486463782924) (lf 16443613373) (lf 16443613373))) (node (node (lf 15302172834) (lf 1080980469741125716) (lf 882808886963765308) (lf 15302172834)) (node (lf 581699) (lf 8855301948771138011194) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1099000916571226162) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 8117513229723985657876) (lf 3359007) (lf 3359007))) (node (node (lf 59926672416805) (lf 864785690750451752) (lf 1044950569250914386) (lf 59926672416805)) (node (lf 131405666967751) (lf 860285394758287372) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 1062972120894373958) (lf 7584211023) (lf 7584211023)) (node (lf 3260753) (lf 7453367401470543560740) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13959807116) (lf 107214597963816) (lf 936842186887659562) (lf 13959807116)) (node (lf 64324987412501) (lf 100067101294636) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 882795693293994020) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 828739301008605196) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386186389) (lf 1008913531129298998) (lf 8560118010396182773810) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 8043735274921919152174) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 1062954526829281322) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 738671708655091732) (lf 2105567) (lf 2105567))) (node (node (lf 31338833174565) (lf 1117024662070427760) (lf 1062952873400926268) (lf 31338833174565)) (node (lf 1035945575865442498) (lf 136353267253326) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257831) (lf 882810542942093372) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 7231871364596804927524) (lf 3391789) (lf 3391789))) (node (node (lf 103915460010125) (lf 963865983540641832) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 105012756414476) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 1004423677142073424) (lf 62129722695729) (lf 62129722695729)) (node (lf 3408225) (lf 1098968476817227812) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 2483134469) (lf 3285391) (lf 7453286337776762372134) (lf 2483134469)) (node (lf 131403384938639) (lf 954868679756480552) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 1004396185324437524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 129757338239064) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 878307491996762156) (lf 1062950674377408560) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 117659287601196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 1044925280483532836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 7231970430594467725324) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269903) (lf 1008911880586788928) (lf 7453367412465659838520) (lf 1269903)) (node (lf 12685107357) (lf 14362001460) (lf 12685107357) (lf 12685107357)) (node (lf 1925349) (lf 120959097602096) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 8560090972305744085012) (lf 2105585) (lf 2105585))) (node (node (lf 102816082665643) (lf 819740897712701468) (lf 8707809066472044118084) (lf 102816082665643)) (node (lf 7315529803) (lf 9150666037728258162766) (lf 7315529803) (lf 7315529803)) (node (lf 136355549880550) (lf 1004413780731969604) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391803) (lf 909817289648767012) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476770955) (lf 3539321) (lf 1044926379995103270) (lf 11476770955)) (node (lf 11215908654132681343016) (lf 1080980466318344232) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 48933972254741) (lf 1004417076045676564) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 1099008066416705644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1515669) (lf 864786796906020910) (lf 1098986069003108400) (lf 1515669)) (node (lf 66524816023607) (lf 9150666019036560490540) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 1004410480183771174) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846332125) (lf 9002893890470824935436) (lf 16846332125) (lf 16846332125))) (node (node (lf 1351843) (lf 954876383787122766) (lf 945857082723811384) (lf 1351843)) (node (lf 35738222010417) (lf 105565330604086) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315726437) (lf 1004411580500721714) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 882786896731209748) (lf 3244301) (lf 3244301))) (node (node (lf 26941055131685) (lf 123155772080156) (lf 9002956974950468698186) (lf 26941055131685)) (node (lf 7315431437) (lf 666609717040283660) (lf 7315431437) (lf 7315431437)) (node (lf 9224444023324234301610) (lf 1062957271447494724) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 7674674287159932289060) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5301723147) (lf 10940022812) (lf 7231952432688632627242) (lf 5301723147)) (node (lf 1089971177395601554) (lf 9150368781461153497132) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653364932) (lf 860278799299035172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 8560027917512914272268) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 123156241842228) (lf 1044950569250865200) (lf 1286173)) (node (lf 67623924949035) (lf 8855274920576303972398) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890928797) (lf 1004400584847409194) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058959936815292) (lf 1062926485121859596) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 30239321546759) (lf 1008923975214694486) (lf 8707755018878469062716) (lf 30239321546759)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1004411580903374904) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 1044916484390453268) (lf 3195173) (lf 3195173))) (node (node (lf 33538124849165) (lf 963864884028997672) (lf 1044956066809086040) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 860290892316508172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 111063492919370) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 9002893903664964468772) (lf 3195219) (lf 3195219)))) (node (node (node (lf 5570453523) (lf 1597480) (lf 828760191729549360) (lf 5570453523)) (node (lf 31339638464533) (lf 9150404810258172526636) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 1004411579561197604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 936825693676109836) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719730843) (lf 13087752250) (lf 8560136024794692288562) (lf 121508719730843)) (node (lf 35738222026805) (lf 837769590141796404) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095537232) (lf 122607492284464) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056415) (lf 6936723450620822208532) (lf 2056415) (lf 2056415))) (node (node (lf 57728185999399) (lf 837755296490520604) (lf 9003074060844199149628) (lf 57728185999399)) (node (lf 1035945575865442498) (lf 131955623329876) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781927) (lf 909832140706365500) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 8117315080136474017828) (lf 3211569) (lf 3211569))) (node (node (lf 846771849111306380) (lf 100059182432296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 50033618231379) (lf 990868890211549196) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184944) (lf 115461539430482) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3514795) (lf 9003056033251550101540) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 828753594659766310) (lf 286725)) (node (lf 1062952877763625100) (lf 117653515960360) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102158438020455122562727954) (lf 1062926485121916940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192074449) (lf 1044957723190165586) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 123156241842216) (lf 1044932977064558640) (lf 12013723795)) (node (lf 64325524299797) (lf 8855274919476792344620) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769431) (lf 1004417077119418404) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 1098955282677366796) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 846763051944411276) (lf 981886984287633466) (lf 990889780731117618) (lf 846763051944411276)) (node (lf 33539064438813) (lf 1008906378532012084) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589668572) (lf 107764957872176) (lf 140752589668572) (lf 140752589668572)) (node (lf 1958111) (lf 882786895388868628) (lf 1958111) (lf 1958111))) (node (node (lf 10920940896786848227366) (lf 774704901304713244) (lf 909834882774548548) (lf 10920940896786848227366)) (node (lf 58829979639883) (lf 136353804124246) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044900) (lf 990896933999181884) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309875) (lf 6567806592340562624548) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3539313) (lf 8560118003799113007142) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 1116998268757737512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 860288693830090772) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255332403) (lf 1044957723861254236) (lf 8255332403) (lf 8255332403))) (node (node (lf 116558702747794) (lf 954857689941966892) (lf 103359999082544) (lf 116558702747794)) (node (lf 100617327796375) (lf 8043708252224643252268) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 1098983323445657636) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 8560136003903971360780) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826967) (lf 14228676692) (lf 8560172056890246201400) (lf 1826967)) (node (lf 864795044787617948) (lf 963883575726948404) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990887) (lf 129755190755376) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 828743701202665492) (lf 17249018049) (lf 17249018049))) (node (node (lf 129204227498123) (lf 1008892084880834588) (lf 1098986069003272260) (lf 129204227498123)) (node (lf 7315628107) (lf 8265123247394833252438) (lf 7315628107) (lf 7315628107)) (node (lf 7449960491) (lf 1004418178778546244) (lf 7449960491) (lf 7449960491)) (node (lf 3375425) (lf 1062939679261065252) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624369291) (lf 3383707) (lf 846770192460939306) (lf 13624369291)) (node (lf 32439284424723) (lf 1080983764853276712) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 990896931314827284) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 8707529812508821061644) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6107389979) (lf 981891932828155950) (lf 1044946171204288560) (lf 6107389979)) (node (lf 66524816023593) (lf 954858784151732270) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241869853) (lf 105014501244966) (lf 6241869853) (lf 6241869853)) (node (lf 17248985325) (lf 909804096448970764) (lf 17248985325) (lf 17248985325))) (node (node (lf 29140078370853) (lf 1080977173353726030) (lf 1098979471933505592) (lf 29140078370853)) (node (lf 96718788228421268019740704) (lf 123157516910646) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693637) (lf 105015306551346) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 8707773011286746021908) (lf 3326229) (lf 3326229))) (node (node (lf 24741897609229) (lf 8265105201110486532124) (lf 8707908148962381332554) (lf 24741897609229)) (node (lf 61028331806791) (lf 860278797688422412) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726061) (lf 1004413780866187334) (lf 15906726061) (lf 15906726061)) (node (lf 3457357) (lf 7231970443788607258660) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1695887) (lf 1008913529384468508) (lf 7231970447087142141994) (lf 1695887)) (node (lf 31339638579221) (lf 927836086473228332) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 860285396368900132) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 765688905688498188) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 12215148598) (lf 1044956066809086000) (lf 51131384569877)) (node (lf 138001394393267) (lf 113261375242286) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 1004410480452206634) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 9003074034455920082956) (lf 1056891) (lf 1056891))) (node (node (lf 88859811084653856798556166) (lf 1080983768276009050) (lf 936852082492309564) (lf 88859811084653856798556166)) (node (lf 125358554259650) (lf 9150539929242110165056) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892455) (lf 105015709204536) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 8707908119275567382548) (lf 3162407) (lf 3162407))) (node (node (lf 90673421238059478307651620) (lf 95661001654312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223439) (lf 1004410478438940684) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 1062960569982378058) (lf 16040911055) (lf 16040911055)) (node (lf 3211609) (lf 8560226089090658467876) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 91265371078694) (lf 1204363)) (node (lf 61026049810471) (lf 12214255656) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410819158163) (lf 1099000914021089292) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303419314385) (lf 120959097602136) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161436819) (lf 136350381572136) (lf 882806686598234160) (lf 14161436819)) (node (lf 93091568025198314593222676) (lf 7822284272944942678060) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1549304248486510676) (lf 105014367027236) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141303956283625) (lf 7231952416195958210572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990895282651824268) (lf 12886237248) (lf 8560280139982768406578) (lf 990895282651824268)) (node (lf 33538661785629) (lf 1080966172666970164) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 111063492804656) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 990873288056373268) (lf 8658034801) (lf 8658034801))) (node (node (lf 58827831877675) (lf 94568469331996) (lf 9002920942854914785348) (lf 58827831877675)) (node (lf 1053962173398212802) (lf 131956428636256) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860028456) (lf 1062972120223285308) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424565) (lf 765702102512386084) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3342709) (lf 8560136018197622521894) (lf 1138699)) (node (lf 35737416622121) (lf 14630469672) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158341) (lf 882810540257738772) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 1099000919389798492) (lf 16443662547) (lf 16443662547))) (node (node (lf 1499287) (lf 981891932693938220) (lf 1098981670956531760) (lf 1499287)) (node (lf 9076653869361651826838) (lf 8043735273822407524396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 105014500917286) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056379) (lf 7453367388276404027404) (lf 2056379) (lf 2056379))) (node (node (lf 4362346525) (lf 14631329882) (lf 909828285704781880) (lf 4362346525)) (node (lf 516151) (lf 1008922871206674484) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 134155384815664) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 7674692292762348781588) (lf 3162371) (lf 3162371))) (node (node (lf 129205167022219) (lf 8855274910680699322396) (lf 9003056050843736145988) (lf 129205167022219)) (node (lf 7315529797) (lf 105014367084580) (lf 7315529797) (lf 7315529797)) (node (lf 15906726091) (lf 990899682979577924) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 7674647265562168016932) (lf 3506497) (lf 3506497)))) (node (node (node (lf 3020136461) (lf 89620666974236) (lf 93464394334250) (lf 3020136461)) (node (lf 92487031319405306755432466) (lf 6862972516317008347180) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319301) (lf 1044957719029415956) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114405) (lf 6789140486433576091660) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698127515) (lf 1335348) (lf 114355115524144) (lf 14698127515)) (node (lf 16711622839) (lf 100067235512366) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 1044957720237375526) (lf 6241820701) (lf 6241820701)) (node (lf 17248919741) (lf 9002920912068589207564) (lf 17248919741) (lf 17248919741))) (node (node (lf 88255274414891845003001860) (lf 981901280086278228) (lf 7305793462074738245692) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 9150566945342316298294) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 1044957721042681906) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 8707800032884510294036) (lf 3473693) (lf 3473693))) (node (node (lf 59926403964941) (lf 94561490010152) (lf 1062963868517204048) (lf 59926403964941)) (node (lf 114912858300615) (lf 1004396184787566604) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676909) (lf 1004423676470984774) (lf 15906676909) (lf 15906676909)) (node (lf 3539279) (lf 8560136017098110894116) (lf 3539279) (lf 3539279)))) (node (node (node (lf 14026924173) (lf 10939170856) (lf 8117414162626811232298) (lf 14026924173)) (node (lf 64325524299827) (lf 1080958476085526572) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106488855) (lf 860290893927120932) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 765688908372852748) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663780156267462668) (lf 954870335600754742) (lf 1099008059235991600) (lf 85837127663780156267462668)) (node (lf 138001260109979) (lf 123156980039726) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 122606955724842) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 6789140490831622602772) (lf 2105595) (lf 2105595))) (node (node (lf 126456052375714) (lf 1080987068958376032) (lf 8707809062073997606972) (lf 126456052375714)) (node (lf 12027736550504854511682) (lf 119860592590926) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 1062972119954849848) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 6567788577942053109796) (lf 3162411) (lf 3162411))) (node (node (lf 103915460059277) (lf 11677319208) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513271053890756686) (lf 945860934504169484) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 1004418179583852624) (lf 1974385) (lf 1974385)) (node (lf 3473755) (lf 990882084149723172) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597587) (lf 3244397) (lf 1098969576328527910) (lf 1597587)) (node (lf 96218744414351) (lf 1116994970222805032) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 860278798225293332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837136) (lf 127558314950744) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981046450943836164) (lf 819749701120606252) (lf 101160975794224) (lf 10182981046450943836164)) (node (lf 65424633258023) (lf 9150449846254446313516) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 990882084351082532) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315284712) (lf 8117396131735627300876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 221207) (lf 954868685058244672) (lf 8560136028093227171896) (lf 221207)) (node (lf 106115557187741) (lf 1080969471201902644) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 115455096930352) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 6936777493816350752788) (lf 8657969217) (lf 8657969217))) (node (node (lf 90068884532267570048622626) (lf 783712100559470620) (lf 8707800059272789360708) (lf 90068884532267570048622626)) (node (lf 8634058124478159274122) (lf 8855401038958056620110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 1004411581708681284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522871) (lf 828752495148138532) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033517067) (lf 3424633) (lf 8560199068592405823526) (lf 5033517067)) (node (lf 62125695672361) (lf 1080977167783411752) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327672078421) (lf 909832138022010900) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315731) (lf 1099005867393450088) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 1116987276527599660) (lf 990899676335603760) (lf 14429905047)) (node (lf 31339772813353) (lf 9150566939844758159404) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029609626) (lf 1004403883113906214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 8117450174931155845132) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 16107724912) (lf 8117504242315940200504) (lf 319523)) (node (lf 1564855) (lf 1080983764853276724) (lf 1564855) (lf 1564855)) (node (lf 1597603) (lf 1004406082942500914) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 9002857866071852417044) (lf 3285391) (lf 3285391))) (node (node (lf 8633913990596238000266) (lf 116558702215196) (lf 8707800062571324244042) (lf 8633913990596238000266)) (node (lf 7315529741) (lf 129755190755423) (lf 7315529741) (lf 7315529741)) (node (lf 16846250187) (lf 1044942872669577284) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 8707664933691781955620) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95118293049483) (lf 819744752848519196) (lf 6789203553321033809962) (lf 95118293049483)) (node (lf 133603213598867) (lf 7822203208151649861676) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 1098983322371915796) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 7674584201973245181964) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 116553870237748) (lf 1098992666072973360) (lf 14698111115)) (node (lf 33539064487979) (lf 7084387489496965791790) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 1099000915765919782) (lf 121510733455517) (lf 121510733455517)) (node (lf 16443482301) (lf 8707809035685718540300) (lf 16443482301) (lf 16443482301))) (node (node (lf 125355869642914) (lf 1080980471888609364) (lf 8117450201319434911804) (lf 125355869642914)) (node (lf 614467) (lf 131953878499386) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1004406083345154104) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 8707809040083765051412) (lf 3490079) (lf 3490079))) (node (node (lf 33538393350157) (lf 11543085096) (lf 1062964968028831826) (lf 33538393350157)) (node (lf 131405532717255) (lf 1004400582834143244) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 1099000917913403462) (lf 7584210991) (lf 7584210991)) (node (lf 3293521) (lf 882795692824231972) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1204243) (lf 102265520603176) (lf 8707800044979138199594) (lf 1204243)) (node (lf 33538930286629) (lf 7822239236948668891180) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 1004410480049553444) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 846753699786522636) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230805) (lf 1080963977066709046) (lf 9002839868166017318962) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 8855392014166615818286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1098983323848310826) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 8560027921910960783380) (lf 2105535) (lf 2105535))) (node (node (lf 57727112241189) (lf 774704900767809564) (lf 1098981670956761148) (lf 57727112241189)) (node (lf 117661570228418) (lf 117661971955796) (lf 117661570228418) (lf 117661570228418)) (node (lf 16040911047) (lf 882808887433527356) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 7453232293481722200100) (lf 3359023) (lf 3359023))) (node (node (lf 130304812884133) (lf 1008901980485435432) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079633) (lf 76972190007308) (lf 16175079633) (lf 16175079633)) (node (lf 62129722499121) (lf 1044957723055947856) (lf 62129722499121) (lf 62129722499121)) (node (lf 3440993) (lf 8560280132286187012132) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 4630618117) (lf 3375473) (lf 9002812839971183280166) (lf 4630618117)) (node (lf 855780147877691534) (lf 963875879145439272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 105013292957716) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 134153237332056) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645553156100) (lf 11544059948) (lf 1098979471933243440) (lf 10182981059645553156100)) (node (lf 101717107957927) (lf 119858310889516) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1044957720103157796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 7305757406889440149516) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1564827) (lf 1080969474624847936) (lf 7674728341350577111096) (lf 1564827)) (node (lf 106115557073053) (lf 14630469684) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990885) (lf 120952655151152) (lf 1990885) (lf 1990885)) (node (lf 2105569) (lf 9002812830075578630164) (lf 2105569) (lf 2105569))) (node (node (lf 96218878664843) (lf 837755296490618908) (lf 9002956971651933814852) (lf 96218878664843)) (node (lf 5436432397) (lf 8265105231896812109908) (lf 5436432397) (lf 5436432397)) (node (lf 136355549880548) (lf 936856487451033668) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440955) (lf 936838887815643172) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624254603) (lf 3187075) (lf 8560280133385698639910) (lf 13624254603)) (node (lf 11216124826914795126824) (lf 1117009263874179112) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 64327403610133) (lf 945860935041040404) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 12349259924) (lf 11678277678) (lf 108857557303344) (lf 12349259924)) (node (lf 66524279136297) (lf 819750793317351470) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321755) (lf 1004411579695415334) (lf 6510321755) (lf 6510321755)) (node (lf 16846332093) (lf 7453376395475658784780) (lf 16846332093) (lf 16846332093))) (node (node (lf 1368227) (lf 963883583041880142) (lf 9002956965054864048184) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 7822284278442500816950) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852597349) (lf 1004413779524010034) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 8117450179329202356244) (lf 3293453) (lf 3293453))) (node (node (lf 33538393350187) (lf 131951865233436) (lf 990902974870650954) (lf 33538393350187)) (node (lf 7315628045) (lf 1004384090159480844) (lf 7315628045) (lf 7315628045)) (node (lf 1941613) (lf 1062972120760156228) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 828752497295687716) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5301723143) (lf 13087506460) (lf 7453313361573549899818) (lf 5301723143)) (node (lf 1089973376418857106) (lf 819749693805723692) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 990909030104334484) (lf 1004393987374891044) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130803) (lf 8707601870102859120652) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537319477269) (lf 123158389325876) (lf 1098993765584617520) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 105564793733166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 1004403883382341674) (lf 15101304989) (lf 15101304989)) (node (lf 1153058959936684220) (lf 1098955282677694476) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 56628540153895) (lf 1008923977362178134) (lf 7748542341442337062972) (lf 56628540153895)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1004413779926663224) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 1062930883168370708) (lf 3227941) (lf 3227941))) (node (node (lf 59927477723173) (lf 981879282806915112) (lf 1099005860212703320) (lf 59927477723173)) (node (lf 8781650092566125297806) (lf 846753702135431180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 122609103208522) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 909817290588504100) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10134659219) (lf 113262784528424) (lf 846774590507466800) (lf 10134659219)) (node (lf 64325255864357) (lf 7084387488397454164012) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 909832139095752740) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 76971719917580) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386137229) (lf 927843788759089210) (lf 8707709977384637136946) (lf 103914386137229)) (node (lf 35738222026797) (lf 864791188308672564) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095537184) (lf 105015708942384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056383) (lf 6936741465019331723284) (lf 2056383) (lf 2056383))) (node (node (lf 31339370061861) (lf 864776894657396764) (lf 7453376426261984362564) (lf 31339370061861)) (node (lf 1663051) (lf 136353669906516) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1004413780195098684) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 8560036937906308562980) (lf 3244337) (lf 3244337))) (node (node (lf 1062952877763674276) (lf 102258474123304) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 63228026216531) (lf 1004423672578670604) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225898279995991998988336) (lf 122609640079442) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539297) (lf 765703199339659302) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p31490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x623b7c5e10c2d05360a691430aaa448c2a89145075e44d40a691430aaa448c2a89145077a49623a1c3fb08b91a86357870c8d3b1a84378869c8e771c7436d47318f7e1ed20a6c14d0e6245142ad91230e86450439d9063007a0124939474387760e84930473b8a761cc48a2926b0aba3efc84b87370ec61cec3dd855b22460d4c0a6800f24be451c3b7912f0e860d923b7c731228a156c89183a5073249723a1c5210a3e107c217924c8e6f06040de90f68e6305343988fbf0ac6498c89147358a42146c1bc47318b7e053492f8583028a159492185830b7e497c0a28565029a49248a3853b225e00fc74a801d0e6a1dbc398875b249e49d413990f28e6b0534897803f1d2a007402490630b4a160c2df925f028a15949248135005e451c29d852103360b5492587610e6e1d0c1df914106d2107c2248457227a3c9c03d8289245a02720a6d25f228e14ec29185210a3a49147df813524e249bc891855b228a00649368f27004244b439a90250ad605343ad87610e621cdc400925106ae168c28c4735a4be451c2918521248a3efc00c912d24ca1cd2928d251225d44b630f8621227a023c8794445888a191a39ad2451f7e49b4793802124be451c93881350a76053c3ad873110021dbc3b087370a46148493791230032156c8a2851b1ad21cd483185a50392495c8978357006e14640cc8569041244b40b8837b06d2103491a52578a76148428e9251a4a20e5239ad2451f7e49b4793802124be451c93881350a76053c3ae87350efa49bc92b9122a4d3107c04d52578ab64514934855b228a148c28e9257036a425c104823f8bea08fa92bd25f228e14ec290927724ad49b69228fbf24be451c291852124e249bc8918019010643cc310853b0ab64514936925524ef107c1b4526d9ace35a493a926d1d2949d609a801d03c20542938c5230a420a241398f2721e6020c00c526fa4de1d8439b8743248a3efc012925f228e148c290801900ee49c47938447013549ce74a83a5225d49c63b1873b0f760d4c92f91470a76021489e842f06c949be9228fbf004a04d429d9265029d491692f91470a4614842ae9145003249bc92281bb00ee158c89183530aba451429d85210a3a0ef474a81eb20c616942e188130e621f6c1d183b9225e45041ca8493094644f4217861f080d49be2918152a4db01b490f526b8aba156c7df80252245499e174812c902f20c440b414d826e497c8a3853b0a4614742b1855b1f7e45140bb814d029e06ec0e481df04e6499c831525f8ab2497c8a2526983aa425a933c1b7222a0b8c87952658302425a931c3a3077a4986897803f1d29497e2af9123077a0ebc92ece9500e644d292dd21f003149660398e94a4a3494422284332282128c89e52578512008409a81bb246e49563b092538e6e49464158646a49f15548a181350a76148c290851f0a36359c6b4923721ee05447938177050a020c812825f04ba4454153816d05ca0064034812ca49b44f4251841aa497147c008800f0abe158c8a38fbf003a0544139825f21e549260e481e120c600f474a52438ab6451492183ab1d29490e2b18fbf24863c9c6b38d69248300ec92052438ab645142af9147026a0d6c010828924863a5401e906306d2072420f92370ec21cdc3a183a72282112489e924780f6026a922c5f5212d490e2ad83ab2289490601c923f817204b291ec5330a3e0db291dc6090c061c3291cc43300f6027291bc54d0512054291ac66f016e11f2919c09d24631d84917c81d0e8548b600e8135083e03948a084550892451c89e828900f60544915c7610e6e1d0c04d52298d121a3c38652278bbe185a912c5e10449488e3428791108e20ca285c4ef0a1548861af92208c3715d4151816e8c2b1854379861aa44316ec0248392a43f020403f812ca43b1e0441f882887bf17ac1ef521b8672088a372c4f50bd60f8a371c6e30dde1b92898c1432261486627a83de903f211c40f47bf8e621efa0aac13d02a9001e00380010ad6059a3e3c8230f8d48261ad9208a42f20fc3b74003800e000c2d28198a42b02c409647df8e6e1f7a405c7351015484e2aa920aa423182c2cc47c18e6a1f021b5c35b0ac60daa3c1c56324091da63b488410f05483e4208768a41b155c2b1855d2359482e1ad836aa413157c22d836c843f0ce410f52078ed221043b84767907e1d9a3b9c8310ee5481609e8156a40702d400c5201816600628ffc0ad00310d3e199834ea3fb1ab406784b49683185c2a88618862f0c5c1a7434586560d12513c08304b9283650682c3056a0b045094a0d941a2d0415b8a26941b0ae41628a0ca3f747e473381e120a947e60ea81d3037a39ca8fbce4d1f4e073c7c251f59fe63e840ed8e58a3e707840ea8e8696a70c0c5a95131810618c412e511da23a44941d29130a23b0ea41dd911ca3e3032c0678394a26747c489983bd223947c61d583a5225147be1de9150a3d704fc2948170a1ef04d40a64fab9f5647ac87b4e899d1239441398eaaa3d747ac7e9826522013eae7d5827b04c609dc7dc51eda3da09ec13b8fa8a3d709a413f8faca1ef47ac7d5d0f704de0a147d550f79f8a09ac87b51ed9f2e0a1484f51eb9f7643c4139911aa3d347a42fb85f3215547a685685f922f5479e1f683e916e13d5621184351ea947960e681d903be3e128f1c1330685) (ReplayFast.packedGroup 6 0x1fb642187ec8f8b210c3e2479d90861e723c6c8430f191dd642187749007211c4014739908e1ce23f5c8470fd51f2642387c88f37211c3cd4791908e1e4240ec81d10551fa640e87e88f4720743d14799903a1e623e9c8310fa51dfe418877e8e7b20c439e47e790821f9a3e8c8410fa11df6420877c900320fc400472f907e1cba3edc83f0fb51bb642686ec900f2124376480590961bb2401c8450dd9146640185189003200428c4759900e14623abc8050a3104663ab81188eab1d6408c47398eaa0462006c73900191cce399800c8e5f1cbc00652f788ae0d9a16fc32d05bd0b8619682e0894313a4250440786b2101a27fc4e709fd13f627384fc9eab10f47aa52ed86b64bda975c13325d54b8619a92e0a52b13cc94a52af866a4aba95ec3612579493638c924ca4c30d7c930526b8c7649aa8e8c35f23a1492e196924aa3070d7c8c1506386aa418a912c339244947f626c91fc84430ce411042278672089a0a9c13d02a50f8e27a83e2836305040d841b5828206d20d9c14103650db61af836c896313c4258436986b60da21b3c35b06cd0e5e1af839687230d7c1c8438f86be0e3a513c143144d0f7627a83dc87b713d41ed43e189ea0f82155c33705550abe19b82ae85630cdc158441586c2105217cc33505f10bce19a82f285e30cd41784171827e05c20dbc141036d09660a1825884bb050c12e441d86c2107220bc361082d05a609f816886f70d741bd448189e6120223fc4f308fd11f6279847c85530cdc15442ad866e0ab218bc335062d09860a1826084b7050c12d425f8286097a0dcc14103710de61ae837886eb0d741ba437786ba0dda1c9c35f07250e561af839488370d8420d447989e611e223dc4f308f50d36199834c8a0f13bc28344b989e212e225ac4f1096912ce27884b2896f13c425b51f186be47c2282c4ef0a091426277850886fb0d741be52c3859e4bb2960c55d25854ade1b092b6a54b050495245378a6e4b02985c56102a948d62799234a45b050c916461b827e186a111c5e10c3105be0b4816f0af2088a984c085014d0d4619980bd06a14c1e01183648e8b1fc43a2809a8edb20e43b6530581624b223cac8390f294c0e90e824ca603178430952ff8c8a4bf61b287bb10594bee03c92cea5f34a3441652f78ab60db297ac5c50b9214e210ec70d043a04b21bec57f06f94bce034801886cb0d4c1b252f18a424812977c52902d94bb619b8665015e0ab2975c4e70e3213fa974c4db0a0d4b9e78790a901c63a02972d2e5084a10fc21d8f3a8fc70c043f152e5a5ca10cc2178f3ca5cb3d4c223919888330d8420c47e389964b1224ec33900ca4892238c0d700c604b2089c71109d612741fe87eb0fda211c42187f30fc64a040898470a5c715442cd47538e22122426592d502621ffc07587b30ea54b1609992c4893b031c35383fd09394b8635782f28a07139c2814a438912121452152df8aea166a96ed1a31eba110c8ee52db8bba176c29c52d9866e02bc15452d78fee20de41c8836a5ab139c09884cb09fd4b4e02c810ea3b715d42cb519f87460ef47674f439e86469c213919ea3573d948d5843123b54b4637886f90db54b3e1a9802301364a241b244198c761062966c36106b6118a02bc0cb00ae041a965c71d0b9a1b72964c4f3250e05bc335847ea58f316c70684311b89437e85e8f150862437a20cc08f08314b16273871909fe493c1a252c383f24812960c52902dd4afe277871f0a0d0bd619a82f4a57b021420d52bba56a05ba95cc261003206a406a82f6a56f13c42798414a56b15f42bc870c849b04ec12652b383b2078c72652b186c2021420c52af8d5e0bd2924c71d24914ab61b08418a55702bc157416b827e15d40b542f7866a0bda954c3350d5e0bda953c0cd02194a962dd8049036d4a8e02c8074844b0ce4112434b86660d2a0abc13d0ac2055a950c5410b19065609c803103294a7e110929d8bd2179429c529b88d6123a94cc72d06a13b2676492991d6e0e8c77052999d924a641d08ebaa5330e9c764cecd1d920ee475752978df21bbc34f5295816211f2949c3a9074a46a2948c13d03ea055a3ddc7f10f754a3e03d8021051210cc9159236a51b1fc43a2528b8286021c0b7852704b94a263de87478f4a1d1a943c57f1da94a1604a80eaa50715442ba91b6a503122427f527f8e5a0d3a93ec06500e949ee19192798e420d3a93bc621087e01e404d824d0f021d0293ad1b70e361c32939c35d09ea13cc1be52718e5a142a937c68d0d2a1c32936c03703311e0641f8780a4d7023c20e429b865e0a6a932c55724094936195924ca4c70a7c76a5261807e0e4292fc019019204b292ec7a70eef211c3bb52598fea1d2e421874a903f207c3e451b78d561aa429c416d827e05b28c1c03f07253b5609f816e9d8743541d190c09d633b0c8cb8eb123053b0e76183a507463b52761d1b7077a3b0a92bc33306a13ac61d583a31d610f7e27a806b07bd474601f8394a327464c8cb83bb1da9464e1dc83bf1d613b4e76991d1077a464a928c4e702664934280924f8f5e1fee3fe87faa49b04cc1a3524b8d4e031c16f52498bb61c32922c4ef09ba141a921c6510dbd48b631d808f04b9451631585390cc2195289ac275088e01e404e512d8a86053a831c56d005a0dc274ac0450a5614a429281b901a2)) (q (ReplayFast.packedGroup 6 0x32c46578cd50c421912657d405280231749ff8693199a06046575409866a0cdc12d861d0c62191466a5407866a0cdc03b807904b232c2a02ccb528023174a02817f195d50169fc8a02a807049405f5401a6164ffc37b870525161a5a9ffd3f9066e0ccc59282d3196a0af415f8a00a7fb335419b833302aa155c66693fb164a0b4c33b8cb4a7f71bdc3828696a7f31bdc19b870506664fc465893f918ba4c2c66a8269196a055416985570d2d4fe69f88cb127ef09941388cb5017a305a9fac22f195d4fc619a833727e14fce666869319a94fc612d93990a3e18c460b815519aa0a2462e53ef866e0ce40b4526d87ea49b29a5d34b21ed4fb60a0813f044118d631c8634a717196c12282b905314bce00c92f327154fae0108148a7d3157c90553e78e520fdc28453e58162141c378847ea7c70fcc9f0c6f30a154f7e96b8686a7bb046c25c53db8de21c0430953d98e36194434d53d780c600629eac7250a0d4f4e33682b0a7a31974055829c8f3f1e543cf53cf8f3a201a9e6c7650eb14f2e2a78364a7931c9c92b525b807a050492d53c7807a016a9e2c3eb137d4c6e09880c5098213fe98d84fe8b3f04c42cf53c3a78607840ed8fa4a7873a0c0ea8e5ca7834f0473a81d51c9d4f060f081db1f2d4efe74d81d31f854ef67fd90eb03a63b928fad2a5028212e402280d3036e14bc00c4edda3ea3b740f081d51cfd3b7687181d31db94eee05b8480a38b196434051899d92211c8c483bd238902260468089025947068e08edd074a46929dcc4dd0a094ede19a80cd02594ed606682f6975b1bbc35986b7168214e25cecb9d17594ece2f5806b07c14ec60e38c62a75f3e6473b81c7208d4c7e9cc8faa85c3062c17f86a7018e4c7c170879d0f514eb601e93ab8b6206d2108d25d04214dd618e9374a75304cc98f53a787da2e761f38b9ca74b033495753a3a55e4a1631886548f43031426292848b3f030c35384c105c21e84076459d8b3a146c2cf419d819a06729d0c0a300314e7e204847c8f9f17ac3e7472d8e5a141a9cec5b9036d4e6e05982a8a49709149255399810609629cbc0b708fd4e569798224a7270d841af84b28f9f01ac11247558eaa1f3a9c8c0d302594e3e08e9218a71b025407847a18ea21e829c5c19f24354aee03592baa71307cc3b7538787ca142a9b4c33526d14e161868344a707173430b531782664c5a9c0c06300e93b0e76190b2a6ff1c7c285537d8fda1fd21a2c34501da1d443d7537ba6960d92998c71f26614aa638e85cd0edd06760ce92a8819704b4064c0c9019600629bcc0d102594dde058847e8f971fb43e55375819a4aa29b9c6f10df21b829b8ce811cf20e8473d536f874a42ea9b6c6670e194dae1c085d907994da635982f50c6b18d438653678e560d3a9b2c5d904214d8e405875ca6c31ebc3fd8502a6bf4d7c1dd83a921614d7e85b83a521894d7635684d30dc14d6e061830101d9089e3808226a6b31bec17b53578b6206ca9aac55f06cd39b60e98e6ca42b13cc90a53538e5618629a8c0a100314c8638f9320904b20942ff534f88124a529a6c21f044a17940db534b8eca1ef29a4c4d30a0d4d1e3538381093d4d1635c84b8a687015400c5341815e0ab299fce571cda06f473e42578d66034412b82f8a67b175c1198775260a17fa99dc0c70d4e0b8299cc1b904014cde08882e0a66b0fdc394850aa66715d40b6533189be1422959c5df00ce18645a092b307c14cbe2ae9204a65b033c25b532b8afe0dea994c0a502114c9e380847e8eeb04bc0f3c717068907960998719068a1ea43ba81e503ce0efc1db9316a64b13cc20491fca647019490d532189be141a98fc71906894c7632986daa6374964076531980ca4b2298bc719068a4c569278500a62702bc05f460190421802988d0b707623a02987c03f00b54c361d78e78a60b1e944134825904a140a974c501104b1fec41252c98bc2486a95dc5eb24354ae62ba8ed4a56715cc2cd50dfa5ca437a955c1f502a54a7e2aa8366a5331f7c3dc529386664a62947c7bb0ead4a2e2ab8154a50700343ab52818aa2165a93bc119100949b62ef83e0a4a3152c97f5249811e18ec12f524382864ae210ec339043905be09f816ea46f04fc98241138cb2044a8f1c3372555464e19c929ea26b04fc95d512d827649da7a1c13f25913b4e9728f42909b1c4494044458a8a1112195c32b24a1212e8c98ed2909313bc974447189e211c2423c3ab2525211635592489087077c9594841815e4a2a41fc13f250520e609a928e906316a4936482b8e56185a411c021246d1ff609a912c8fe3008c89a47b38e36490a39bc5430e6d092e09d824a829304d40a4434786560d1a108c3310421065e09c8196833704e40cd419982720662280c4e70a010dbe1aa836e86e30d541b8429d865e0a720b2c13702c9059e09b816684270cc41094299865e0a6210ac3310429053e09a814e829704d40a54151826a0542127c13b049d1ec619591e286870cac1a1434186560d0219fc32b067d10161ac840488030d64200440386b2100a24dc4e90935127e274849e879b13b41e647558f661d523d2c7b30f611e5e3d9879682331ff408c47518ffa1d423b2c7a50ec91e263d28788801b1fc400647d78fe21f5a39fc7f10e7d1f863f887e09043208c41047cd90461f323c7c8390f1d) (ReplayFast.packedGroup 6 0x1d5c5578447088610f456a8acd0746386256ad45119ee1b4c6784acd99da508c6ee4aaf983620f6a119451186e0e8c628475784d60b5c19a833715fa27f419c8ac102b627fa3a2c7a5107911162498c67178211143ab8c1118de09b463989fd066a0ce43a28c6105ae2aba3abc49318e61d5c05e8c6a955f51b45604819849e1e243ac4745a846514463f83a3194111162498c6718e611146448bc110320cd438583330e8a0c9c07f810523fa304464a8ad519421b54a098ca708ca31fc13a849516591d16633875718d6111464486291782206405e8c11178207ec650854715ea329c13a87450c8d11165e086ff066a1bdc1998445182203fc0428327014e07ec229844d0db511165e08819088a20b45668ca70c4209d45574af583f6328436b8ad587723252222d28d088a329c566c6d70daa32541dc8ca0888b0cd419982750fe2111406e8326955f152c32344458c42152c0118353178227f409b81fb03de328463085a50e8a111464a8aaf0eb215b41d783a318f2321463f83cf007e128c1c84aaf80f21d1c04d4745804601e43a2882c90332064644841f2872325408286d7194e111c9848c108eaf2f043ab8c67155e31bc13189fd05260cdc1998aff067a318a557cc6713fa0a4c19a833706720ccca1c8c950dae0414653832704d207bc55f946d18c120662118c8e8fc30cd419b833315fa2bfc180899c8eaf319c4fe829317821d5c2a3854b1942329c3f08267103230423f0d45118c21f8416b86d518dd1f8619a833715f91d5e6338757178230443f0881993fa0a4c19a833706720ccc131826918de329c07f832703de3184631820b159a2b44161865115a91f8660889fd05260acc37b8705103201f464487e1194e32c46474819982227f41498af51032329c5ac8aae903327f4149881896b311641d68c9495eb2f040398c84955f0cdc58148198c4209343c088290c8a19e464747e1866e114c58147578126500a2a2c1650a2a0932249cc3f0a8a4fd45e09407066a0cdc19c82592732096c03b800f0a4e1874296851f0c6206e46309463194e32246398c1108621bfc19a870b0dee0ce41998493064e04148fe8c9508ca1b6ca098c7f092a2d6457a818b155d124e21881bb03f632842d2849306a627f409b8819105a1d5c2e186430ad617bc33985951935124e21887e1080e124c1d191d118fd518e19a852d067206e46308ca7191231cc608843113fa31bc143946328db082c6315463866a0ce41998ac715822b0c232830109c2265a71cc76702cd151661f8e390a9615146398be3258236ea71ccc3f066a0cdca31854727f2329c60592c11c7130fe1218c3f0a9e1534a13546782e62f42a30c0dd013d500e1599402987f5184a2f946d187e501ca0d802508c651bc70f8dfd0512519c0a7546f887a28aa61fd407187e506c62b842f08c628aaa1ec551287951b64fe8173183e27f40b9946f051251b2a37c335066e4fe4696546d888e0cd419b825928d701dc9675461a8be2f8ca308c2ea8d305cc6835467886601ec915546582ea2f1aa30cd070486501c6d19461037620e4a31c243284d518666a8ce5037a20e4a13545f866a0cdc9cc419382c6064c400545d829e05cc0ba8cfea8b70cd419c9424a8b310bc32254578cee1912a2acce528a7082c6835451866a0ce42d89424a89f078487b544d83aa072466c544b97c6071c672458b8bf2162a170c22b05c12fae5e5942317d551262b4858aa88f18bc956543f866a0ce4a1f544581fe016aa21c03100663394a118d98a88309fc0a7543f840e07f42d881b8a87b182c2ca543b83da4ffa4fed3ef13f9098619a833701060982a1cc435191d50de2f7858aa86b0aec5a654338b5e460aa18c44725f550be34c942d8cee2c92a15c33706663332a14d37b029d509e19a83371b824fe469c5425807a06e2a11c335067250862dd80490371507e2d28800a83b1cbc3ad814ea8370cd419b93f8a82b14fc13a9414a8330dc420294178fbe1f0a668c07904e23342a0ac621281538d6a0a8e351c3e19dc70a4e358cfa19e471a54159ace35b433a8d70a82716bc8e8541183fe016a1b7c56906dd503e25191d0a81b48ac0a8540b8cea10fc32254098abe11541b35407866a0cdca02c08f0c760982a00c5512415335619a833919a94ffe19a833926ad4ff607f8326a7f318c412d53f79026170a39ec73d0ebd4fce2a98654a7e3040405352a18cea2c9266ac03d0361334604d92310ff9331e0108bc699871bdc382869e997715a49504cb58ae60dea658c69b0cf22c9262ec62900fa101260bc6f70e0a1a6a5e3d22b029d27f619a8337196a31744fe8cb104b648b49cc93f10c62330c60b8bc719aa06ec41c4caf82a21914656c81d0ec127f665a8c5d27ee27f25e3c337067232bc55f833515fa32d462e8a5f031632b40d981b10b6200f466881e1178d27f619b8caf06662bfc4fe8339198d32d698593f519620dac65d8caf19aa32d460b94070046111c9f98621049a1d143c353f5866a0cdc12d851f02a94fce9f88275196132d666a8335066e0ccc9cc93fd196205541348557196a33369fd82d2998f4fd455f4cafa7fe500462e9405198e02f460b8ccd195e150c2a693f2999b107c21e843f19764d5466a4cafa80a02f460b94072802317401093ff0ce64fe404d922f251a1d84416814f2812))) (q (q (ReplayFast.packedGroup 6 0x2b343b1928d02c6064603c809a82c727f419a833902c505862a78025184634d41418acd0ec64a3420f862701ce352c22592471a8505762a78025083e065c0ae8161032234d20b0c54f004a107c0b08d9103234dec566416193fa0cd419c81611856058e41e8c1b05ae2abc56041618a9e009403c816124560c420b0c6210a9e009492a8acc82bb065c2a7802517aa2f740cd8c0b02a2188492a400b81be00d420f844509260584005815d17aa2eec0b18c0a82bb002c0cb82fb004a107c2a2815d031e12ec08284db09aa064412387e118a1091e4fe83af048e0a4c3f08c26848f27f419a833706720ccc57e8aff133a2afc5838b05262e082c2cf41918a9e15143b0881d1aa634c432486791a8d063e37f86f70db505760cb85450ec64a340128335066607ec1239461064d002e2a78025068a002c36b86d50321002e00586d70daa063a005c0250a8a1d8c946875b242e0cd4199815d0c4e0374193815f19b6107c4fe81bb03f6354467d85a504160664005809a8c4f107c04f45458a9e0094a2e89fc82bb01e4012815c868b107c4fe8bd517762f6403c827128c905862228035083e124c1a28bd51776058c0b08c0a82c7188413889fd28ce058a1a2c44501be00d424983450a231b5436c8466848f065c0af854f004a308c60d8c570c4249541238150868b057c2a7802506a627f409b81250e0a05840cb83451846306c6288c570392169431081510eb620042b3856d18660ebc1d18c3b186e00fc1e78391273e0dd21a2c161032e057c20f83450a9e009428885450fc205422a2c15f102e33d2288c15f0a9e00943f0944d02a10d162a78025083e27f409b8cdb1aa2354c0e4937b1045065e5688c230512354a0c8c19118a209c46a84191831e09c4313418f988e0ee46284161866e0ccc32882d281bf00d420f8445092634e45f18c2f004209c403c80df02be33940b0818f1b760724a06418f84e227f436a8dc10c4251a40b141618a9a15246e086d51b75037e69c89fd185e037c03c8271004235d40b08acd0a1e14442a48dbb28a233940e282d727d6093c0ad87850ee6065a0b0cd39185e01e4138802102bb107c91540df93fa51a403c827100420b246e0815d1aea058406f814882c301e420f875b0ec61e04946824d013a18a40738da3089636ba0aec02104e201e44fe818f032100d6222803502ba05846d442c98a9a18840a7824d04931e043ad419183221d6c0a785110a1a09343b4816483231d9c3c08544831f057ca2a416197c6124c69c8c2f04e20ce40b08ac702be3394a2989fc82c700842a69255029d0586617843f0872370436b8dae82bb00d4222849302ba2eec164849317aa05845e5807904e2153c012835313fa0cd419b833916062c34563824902b6053c3ad876502c5058603c8271059227f419a833706722c0c5868161158d05760ae81910886063a0c8c15d032210f47078447087a1b5c70f4191988e1b5c62b843b1885063e21a8c42831b04bc1a2415d82be057460d815f19b609c40c6833906662c4c5638a69045633620c6c15f19b601e4138854f004a06eca06415f83de33520aec15d0eae308c6a9828919f627f419c820b158d05763ab819115a205743ab8ad10a9e00941a98759037a34b20aec0790a9e00941a989fd026e0cd419c86210fc2208c0a781bb0f3205740af815b15b606340c792828fc301e4915419195a2153c01283530fc20644123c1bd183d06463cc89fd066a0ce45418a57048e05860c8816095a309cc1388c5682c3153c0128353026e056c0b0941c8f330cd419b833916762b440c58a768eaf1e6436a8c511aa2153c01282710eae054440bc1bd1a4d1d5e1a987568fc306ec3ac47998f320ee436b8c468f3307242a7802506a61b5c31382710eb305443abc1930eb5189e1dc8d4a806b111424980351a6a35d46158bdd004a153c138807906221d8c94686271b1a1d5c04e83a301ba35f4a11803f28211d5e615843d1b05189e012854f1a6a30ac13883110eb60d4ca288ce10326110c2238d870da636420c9c9fd026e0cd419b833916062c34563824903250c464fe814f02e6340a01ac4450926047c01a8be317aa2eec08380250a9e09ac0cd81510eb61d94188462585ae2fac0738bfb07461b4c602416393fa04dc19a833902c50c4603c83530fc2092c188862705ae18945e5462786a627f409b833506722b040b0872f005e50fa312c9fd026e0cd419c833304920c04561816382c605843ac872f0b4200bc0dc4311934a0b2621e8bf484970cd41998a6114c60c044c3419b837607140ef8bcb27fe301201ac44509261d5c617803501bf06ec0e28cd519c900d62498d3904d627f419a8339006a339416b9453158100d6010826b13fa1bfc37b945128b636ec2d0851d1a0e15240b98acd0ec21d7c3cc88170dba170c01a85f50ce636d43498d5905260b2201ac02104d62ed42a481df159a1d6c3b0875f242e1e043d18817006a3394a2d85a10a4a341c2e185f50bde16546da403580f227f419482d70b4a065c0cd824f06220c4c12585c3041e083401a86250c4e1c5c06f829524ed2b561058d1a959b27f40a7815102e606ec0e28cd519b12abe1058c1e8eaf0cd43ab8acd184609ac58682d7155d2b362a78025066a0ccc1418b0d16260bfc18081510ec64a3404f47578eae308c21e8d468eaf) (ReplayFast.packedGroup 6 0x13c45d2896b08ba49ac69d82b1017a2d3c1498d5a879715ac09b86750a7e0d5c24a8da717f61d0c4e1861d0a3e1464405858d02ee0f2a237cdc51b5a19d45d984f309ea0df41e48d968797055463b43c989de13cc27284f109ea2dd45c88b8d170e0f2c1e484fb09f2126424b846f08da49da678c3bb00012f7627984f519920df46e64ba9817a35ca5ccc4f309ea335c1be8dd6938713bc27a83871736130405289c28e8713cc2788bdc8003338402f84f309e23784717853f19e2107c0008b991b661d0c701836124d602146a68e13083a188433a851f25fe09cc0aa8c988e8737846708cf10e862e6602f8e2f0dea1c0c6508e030d2e384c33a8d4309e613c427a8ba907022e62000c41f1a960004002801f1b66328462b8e031c26373c30f846b283135462b1836699e337846a892ed19e135461d58e2a9a9f074c6904d4b89e613d42b5856919960df46e74ce19a6a48246708cf1075233866708de09a8711ac62b8dce9a6b312c1d48c38984306046104cf78a8600740a84cf1874a36ca670c3bb1b39336e3188cb18106097a64fc3a51b7d31466bf826b1982357c69f8c4f853e44c20cdc54f033530fe27884f524c130ee31484049857187c6289238975730fc1fc4b3ba5ae1a1202fcbab1bca2cec02f83a31b712e8e0fa815680bf017c59d8bab1bca2e8c22483a71c4d2e8e91e92b6972b113c6024b3b9c662e542ac8c2b1c2e2e545d18bab1bca2cec627844b1875313e27984f519e2381a61dc3a11c4d300e89880bd055d2e565d1841f19b6300c7198e371962389c6708db90a9630ec22692c11c0e1b6464f861f1b1600945ca828524a61ee261dce3719c236e42a58ba3083e336c6018e3309e613c46278c3b19ee0d8493592fb1a9d33de6708463174530ee1448c3a99c330dc7194cb19c6632c45d583a11bc92e8e71984f309e22e8c703836124d62fec95b8c051a9e313c30e851f1c6e33847138bab1bca0d9c1d08db899c309d427784f125da33842718db901ba152c32392f90fe12e8e66d8c031c6613bc2788cf71c6e187c5d18e2725da138c36c8db901ba04046c5854b085e313c143802318a2027a5d1ccf71c6e2eac6f28b3b092a10ac5d14cf79c662eac6f284f10da6389c24a8e1708422de266dccdb1c6533d62ad92f6974713bc2788ba30dea1c0c70b8697090e2e9202fc05f1c0d33c623583771ba1338620f844725da36e266dcbab1bca0e94658cc371b7132862288bfa991313cc27884f507220e3c007852d0839321698586da98ff115c2714c79817a1bd4381869e98df13c427a80490b760e5a633c63104bd017e59d8e1708d6315c6e8405d80ba017c3974c6189e613c45f74c5789e613d41bb4c51a5f2191a61dd2c1193d309e0938457017d2f2e03093648f5b1eb45e58c268fcf1f9c3db4b3b98762cea108c0610bb2084261fcc370c2530ee5d58de5187636e4619cc37186530ee1d28399180601cc6fb4c378ab6482a619c7070dea184a5d5c4f109ea0e3c5d5851d1857482c6dc4bab89e213d49308bbb18060ef47194b978d0e4b5c27e4b95883e11641b2854b1c6d2cee5cb84ef09e613d459d8b9507d230aa59dcb9709e613d459d84ef09ea30aa5cbc4ef09e613d45d58b9707ce30ae1fc8df6984f13cc5c24c238c020d1a5ecc6a7279e492a5e5c4f309ea2cee1f58b6c8f5b13bc2798b828c0318043d6409d98062fe404e8b3b0cfa02f45ed4b3b97f2027460d8bcb17b2300c2a08b3a9837107c2118bfb17e52f66601930b17b12f2e5fc8c030dea1c0c6078697087619d45e54c0b89e613c430e861f17e62f76042841c979715045928bdd16772cec40787bb06ca00945e54bdd97ba2f841428bcb97d62f1204ecbf918061bd43818bbf013a303c34b8675164a0a1c1448bcb17c102765df8c0317f210f46058673004615041b287b710162cec3de874718362f745f08beb178a0a0c04e80e70da62ffa605cbbf004615045fc843d06ca1ef43a38363177e306c04d8c0b0daa2f82605cbbf18162efc27984f104da2f5c31886d308be023c20e4c1b89e613c403b807b00f22fcc5eb863b0839302e2ac86550da618bc3188bff17e62f5c073807b04da02725fdc4f309e22fea602c62f256d2fee042841697df0d849354beb8aba05525eecbc117b32f140c08bd297ab2fa41be8bc897972f145e0c1f7265d2eee27884f516b316bc1c74b3b89e613d465d837717d12c1e9af9370960b390478483a51e0d2bf61689256936b4f144da4af5889e0d9a56dc7230d3d1a8638e86a095a3150433e817d0b192afe16a81b6955f00b40b3499d8b32166c2ef926e907b15d493148178ae60de23b4c1dd0ed10026202800906e11f8614281dd02a11e6633a848a8f0b1ab42584773838e20e23b5c5b10ba11da614180e3246605423acc5af07251d5e292816c8e6716ec1ca4627850a191a312d20f0e65151614f825c868b02c423d4249808e012417b42478cde4eea0cdc02502a1065e0d180d505e1058e03e826b049e09240a841618efe1daa0aec0a701bf003c02d40359b0e09ac6a5400b888a124c01a841f01be00942a7800b02ba05845ea8bbb17ba066c138807902a21d6c3b18781251a0274073862517f6093c225862917dd05860b0816304d609c4615416382c2153c012841f02c630ac3f0831082c705842a78025083e)) (q (ReplayFast.packedGroup 6 0x15a42b586f50e06160c6014c0b89e613d46ae837d196d300e34b92a117b92f5627984f517a92eae0f9822527592e8605e838496530094a14451989e613d45d5409d870a14f400084f1013a2f14a0992090da6320c63b83a119310e0e01e81b4813b0e1402f8383013a14643698b291ad609dc598c6d51b112ca690486d31b6600943ae8e030a86384c21183650f6a1d9c36a86d31a961bf40908d8904d6353466d913105ee0a4414f85b103e600f40da8b31199514661c28001190a2ffa04ec38300be150c1c2800109e2161c04e94131742146427c8d9d004a10a41b287b50f7a1d9c3b28c030daa31446bf817704d643dc69f81bb038a44c467582910b6200f459481b4980709dc36a8d7e97431d7405e8d6504ee1b546c04b3182ee2ca61048164954f020c4b5c0ff014d14662c384950a3213bc27984f116f22e245c083a11b5a121c3288b8c9033049c3818c028a3310a428c461d8c3a099413b8d368c3b355c1358d328a3310846d64383870631e41c243838a32017c2a183850eba156400084f1164a161c04e941310320d4c012814f0eb61d8c3dd8365083e1b4c32a861d07060e842148dda8707150c09a8d4b1bc20e0c400481989e2504c3ae84ef09e636746d386d31b66125459a8b31090e36b23aec45317f5027604e8be68b0f48241c24519870a017c0c08aa6870b00045df858718aa0e1428c8c3109e2504c61c83a10da6312a28cc55924150e1662d8c0b09e200045df858718aa504c61c835700be14f460a8543026a10ac5d08c31004a0e1428e851f0a320d943da87bd10021d943ae4519883e10bc95b8c40870b30540128c5b181613c4a098c3906ae150c09a842b09e630741b283a1083e10bc6258c410db20d849358417185a309403b82850706146440c880b05ae25aa1c1c4f109ea0e141c18b28983b13c4a098c3906ae150c09a842b0f6a1edc400880b0b5225ae4b58c1c9743161c61b8c548b17150c0c0858a92d7150c21585b103e63084a1b85d08ebb16a460e81f3007a06dc610814f04e60a143ae8c248b0f00045df84f109ea2e8429e8c15026a33dc02f854300022efc2c380731879161e69a842b18b6302c1ab8519101617cc4b5858699ef00045df8d130a3a157c6188cf71a8713c427a803f072d34d62d185a5187231bc60e4d1380022efc689920b18612e869308c388ebb0b8c616453d93861d7429e8ba125823154a048c311a2713c427a8d129743270c29e8ba1258231525d0c9c30b7e2e8469a8c30974314f42b19291174134d64e184f50a7a13c4689d26119ef0e8c61c4c0b89e613c430f8621179f31045f78c2497431bf437a86dc938714f4960875d0a7a040437e86f509de13c4271845925561b724b0c7070dea13bc27a861307f114f63ae800100be1bd43818bbf190a302429e89c317d24c2c6078c0b17421a5c5fc867512c217d45e94ba1a616303c02f89c317d233845f986f509e61c0c34b8bf90cea11ac2128ba093873214604805f138613d4279837d179214f46708bf306b2302c67b8bcf1052190c33a8bf8979f15ac09b853d10022d3c2d18bcf18de2fb267bc42517f1327e2d1880092c315a46708bf306b213cc20f8bf908d6161c4b088090f7e1f6c0048800990b027467a8be6969f04e429e941e8ebb1bf437a875d1909270e9858c0e8ebb00043ae92c1177d1d763ae92c117fd1d764e183a1169e48243ae4b4f97821bf437a86de93872eec9608bec8ebb4b045f3475588963012313c61f0c89162627984f50ad615a469a400180022eec38386f50c262d3a000c05f0002270c6be8543003a189c67b8d871a2616246f487550dfa1bd436e9409193d1d5627784f11b15162602f85431b0e1d7440581810bea0eac27c8d431bda1d542c44d138ec61eec20f845706ca36741d58dbe99ef00044e18d7d0c4e344c1d58d2a954f060c6dc4627803a017c2a18cf50c4e342c55387bd0eca1b646828cf70da634ba67bc1dd050a33da313c627169d2a9e67086d3074a376c6f6842f06c9189e02f8d870ec2207467a854319c21b4c36c85cd154e0e946ed8ded1afe187c2178626954f361c3ad81d30a8604d427884f51b3a369c24b8dc506ae187c400838507062a9a6dcc0bd1a01361e00e854303a6060487b4b4f89de13d41fc8b4e9afb00044e18d7d1b0e37a465283a51b7e115c6a84daf8376054a6d4c1bb265d36461fc8dd89b0f00044e18d87074a2fac6414d8799ea2fac63b4d7d9b0e0eac6418d511af9362e08184e29b0f00044e18457075635f61de8d9c9aa7315c63e4d43877a50246ce4d359baa0df46694cf18b6206da670c44d17f52eae2b58569174b317c1be8c7c96eb0e946ef49c3938630e25a7c04d025601d24e1c9c3074a30c24e1c9c30e0e1bd427784f51755270e1cf8c3c92d719d46224001800234d2215c4f309ea15ac2b48c1906fa30d21e5c9c109822e42000cce100020f2c1d4842a8a2f145c33b86751ad1145e711867d1ae510ae02f8ded0a2e10ac3aac6751bbd145e37a87030d2d10ae6f68ca11bb610ac27dc4ef09e22e345c88b7f098202944e044f989e613d42b5856919820df46e344998eaa0f32004c5170a26002224bc4f309ea15ac2b48cbd06fa365a237c1811a150f2e0008ce100be1bd4381869719e236746e28dad086e19d42378cbd079632f409384f30e06) (ReplayFast.packedGroup 6 0x330461f8bc9021203944db89b9137a26ec24383cb0ca21a5a2c4c2c90dea13cc381858328121a5c2b38b7f170e11242358cc487930b245d8809309e6048466583c919ae157c2c48af51792042466280e508d626e21e4c6f50e06160c31f86750d2e0f222c4cc3f198213cc27894090abe332c57a87431989161e03c8621260650522b3ccd70cea332228cc6f5053e498c169852704b60d3c14f8586889f1c2c0958289050609f4138844f19ae364c6b98d550a2b0a7c93185270a31113e138827d0506159c2278cbd1af2356c69d86310a29113e0498127017e157c1b382c904e20a0c27984f109ea113c22a85a10c62162465c8d891b020a7c931846b04ba149400783971a0a35fc0c0849514811456383812b0a29168604984f3024235346a2846b0b4234fc61f810917ae03944dc45a189e613c42d0458988aa162414f8ccb0daa334c3c38c3f074e33023c3cccb077e2f222c4c63109e213d412e800f0722115422782c909e613c42c48cc5199633043a1c46b0b4312545c045898c62096c2c3c2e30e1604ac0b7456784e209f41418707025635a46648d851a9218c428ac29f02d2096c171921a89f313e428a85671b8a10fc6d64567888e10f471145158a2a13e420f8c051b4e10f46ff451589f210c42138dac89f3107c1b4442b89e613d45d243ff8106029a1c3d231196d0d5e01285430b0600046c3843d26f50b2662b83571b920b24292851b09e213d40398bd5071e482c6e383a51b2d0d5e62b85671af634342fc86f507ca160c3838619197e10ac1648525080e4c2c63e85430a2a06040e88bd51a86371c1ab838500420a0c27c435786ae04d427984f109ea1d74610858716562ccc59b814b070e0ffc9e6458784d609dc5538c4f1815159e62b8d0d0bf21bd41f285830e0e186421582c90a4a13c49858c7d0302159c000838517aa1d7436b8d431842373c6e38495148d159e62b842b197e4c2c63e8d0d0592149c385812b004213e4138827d154e302c14f851984b60b8c0b744f9880e13e228ac42b0592149c2c18543000214540108769083e3014610842717b9145627984f100ee01ec20e8c20892f0a0c65c442b859214a45cc849718ae10aa24bc4f309e2187c3108c2124d62a9a215c42b18fa04d465f8b990a7e0b2429585290a4e149420385830b0e159c00083850a322f543a185151a8630846e38359100216a4674803d003201dc0418d0d092e2a9a2b3c42b18fa2e6414480210a7e34340c0814f0ec220742b345878a7e20a42c382890acd161e414875b197e14fc16485270a36160c1c285190a2a053c0128d97017a302c33b8645083e0d9a28ac27304fe2a9c605829f144d10ae164851b02a90b2637a87030b0649cc1648aa70856302c28a8c7d0a7a4c2c5cc8699050250b228ac2c9154e10ac6059273197e160c28a8c5104fe09dc1c28b991af6162436b86d51b2e373c1dc8dd48a2b0b24553842b181649cc37a87030b06161c6cb8515070a1624a178b988b131bd4381855f08b61a7c9424587a4e6161c5ea83a5077a371c5dd8dd48b0f49cc27884f524c2371c1cc80731b9114561648aa718c230842158c0b0042060c2a1814f0ec64a345ee807b084e026a164d273197e049c381824305920ab476a449798de371c1ab8243027600f424b81ef0f0204ec400824f0b422afa24bc03d18de371c1ab86fd024235ec17a81d102961d6c40085a10b4606dc0f98dd4859349cc65f8ed5092e0b2463e930b173209d49858b990a7e32fc31085150f0220a42b3d40b17b90b2624b8079052232fc2a18271004234340c0814f05921d6c3b18b990f024a3428a8629184249a460245198302343227cc5430302162c9b1814e892f160c5d044078b06159c2b5856924e6300c1c28407154e13e405e8c0a880f160c2b3856b0ad249cc601853d0a320e14203842b1816161c3c382771732116c22c8d7b092e352c36a83b90b1110ae939842a980715ac2b484070ace32fc628851902aa4c2c28f8b9905020a1c13a8c0b18062a9a628c27104fa2a9c9318c0a89f3101c2c1826504ce13e2601c707025632fc6bd829f04b60b8c90d8170954f13cc27a8c508f0f101c2b4856b0b06000429e838517aa146413282771a7a2a9c6bd4587880e160c13f828109f1101e2b4856b080e2f7228ac291053e34f403c824c89f314f428c442ba4c632fa203c56b0ad2101c6018b98880f13e42b4856b0a1a13cc278840718421d74602844f0c5e10ac24b946b0839101e63f84f9080e15a42b585150ace160c62b8cbf1daa498c148836b1a7a146403e824d0f0e4a342c38cb78042026a642c0bd08bd31fe24b84f9080e160c5d0850d18f301ec9674c1d8202138a27cc5690ad6107c60e8b99180a13e46108423092d30762b4856b0b06109421b843f1842352c670838489f3107c2b4856b180a308421094091a95101e2b4856b17ba321461084070842108c2128d4b092e50245cc44078ad615a46428c211816160c63c853d0a32060c1c2800117aa143428a84ef09e22ca424b8c3f09f248245cc8c1d105220bc3ed8765029e001420384951a96040463f4c858b0631e429e8519070a15ac2b48c0b17ba19f428685150eba32845fd8b99092e107c01292fe98f3049c62ac093017d314669e837d1965308627984f5198a0df46e54c1d8a1a1454a2b4c038c7e)))) (q (q (q (ReplayFast.packedGroup 6 0xe8c72891831f91371e2c186f30e023f4c34b8fcd0cea2af26bec51d0df61bcc4f186dd1ad607640e1855f1f8e3e2c1d183af12523f241248fca9abb054c28e86fb0de63f446ae8dc70bf235f46b581bf1f261b7401e855f036a3f6c2f5839924423f8a6aecfd10df61bcc0bd8f811a8a3e4c0df8d5c9b8f054c7f48dc700e635aa6e3c1531fd23f4428e86fb0de61b742af89cf1fb6371c4e982491fc60e940398e5e84931bec1e882490725371e17e8dc69ba30f448c14dcd82da17ac8c14dc7869e27526dcc2752861362e3c0824e9afb3f4437d86f313c605ec7c08d5d9aba193c36e4d438a3e147437d8d451a860bdc14f808b04b935ae6b581d903ae397a6b5ce5103b63f426b0c3d50e69351628d8d449abb147428d816d24c608646a18fb71f260b5c54385851511027603c809c9a970d3c54a4d45843205b26a1c6fb05e60bd410c8d35808a06d2566c2311545058e314816286232b341884d13a7da4bca5d6c6fb17591da600e876899a300846684cfda7864ef267bc7172679044e243811299d74fbc89a4ce984ea44b257ec08b15f91a9626086a499a70074a274ccf8a824c1a2c3c2750b0d1a8619a86a095a315ac5684cc980c24daa65dc0c7268d2136273884c9877073c61d4cb98e56495a39cc41f0e71067618d819c99671c7c4244831827220c2411c13510451ec638c87b0994307cc9d649c38126270a643c06724d931fe27891fc801300246674c51823a01d2627cc4f045608bc4354c4f90f208a444d43c988660f2261dc0310b4a0662615d34d0361308608180a69817487c0534c038cde4e5a5fdc56f0ae21c325eac4d717a92f7601e803924352f562048bc9819e12d25e3c7010df618f496d4bb18aee0de25d2cba51e3609ac77a4ba5850609b47d84b6d96da09c4144910496db3d441398f18966f2cdc88982891e392cde13982711ed12cce4fe817702ea35b2595d30b02aa155ca154afd8242047c31a825e95eb13d4033812c9473046c51c446f890e11ba55fcabf07720e8c8b14abfa2ae0e9c8a8428d848a0a322ddc5bb009213641ca4aa7864249e2523c5e30a71290637d9218947704c438c93849473042402991fe86571c641954961808e12ac1ca4929807a06da40cc6f30df61b6a405c71b0d2d200623880190f0f13c49c8475d8e4e2bf23a1c3f700e91ce6213843f087a37146028da68d4b03142d0c13101d91466097935a88df1c448e2444f8ffe1e9492643c980420a24615409d8c42093204bc28904ea31a202ed3e90b0601741c2875d013a113c2c18385059202f404b435788d6317204bc7030b061bd434f80971c3a0d5c1d78df286af160c4b040978b06258438386f509de13cc27a85830c22025c33e8b8717224e9c2358dee812f1c1c37a85830c2213cc6b28d6f1ac211ac2f98b8480bb113c1ab80972616318427c854100460d943db880b0f721fa404980090592017409383c8812f0d5c04b844f09f2150401183650f6e202c28c92cf0b424c2c23745a1880e09c46a0858b19f9146603b85a10d4911be1648357012e113c27c854100460d943da87db190e31a403c87390eaa0eb464c435789f2113c2a083571a9201e496782712616324a1abc009089e13e4164854100460d943db880b0f6a485c27884f518c218c49858dff192601ec09a92cf04fa0a0c6b48d850a320a7c931867302d2097412d85251976082400782e3072e051c67788311bbd025e27c844f0a82025c967807700f616842378b292616323204bc44f09f20b242a0802306ca1edc40587b90fd21ef43a387b50fb6024c00481272616025c1ab8c6100ba0f263398519017d017665d929b00b9025e985807904e2025c39c875500e60f221abccfd18d20d5c0398bd68e7309c4646846b18751a9603d80791a8919ee03c8271259d188e51c84871475168627984f10b1318bc20e4567906e1a02237d30b00b9113e2b384f309e216246d3862f083a113c9858c76889f01dc27c85430042113c23745898ace13e49858c77089e150c03d802108df11bc5e345679b5a0b242c1853d070a31dc3ae8da708d636b437a84f30e06160c05e869f1ab619f40c18a4489f70084919814e87932f140728c9880bb32340c08d18805700ac63482831a6d00ae138826d18e1002666482c90b06002465e83c909e613c427a8001070a2f246508c3f198a33042358b6d07022e02004c2c9080e1bd438185830a821d0c015853d070a317c09a8009198a2fec6708453083e332c34b856709f500261aa846b08460d943da87bf0fb60024400861f0c52335c40c8cb28057160c3a1854105922ec41aa840709de13cc27284f509f20d943da87bd0f721efc3ed8747103a1fa42c48ccb0f0e1684662846b080a100c4948b6d17060dc431186a500ba00ac04b929b0cf6031409881190e7220143f983c70a01168627984f106c249ac3aa85a08f0f13cc278807b00f233145f78cb28b1313bc27984f10b122e0425f8b828b1312ec2c187430592150427c83650f7220743de874701260d8c27984f108d633141b0926b0b1232cc23380790f0e29040738cb9259e09c45d18c5e948301e404b47879792039404b47438046009429e8c5e8b1313cc278858306c249ac5fd8c05196616241c245a199661626a0a8cd6879313e404986f509de13cc090870309e2160c2c48ccb0792) (ReplayFast.packedGroup 6 0x13411d8ea1152617ac38a8a8d07d6044417d80fb131a04c426685010e921fd43a586a501de057454840fb80ca148428d8053063a497c07d4111847606040bf81108e9301cc89b43c18782168603993e087830924065818102fe0f0454a8ab9045e04cc38c8a5b0bd62aac24d82fb260e03c61a189950f5e1fec07886fb0de612ec26586db0ca62aca24dc6fb0de61b74370863f0ca6193c25d8ab3157a12249ef884c8783013428e86fb04763a8454985eb0e2a2a341f5811105f64c1c4c681312306133428087f50e9603bc2d086a501822a4425b815d89aa491c04a8a8e82233a842f58a8d07d61c5437d86f30dba1b8431f86530c9e12ec5478dd109122e5a078c3e70a01032e02682490a3a1bcc4f180cb24ae275475085eb13b203c48c183e9264225dc09781110ffe0bec9238f190dae134c26d930313be276c0ae87490e9e03141c080950fd61f1c1e08f49085e126a78cd24712ee044437d86f30db6154c329923d13b6057404a8f288fff25dc4ea86fb0de61b7492386530c9e0c2c4ed815d1ba202541618f2081e33a842f589d913aa1c5c02689e1026603c44bb92ff25f61fd43ff874b0f4a3c6417d80ef0f6209f49234f1993aa1bec37986dd248e194c18589db012a03ba078cea100ca148428d805324be03c418e80fb9daa4d32078cea10a42146c38486fb0e0e1bcc37080fb025a3b5478c40cb8a3a146c37980cb069e4c244f08319125203c48e4c51b1afa458c97c41118df61bcc25d84cf239103c691c85ec81df03bc08880f0a613013406589e324f625dc379834f05f61c54098831913a6030c97f85a10e961fd41f68500a5ff1bec37984bb09964722065c2b313c6013437989d51d421c5c2f589d925fe032c17d930712ee04bc1a187af0ff61d4497d89e126061b5c28353039032379498152fb87d6140497d84cb0ca6276a983c0650a42146c384870701f24be478c812c81974bfc4f189d50e2e3a84159804d0a421bec37980cb12ee04bc18583430f5e1d4436e86e10ca64c0e25d938d13b5032e03287090e0e014c8ff80caa5ff491c4f152fb87d6140425d8818a4bf1c24383920124bd1d4e04a8752a5f31bec38386f30e020a8c10e505b848a416a92acf6702d9092612486f324ae4be27bfc18502f23dfa50dca1b07d6288a120c0bb0259076e0ed925482c305841204fe38a3a146c71bd27d1c6e01d27e1d249056109261248fc325f64be27edcfdb1cbe0e947f152fba4564bca97cd2831f852b965728239045a08dc4f652f3a56e4b5e519822915e14ade116823713dd4a0e9418239046e2862941ca33046a2d82936c6fb0de6289452487b10e3204cc3d787fb0a0212ec264931d14792b965728a25045627e2935cff303863e3a934cff10bea3fca92acf930382397a929c78d0f253c260348f0883b7076c0e18e4a9fab3fa40e18f8c9bcb1bec3798de4843f04747ea821ea32f0b9412f474d8f1e1d32572c23504522b927a7c5f5232d3d367a78f4c9ecf17ac5d84f4f8bf217dc7b34f4d9e9e17d47a652318de61c0434f4fc39f862a8a915c065245648c2925cff102f63dea8fec61b02593f0e0a991fd1f86154c37987010d361672923c9cf0476298a7e1cfc30de6495c3798701247a08ec53182c50d3e374291ec6f30e0227544e782c31ba2193c34c4ee99f063ba47b7c2751edd48e61f99270a3fb47f4896923385a21672903d20702cd47f60a99113049244b428e851b23fa17d403880731cba48ac91885ed07a20eac7f052318e121c1c6be80bb1faa04b2915c6fb0e0e1bcc1658ceaa3fb3fec37d87070de6275c2c2817b154a3e041668cea85470a8c76a5113a3fa17dc88951fd9ff617e47f451c9a63a276a8e2c0bb08fd46c60998df6a2c700ec07c805aa25b2a2c11d89d6a22717d47f34fc39f8617d47e043718f6a1efc1b84fd585d201149a64fb785d206da7b4c7090e0e097412d82e5010e04b278cc12323fe3c2601e821e9dcf04142334ea19d4208cc11d89cc9d4327541188a509cab196c3404e3780ce17b2713d2eb249e1ec26fbc71926c21ec26f2c4db0db5374654b823b13c9352e044841c8b771bcc3808696849309242dd8e2696772cec28145bb8de637942a985611f9e07646e88d4b0ac2154c7e7855f1fb21bec37986e114de371c6fb830b132a16ec71b4dd19bca154c2b0855f1fb214746e883bd1cb937462fb8fe71ba238de1d18fe08d0b196c3424e33a5ae140a713c2491bca154c2b08ffa9afb019410f42498492389c2fa8e3303b237942b08fbb030a35f2719c5f51bca15843798e331f76278c0bd8f711a8a371c6fb8a6e9c6706144f14e278de609241a68e271bca15847e88d6b1f86061419e8a250bf201cc7f44e278de609241a685830e02389c7e88fc3067a1a7c7f9867d152d389e37985610df61b7270bc2190bd9381e75083a31d3937fe6ff8fd50756394a6ffc3bd074639526fbc6fb0de64ed44ca834f06162a526e6c3a51d51371e5378df7150d35768d891c9074a3b9a6a1c2f7276a035402d424982a635742fa8d7d02f609240ec81c31ee635147c542498a3a146c6e38de50abe09241d7839d076e3dd47ea8dcd1ca509262af851d0de629bc6fb8a871a8609226fbc2fd1a9509267ba8f79074609247bb4de58df61bcc36e4dc78a3a146c7b9816d0bd6371c2af8fc7077a)) (q (ReplayFast.packedGroup 6 0x22e60a183610c7614e245bc8b7117214e2459c8b1116614e2342c2bd0d09165e2f08aa30b2e44b24cdc2c3139d25e61438ff48dd309d47d845978bc217a406586f30e0248141a7875d0b2e275c7b3897915421cb49bb8a9d09b62a945328a9b0c821b5c24286e892f317842f480cb0eba165c55189d7154a20d4450929d0de6495c16585eb15320acc902870107d625e454d8687153a121c40949799e52132c93d898e906b050409f8d7c90271bec38386f319d61e36925818102e640f2374cadd23bd1a1e20592948d071a1c37486828f17032c2e8474d9cd208a41158a1c8cff08bc52b432f95262782077ce651fa9032e06585e1065e03bc6e8432f819603bc2f08ad2851704cc185881281df032c2f0851f0a3a1bcc3ae9257069e0b2c4cd85c9063206cc12d828b0cfe03bc1978229151119fe51c8229158903be14586f3019617844cd80ef04522972077d2570a3e0b2c1a7831904b614740d9927b0b920bec159867f13ee27ac4f48979109227cc3208095009e133c146874d01dd0a2e37992570a3e0b2c1a7831904b6032c2f0851d036617244cd875d05162f64197cb2513f6284c1978a168517266c14582291406266c14586f324ae147c165834f0632096c06585e10a3a06cc2e4867f8452283c50a832f8316091454881d502a63e1a145c0cb0bc22b144cd80cb0bc21bcc92b82b305960d3c18c89ef0e22139c2e482fb028e174c5678ad90cb609141978aed15520a2c3c5878d0f2220d49c5817b0cfd2aa637d86f30c7e190436d84d515d12a2699a8afa94bb4cd45774a39a66a28224cdc0cb0eba28e452e80cb0bc2177c51c85c924f61bcc1a7831913362a24532499b8df61bcc557865314b2264c59b86db133613545544a898de6032c92b82cb069e28e418c85e113ae147c12d851b02e22a845298a7515022a6c0ad82450c824f9c36b901e94bb4cd455d4a398196178428d86f324ae0b2c0b8834f05f61d742ef851f0a3a1bec2e98f490b920c64329825b0db613541c78a3914ba27945928a7d155a2a2455b815b048a0e0480e4a3994ca1c442738a75150228e454f4f4989ee1bcc92b82cb05661d7406585df166e2a6c2648aa51e531c4424484fd0fee20dc78c864114c93c66340865b14e93c26027931a9def01040da4ab5845e389c4f04aa995522a1455a87cb99761f2c6644ea18972046c2404e6583aa39926b0cd6124d5159e32d85669cd32b8411a89f29ccb41dc0de8fe89bcb39941148de49ccb2b8c11a89f69c730f9c5ad4de58456288a6e8cdd1046a08a456f4dd193de08ac50c4d61837a075483c4d45946a2f661148af2972f279454b822f14b92a4e52c822f15252b4e56989d6966f2a841f38a9895a72a2c1178a5294ab2b4c59b49d993b208bc52a4b6d949608bc4e74b379fce05cc81d49d993c20f9c4ec4add83023fd252aca5507ce2962569c18102f63de20edd1f903b52abe3298de4955713649964a918316416a546c2e3036528e632d832e933712ec26788190ca62ac2120c0b70561032e28f851d0a361bcc065855d0482288492b834f059628dc07d85ed00ce3da49f1927b06321b644cd8a32946f28845514a2581f60902510c24101f625fa4c1cf0926990cbe1978bd88ff32cdc3fc89831ff9286e5b68feb1de609d47d749df93be393c0de8e6893bf074c0e08f88933708a457c8ac915a62b744cd8147048a13347d9498384ea0a247da497fa56e275c1188a52909b07440eb8e58904312dc25880d32559204e266881290371c64409d3150f611ffe38a84fc8ff32cdc77b411182222b947508a95045e296a065c52301951fd610f812c8f8f0bb409647c587e6142a3a7c08b02591d268998e9b1d1e0e8c74846a58616389a2fdc0d901a2106a2d0c025029d126e71c875a8007204c40d92170eca000c87b42498ada2aba0b0d22327a1032e12480cb0482168424d81d303aa47e46a28e6502e63f8c6b08ec1005a15b4379834f067614740b08209063206ca0b0c16102cd168624d86f3069e495c91592b68937275c0b981811fc61bcc92b851b093617ac1e8816d05a216748208e63075640da24dc6f3069e495c28e851b245617b21e1cf5d04e244221e0c08b232d0906941912d15450576044841a82232b9475089e28197092406581d5037a0574088817301f6147428d838302da400a088c15d0a3a146c0888a3302ba092406581bd03aa147411680fb070627dc1f6807320ed05762d080cb15ca09240ae83c104820f0c11a8147162d0f0e12480cb15ca05741e082410bd607440268a25146e29244c181330e3213341f3850124da1fd43a580ef04fa282a120c5eb03aa074402681450a3a1bec2e98239046e0904511897f0e2a04c48c184cd0a021fd43fc874b0f8a208435280ed078617ec51080c106c6160c25b86d70ac90f060de81d503a24f1c83842418472286a0aec0cb15ca019412481bd03aa074429087090e0e014c92f815d01f2041407f8a390259057603285210a3e147437d870720e224a49db80cd05ea021c9214111a47203ec2f640cb8de6032c1a792570a3a146c3848707022217b403391630481044628e86f3069e0c6449491c924ad03ee379834f2456495a065c5a1019503c6039850a81970f0412480cb030205fc0888a95157208bc099871914b617ac555849b05f603ec078411182fe) (ReplayFast.packedGroup 6 0x3ece85e90b5087e3c1a7d8cb7d16d60fac5bd4b69a1aa072482643478b0a0d1a2b7c56f0aa21662571cb6904622b8a524ca49046627da7c3c48517053da64f78a19046628ca490c92107ce24c272ac3011ca922061f6893490ef2204443888f091222044438879109e1f8c43b4f67946a28c42438a2c9eaf178c8e889b29ea30f9c5b94f49945628c426589809e8328d4515848914612a1e0a18a869d43008c22392509cd33a847344f299f4a414c0e490ea9e33076c10a4ec9873a0ebc8584b519cca26c4545830716a13a868f29055038a3e9a734d047215a07247cc4b5f96c20fb45af46018e2e18043ba4e659cca0c341808a809ccb263c17f89ac9cab030c0c64dcd8e2a3732341cea920e2071c7e843478e261a0c1a34e398e121c1c719c089082d37de008805a9b9b0fb42e088249b8f479c5c7415d8e121c1c0ae4b5b96be2d6c5b04d458e2e0d1a69ac7170bfd19de84b90e10cee43925adc3eb16b52e5e0998b6d8e32140c92793a896ab067c02a8200967701340fe4b0f8a3e097a51cc687147111be38884871c6611ba539c25d0a6647fa16fc7090e0e16d40dc8a73008204b208bc11705bd211e26a86da8e8b3b248c48847077e0eec8c646838e8a1a0a57dc141027a07f2575c4c315f52b761418f5095a73c8487882711f752af609985029577173c29c4a87950e0062145c71905152ae63888659090e2cea55ac08508b92ace49983e712452ab637d87011d412a56369850695130c145a84a878e121c1c043874e950b3d8c7fb8271221d012e0d1804a94f7452c74c83bd224d29e603383f300e929ce02289d88bdb14ac29885ec94e31c4c1a14a67a20a09ac7f54a619f9643e4139916c94b73a948b083a522a928de8b585f522d128961d28f40944318c412e49b380ce0f724c3c987162e2d5418289b293c749a4544827113c50f0e1e18ff093c744242fa910a93b316d40dc49af8982132c5bc49a98a0e0fe24c5c51b13151e3e318878e932b050409e8200932724ec4998487125926362438aea931714742f6498986160bf44cc4987930e26a41808b0e930f0c2c17e89ae913b1c2437d87070de622724c2c5b307251fd6488885f0616234201cc03b007204b210dc7090e0e086410d87f4865f1c24383832f1dee499a4bfc08b05ca096207dc0fb0bc2289207dc6f301f603c4065920501f6085438487070de625fc0889257069e02ec2858071155a04b40ed82e9065d25fe99a80fb81f617bc51046818b6a06d207dc2150d0225fc07d928292ff4b5c10a4681819617742cd85e1042a35142ee85df0de61c044bf92570d02204e1bc91c48d031bcc92b82cb26ce032c90285db0bc2177c10a80bb131226144c3848710261a041f38a289313176c2f082150e121c1c302807300e2076c09682e90365261e518822915dd2616516822915d525fe2f08dd1042922e6022812c913b4ad40b84849972620ee2438b84906714d420d47a18b66460a3c8c36106b611723c7c8b908c51d4e71c8b5e8d033f940e981bd1da20e0c83a467f89be4f9a2cbc4db27cd02a605482b08acf05b4158432f8b6a06ca18bc0cb15590bce0e18f8a85334f049df428f86161e8210ac2150b2e1d74569428d9fca05cc81c42538ade166210acaa5042a165c5694215842a1bcc424821501961c0451b85db0bba094c55088a1113e121c29c86871539094e51b85dd0de6032c92b92050596166c40989d6842b085499a8a36842b165c10a8b97042a165c146825309120cba129c2150b2e0cbc10a8597051e0c5c10a828d0c82094c38885df0b2e0a641798a8b0266276428187f7106e3c62179c2990b2e177c0658a8b026627646fb82fb05fa2aec1798a4e84a70c5c10a828d0b2e094c147cb6d14c5094e38885970c820a6433f828f09964b5412986a50fee159c539428f930a08bc4c642538c821c442ed859701961bec265809525aa1a943fb889b113a1e3c41b92db0d06094c0c0828e8cff25dc4ea89cd09960c2c55a4299858a0b0c4ea428d8b2e19fa10acaa524f60c5c54d86f324ae165c1a785df0ba608542448aa0842b0b2c1598215132626144bb8989130e1c440ad865b0c821a04419879127160c644c5421585960acc1468a6d1496299c4e78a5f09ce1c4496a833100c2056c32d87f70fe61e543bb880306320a6410a82dd14c10a3617d82cb0566190404a83190ea629644f08a79150a056c146925327151d4e320871125aa1d4c3fb80c3106e3954538431792fe165c06586f314b62af455c8ab3062e2a5441d8995157a2acc24486fb0de629bc1618aad15b920ee3798a5b062e2a5424484cb14de1a9616186a4862f1224388925705660b2c4f18a7b14de056c32d86410d0220ec41987fb0f224b549c58995062e2a1a5ecc5270a5a17b257dc4ed19761a9c403467f8cfe276a56ecab30992389c17d8dc70dba03349d14a7f882231fa129c2fb060a094c53f42f3845e274a155c16d0555094e12982f31a6a0bd233fc67f151d2b6609180749577176c37d80cd276a0bd40a081b504a62aea567c40b08f92aee00992da92ff165c4bf4ab7827e050c1554aaf8b6a0e0a403c7ed100d2ab62d585d0948f179c5234aa9a2ca37348ac4a939eae108c7a04a918026016a544cf5f0bea3d7252eca9d154a121454d4a398a72285e1b0835d08f1284e05b82b1246a))) (q (q (ReplayFast.packedGroup 6 0xe646e147e78fce122a3dbcbc30aba0ebc60341459802160c24681450aca0ec41cc80250a7613b427386d9177a17e40c083ef0fb21f443eb87650f6e203c3fe83650c82163a5dec53b004a378c28f8d111a2e2fc45ef84a3050a32a43998bbd179a111c0e2819a9a2f14ec0128de30a3a503c68b4c0198021232654c44d257930061d7853b195200946f183ad1801378e2178de2995332a4718855d193930061d883991801378e1b292990801300628e8dc30aa230047128de3281e38126e1ce29180e379ca078e08880313a4275861f080132a62a88557194531668e883d9095604b25dcc61f09d213ac5dc4c0d807e00625dcc401084a36aa3efc5f71a1112365dc8c5909d213ac2468dc300460ec41d683af073230347168e3b1bd616bca078e0b00f610c420187df0f720d942a792c1195112365dc8c591c42123470592fb2415123627584e7084e123497c87db0fc94bee28e855b1c760edc1d9839d181a38b4a078dea8f871fa43e1436f89da13ac1b752f989d213ac03d8402a5d3021400c52d58cc64a525dccbb91b864b545dc8dc325af115c1b452d59c5a0ecc61b8e3a97732ee41d88c0c97732ee427283ad075e0e647168e3b1bd6504c2d791830956019c91f526d87de1f4e3e9875e849b18a4126419583ae0b5c1058194882f129c20d84170cce4dda935c7150a0149a60aa922b8a3605b240dc1331035447e19b86650e191d0e3a1922b17ba447a399c0490e65499e0588800a2170fd4032857f24493a2e2c985910a71396e72d82731d1515fe2bf83788f1b1e34885525f8cd611fa921c2eb273908862f092252486088292ac5250a3a166a929c63504b5493e9e9859a995f153465751fda3fa4892925c0691daa4892319c6370c661c32923c6670e1a18dc240524380d206da91ec07904e2503291cc0bd1ec118b6316862b0e1935a635782f88edf1c8c3b74d679ad2359c096522ba6321ca41fb93890e85488e2e68614a3f7198432f85389577171c55d51f9a27a451c2179122a3ef19bc7e151e7859e478a68ec6630d2d2f56394861895071944405438d871a0f8a53fc71b0db511d6191936688270fd4033841300e9111636c810888270fd403392a3190e0d742ef921909ea1c74026805324f62d0430b861924161714a09857324ca47c463f84d90d5a0dec23a8bd514fe104c9db812d25ea2d4c222800b01fe27f45418c4f02e621b2541cd071a3634746818435150545ae325880aa27727f464781771c2944ce026800a88eb11d41bd50db8cc611fa3a1c0650e851eae3d5916b030605f47b64fb58af61c325a9d3ed00312c360b9817f204d089e11382b08b13119c2c4845e95072d4c5868a6905fa2a0a586c30905fe2c325a9ca8f16a62c4a7d9d1331f6a3eca787c52b06f129ce29383788f57426c89d8f968f37050c05680af14e516de85b90db08623c3a14dc5b7071d045e3d587a70f2a1e6c08b829aa3cb1bec37786129f8702dc60192351f0e3f0a8e4c6ef0df21a5a8e2c6fb0dde185a8cbc5930b2246da8c6c0af0561084610893a880bb017402f409f8e4a142a04cc57526263b52002c09f000a0262758c5730b3103a607280e91e092b8e1ae8eb0939728544c083011431132e26584bd1395288e5718a22a26f111c0cd50c7a3fe2002741d0b91d060e9486343c98a9a0f22170c13305c1044e25e8112a07b076c81e4e178b6a385a567c667159d334e2a48cd295571ab455546878cce1a1a7c3c57f02d9267618e93a4893313b424c48d789ea26720c9c8d703252e1e89b8f871722120c5c3511f80e6447a8b5d01302ea3e92524ca4922d60afc1638b3ca31315e492a516b96960aec5b143d587aa2ec22b7c6030add44ee0bb9006a23f4cc402d4ecda06605d47eb4eb18aee14e2757ceb11d9a0ebc1db839d1d5d3a4e89d8e93075e0edc7474e939d260ef488f513ba27644a41d88e9a9db3468476c83a5237d45a633b86790cfa43b28b2c0730c291a0e0e68682a2970eb41cd90b0a07b47dc81e91fb038e3a127c3d13709123e1a89bcb7b16fe121c5bb51339f6610ec21e8f1494ef29dc0ad8a568edb01cc10341cf8eda1eaa0e6c1cd039d16ce2d9838e9d9b3b341cf83b123193b3675d83991d9907360f181cd03be392a0e7c1cf1ca2072473541cf83c2073a83bca3307da28c252aca5520ed44b604580da9eb33b4c972843d08463d62885cfa121c205dc80751058aa217427b4cf69220a2bc41178b60a20b08c411d8adea1f315dc1eb8378a1a7011c25780da8c93152c011844725fa192283ad075215541e61da83bb21652bde117823b15ed41de7cf90d302ee403283acf9902ee4022508c2bd14213f260978d4495f3450c0bd902495c72b8c117823b15f117fe38a92e90bfd292650c8a35057a283a511ca49144535167e48d449c2f15e470b506da0aa416e5518aa107d62a6282aca8b06562a82829ca19065628c281ed1f7039247ea0e7c1cf03c63e2a5cdc3e9173540ee50c89d7061a26020f3c1e71f934c1469a4ea59d4a3f340e3906c9f8f3f1c1d28fc8947b050409e81fe93e727cc50e82331479066e0cd854f004a4dea81cc54b1ff922f6118823b117940767918f2d085e3c92801c07b08624b3a7f4c57902d93f9e7f38447086244fa7f3d12b086644827f1c6210c8d3f5682781c921c53ed687284471e19) (ReplayFast.packedGroup 6 0xa24239848108ee06ec01e84a9096235340a78781049e0b54255414f851200842a6875b029e34840c081d500be500471544b1807a06ec25844a9807a12040dd8db309523534258c2e3095733c424644a9893638bc23984770376123422382890a9a33c416a824f0f0220a4323449b890206ec6258d2103a62ffc01e9444891b38ac0ea8d20890336240e88d2088e701ec03c847288f3017c0c08d2088ef188430f84739a9a318470143d987da49aa1ebc03107170e2c287850d240e06621c5d0f707161d6c289921703310e2e24d90f686df1cac309436d9f0e01ac2bf434d867217a438640d7826213fa03fc07f09da13a45b783e5069a1c7c28440d381ae034a1a6c4e709da01fc5b8404380860e4a03fc36d00fe15642af834d0de20e2c1b783d70f6e128c94a43d78f820db61a686f10716285c1f283d906de0db437984e70d6a24c43ea438b87b212321b7c4e909ce0f645c4436d869a1c7c273836d09d20f941a686f300fe18bc2758ba70a5a019c90c91d10de20f9456c847c86db01fc317834d0de61bbc37884eb09ce0f941b7838b096a2f2408d83d707b211f41b68b9f138e133c7008427084631249048db087b30f941c5850487af193403f438b869a1b2403f436f87b60f6490c434d80fe0f949c3834d06de18bc315838b07ae1f4423e43d780fe18bc27287990fbd0e2e03f836f0c5e0d3427283e50fbe0f5c23c436f87161f041f2838b0a46147428d87dd06de0d3427284a3095612a423c87d907b21f5c382847702590e2e1f2834d0fba11cc9c384e509ce24c41c5447386c20d7c1ae855c8717291c35a87d30a7614e41c59219025211cc386436fa70e1ac41a6938706de139c1f28481096210245bd448180ce1ab424047d786be01fc29c814b0abe2052240c4e500fe0d3424083e50fce0e2c1af8a410fae14e42af87b68faf4e1c1b784e70a461f5a520c4e500fe0d3424083e50fce4e1c1b784e70ab2052c3ebc95124161f5a240c62f096a046c08f84810c591f5e1a6807f09ca102425a811b023e120431687d70ab21eda3ebc34d07ca1f9c1c5835f0fad0d369c3848c859b0b341a648238a7614e41c584b68a13134c284436f87ca142c27584e706de2e0a406c2d106990dbe033836e86db01fc70883ad1b56157c1b644738df211cc1ec47b7901a1eda40ac4e5101a205438684a90f6f1edc6d84815976a0ebc5db480d875a0ecc6de47e78bce0dcc1f047e58c5e4a521b7c36f0fbb0f9428586b082970d7c2ac814a86df01fc27283e506de48641f0835f07160dcc3ee87d70fbf18b4317862b024a11f23eec07f09ce0f942af85590aa618443ee87df1b6e17cc2858b8e8fbf01fc2af8559075e1f766de8e1b084610d470484a31c510dbe03f84e707ca177c3ec87dd0abe15642a987c1094614245c787df06de36f23efc3af0be636da3eec07f07ca1f643178701142e178c2f387d78fae14e23e0c07f0ab2157c3e08de7073236f23ecc70108f211f41eb87d08faf0f9428584e712611f061ce83af1b351ad6293852b06e61f4a03fc07f07ca142c38f807e81a7034c00c407f89da139c5b886b500fe139c1f287c106c212342088931148e1f4c1b987d58a720e2c2c747d3948e0f6c1f0838b0246497c29c47c189d6139c3e08b828fa3046c0918a4109711f0635a83e508f21f0438086fb07ae4f7423e47c181620f9423c837306ba1ad403f84e708fa1be433383d924320e2c498853887b304741ec84b888f311ec23c81230e020f823ccc4e909ce13ac5d3870125291ad61f2937f0d63139c2748b888b1f019c90c44b38d5a12e2258c4b109661bec9c7458b81b24d122aecaad07b514ee35886b50a71124603383e0891b13ac2738b828917011c1ca44818e020f5c240440180ce4a8a1f7c5710cce14e20a5c5af0a71051629285d080ff01fc2aa855b07ca1854246853b0a3a01fc2b181450802122c1f785f307660e746888d1f23a2052c2738b8e87df17cc24881d507de1f443eb8815101e162c28985c287df13b427383ee892317cc27684e7192219d41f784eb09ce1f543f484908917156c2b1853b194634a42fc81811c3619d4245858f09a31fa4406448b8cea13ac27384908803156c2b1840119460edc5e1440189160da42ad8c07083e13443ed840117e211241d98bfc89a3107c27584e70fca1e645fb448b8ab6122c1db8d28829713441b4414580fe158c2aa8c9d0ab638c424684ed09ce34942fb81d507de1f643b28823189a0ecc96b8e2480ff147424684ed09ce01fc0a2814b1b7a0edc1ce8be51b36503c6d28bb90fba1f443ef83ee891713b427385f924da361a0a5c14b0db235da0a5c55d18ea15446db853b050a342427684e70bf206040e883ef0fa6052a21bc1832881051603f81451b6e15446de83b31b61051603f8dab00fe36c424683b31b7a157463a853b09d6139c33a843709161fa44068d090bf206042c7407f891a300403f8145075a1ede1d78e2886df0eb471441458a7615741d68c97004a384427584e7087619d43f3836480ff0ec40a28c01091a148c290851d0a7613943db8bbd085e378c20080230fba1f041b783af07322ebc2ae8c531ba62edc03f8de6975f148c290851d09ca2ebc6098c7b190201fe01f9183003201fc62c4bbd828a1edc28e8bbd0aba322ca07839919012ef625d851d075e)) (q (ReplayFast.packedGroup 6 0x351c01283350672127c3ad9217032a33b4a1083a51bb906564fe81951a35064e27f8d4704e600942a7850d1b06077424f875b074a0eec6ee8e0f284633b416b819302c611346fe450d896a38641dd86d91c1d142664784ff1a8e153c25a8e1906c6310c005844700f20eec3b48e0f0a031b646c144ffa80e37f4a0d8e1f06c6124c19a833706724e6412d8259188614b400781b90ee633b227ccad5158112d61de83af17ea01cc6f844b18a4e147c2cd44ab86420d3a254c24521e11236279936c879b0fd4910418d809e063208ac3810d4e031c65d848d0fde04543e683cc893f15343f0449b922a21fc1638948893312fc1c0848d8a024df424f448186420d2a23cc2751f5111de945820088e71c8418c834e880b01946be921b0bd23b521ebc797104d0b3639382cc876b207c664438b8362010445c437f894a10521a3cfe7203909361da83b31d7501f603e824c86531c047f482ae806f08bc01b423f9cbe0714739414f875e053a11ec075024602fa0a8c08d10660322028c5412071007600e81510e7a01420e1d123227a10c4793419980c60e4475741678a4a14742ca40b3866e02cc3a78665055905960648106829308ec1a34057a5b6184a014c62502cd009e13680e3133d001e0b28d070052101419a833913d600a400384931a72341c2028337067227a412289e6800f00a401380071a0e27f4026820100ae05ec0a44057805233940038dbb1a0e101461d8771241e27f41248d9500ae36641db8d9f079e1df401381bb102e08fc6da4057800e0eac6dd4029800e36ec19a83392842366402b802882cb341c4fe817302f631cc0a4d28b1b69015e0038dbb06720cd4a108d99073a01cc6cf4027800e36ec19a8027254a33546cc802987562f8a013c0071b76341c19a83370672339420281c3149e29340138a4b2732091469c4027804e35d419b8339149a0cd45278c2f005234e41228a4a80531bfc19a86f7066e0ce419994052836368c6e0832708661b6c2708a56804f0ce419a8a4f0dfe1bdc17d82d71a72506c36e40079a0e0cd419c8333000e009c9ff8ce5080a06fc5288a4f05fa292a013c00705f6341c08f8339004e07b40fc8ce5080a2f8c0148d392836517c6e08c2f020e0a1c0718996805327f419a833706720b5c565829316563562013c0071a0e31cc013840503e62f8c0148057050a09aca13405798e600744fe8173037605243b1873f017a0ce419a84052842366401981bb185e038c0284029804e341c63980071ab209dc19e8335067210142d881b9001e059469c89fd066e0ccc1498afe804f341c6398007066a0ce4199802719ca50842d881f31b3206e45f18033005202f46ac833d04ee2b0a014c01d13fa05cc0dd82fb066a0ce461780570506038c0a480291331059619a833704b100a63af877f0ec61cfc11e830100a1009e63982fb066a0ce40c481fd009a124c69c82d704d62b02003cd071aea00a42028ce513fa0ce4003816524ca31cc0b9802682cb00a42028ce513fa1c2409481bb03f607dc5f18c7308e6510c00e81731b320e2c418802d0ee2485c6ca920f0eb6205c2b990f7243214342a6943d02ca3704a13869305263562003cd0713fa36d40bd8d75005210146728339000e2f8c96081fb18e6009e0de89cc800f341c4fe8db502f635d4014840519ca0ce40138d99038220c44e68771242e07dc907875b18e6001c39b402983e24ffa013d443009a341c4fe8db502f635d419a812906520ce4199837f2846339420281c1139a27ac4f681f718e6007439b83d70eb61d8c0168029004e485c39f8d950332169c03a805107ca0f3c09780c3093227c2239d423009a31cca25801d288627f40948d07071600b46ca8817079e01d21c5cce513fa10140b9838a880b27f41058ce485df1c8c30b414f86c6212c1d883ad1dc104de60580f7247d03a60748f5f234a10c48eb40e9952610f4213919c813302bc19b870d05620bbc57e40378576056c803402f81d239040738e76801b053c04c8db3001a3264202853d0046017c203854106a60d943da802f00ba38bc23b80371bc231bc5dd8cf3169e38aa01bc00d19320e941d18bff258238aa017c0991b661c1c09584f109ea056409b802f072237841d283a3006e2ffc7158bab19e5053e0068c99080a14f404c8db3083e1234218814f1c5d116e0f58152826f02646d9800d1932101429e802308e60d4c09b872f18ae00b46e74405801a4a2c64c414f980a380a04cc00d06d63262006c14f001a02646d98c3f1bc213bc27a8c371c560e741fc8df4829f02646d98c330132484c6d94099801a01cc27a800d09e202649308de081330e646fa400d97fe053c6d9800d08f2101404c85990aa20ef47154099801a026423c440597fe04ac1de8e2b06ab182c03a414f801a484c23c40998aea34840b98cca801b13c427a84811b6600346f0838f0a3a482a006c4811b6600342a1921300bd00365ff8033090236cc00e814f026a43dc1aa84f9001a02647174355a426000204cc4730512331a006c75b0fb61d8c62b8dcf06aa2e547018e1308d6116c0498473001a1014016862900ba332c6a6857524c6026222dcc4b0002116c94f448197fe0e942408de0891b10ec7094481877a2eec715414f891a053c69081d11661053e0a78cf3037a34820a7c14f1a9e2ffa0a7ce2f0936) (q (ReplayFast.packedGroup 6 0x1f8601a87cf17621432351cfcf02f63dca2bdc57b0cde0dea312c5d10e8900d63f086a30c4a00d411b8a52806b00d43f08af08c4b2a9c31247e1806a3da43518229046200d45538aa28fbf056c81347dd85964b623ecc0c3099a0c1c02780d68e9b40f4435404b81aa012a351c0351ed228cc95b8aa713ad189601a8f68895f0fac51440358d4600d462b835d0fae18941fa87351e1e0de42bd874d095e28623a6c52706661cac1a7870d0d86015a257c62507ea0de41bb8f0f0e6a482c3eb80351f0e0d74257871d0c2512be29287dd07ea01cc1ba873708221f7c1d284af0d6918963eb80350c491a8e01a86a30e9a1f5c3e9c3f717a91ac60218eae8d471ac419d80350e9a1f5c30986a30fb217343e947d98676379411785cd14b11a8e3a687d70d6200d430c83f506f215ec1bb80b11e1e184c03883e50676315c1ae81330e321f6411787df242a200438680c10d462b9c24c8aec8fbf27f40bd817319361f762e6932e8fb31f5c01a86131ba217344eb474d86763da2358c33b0e3a3da2315c4bf099a13244e245c380ce0fd403a4035806a0d742ce8573102e49543eb837b0b36019c28483f50a462d0437b85c324ce47422e1c06700e912be03880bb100248540238396895b15ec331837a886b16e417581b8806b00d425644118b863dfc31540358eba00d21bac37502e61ac21bace630302392201ac41107aa1c8c1fa88170c261cd4905837706ea3e1c62b815f25aa2b6c34b80bd261648b43698a830b9a1b5435d870d13fa001c005843514060eec01a8c94886b10d43a68a7688231044256c75d1ed110467c38c5706ba1c8c3eb86191682185c2b9881706f6019c28486630b5e284c96a80752826503c20884ad095e208c91d88e710f622fc0ad89fc8faf177c5d845ad8b5a28023eac88b10da08cc43c45ad941608cc4f345ab8b5616b438647d18fa204423e9cde513c117e62a785f88fa303ec28647cd8bc218923e3cf611dea09cc78d47c184fe09dc8bb47b7842e4de467847a38de2495a153c2a70f8d1e6635d86c108cd1e5e38d869e8bcb16ac2d89322835b06b42f293228f27090404792348eff3f5c7f684311de91df613e843d0a1d192e325864f0a7117e6012877c8bef17dc2fc8f4e8efb4d2c1b245f7a32a17dc8d64775a3d228da3b9cba31dcd1dc6890842522551d8e0f4815286eb15ec33183748ebf1d7c0bd81811f011d7e7fd817320811d3e3f687928e7f199415844358f1a1cdc21a843b0e7e05ec0b98ff70da63ff239fc73f030240fc36990428e7f3e0c3698f7c8e7b2bdc570823116c9128e25184628a2716c428947378e6e3dd40bd8fd88e6f06040b990348d6b1ad40c08173206d1ad67f0817b1eed1ac60bd8e5c8087019c0214647a2720ec474c462b8b863dc40bd8fc08c4b1c7430c45c383022c322d3cfc10cea3f122d1c3990746473a2cad167073245822afc55f07320e94768455fa36a0ec4763455d8de21c0430c453b8b9a07fa289ccf103660104112450f8a9e2ca2286c0650449142603385df07ea4862280c66308f913fe2ba844089f3170425ac3ed099a17fa24fc5b103e624a2222c71d260111060578ed487930bec1e481d11ad50f264218fa703ba3a12120c66f04810c4e84582711e290c4639992bb07210656293851f0b29064e139828505123c5a0b1c16304e20a0c88041639e6e09ac78f415f8cca479a073c3010ee9009e393880c800727f40738d83032a38640b18311191e15240c98bf502be33b40e480271c2a44ec68d820b0bea000c2e14027804e484c00341939a36065470c8311191e27f419a833902e6334c3ad9217032633b4a1083ab1bb90c46013836b000d06560138c37000d064e1058c3a82c70cd419c85a50b4633b4a108ddc81cf009c003811f05f6064c621816305ae065407394091c1d0b5ea04810a832b065417d86ff066a1bdc19c8333133e265c4d082d705fe141c370824b134e16fc2e681330e32261c1f685d70466209216bc163004e5024003419582c6064c621826d2836351a0b1c195191e064c6218e1f050e0bec01380070dfe1bdc36f86dd0ab60b5c1b38163089237f216bc6ff05f61bdc36e86df032a323c0c98c431c3e009c0038bf501c60f246fe844925d906560c98c431c3e0a1c17d8027000e27f437f86f7023e0ce43c186dd287607e46768bf51a36082c0718107132d064e013800724120bec01380070dfe1bdc0c98e0f19ea1b720c9c2fb09761b7a0b1c61f086615340108647195a0c42013c1951886064c0268163096a38641b1811f0626360c083802701c6351ca0d94071c3e118c97282871349009e25a8e1902c6064c02681950626360ca1d8ced05ae009a189c335023e0ccc0fb8445064d009e0ca8c430326013419a811f1b06041c01341958326013425a8e1902c650ec67689fd066a047c19c83331782517c6c18d4705ae346c1058ac115ae09bc4c48e1f0da604320c9c4b51c32058c9608bf482c712d470c81630daa064a0b1cc8f09fe351c6c1826b032600942a784b51c320d8c19c86d3032a2fd40058ca1062233b43b082d7038a1e8c0b183131bfa03740428453014d06561dd8e0e8327387c64784ff1a8e09cc25a8e1913fa0cd419c850903262fd46508ced032a360c16b84f8832b0cd419981fb27f9064e25a8e1903261104707850109fe) (ReplayFast.packedGroup 6 0x3efc891913d228e0094314842f24a1141636b855f0a0a3e842af8fcd022e07643698ff28a0b045c28281d103be1b4c8714505822e429c0ea86d322e91176133824308ba09ac1388273138e141436b92391399141622e827104ce125405e849b86b60d7c891912f0742450224ac35b06be0d8479e845f1e8a3d4c7ad84950852141222ec2670486157c7df845d1f9a02f45d2445d8abe099c7df845d0dae3fd413a899688bb157c1af8fdf06b6168c7eb42678abe0d6c1af878908ba098c13382651f9a3bd47eb8fdf1fea126c2d1c3a11fdd126e22c85a288bb157c22e849b0b4316840bf81791ef516867d08175201d126e22e82430abe045c290852906ba0d7c76a92ef00d60a8c19d82351f42430c85f818321c2126c1e290cf00e6484476e449ba586126a29bc54f0b411176417845d0abe0d847d090d90a9e16843ad878100fa0a441498537201d20be41781170a520a441498871054608e44468ed5093921c62af81170376004c29791eb036a3dec0de900088bb0d6c22e8291052614dc819445d88ba20be1218891258621d222ec35b0abe11747eb4789822e0d6c1348871105e14dc9778291054608d44598789216922ce1b090d88f13152c3108788905f21c413486210abe0d6c1b08ecd0a9622cc14981751fda1e2603e8789105e5162459c55f1ef605fc807487184d221c22afc11703764bc208bc975022d14163c2894e88bb05fc85a411786b60d7c22e85050abe045c8d091bf073201cc8e54117822e14cc290852f0a52016403988af266212fc4594595814a117a2afc8d10a0a1174080859506b60d7c2af828313c23cf47a283a30da63d7a2afc50508ba0404082859506b60d7c8aa91611e620e8c14491750da645da282c35b06be26944cf85050db227a2282c59506b60d7c4cf89a50da6141414288d08a0b0d6c1af895f234d11761ad835f06c214144cd8463017a157c4cf845d13d20d2c3fa445d86c20d6c36c845c9337141400b80a71335278614282831ec114161ad835f0a0a27844f589a493c3148429989e10ca914161ad83610a0a117c4f6855f9966157a4f6c35b06be27ae369899e93d30d6c1af8a5a933f47044cf918707563ad24f3c75d12212786039809f0abd14161ad835f08b226942af80730a09269676c89a5230e0ea475a455f80260d6c1ae835f00b601cc4d98ab30abe464248cc0bd123127368798273228d271e88a80bd1e61265e05e8ef48b47005c610459586be3f7c1ad8fd7074a0e6472c80731fc9157e1ae835f1366157c49191b507d2265c559455f86be157c02c885f06ba26cc49185a3070207ec55388f50b2a0c04488499f8746267a4e2c6d91db926961d083bb1d8d267e1de8ec693372464493499988c61b5c22f4997a66a24da4c4c3a51cfd25d629081549297252c871495f9dbe0e948e1494b86b60d7c85a83a321851cc63988364929314bc2e8491986b60d8497291a710633d8421891d88f57160c309441188221eaa3cdc013133a1e6c9db44b9897e1f2a259c35f06c212ca166c35d06be0b32151c19300ca005c29080130a5e0d6c1af8361122249e4553920510620c640db932312320a8c3c284d509721b5c0539163207a3c6486f88a8854749e418c80130a5e2a9c0db93230e0e01949a6872124ae0ce400b852901b60a8c0964919a4f20c64009852f154e06dc98c85210ba124562698784832749ec48841638326058a47ec2a51da91e8e16580af0f460ab247ac35f06c223f42c5892e91df174481e48b98e42495a43fc8f5048e257a436c32124fd21367fc82712221210e42189730e2a25d2421c70f0e2225ba419ce5b1dc520c6009852f0df61abc0db921a8f0b0d7c1b087848f2319443c8406b8bd60d741af806b07c5209e3318a168f630d741b083448dcb0d6c1b091d3234210c47ad46e1a616081a166c5df07b5045e0679392819b2184066932112a503361668117019e253c06689030d4e0474060835b06ba0d7c37088a9097e1d142df8aa7123204cc38c85cd12ae0fb424c893d07c6174c2f585ff04662312370c2cd022e033c4a780cd1206004c29781bb036e1b8448c93670c491b860dd82e1118a4c64312c5210a5e0d6c1af8624859b045c067894f019a240c08e8521002614bc1ad835f059a254c370891900b222a40db84bf05fe0b8455f9179118a4b242e846e1859a254c08b80cf129e033429080130a5e4d9c02c8957115217440db85c1097e45e483d81bf21d10b3608b80cd1206148429793e700b2255c45485d1059a170417f823921590b3693f8918843b01ac372411791b214cc290852f022e1954371821d0d5e4ed495386df03e61c742e8421d8a4214cc08b86550dc6005c12f810b021a4b0405e8faa822f4e4c4a78533002e0874477825d133a240c353824506c2009c96a891927aa252c15a82fd12a6197408b87b0843b1c6c29980170cca0b3448c92c304be1abc9da86e1254e07cc65088a9061202bc0af8883043a08d468248258a36149c2c8805690470b3c989481f909a3f3240ac9d5133627923f7cdff1fb51fb639582cb24ad1f9e99587cf06ed1f8679a8fd1051245f2323c647050a058a323c6471df209bc776464784da0a1c7dc457b8d9a1b04386436d8c8e449a01ac7e126564a1c05b857b006a15fc95d918906da315c1ae847d067204b4044804516a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252a066c4950ba103160758017022e08e411682a3122211cc45d406b802e24ec0c98903018a255c387806b10c203344a9818d06320c6c0a48911047222a20c6d27f1222063411d8882831b49fc488836106be162c4a7806b10c203ac0c68116819b064c00b8903018a255c49d870f00d60d841af858b01d613dc2718485046901ae07580dd063a49ec12380cd1222231426f806b033a254c49e88a9026617543524247863a037406684df12a603ac25d83ed09fa1fcc3e4836106be162c4a78cc90bfe24f211aca910c4905261b0835f0b16253c18c831b122206344544115858e0522062c0eb090a24ec08a871303260d841af80171206162c4a780eb115208d443080c5098e0c34027818d01ae08ac07d89530e86231211ac193115204541b0835f002e240c2c5894f002614bc18e9375036a01ac49e8381048e08d4441424783260d7c851830911b1063606284c7061a063208ac193002e240c488831926cd044e6ae919f231e0eac75e40178226005c3c284bb096603041b08c7f122a24ec0758115009a21c44888713025e0c0428c80d70e961ea41a182c311bd045608980170d5a1e1416a80eb06c2045c2af89c503760c1c8fa8ea48227005c1b08c7f10bd005e00b846f0225005e08983f7002d044e9bf80179276064c0758115002e253c4b281170e2203ac3ec84c910c60b54009852f037606dc1ae8c8708ea4c644a08911118e0f9c17f822b262d005e08a893b032603ac29980170a420d6c1b089330e2212fc0898911154e091c23a84e30caa029c8d58641112a1f6442a4247954e03ac45487d924f62182089c4bf01d60d7c97587f30fd632ec28486a709d21c74196893b032603ac49e8113048e196c16682bd0b9a389c17f88a4859b1c4497587f70fe620dc40186850ba61eaa08ac84305aa064c07586e5097a0b3427682a3093204544a7896512d2218c26d87e289db210c0c980eb09da175408a894f12ca231c43187d9115e2a9c48882330fc513b64b7896911920b661f384b8859b0b5437284bd0be20b342ea85d911910b362768843065a24ec0c980eb022a253c4b28969118e13241f387ff0fe61fec3bb82cd100a49ec4888233258a0b645e542cd86ba0d8432c865b059917c615182d50dca12f44218499022a24ba26dc23b1109045626d84bf07ce045226dc32d1276064c26d8aeb12a5126637585d512de25a409983e7018e126225ec843065a24ec0c980eb127a25144a3894109ce044c1f684bd0d4e091c27e865b0fee1fec40288370bae230c15182bd0d0a17c419546e581d61484009852f06ba0d7c03589b30372045c2af8073037623ba352c2391b9917fe27a80670f35064e49d8193093515a63ed8c5c889f113c55e446f81d61484297835b06be045c0dd85d100e6267a232c541199e15a4947419399660d741af819307ca17fa0c9ccb312661c4439480eb11a224bc0c9885f09821a944888aa70dca22820c9c8d106b60d8405284e108ca18fc0c98133058611ba3c8c235022d1ca626a87848dcb0c3c784459593be16522ffc9b3156516568228f97038e39d226dc35d06c2196432d887e898b1ca41fb8616892b03ac242c1bb022d091e1ae836111d6091c49f438987121cba1a8c55f08b90b364ad824711e103ae3d880eb0f2217fc16680eb27aa254c24a8867002e1e144b284c50dc903ae2ff892d09b6121407588df19662362075c4db0bfe1254166835b06c2165422f8cb30126219c444878501d62444390835081d72594162812f061629c43d78751098e03aa26dc5ff125a25cc65984db12b117fe27b89930f2217fc4964791859a1e42372c0a7059a0d6c1b086299eaa3cfc213919a892b18a449682cd27aa1b9424a89268c5312542cac8751259136e31482cd090a4afc4b94495859a0d6c1b085948677108479d42cd89b624cc19d84db0f62264c4968483124e1d74488875b092a0f941668ab28eb72344160887c892b12ec488881b09c21fd219dc7b109b6264c24a880d126e279c3ad833b047621f23adc35d06be0f941f589b312450cee25d833b262e0cac3fa882f0eb5203649984db8f6224b440684db10eb24ec2428926901b203424a4871954e2a42417c10110452036039809e8ee31dc421d8423227d1e2608d80be8eb7234415a88e88c53120c24389588bff120c4934495892a21c44994495893617fc43884690906264c49384e10db21b3424a880d0fe917fe1ad835d06c217fc3ad8629075620bc75945ff86ba0d843c485ff074a3b5c2358ec090e3126c438875b10ea18a2438c87110eb1c7c48a892f07021f14491487189b6126c2ff86d3122a24bc493862906be0d841fe843b237920be2358eac8c530d6c1ae835f06c218a23adc3bd07461d6a3c4c35b06ba0d848ce846b23011d6e1ae835f06c23afc2358ec48dcb120c49945ff86ba0d7c1b091bb08d646ca24dc7b11259125624a85ff093518a68c2846b22fd17fe1d2835b06ba0d848a9846b229d168e1ae8c868a0b175c11983ed0bfd126e1ae83611d3e11ac751449586ba0d7c1b0915b08d6457a075c12f018a03aa22ecd611faa3e82216c42d1cde074c827442d837a071c73f426784ce1174282849b085a0d6c1b08c8511b110b605e835b06c21254372842d08864662282c5050b4624642d1845d017a4b3446c45a388ba099c2af835b06c2) (ReplayFast.packedGroup 6 0x113c4348233027a09c47cc40f1828604f40a090590ba63e2a073c14302824b84035885900fe1c7c276885305fa12ac42d40d7802a32cc053406b80d601fc38f80f0818713f41178231123d01ae57d80a900fe050c0a092e109fa14d400a8523002214c46fb80d71132226c1868a7911460e4c061859727ce0fdc45383670976134c75788ad08361b4c1c087cb22a201ac8af40c382860504970889909fa148c29885d1116a030c1f488ad098e1f2a06bcdf70152050c0a092e10b4623e4186849a81871c7c9ae40a9a4fe01fe0548aa700fe050c0a092e10186216c2c588f8818701fc0a1814125c2030c42c82fd10a5030e0a1814125c201fc180830b119501fe0548141027a039c03f80c310ae2a9c29d88e509fa035c47b40c3815201fc0a1814125c2030c42c8119154e23e208cc14302824b8427e844f1216035e119846e8187050c09f80c32036035c16d80a900fe04f40a0820f03fe04642e68afb154e013442d84b3123e03b492c83d8841f050c09f80c32036091405483fd09fa08cc22788e0841b4ea492e82128187035c054807f023214bc27e820d041e139c198813d02820b6c12282950a76030a08cc13302622a9c42d40c38e2a238203fc0e70152035c0a1814125c213f4198813d027e242443288f3018614bc0ff8aa7089e16fc48e896d19ee04bc38b85d7046601fc804820d0529039e05480d70286050497084fd027a148408c891d12122194227896d0bae08cc38b80e70f4a2cec0a1813f04822574275814125c2242427e83311caa12ec26784c712a2258c35687b312e2196437682dd0a5d12ce266885a8233148405481190a4202a427e844f096616fc25a822f0266141426688690bae0fb40f3450589fa08bc4409316896b13f442d891f0262175c11884b4896728f4054411989fa082443c844f0faa12ca054c0d70286050497084fd027e141428c889910a222c40618131023214bc80482dd041e08342b58897015249e444d456b848a224a08cc14302824b8427640a989ce13f41988143027e1c649d487af0f4e046405488028a33050c0a092e109da37dc24d450589fa49e462740d7a4f2035a259c84f08de222a06bc4b30286050497084fd01ae226c627856a81af13f4104813d028207fc2df85cd01ae216c43c891d123e04c445e85d70969035e09e814103fe17342df8afb009a141427e813f0b1a035c099830110d2146442785d707da3e147ff81751a89163628284fd041205044328a230602411a2c5c3051199035e38c84fd0a460504823823310d2030c2cf84cd12ce41bc06b86d309aa41cc4aa83670876419a282c4b302860504970889910b224240a1814125c223e4098814302824b8427e813d03fe16fc2e6890b099a1412259c14302824b8425992790b1a23e2259c141027a162c1838f8b037617c46fb84b28be305042c58307208d174e1388efe8b1706ec0a1814125c213b427e858b10d208b40a090468b1706ec0a1814125c213f49b3858b10b5168e183849a8b1b06ec0a1814125c213f42c5c22b0ad70c34823455fa0e2075473444a985fa0ad4254453389fa04fc0a08f051dfe082c77e452f89fa050c09f814120b241fc105901a8a53057c45b40a98cae02a228cc4fd045e2bec02c884e8683050c09f834127520acc28c88868a43050c09f87dc8a330aec96c88f289fb20d445f44f7a5b221ca276c4ed09ee2264187885889ef0c0c182885089db224c465830710a50a5e05890da852b0b7414a829724ed13a617e889289bb35a4193430d861a21441808898861b0bfc1868858844f050c09f81410236047411344db916a247c17f890a85e70bcc7e8449b827a050424d84b3097b39440e08f8a896706f40e98e6a893704f40a093ae89331d2c3d4833e892b0fb440d44858a6a148c9ea8cb30ca911be1f684cd262d117602c8afa889f04f40a0853a87fb04fc804411781b2045a0e1c1c307fa108c2138f228387107c0a6836703850ff689e8f25087a44821dac03b00e90d86009801926864e02062c23b0b0a03121afc32525a50d7626e810886b7094417c435185ea0bc42dc8382818b04cc1f585d501890d0e302860d0c590cb65218622863b15ac2a181770b190b5678990eb202a3e9c844817719a10b3686690d71e1620e47cf42bd8cc21602151d2e51da63d64418426784ce452c8628399216d099e86090d1074242ca0efc0130d661adc745419390a6237426088da829309cc657402f805e4b9a08bc14302821ae417c40eb9cf642c41de90c8818b1c5c611401381d6004c08b40178a960d92009c1bb0026148406285ef1291004e00b867301d6099c2af81bb018a004c2978149054608e40c981b71f42438c84281df05c6429a0c9c0eb06a10526075855f0376004c29781b508b9031643e80c501d61e440a440c5926e21f40c985291daa031400b835d11d2321c24e8923118201842ec815b04261dec3ca93d1104e24b2123c4c9065508d638c844e833b07bc9214193802e031407580130a5e0b3c961815f015e24dc08b81bb25de4c6403281b705da359a0c6c5d7076a34d20a4c9e7002d03163ad82b312224f2400b406b876210bc7674017818a0524035801711ea0ff424d40c5831a168c062418d92460e0400b88f4818b031449b414986c20d7c07591b8819b447474b40c5818a148429780cd01d6)) (q (ReplayFast.packedGroup 6 0xfb4145455f85f204b410b816c8a93014c1c9453b8a56148c2cd4539851e036a27cc13109f114ce38086f30d3114be2ba85988a5315dc7da40138026431a290c0130c9514660098aba8a0b004c412450380264e520a8c01302a113b600992e889d7004c60643ef80260fba02bc01300ad034e00980d282cb004c0b244e980262d4a273c013232d137e00991fa89b7004c54344d98026291a269c013100112e60098bc68193004c06444b58026344a259c01327ad12ae0099350894b004c9d0449b8026496a242c013253911e60098bac88eb004c9a1446f80264bd222ec01325b5113e0099192886f004c41f43fd802649d21f8c01322890f9e00991b687b3004c9004393802647fa1c0c01324050066009801886ff004c29c435b86b606f4736435b9f1a070472b43418c6e129420e414982920cbe09e813f08220d0405e832e868304f409f8411017a3bea0a4c13d027e1e3417f82d509fa050c0a4815b0682050c09e8fa51f2a161c7d44341804205dc8438ce921d9052627e8143027a04fc0a08f6d202640147ff90170042188403c94150cea0524414818b1b150bfe04982d5028604f417f87f902ee0cc623c8f9485ab04f409f841100d613f40a086d7017a12143c682d51f463e147b68eeb02b610e4198865106820b4c18c832111c6062c44b4341828604fc12082dc866314d42918655059e23b216ac13d027e10443c680bd00d61b5c16a841f06820cc419742d5827a04fc20880bd00d61b540a182d50a920d6c1c0900506fe3bea1c0c13d027e104405e814302ee0cbc843837f804248f21adc13d027e050479481c902ee3ffa198c14302ee421c19890e68683050c09e813f200a3db48088efb066309c421c88d4865f3bac0bb8f10861b00840a4c62102910bfe0a1813d027e0bfc7c18271203d0bfe0a1813d027e0a247b742dd927224c4243892a855713f41048143027e14ac0a082a90556046c37c82f882fb27f464d817d18d50b6e37d8618821f043c48042d9828604fc39f41e78a3e079a062c2c70189030e06187d4852b0bec323414f87ca053a147c6ad108d09162a184368437086c08c422b81a20d6a109c63706fd01462a78050841f197c8b5420d989e13f20cec03d0339079e293878e83cb0acc8b441339eae124208cc5b5065d03c6097828e81cf14d400a92ad0546249206bcb691f3d02a6291920a80c301ac17d84fd06460c94054867f0826035c0c5889b1162228c09993a90e32176403087af041a1fec0ad889701ce0f9c28140e7828604fc12088ab116214d429185310a56121c29440d7882619fc0a1899d00d60c8c17d84fd027e23e448488ff02661764030820d02b6238c120890501ae2db4243815f1219035e0a1899d082619fc10940a982862674035832506460bec27e867f082602a407380d71136084445140d780d60c8c0a1899d0cfe104c05480e7028e035a073c06b05f613f4484891d12860b045e587790eee1e743d38341067e1b9c99b40d780d60c8c487806b05f60792054c06b05f613f446e88cd0422234a035c4fd0282035c07381190316411c27e80e7023203c403580110a6208ac93d80a9123a104c1c9891315560b6448d411981e201ac20980f1027a050429d806b0a6200441c98aab01ae13f409f8141114622b41c09069205a082c85140f183ce01ac22e88b5041e035c93c889b023222c49d487af0ff604cc29185310ba20f6426484bf114e22b499280f08233079c035845d116a083c08c80d70a460044298933107e617441c9920b157e42b20f3c0d7028213f4073818b027a3e2c035845d0a4614c42e8855e823301ac22e927901ce035c27e8535002a04f429185310282137c27084d90ba20d9c20d810f0232062c341906b20ce10c40808efe823301ac26f84bb08ba49e406b889b116a22c410783ed262d043e27e894d122e254417088a681e301ac29a801518fe136406792ad0dc6114c08540e780d6050c0a092e101ce043c1f2933101e1043e27e814302824b84073890b24f223e411980d700d6148c0088531021e242499884df07e60e4c47f920b15562afc0c68906821f13f40a1814125c2039c485927911f208cc2eb806b01ae14c4099931703ce12ec2df85c1021e016444c40e78286050497080d700d613f400885310cfe104c22e847512120e4c109889911f22aac1158907097e4c5a06bc06b0286050497080d707ca4cc408c80e705fe03c4209821281cf49e403580d707ca4cc4073891d08260f9c489421392120f9c47f411980d6035c1f29331023222c41f683e7116a104c451420f80d613f4119927b1135035e08c814302824b8406b889900d649ec10740d781ae17bc08c84fd027a148c2988141045a174473440d78232050c0a092e101ae084c93c84da842701ac0a1814125c20044298867f082611d41c98aab11f613f417f891d122612e448d40d7823201ac0a1814125c213f40088531113222d433f84131162228c1c98aab0972035a107c4e91135043e087810d23e21d1490486e28233117403540f192160fb448440e7923e0fb448e40d7889e22b2054c71d00d613f4008853126620fc41f2839312262aac48d87cb0986491448b407f9cce0714726406b81ce01fc035852e80ff039c03f80d70a6501ae035814310a60504970885901ce01fc06b80f10152216c27e818b10a2) (ReplayFast.packedGroup 6 0x90c0908d7300be14fc20384f109e600a46998bef1aca187c1ac8263051231b43c181bb03d2340466f85f5169e16949fb426380ae003497b8c28848704840808d73005234cc02b800d0db2090c6368565051230a404181030cf9090e02b800d0db235bc28e85631ab613c427a838f03d906ae1de8bda824304040148d3300ae00340938703035601740ac82af2262048436b871483db0e8c6af4121820200a469986310e06049c0d5805d02b20abc12d8057001a158490286d70dfa048417b8c6f03da07ac6af8d6f07562f6a0d5c127017e154c08080291a66050c02b800d0e161bf409386f502421c0c36b913119b6116415782f7250a162c29081ab0c5900a6080802904de09b41358263048609a6636928b0a79098e62d8cab04d2270a121d30b017a305209dc057001a13bc278853d070a000422c8c1d178900a6121826304ea00a4015930b1b2500a613182710126090c02b800d058600a41d3875500ba18dc64684270e26354a014c2630586017c203827500f204ec383812b26161d8c1b581552556486c67c8dc50a36303c697926900620d4c011927319ae375c105817b005a00a21bec05728120032161d28b0126090c02b82c30019098e1218057001a0694131826505871b5c1d34265a5160e12131c10104c6099405e928b18d909a69458caa84cb09cc02b800d0dae04045d4426380ae003436b8101138602f43208d7283c7015c36c800c834b30b408080bd1aad0406080928b0566049c08089c3017d040608082b3024e1c0c0d28159055e18720d2c1010566049c02e8553017e04041598057001a1c2c37e81270dea0484381826308b21b5c55b82ad055e18c49428cdb0b160dfc31681ab05ed040615986f524ae0acc08082c1058a1c0c37a869b16c504060d284d100ae00340f18cab020210ac6708c8d05661bd427987030e521a6c23586791489078e0d284d103c6020c02b800d19c2040415986f509e609fc13b8e0d1732364c081872908d6029c20f84571b8a153c01283650f721fa424782c324ae287a0f1c26504d235520d2c2b3024e3154080805d05661c0c093873f055e15d455b8553055a18c41bf8057001a1d5437e84f302420df46498c8d182a10ac22c86d70106336c369846b18e24fc417b8ca5178a06940f189dc86fb13cc27a82b30e06049c39f82af06fa09dc02b800d0eaa13cc36b8d851af636042358a2c8e7f0acc093861d84c602fa080c1010566049c05f44d189a232ac1408c1489a309f413f8c5a82030acc381812702b20abc131872905661c0c0938159055e098c1328057001a338408084d1191a32ac21286790c3919f622b80a68c3b13d440b8c7d0d721f0c94d44d180ae003413f82771aaa364c041939902060b8c67c84d1014e015c006841f08ae17e46e244d1837a34ba080c2b30e06049c0ac82af04c6099402b800d19c2024c02f80010cfa187413f8c0f1c1a35540808083014e097420f8c270a4e37149398ad109a2375a30ec05f0cfa024c0008057001a33841598703024e05641578c8d19562f1463484250202020c053825d184e149c63b927315a231f4268c4d12535098e1598057001a44c436b861d18d2098c63847299c4609fc64947158e2a1ca4614827718591ca613e82831aad1c566368c1504f231c2134c27f18d10996134826519551c4e23586b9282e3172376cbdd00311bae0ac805d0aa61a4c96f46e7a516270a04ec09d243a1a7a372c1731a311ae623590628d6713c427983a717de0ea462046a582e6343234fc54d04e63f8a34ccd9d18de339a33fc61f0c4219fc646468589e613c469f8bef1bb519fe6308c688cbf37141d18dec8943017c0bd817718c911b61639434865b13bc279832d147d0f1e0008bf2878b11ac1e2846d078e201c250464b96b235fa323c1270d2602fa320c27318d918de6a48271192517460398dee875338341448c8c874f025c62d8c1504e6309204bc0971aaa09c4655439b8a5a147c2e8405789de13d402b83a907360e9c6ce83ad1b210e6e1d4805709de13d41cd83a107f219fc32343a7986e0e9c1d4c4f109ea2eec31b838e874f1904039864680af1c1c37a83a90c260ea438386f50c320e9c27a84f100ae0e3c32f83a709ea13c402b838f077601cc5f643a9874e13d42788057071e484c3258d9d1bd20eb43058dd8874f0e6c1d383a107521a1430592131b7d1a1638386f50cfe185a1d4c3a107520e6c38386f50c2630dc5f380731b4119fe61b8da08cbf30dc6ce40578a4a14c4296846f00ad196630f86210caf369c6308d3a80af1bd431b80570c9637a41d08dbe8c970ee41d38d9c8c8f191c1d983a71bb1191e6f4839b1bf1015e28e85310a5a484c02b46418c8230241d48de88c830efc1d38bec8c6f147427884f524c2482c31b8dbf077e2f9a31bc3b907763022316c2cf0cca057c999869e8c4b1c749c1417d966605f2311c43108664564a04917c8be33e1c60145d389fa050c09e813f0ba617c41058f71205609cc80c45ff877e42ea27bc143027e13da2f8c143027a050482b8f8904e6419217fc2ff065d17661698a0d0ba5168e0a1813d027e168a2e9c143027a427c7cb827320f9170699480a50f11168e8028f6d04e6405a2cfcf151e0209cc7754597963a2c842418b1a8b1b0324084458b82b24ad42ba805c8b0f3f4c13a8fac8ad7))) (q (q (ReplayFast.packedGroup 6 0x34bc00280090cea1922136c05f00ae00343aa805d04d232320c8c05f03da04d4235800506c614f439c8ccf0f7a1d1c985800506c614f439c802300be002437a87030d2e09b47068c6103223552136c0092541093e02b800d17e61d546308c0f282a2f5a0f6c1ed18ae37240398be883db07b462b805f0592013400d8269049e31f2134c005001205dc287424f80be002437a870326161a5c9508dd683db13d440b8dc9000a13d440b807317d213bc1fc860b077a375209ac00909e62c72080c6f50e06056495c805d0d2d006e002836300ae00340d284230e721d541e34005800a30dc00292130dea006c38186970012017c09a810103da4a846fd41ed826a001490986f500361c0c34b87070202184402f84ef09ea07b42f98e3d0cea4e9c5cd41ed826a001490986f500361c0c34b87070202184402f8c5709de13d45ce86751bae38f41ce8ded19121eb42358e0c826b00140808e1d1be60e746ef8c3f076e2fe2080c4ef09ea484c61983f8800b00146d6401d81c6077400e40c78a4e147c2cc4005801213bc279800501372c842438b1c805b2d1c0ad8aee8043121c4c6815b1689001600d80090dea1c0c002869b1649001600d803309ea13cc1bb8d97004206946e286591766002437a870309e20acc05e846318620fec32b8b1f164a2c7458c869705a24a2c5888c77005a1c6403c800900ae1394414882d0f024a341278005018e0c0435383c5103500ce00484ef164100b62a686448043006c0d280968037015c006812709de13c41be801b17ce008405f84591839008602b800d0eaa0df46d38009261602f463b8dad186201ec39c8021196e48bc3b0810106fa36b405e8c310e724c2c63b800900ae00343aa8da700f632dc3a087db004204d400d8be7187e36741ac84f309ea205c2a986931b2e11ac1ab84031a764a14593802d0711006e02b800d0eaa0df46d3826908b230c403d801b083e00cc1ac8009024e02fc04d930b0e8248bc63b87db0ec204d4397802d0203017c02e81770ff900b60f6841f00ae00343aa837d1b4e13d440b8d9706ae00b4080426986fa36b400484ef09e6165a019c03300621a62132c67f1d41098e0048057001a400c6f7875518c237ec0158d408487002480141e38ad21d020d5c4f309e22f3a0d2c057001a1ce40d28dc518b6108c6708e0c834b1ce402b800d087610946188ce11b4d04ee20f859682732c84090c4871649025e0048b1a8057152c6dc40298a4e1952004c029012e00ac383812b25161d8c0aa8009243648aa014c02b012e00a41b592ab1782342c5e983bd1a5500a609d8139027605640958707044a025c090802b0dea13bc279870325161d8c5e0805f0d2e00a4309817b041627e44fd89f713ea17d42438e1c82770dac04b4029812e1b9c09080290dea13cc38184f119de33745f7928b08c6017c34b817b065904e604b86e7024200a427984f1027235545f792c68273025c3738265005210cc2238656820334ec41e8cbc812f040404b8139017a311209cc139012e048408084f503560e9c3598c5b182a0e142128817107a30d460c802d0ada04ec618802506e24f2a09dd213070904e608080bd012e311409084f50d660e1423588171869025e09c812109ea024c1d481a5012e205c9098463027611ac6eb828918f904ee09081390752109c2798b76812f048437a87030d2e025c09d81a58242388c1448c92827713bc2798f66812f048404b802b02021c2c09584a10a2a0022090c02b00ae1b5c006402b820200ac09d812105062e82090c24303c600ac02e805f027605dc09081391b0206946c28d8f084e0df46bc85f903aa3412121c1e300ae1b4c006413b8242078c015813b0272017402b800d0da60df46468c93084e13cc27a837704d900ae090802b0486324a015c02b03c6015c006812104d21b4c1318455083e13d440b813904da00841418d811af635e435c854f0e6109b66468c7d194a31dc35c854700461cc2015c101024209a4015883d092e317a134c1e300ae0034131845508b2107c27a88170202048409c8029182a311461a8c41184a30c4012854f06ca1ed43df86b9107a3062131c1e30aa60404349812100524a1401580bd1849090e0f18057001a090c22c8d8505063112121c55302021a4c01492851a9107b602b800d08aa36b20f1c12103c632ac6c982830356316a0f1c1e3024231c414481a483c704841428287182a06ae05e81008273015c00683fb0eaa33843594121824204e4985836b17d637141de8e3c8273048427a930b06d605545f58c0f0a3a38f48c1865e82434a2c29e828703c62f8422d8ce302724a2c29e8287035613c427986e702422fbc945853d050e3604219861f06b2017c1b581551af2146c23292731af5078e945853d050e0dac5f58d79077a363a0d5c4f109ea16942d4864b1b1d04860148d37050e3092080c101024235cc0d58d57050a0a1c13441ab820204846b980291a66015c006824318da0a246148083020606ac33e8d5a835704040f18d6f035604040f18d6f09e213d493081ec84874a2c08081211ae6017c29f840709e213cc0148d3317de359430f835900ae003427a86d91ade098c6ad842f048631b409a828900022f6c28b92610c86357c64f8828848704041318d5b00ae003436c8d6f04864a440d542638202015c00686d91ade) (ReplayFast.packedGroup 6 0xd9688d82891e410096293855f093a149c2af85470b620ce403580250aa215d41bf843700ae19a495c42458c1215442d8857506fe04d495c92c30b3500962af85ef0a8e16c40e981d10a4e0ce40358ea703020d448858e9f0b920b0c75585432892203c40887bb0eca482c74e802506ca14dc122842f1d123a341b88ea286a3149c3e6855e8587172438e82c30d760d422b4c5470a4e086401e833900d606ec2748393054d158e0328ed509d203441d4455fa4f24a0a24bc49722d9152e26f805e8a8f149c98c8527037617943c59322824f049c1bf8571027106fe0df81d91f2512f625e81bf03ae392a2a2c0bb001915067e781d71cb914f633a881e8a53484c8ac4527a4f23742198c16d0afa04e2140c2811fa506c61c1803d0a4a0cc40d8417181e205c21a8c0f106fd0cc6035801902e2034412883508107020c00c431386260cc228bc5d50c01145613e82811f5113d61c980be89e73ea48f990ee870f0e1c9f544f18d8604ea277d377084d1396094807489a34f2465c859c895f1bc4380861689430804174820686270a24189449b85324f0484e409b81362c920b0c65b02c1126684b8fbf02e640921adcfbd212605cc811428d851a433a077c17902fe3de206bc0ef01ad071e99f804d06b63e7c0e3904c892f0a24797448f851245da23fc13504b902660af83a90b3615c404c41878576056c0c341df866a077c00d44799f423c34138908488d74d9c013859c88cb1f1c14482712219116e138827d21e511567a58fe504e2440a219cb2316320fac590442b80ea314404884b2884f2a9454e84871541101e06a840381a20062170ca6516222c7c5628b0b05c22c820a8c0cf02a10e7e73c90b3073e42c21fecc37242618521fdcec31d9243241cc90ba878f0fd491343c581920034031806d095604220b0c15b057e05821d4c337015e00320e7c0650019058e0b185871de1061e0c381cf24990e9e5198a31092212ba1c5c1a901aa4d6490d43898c160e162a88eb086fb1c7c9a44371811e18ec2a243599fa231e413890ff053e0d621b1c54f0cf50d66943915d1daa15f429381691fa24ae48bd8d8d04e209f487f91191082096c916854508fe45bc068917508d6003410b81ff20e242b40de818113b9005e22387f12512005a079c1a501e60032016c339066e00b44fe4357828e3e921a9c6af06321b7a1a6c5752572182423c837f0cd2006a134c071015e0b3c961800d09a602cc13480c901b7011406d4343851244da196c21913b10bde05782f70f4502de33780b71f861e4c00c84b301aa003217bc33300ca4c8c006804501160062000c0010abd0b260008528858700041a142af8002494a153c0010f6d09d600085aa84db00042bd426980020a9a132c0010715098e000834c8133000404c4137800204da059c0010165093e0008e328487000492341ed800247f201cc001007106ae000911e834b00046054191800248fa0c1c001226904ee0008bfa827300043504135800218d2096c001276d04ae000849a81130004044412780024da2080c001108903c600092b4812f0004675407d800249ba02fc00107f90176000922880af000491d40338002490200fc001243d006e000870c801b00040964009825e0c2c24c80f0800b00043198d4a8003002400283b10001002600f8005001200345df8c1b17f1003600f8001000a30fc04b8057001a13c4277841f18390026002800900ae00340198c3f0036153c012810119c201f402f82690a1e4f2c02e81830f72207405e8d651ae6145c313407d89ea205c02b800d187e006c0808ce1000a009400487070a1e4f2c3da8781024e372c09a8cbf027e4ae4999829100fa04ac69e413589ea205c35241278036001401293cb0f6a1e043df8057001a30fc0808ce1024e376c09a8cc10d72377a09ac057001a338461f8ddb00121c1c09f92b926660a4403e8d3f0257020c3764127800a0e640004101800a007c0008097873230e200dc01f012e14f400d4097a516006a019c001000a13c427a803318122d641cc8bec806700141d78000803f007c00280330002025c1cc8dec812f00140008057001a0ebc1cc86d31bd100ce000800500660e6400f868500560012019c0050a96090a00fc00500020ec41d78bbb187e302200dc001000a0e641d784f109ea32945ac8c82800300140008df300e62fe45ba8005000237cc0398bf917760ef470e400180021c0c37a8057001a07b409a846b0036025c3aa801f024e1a6c1598ce100121c1c095882300660b44501810116220cac11782251589049e002836300ae00343aa81a5001213cc278859d0962182c20e8077259e151c2a58e3c803f00141b18057001a025c3aa81a519c201cc00484ef177e316c0d5801f0c4249442438b20812f002427784f3024e310409d8057001a1bd4381809708b204e405e869a827300242778138824f049c27784f30126064432380bf0dd64c2c7b38cc50dca32320c8c00506c61ce40498463012d006e0f6813508d637bc0028057001a1d546708c611bf635040158c3c800300040398057001a006c6708385000a017c2a08262803700040f6813508d61742000c1ed026a11ac02b800d00360e140008ce117e5006e00281ed026a11ac0c8801b04da017c0048ccf0f7220741278275195619d41324275800a333c3de87651b0e)) (q (ReplayFast.packedGroup 6 0x403f43ef990e142465a85af07dd05c60dd93ff02e110be00093ae879300048468e7503ba3e5a1aac5c50b920f9c299427580020f247cc8e7703c242b20f6c6d50db217140f6801180221d6458341ed8e4617241ba41db8a4216ea0ebc327097a0cd409a8d688383268c2668b2082e3000466c93b117a1059e0ac89fd0d8605c2093c39f07620e6473d4101820206ca065c431055902ce2189340804b01147db4001819600940dd80b30002049c0b3856d15c9059e19993c90e4e1a3413a41278aa2476c36787d1066613c2000c1d700ca0ce400080cb037649940ed81670166070409382250aea3b54134807483af000406581bb24ca076c0b380b3004a2b940e983332792049c03e41678166167406540b38002032c059806506aa032c059849d0aea4c6441a833902ce1dbc1348ed482cf032c059849d0aea4c640328339004a06ec2209255039e10bc07dc045036d02ce07d8001019602cc30584e50c12157c012413b881a11ea059c0b301f71d746e840b38002032c01281bb01f6495425880b30c1e499403881db03a606cc1748335003604ec90a83a90ce102ce00080cb037601d493285408003032c000875d0b3a059c06580b300021d740128349033b0ccc2af4167837600043ae80fb00e620aa000c0b30376032c01281d715ca0004093856880030ce407d81670fa24c8c49485750c36067417482e30001075e05980cb004a06ec6e8833900ca4c642f081ed007a15a417481d68adb1794882456986724c8c0ce807c84eb09d488244f189e24a02293d2df27a502ce06584d1019600940dd8dd1067202cc98c849d0ad20cf42ba8526816701942ce8127044a2f74274857501663b522b4c5e10e3a01cc30b4437864e0cd421b455f8aa213c42cd45419dee076a276c7010de61a6a1b7c4ed001602221a7c57324bd042e1c9810a837b01b40648053037d032e06592f3037a01cc0dd834f0eba03ec9a9434f819637420dec0cb037a4bca18bc31704c906f60de80cb037637442a0836e837b032c97981bb019637443ae80fb06664cbc01a8025266a1cac65c87ed017605a42a381bd069e21ec7b3925f048611ba2a3d3ab067a4ffc031800c86eb137c34b42eb8e3a0bac00d41d38b72074a1a8c03f09d60e04044847c845b158434e42298072016a0e0c4fd045a08a444541bd837a0dd40c0817b03823daa175c2c906f6199c23741d385d606ca0dec351037a074c7384437864e10dc2e2843102710b6e37782da897b0c9c06f825d1ad10bde36284bc830b01bc00640cb830a082427e81bb2646032c17b80fa8a831d7407d453d8bc2082427e83390b8a1c742e486c30a6710c400d42f7841e12120c2c20909fa06ec29e875d01f60bdc0dd853d0eba03ec2998339004a0194217822502a63b542928929036e33f402281cf242a3b7405d9293030914f69418533088914de50c91b114610a6605d9230830b3d9c0c282988a67009436786c303760cf429985c9041213f42d883390bc2006c218833903061272299c76b0a36032c032822507523b52027c04f099a20ca294c20909fa0ce400d8225086215f476a450f841213f419c85e10b92143c11045278882073a287c01b01e210c476a448d891a19ac1bf44658f8e11943748ff485f31484299425784ae0be435b837e89f7022495644bd8da2006a235ca251e8d110e7218e47074639121bcc2c906f110de19386cf08fe35a2218c66d0cd20dfa217c20909fa0ce40d482e9037d10b635f801a84c71c6c10484fd0d16098c29043718e1e1c445c743598d161a4400d43519f22070472e434f885a39640e08f8e869b0ba4193433d85d20c760228cf0862f0ba400642f38d861b3c00d40259b5e009216bc3390726073a153ce950019092637b87090c2508e67aa917108863cc211bcb7b135e26da10cd05f20ba0e6483041d9a4423aba0eac57d11f906fe1c9800c821703440064025821601cc293802500ca127411286f3069e4a0a012c1d5037e149c10c810b007a06ec01286150ede15d42b181d7a4aa06da012c1d5004a075c11c8237222611ac50c41d783aa4a0c93f834f171e1bc4393803517264ddc41d81d683ab149c0dd81d9093a07520ecc5690215075e0128ff303b23f320dfc025037e0bca0eac06503a907462f08bdd09d20ce4035849f054e03441ec808725720bd43778618821700940e8855f021635ac30585411ca24d9c0eb8e4f030a0cf450c41d7804a35ac0e8855f097a16c4293810b0c16150461b8e5300d60ce424e82c31cc2394405e8e3f050e14f4324410b804a35ac61b802503a2157c0eb83f5021612f20eac3170449074693e8526821748847e340258a4e06ec0858065004a127411281278196094a012c527021607540e881bd004a41c40e98ea90a52153c10c8065007a0ce4274812b01123cd48b78127086205fc1ac9118821707540e880250a4e08240dd917b0302042c3e7903100ca089407d867304921d9c404831c849309245d8915c821707540e881bd004a41c429381d31d5206ec10c821722f6150c0c0803d067201ac27480770256022479a916f024e456402d80dd01920b5c08587e10c4613ea093c4310a1e0d6413e9118804b149c03585470b62157c2f08025093e0d442a88609069a489408e8126869b182c2a8849f0bc216c419c806b06990d46012807306a1) (q (ReplayFast.packedGroup 6 0x4acc37886f706a10cc653a8a53006e2a2a077c0470721015e1ad80ef00ad0c8e029801885df168424c42e98b760b54290428d966e0a32170ca9914a62a7c3e58a8085b72a6c550848915490b1e16082c7164902de19b80b6848b022420d422387520f0496c41c784ba13720e2c3a9008e00620d8ca8b13ae294c550818714e903c64fe80f0824329b40908a6a83171c14001881709dd04161b4800a804b17c41204011804a36a4012810500e606c461b801108f610bc0e28223190e062a0e2c42f186e1c7430c85df031750cc0e24011820a06c498c80730e3a00440e3861905b63fa40c541c5800209140e28f9b07323e72122d0490732412a085c10b0031071e08280252802182c00880011a06088c6439433038d088e0128551020a004403583ef102d071e85090a50732428a0c5c001208e06ec83a89ef0316350c50a41b1820a01cc0088025037632840d8849c820b0094008807f0b6205c403581bb0e3a17240e380250b921c74122801100fe16c49b381bb04461814038810505c21abc294833085c31c742d893570a1e1b040868b50820b004403f80250e3a088c03886050b9216c49b3806b03761274289813909be10c40828a4907910916012801100fe16c40b8806b03761c742e48245038f182c0e34245800200440128c3721421c7473b807f05de088e01285b10376088c17041c78c06091424e8513038e0ba2177c3f524420bae1d290a2821b01ac064810c84870c1c4d0423f88320a8a082d3ff020907b619b83d90032003404582b083bf034c24541d7801e1d6201fcad9085500460eb803f0022009436a880b00e615720ebc0250daa004401f81d70aba202a0ebc025186e004401f800107ea07b20e9c5c90b8a0bac121813b06fd0676121925f06fd04ee3358580816b02d409d41678bc23fa2027c4db0032022425c401183760044039916307fa01b41d4803f00e60b6c01280010daa1c7436c8619012e1c242a2819108223ecc2338a2a8023009400081bb0022176c2f0860515b201d41fe854700860672008c1bb004a004456c8c5102e200041fe8075039e170c03185470eb20672008c0250b9200940b8860d186e01c41fa86c3003600042e286d90a5200442188167004a00fc0b883f507ee01c42e281d30db21b5461b860d0002075c92b8319064602f415784671f662c6c5bd804f136d075e52482d30b29074e0dd81890366041418c841103a5071e26f81de83573e7c85990cf1e16424c3be80579f3e40340ba9092807f015c01f80250c0618240dd86c3047e458c0d581c70eba075a0e3c0250db230dc3058001082650cc133419d824e071a02bc0250c16139401f85910c0615442e286d90d86152c9f38057028212b40e38c871241037e19a800c807f0094304819d004a00fc026860901be03fc909800b0abd037e0dd803f047e009430191630aa237dc06f8436847f0094650853d2572127201fc0250c161394304855e804b009401f861483bb01ac29086dc839701e466341c9803e022423141198d0608fc0e581dd1f2504160a080bb001a0994022840281af011c0698396807f00fc3eb81c8807f04140dd926500023e9c643811901ae00fc4c281c881af041401283830ede06ec08c9265000207245578f9d073a035a082c119020a00fc0e485df130907261c1802505dd04160e481050766321c1c187230232009400092132176185c1cc87a121910ece0828025000243520e4c509102d04160e483830e4606ec08c9265004a185c3b78aaf000206ec06b8e6907660e74828904b020a4c3a1c1d2130705126e05d822887070e0c08c81bb24ca06dc00080250a7606f402dc05b007e0fea1c1d2550376046401e83831252178424e85750ac50c261c98019003e02fa08cc02503762b64932903d04ea0c24391876f0232185a184c1bb004a499481e84e515b231440e782e9a4aa0b8677b8074804b01cc012429994322e5c51841bf943208d4518402585c20a6401281bf0cca1c8c0dd903d240a158434b42e18532009439181bb1b5e0b8401e93010d02184a170c275053200940df872303764c0430985db151a4b0a14cc0250b260a6403981bb240a40f214cc1bf004a1c8c30381ab0b26164419b81410b720dfc09a92c2837f01cc0df829905c108861108e0685c3009439181bb02ae16ec3094299837649940dfc1bf207908465018a19056a283a0e9c001140628645188a2913de0c2410841bf8282009439181bb0a0a09d476a849d037e184c14c8118837f009439181410a0a3b5424e81bb04ea074c124807107ea48841fb80010c0e484c2c9805d00fa006c26f84f31972126c17481bf000206ec19392d102062aac2708fb305c20b045ae42e9940609fc3f741bf85d206bc0df4445945a28ac2418a3083a7490c92581d2849300045e88d2703c2318a110c3ab23dd06de0008cd91a4e072463141b58682118a012c1bb02a60092080c045036e06d406885e109d10096038807307ee09d481e8025066a0ba400681010e5602ec92b4101801a02ec1d492151dba126c506809a804b01cc81e827500e206ec01293db049211140804025a4aa00940d98339044213fc00644bd89c2119a0e8c71d0db906c60e881b088f7000466c81c518c510be0008f9f038a41321f7c06d190e14241f78351196901fe000842f00fe07740e58f8480ff) (ReplayFast.packedGroup 6 0x4498c849d033e13a496f808d003e154c23184e30e8904d6037804f066e00446288ad9026a172c0e79333249d04d60278ad900de12bc15883370aea314405a406f84a204d40278337002201bc02a814307b205aa09ac251030a1c8c0ed81430a0a013c3328337026a4c040b6815e826b1c8c0a185050022181c2c9801b026a0dfc2dc847684a300440a1804f030a1c8c0ed86170c2a164c22e825506c106160a1804f066e02bc145818505ae09440e980d500310b5e057833703a6022c5878154830b0a2c02780af03b60cdc0088185051601cc0ed828b009e02bc19b82d700210616105818505ca0bb40ff42d78402050c03881d309a60114064912c8517013c0ed814300220d84007808b04a20b5c1d4806d0c2a004494592552671086610c8e85261a39f210cc21921660ef486a4219876e0ec485d420b84020b8c103416b82d600320edc5cd0021074631d85fb249105ae0458474809f013c65c81db02d629220bcca3f142228720b5c1db041616442c9817903b6082c0b585930b2200442e6871d078e013c65c81d100aa01cc03681550c4a0d6c3848219051507460ed820b0022173438e83c72426164c2c8804f132a139c1ad860700e20e0494581d1040248840d38309182e1b5c3a2420b8022173438e804f19724c0430985db0bba227417c813d08220a2a0edc20b00220b8402a81db009e01cc31287090661082e0ed85910b26082c0bcc339106a17840bc854a8417076c0b582e103b6013c10543818a96148460b420b8022484c2c885cd0e3a0f1c039835b0282082a170c1db00221734909928b05c10d6e2e6871d0c4a12bc2ed85210d35076e00885cd22ca00442e693db009e1e5c38e86132446479498083c719721f5c0e882fb03b64ddc1f28f670a6d076e3cb889d0822076c0aa836b0ac24ddc3a485b3051e2e1a0e8c5cd0dc20742105c53109fa460c10543318a760cc21aac1df00190d46045800c8433015c3a982bb11ce0c22105c21907f6082c8119029075e4082198c06d061105e600881a1263105d64fe817502f2318a189cd27077a2f42177c1a706110ba61ad89fc85c3013c00882011d260f343a442b5808601d20c3c22f030d0a6e03584b2851721bc43982b510f109a6501898114620a2c50c41db95f2425a0c5cba500bf3cc47e6827121f5013e0088aa703b60a6c0ed8011154e4cd402f82d30d26164c0c59213002201542e6871d078e2a9c039806d0c4a013c4c284fd110e09a448e418b83b6004455382d30b9a265418d933500be4ae405d928b093a080416f802d0315076e00885cd154e017c16981db266a24c2016c02d1461013e384804e854f0e0423e429b85a601ac27386932595017e38e80110b9a0f1c553805f00e601b402c805522ca18948e29213102e1c242ed85dd05a60a5c05e81dd0d26164c2a2831b009e005429c80e680bf00442e689950176017c10382032616074437f91e5238a1aa435592b90aae01c41bf849d054d017e00885cd132a1c7455382b305f60b4c2828ed5093a0a6c1f281db0d26164c34684e70c0e1b6c02f84bb13fa206c161ca1915be056c59e41db8e3a141430985db03b50a6e008831b0b9a265491183610c4a4a2c00789d904010a36579815b169506e602281b884db117c044858884d308bc1fd41b5836a119a106c6d500d5074e038800c8363123400d418b89ce01f2030c4b324290046030801113ad04060498312816b11040e7816c80c31c740e98061027e4fbc0b393330aea4ae498c806506aa0ea430b810104d24952030c0b500c2074c008933506a2062a05ac49d002202d465c81b10e02478c19841b183a6018405a8351102e499400881b1098a495429d871d05de0b6c21384ef071e02c41a286f90aa602fc226873a8363074c03080b506a24994008860b25c6015c2b88b3704da4f9a05ac1d300c214ec258921324ca00441a880b50e02177410a845d0aa60e0a05ac1d300c20d4440b93350176495429d9213093a499438e80110362185c0398071001a134c0ef899f0a76495438e88170362185c1f282db084e13bc1c780b50df2154c00c873b01aa12ec17041b1a4aa14ec38e860b0aa20e3c1464061893a00440af875d00c20cc44fe86ff066a1c240e9875d266a499438e8011056602f434980030362185c36e873b07ca0c9c25d905509c205cc53b8ca7087e30420d8c60b186e04e689984e480c3074c3ae815f266a12742c1801100c208540d840618eba057c24e80110662074c2c885930eba1a3409c805f00d60834030832683a71c7400881d3027e4fbc0b387d30c32184c1fa80730b92171461b82c30afe0ba41c78399003609b4356829a873304fc37c8431012d0e3e21384ef0df2123214dc29b13490ba626f880a83a7054c38e8011082202ec05e82e9266a1e3416d8427159e227c1cc86190c26074c1fa85c5186e11bc3828007001604ec9a78035074a0e3c68743998e021f5c27741d38e3a184c0e98c370f310ba60af849d0e3a004405e81530f1a0ba43098399186e1c144fe80070016202c5418a770da60eec21e8c4685d3176c2ee821505d10e6638e80110c2617242e2889f072f137c1ba86bb00350e4616282c7152d0e0e00880bd10264cd47d98427216a3e8478690e50512066a1adccff02e631aa173c2e704b50d4629d80670a12321c1fa85c3196a))))) (q (q (q (ReplayFast.packedGroup 6 0x133e38d8a9506e9094695d873504a10d3e1a790db250113361cf8b06898f2ad423341c186020702261c4c316f2131c4db44c38986133c4dd42eb9cee0bac85044c98e4a0dd2262d2bb0e66087225fcb5d16fa26dc574830b19ed10a619d85b721b210a485a44959b8e0fb47a841c196462c4459081c109290c065858b110602268a134d07704d1128e31584a3046d10c6218837287b73fa41ed44b9962646c45974251a57615fc539825085d32c1414382e887cf14641f3863c889b113498890d0889b41e473c83ad1cf90bf62269294849b093421a809b239909be17e89ac849b0934658826e882b06745c34373a31a0b4a09dc3730275075e20a92ad03ae2082078c0f10a310eee4b083ba84df09bc53040f781ee0032257c4af15d112c6028854d0a8646ba257cb7d16ba26dc2eb8fc8895312fc596449da5aa48d4169447d816211f4378849c8947130c26789c8893b1be438081b0891713242618b3487a7023486943bf84b62f6415743bd8c9a1aec1648518876f0e8c2338b1116462c8425d83ed06550e8e231922d02c509be1378a6684bb1be438087050361022e045825c848f2c8c58d8b2116220fb4123438796fa2dec5ae856b136d0d562d783d306a9093612683b71fd60a1c77942c7874a0ef48e342c5858e20520bcc27d070d013e0278178857f3b2c1d18eb885730ae42458b25057e297a15bc2c5056e2d321ddc3d300190d1e20f92ad068d0ee61df83b907760ef48a443b99d360ee474b43bfa25244941df8e8e89331dc48fc4497810e09720cec0b10362067438087e515c512367b3909688f727544e889cf0952274a142c47b05090a6681d829888ef02c4601925f1da903fe07f806b0a910ae64f289d10572273a1c8ca35141e0ae450142c7858e0e445314439a3da10e423b90ae89170b1415b8a7c87af3cac893914d005643d214ec5d702b617f41eb829c88f71f047e6827b1fe90d961b28fba88ef09fc7cc42859f7e4454142914688df021c12f4439a3da4232138d1071eb609c47f7433b9eaa18a421c833a88db3cf47a984291eb511ae11c915488bb2d8c2c28b60889f2dec5be8b5d089e2daa0c6cb1f16222b14591818d16310ac615881ec876f0a1456e424d892e3f2a0a7c84b029e09348d483b71d6d113e1f5832a8703034c07741cd951e0cac5584119839a0462158c00f0562003214ac3c90aee0e020b1c29502c509ae1358fce81fb03f4006439d87ba12442f18960861b29543af839d0d6908c6000823082cf004408881670a19095e18690ce81a3034412b4017983e34b400b8cfa8887002c1fac0f9001907960f28b2486a30cdc043939a846313f443582311169021e043835083031aec3b6417b8ff206040bd8ee88743033c221422f845e16b2066d11d019a0fd41d08e908887135c084443f93ae2a942c28aa2886f3cac7e0827121e9105e221846b07560ef479c42b18562035463340df944218c4045c08b010e037c12d4289882e3e5c7818289213d10d65928a030b0a2c8a217c2e90cea3a0a1e3c283078d10ae2158e790bfe42da215c42b07720eec742442ba1d20ef474042e3a07a0b8c13a43c784e241fa075c3c701d508be117823b04622b0a116d28b045a055220cc4a308cd08fe11f84648427059c99181108123084c04844178a2a3bac13f8f1484df09bc1428fae845f2c5c1178ac887ef0fdc7d2441386ee0dec2f3858e868742cc7cf90d706863c2a201c1e5111d02de05b814304810b7e1ee83db2766048c16f43fd8416097a1acc5b90b6a0d621fbcf11051243b2080c1010b3d0676993819c87eb447474743ef8d4606040b9902e87d30d6c34e43e187760caa1ecc3370a650f362d3819b224e19d489543c7878e4dbc74243c9841e14621e3c3a3075639e21d9d2bb254a08721d8c5250a3a16621d7c01b0a1a10d21d3d1a31eba111c8ef439f8e7a27ca1ccc3e5074d0e5e5be8a2b04762d72186cf0b1f3e435c841843f06190e3e231846709aa10721c5c9b513790e0e41a80c287031c6c1cb435b8aa21664292910485f30be485c4331866242921a9c00114a62b344eb41e583ca19dc84d8675213d0cf626c83e0844b121411243319cfa3c2c07190b32106435c00b8f0a85f3402c0bb8f9a828b146c0a242eda7de05a4032816e847f107c11f426b85da0a0c1358f1c85db43f41388f3285d342f486583a51d0d0b9e861898921690076141801c831b0fa40c642e181fe1dca0b2c06b02c90b5e0008f288047000451d40178046005a145c00109f109569f6850283cf14b40f34251906a113a0bac17505d108ce31c82e680d301a41c541cf8672073a10ac72106a507860f8833c81e30564078418d846606320edc0111c6d0616046841682d73c0c8478f970686427a0b3c0010429049e093839f21820e9473e413585060a14796409980023bac78981e11c8101be7838f9b04e24202027c46d167e0afc5b34041808201140c84011a66a013c03792c3002202642e69165009e02bc03781350132146c03980110b9a013c05792a900de013c25785668197032c09f82a8813300442e6804f015e0264037833727b6479415881670e3a006a09ac5270b3502660278011026a182c303860f00e249541d4816b266602642ab8201094206e20b5c1350a76013c03883a901920fd4057833709a603bc303860b2426) (ReplayFast.packedGroup 6 0xb3c1658cb3013a026c7b387f903c621242c283ed10362d8a105c407075102a60b993e9083e004405482d119660c840edc277013902a601d844901764fa400882d3024e16ec8e480a90da232cc4058183095a482c28e81db07f2064c114803e83b72bd4033839d07760f8a0c9c1bb00220fe424a8a1b0022143411782cc82e700ec05d801102e60cdc15082f72416147c1e081cf15ea262a0b9c0bb002225fc0e7817306660d2457a8319077d05ce05d897f039e05a401d844927d2004416981270b76003457a81d300da027c36c86d1055e125410582e302ce0b3206ac1691daa0bb40e7852501f500ee9f4803b053901862068c030966006490a80d5008a09448fb403b850e484c1b593e908c2107c0088cb300c20ccc10a82cb0642492404e82770812103491b817302f610d40c984b30032485401d8c37039733f4532417b820200040bd89d6813b119421a91df1eba3fc4884869f00f220b49468cb680c30a1c909836b27d2118405d82d3024e0a4404e840b081a300c3378061004a09040e7813f231200641798b5501aa0c9a030c14304be0b94030409d9966484c1b593e908c2107c00882a70396076c21a809b23be3d747f8809d2211076e153801108ca1fe416e81e3052a0a020e5d21306d60044072809b1ece2a140ed81e30cea21245b1823b020105ce07282b1086a3d8c7fb903f221e439c8f0854d02e6072a158ca8503b6040433a817b146906360c6810081873b542bc80c305d909de04d8277084d045e08b8294854f050c14a8bee853b482c2ad86e2852b103c2388018850f4fa4905855b0aaa472453f427f80da00e40854121886a026c8a1405f8242109c02f41e39ece04565c78585172101ee03d81e3196d03962ce8271086a4772070c2d30c7e0044070811502860a7c150829500ca01c4033806d14463c348678e7f01ca0e2a08ac0110b3a2e9402f86d504fe2e3a070c59d086a2c9459c8a09134e2c547ae80e10229096e239825a85030a041434295866e0ac2140c48705010a1e1e58b8c850326e42608b8084ff278c23c406f8ab24a14369865508f201bc3178f5484cf42cc13390ce84fb003c20682a683e707cc589832b165d09ee78283c71f31025e04b847e8243298c09091b114d909e6187830312f909de000810084cf10f4785425d9cea42441d2908e849f07f4020c041094903c632686bb0d8e03c2124c3ef20e907e60fc8a38844b4c7c09a40d1906a089200ac01501a104ee2f3813a82e305c412440838286020a085c3350215091e00a836e83bb1c6c0ee424386660692115c135144e3eaa10ec30513a5085e1878e65060626aa106c97b139e0c1c4ff41fb9cca2c241218a6283e7122c2548b2e826b04d40f981fb05023bc20fdc27b04f23be209ac365026a3f141438eee83f31bc412e41f384fa09dc13f8f3683db0ca41ec41e783ce27844bc8ef4825304a4384921883cf3cc42478fcc83b721347b241d7823a077c1ee41b1a50e08740b440ab87be3e1c1ed40138566004c2a88eb1017a02ec945859d24660d3c34982cf0ade1544297850d1ed23ecc2c185bf0156119c36c81b0815728ac5ae8b7d16ee2d0c57487170cba02ac14e41b199660eda0c6c46502f63d9a0aec2d510f5056e21882d2824f0cdc6664051896201447ee853f1fb1030e9f78169042e022425a4097866a0962015d0b91e2243b4015908680872df42c28b7e8027171c2e782b30362004c38d8aa7017a0a5c167820f00861b5436986bb0ca2098c035835f012e3da41e482bd0bce075c2838247070e0fe424a833b219d010e1ba84fd106a030c43d88cf11ce056c2d14013841a1c2437d86f30e0206c42e385cf0566010c0fc81f303f601ac553805900aa01cc036937f05a602f41b08013045607b426d813303823fa40b18485092a193420a84548087083438486f3036216fc021886d2642049c9bf87c50a0e0df4659818d07ca01c45ec86d302ba04dc15184be824f21b437985cf106a17a4283806506fa32cc36c815505a607f4601819f049d010e10685c703b62a9c7b481e700ea010c09341e7841a1c040d881db154e3fa42e780bd26ee3da41b9814301761c241fc807103a60f442f384d909a603240f341db8b8e17ac2f483f903b5093e38085cf0da638e426d83e683cf05b410687090e02093c0f38372849f138c12784a30b6e1332106c20d10da1c7c2e385cf0b7e0acc990937f0a0e32cc1f280710da61b0413380bd1f6614a425742678a523da2106c1b10b8e2a9c10680bd01760a54248849504ce50cc15a42678376099c09386d303f20d0a14ac5bf07ca0fe4039807107c60a540e9835523e213f40358935121e217417d8cf6852b0acc19c833713fa001c0168bd107c20b0a106caa7070602ec7b4833900ca4c8c0e784d303e613141fc8c50836306c417485c70b9e1c6c3e28f0f099d06c617484ad03621c242e385cf1016083414a42e98b8e173c01a83950e3e02f41be937f0f8a0f540398b5905d10e5655381b1176243e41ea91890bd6104c05b82d2836302f401a85c70b9e10bc0d8804d03f207ec02a806d001601ac00c801306de0e5423e8412836313940d8844c885f0fe403983cf05d32c1c1738b050db21b4c0d8842f05d634b41748649000d06c636c806b03610ef65f581fc85931b1c1de41b18d821b340d882c906f5)) (q (ReplayFast.packedGroup 6 0xc9a047c66127b101de00a80770ca21a7203bc11d002a00cc20f801100ee023c054813f0a6a0e0c0a4886f04461b542ec40a9802231441fc81e12576047c08d83550db21b3c36185c70b9e07b452480cc80ef047c08e811b002a00cc20f8011011a101c26983270376080402080450e66006403b87ef01d6105c3a4817f02f1023e0088327080e0aac36a838302921764437408d870606fa02fc9ef130228cc51880a913ad005601980bd002a4c2c231805f011a023c05d81cf261604f4945926924fe0342047c0bb011a073c02f80bd00660054985813d02a64a2c55384630022049c00681d315ea12cc24a808f1ed20cc2046c015027a02f4019930b08c6023400c804500be054c5f5820281a302ec093800d03a612cc285809f011e1bc41b9405f802a055428e928b1782054c985805f017600cc5538127001a074c358405f802a055428f8153251600cc05e930b08c604f408e811f01a6023420e8061154e014602882d2802b00cc00880150026081c02f80110066005400980bb040203440e7801100260c6c36b94210e89034600a80110066004c1008995017a047408f8045003202244cc405f996600cc00880150026080402f803303b201d202fc0bd0066118c00a801100260804233805f017601c40e98709000e508c1fc83e3006a0c4a02fc2010942129c04680da80a302f4019846308ce02ec093800d094e1b44028401580be49e400a405f80be004400a9233083e045465980d0822b050411881490daa1d32068c01506660d2402f82cb01a21b5401986d7029d034605d80bd0066004403881d309a6101c06a89990a22193432986bf01a202241e9841d062e0fe40ce84d90b79017e00a9279017a00cc23386d90176005405e82cb002248cc168803308c648b4008831901aa05ec21a81ca802b32cc00a405188c6049c2dd8d1d0009005605e803300220054028859d059e1a4c95c83a302ce017c0b8824b1a05017e00880510b3a0b3c05e80330d26118c91692b902ce00541d180bb00be074c57a84330661017e0358033080e0f4c0fd82ea80a3005405d80bd0566004408b8337059e014402f81cf03a62bd4088811509761b4c13a906c822b00cc226405f802a01ac08b80bd01760b3c02882b30022047420380d318a201e41f2844b0da6127413a8427022a059c14f805f031607ea08ac11521c101e619b803308be01841364051866e01ac019841f0022118c0288061054e058c21a809b1eba45cc76d91091fe201e43b44117802a0b4c05e82b300660044541865103aa059c1db4015817602f40198011002a167419382cf0d261a3419a899908ce0bdc916821b04a613742918406802b02ec05e8033083e004400a8337059e0c9c28881170dae076c0e781d3022208620edc011080e0b94113802503b5045e05d8015064e00cc05e8999022e0cdc00884670c9a085c0e781d30222113210bc3370066047420383c104da089c0124015817a00cc2888014822f0cd408b4015817602f4019832705a60cd44cc8a830e36194410785bb022e48b433186610aca1074002801500e2076603381d88287050c15f82c70756462a10ac327066a0c5a105c6f10df24dcc22c86dc837f052443d418f84422aa208ac115037d050e90682c71dc904c6504897b140e04c455c409d842e07ea01dc4e10b8100ce1b5809d007600cc02a920b0a4601ee1c98142806700449f4803b2426027410a8c3700f6115c252818f006501ee00892130d3a30dc03680bf04160494057803d05da482c208851f00f6125c0bd42158d3a04fc11884110805082e05f8393038b04fc1188411051221ba04ed20b0a4600ec04e8ad900ea05360318143894a02fa025c14300950276905851f0a360dac61b8011242600ec9f4814d038a1a7405f80ad016211041fe84111966107c04e414d80e2482c291851f0a360dac61b8011242600ec9f482150146053412f820b144d0536659801127d200ec9098c3706d6482c28d851f00e2085422b80b9029a4b44156414d80224fa401d9213186e0dac905851b0a3e01c410a845708a21a7476a8411029a3d9c9689294829b3b7415c814c842b1a7405f8125015e110424b841102f610d467e89ce838b115c9f48c37040226540c780408287020c0a181c5008e4e6419a819081974b643ab80ca836f292429b409d9ece027201fc14102861374035403ba7d200ec05d9213007e01b40398059186e482c09693b906d614742918929037a0c8c38293fb000606dc13e8426807f00ec052803f028613842c6403f842a00ec052920b0a461634224803e842b00ec90980bb27d2482c29180c92856074a01dc0bd0075045608a823508b9079e0b182f503f502a62eb828a80f710d416b89ce80770dac03d8011242600ec22493e9083e02a416582d1241630dc28f8cb30e42096c04e86dd02c61be494a809a815301ec909803b089202ec9f4849d024e1354659920b186e146c28e851f06f607740088215045209d421381e7086a02a210ac06b0022081c0ff876d04fe474416f8495049907768e481dc82e701ac10381ff04fe509203dc36b00f502a68ea91df1eba20e47f8407b8022484c01d844901764fa420f80a908d24a5491a8501068a1bc437c8705006a0de457a897f020210d486e8fa5210e01ec78840a985f600ec25d82b327d2107c00881730152) (ReplayFast.packedGroup 6 0x16e06a8c2a804300cc002806d004601ac008802108ea004c0ff930b03921bdc37f86dc804302ec05e8005009a00cc02d932f0041016e0088005080a0d4c039803300b5026e54489b080972c9421a8b01163a280c562809b009501a67828f9921420d8c83f404b86e20582011c0050022008c02580a3255602cc0f7847505da01a2059c04b000a02e4011841f117201b40088327066a04ac0b7827f02ce14ac2918599037d012e01188b90095027600881ab08220e62025c033013a1444025409d804600140268033002201540fa81ef001601b4176830900d314ac061405186f6104c292852b03bd012e011803f800a00cc05f811b015a00fc024c073003213ac01e82ed02ce0fea023c07306f6104c29584ea804702f40118aa7000a01b4019804d03ea002c0f7840500aa004416980470d1a1a4c0e4846700321b1417b852b0a46235c2f64047800a0b4c036865100a101061f58a30804700140268033017a02ec0a98021801608a200acb2116222c7c53289a30982008a002c015000a01ac010800500d600540238041066e0ea41848045077a080a020c015000a0d2c0238015000a01ac02480b1017e01040258453252a0d1438282c8809700440198015000a011c02480b1017e028c03584a50d0e01045f58f43009601a486d83850d3901a6035859d1492032c659851902760fe2020c06900d64c2c2298205252a1c14020406984160bf43714049813a194404e800500d60054034804917d6011c60b824e813b0014035801500d2129405180b900922fac0238a49013a288422c819703fa038c2d881b90082359c37b81750a0e3d9a04eca490022167403584a5014606ec019841f009610d459283cd2285012e112804b1f5501a600a8069017e02b401980110ca203c2034c00500d6005405f839300922fac023801100ea07f41f281a31966036a024c047002a0014035803300220124116930b02aa292428f80690406038c0208f6919fd01a605f8463015a107420c87488093011c0028206808f00140358069008e0cdc0244047802a00141a5801500d202c405f86871e86011c002806b0066059c04e8453252a14043358a490296097204ec06901623d0c0b380150d0e011c9978005002208ac03a809721b60e2434e40978b3a0792034c04719664cbc00a800500d6027405783a9017e101c034855919b602ca034c06b0752101c1a5833706120114008809700fe01a204ec015000a0d2c0238cb3265e0054002806b0066004404e80d101c605a408886510b3a2924208848c81a300440198015000a011c04e8cb3265e01ac071811108720fa42ce8a490241027699780bf023602b40688463036a48b417a809d01e31a74063838e81a302b408d932f14421944030d2af0139011e00280150696011a024c0612469011e002806b0092005405780bf07520cdc18480470066034422c874481a300140358049002a0ea42038337061201140a981190066004404b859d087e0b1453d4097866e4b0c34e80c708dd01a60688427050901260a98015000a0d2c00a8033012e012405880bf08b2114c2808a4907710126002806b009201a4071c33900821012034c097009211640198011022210aa024c00500ea025c0358015017e0e4c65983e5002201243f3806907660fe2024c1690ca209d42138048812f0054002806b012e1a1c058822b017e129413a80f1139e05d40064097802a00140358033002209d407180b901461294078800d0dee1c2419a8175012e11ea078c005002a01ac0198407008e08940fd818e81c702fc1d1846708c6046c05689cf14be298c537922d0682079c15d823b2119036e52480db026a4fe409a859d00d62b4c4e580f10821036e2ce8b25086a426c7958e99222e04c4071898704762682065c59d086a0db2059c0b30bca032a068c59d086a07ec06890ab00020b1204ec59d1492034421b8ad3013a10fa068c59d086a07ec88b40498fa216742088298800b32cc002402182460532002c0150022008400281f70092048c03180bf094a14ac09f80c38a4602a62cc808f882221ea03bc2a9055a15f40b64049804200140f88077002a00cc00883a900ea0bb455381f707520124382800302ea171c36a85cf27b20fe42ce8f67149238d409d81f90ba62c92024c1910a2100160108077002a01241d480150042012455380048093048c03180bf132a1292002c0330022001419c8f6901a100160108077002a00cc0c89215002201d41fc83e505f6266402480cd01861674208930b0152119c20c83d10da20012024d3d90ca21c6c4cc8701051e0012010c08f00ee008419b80af03a60122010c07700660044024807100421b640a2839b07f21b542888ed50f9e131c05c8215038d012603b801500ea2b6403180bf094a020c0a084dc804301dc00a8033002201c4010865109da1a7460b81c9007e031c0e98191242a0e4c2318cb5083a0e341fc402180ee0054019801107f2008441a81cf080a1f3c1c980490361008600880710222034490a859d02d2044452490972136401c7b381e300420a32068c313000d03367b381b680ef32cc08e8077027a0054019801102aa054c5f5851d0a3e07a462883f903be4aec9348223045a1204054ca490e9101de03b808f802a22e203bc11f0236005400880770b3a02fc04785990a46154420380410402))) (q (q (ReplayFast.packedGroup 6 0x408d88b900420182000c69d0102000421f8a5d0572450a040c289012d01a60388009000a004407480cd0162436c90a80d108ee4ddc1a280bf01021044333841b048601ec1c18068819b00141b4800900e200140d280bf015e02b4074807307ca0334035876d069607f418480e3033e069ca23855907e21e5c07240cd800a06940778aa7000a069405f80af015a008491884b502d2193c36a820f057a265410082ef06fd008617d80210dae3b54365850708220332077c0bf015e02b400280110d3a038c9499257062a1bcc12c84b502d210440c68f41140a10d41d340e38d3a02fc05781bb000a0044524816b01ce3da4071830881d301c409e80e101624ddc1a2866700f5039600880b71492070a071c19f080903860388009027a0c240028d5100e600440d2822d02aa4c2c5f580bf0a3e02bc27d82a301c20d2c101819f016d03869858071000a06946a882a3001202fc057822d002207a42028aa7016d036e54c898f1546145c54540d98d7a0172065c59d0d12154c34782530859031610880ca801300141b48005002203140398071017a02ec0e980090b3a499491980c710461a4c04580d702023ecc46a8a69080e0c9c06c40098176074c0388073018a002493c815305a20b2c05e8005002225fc070843f14ca036c3fc86d70e590386165897f02a60b4405d80bd000200ac01086d506323b5481e821f04c9036e21f8a6505b60f0a004c1530011035e008823102ce101c06a402b80563ecc0214009817602f415980050022035c03584d3080e2d4400480d5053e208c06c843f04d6299206cc275063a01fa004c1670492002206bc005069a0c9c03c840701b2002417f88ce81a34f940c2834481973d2482940c5800a0044009807300e202f405d8995001a101c062859d24664a2c06383b10d26208c100807b03720a8c95c87cf01ae0e5c07540c5954e01c4008801300e6265405d800d0196080402280190112021c3b6840709a602f400280c507e61c7c07789a90d8a1b5c2b282a301d60e7c0d0852909920cb40ad40c58022004c039899500e202ec00680cb0eda080402280190112021c26980bd05660f9400280d101b61b5c21480c481b70f94151810103e5034620382fb017a0044009800501a21b5c35f80db06b2098c0dc40db893a02ec05e82b3000a004406d8043170e0f0c25c40db802203a419d92dd01ca17d426580e081a30a8c1cb40cb8022004c039899500e202ec00684d302aa147c03d8aa7261602f415181550a3a146c008801300e60f9400280cb07e603bc07580d10ec6050c0ee804281a305540028011073e101441180430285032e00882b3000a0e5c062cb7b046e031204dc30101360c2c13740c586562d72012d23503a20092059c11301d602cc20b404f8b3a0cdc1998043009e35b2061c029075d02de2ce8043009e0e7c84d40b3888e0e7a055c981138216144df40a98a56148c2cc40a3827e028a052c337149233fa021c0431455028e09e841110d502369768367207a147477b407b800a134c12240798022084a034c00509a6036443b405f80022dfc5be8b1b0b0a0d5a004ca03143226045158009145d016e5ae8b7b16fe2df40628b6a807b083413c821d12ed00ee26e82f08053262c12940218a3600a2002c005014a0084008803b00a613d4295813f0a4604f4054403b800a008401d40338fce1312010c005014a00cc00880bb0042016400983a102ca0c7c4ca80c906ba009c95184010331009e008801300e2074c1fc802726164a2c09340278e120804005873307c600d469383ab1a1d008605d8005014a0374019801100420134036802700d603240de81cf0666001c005849302224c2c00b4027809a0b842214021800a02940198011004e00842ce86930979009e93d80048043001400880a5083e1384046858c800b00cc008800500420cdc057803900da00f42ce8027027a006498581c8807b02bc19b82cf05b20c22013c00500da008405783370072009c659803c804f0cdc184813f004d00f6019800500e6008403683a9018202bc19b8039009a107c00880bd059e0b2c01e813f053e0a942698019021601e413e81c901124cac01f80130266266436486bd03fe385c00d403f802a0c9c5a8826b04f6000421f403d85960acc03683a900e602bc19b801104d2295424a87cf1ed202dc0a4805109a604ca013c29106a2104427b8018804726fc1f689bc8043001402680330022008c035806d00421674013805508ea12941c980bf0d264a2c1238462804f001403980110042167404f8023004e4ae40358167007a028c25280b909d600e409484951a2900f601e8023002200842ce802706b600fa01ec02124ca00140268033017a002c24d4021800a008c0358021007a015403d403d800a01b4011806b00be00f4085839300b5017e011800500420d2c03582ed02ce017c25280b902a600e420883351396340a02fc40505da008c010834b002200fc9978cb30822017a010c00500e601b4011806b009a00cc20f8011056602f405d8021031200f40858019093e016c0dd81eb0016091c269808708be1ccc25d80b302b23d0c055806907f6030c88985f71e9a0a0c0cd40c396922e145c58b7316ae4f443a78cba80d301a43ba8b49170a2e2c5ab93d10f3e4cea059c3fb01660c3451985f9222502ce39b85f71465) (ReplayFast.packedGroup 6 0x1494f80bd017648cc34981111f66004c0338af500ea134c04580c1009a040400a40138b06009c00d400f800a006494f8019002216743ae80192516004c99980110b3a057c004809f015200141b0800f015a0c2405f806700da0214014801d00ba032c35d8206803b3da400d80571f6210cc5ad82c10931004e00880130039009e5bd8ae91686061c5ae401d80320044945859d0d261a543469233017602f4999815f0012027c05483b1018e00141b08173001e0074036854509a6022c030807b09c6009c40c8192803b004403a820100ce030a00cc009003a019400c820909fa0c240078033000a069405f80af006b01942028075035a06a44944033841213f423a927c80470ed40c8401d8046054c00c80050022007405f8033016202bc9aa8000803b0044011835302a600640048005017206941ff80a700ce01dc04281690822007404f875d0035007600e839125263d0484b40338022008c1a981530032002405f8123015a02c405781690066027c9188075008e0272019c0bf015e05a405880ad024600441a98153001200140198035010100ce938804b170e00cc11f944701be0d2c36b877f08b611b2019ca2b056e28ac57480430fbe2d0a011c0330eba00cc01180111ed2002400c8005034a02fc056869d02ba0d82019caa70032001401181a5017e02bc05880ad00223da452480350066020201ac0bf015e29240588009000a004498580df26fe00c40258b87086e3c9c04a80aa806735440aa851f01160d1c02183d68047006400480050022048c0318067017e020c03b81690046027c3ae822d1ed2104400d40238032048c05f8063010601dc0b48005014e02140088aa7003b3da452480b7212e401c84d9095058610d40558421084a0c2c84c909f0dae423200cc01d0176008c1048065039e13f42038019059e00cc06a8982803302ec01181cf041213f420380d30182019400e8153017a00240088035009a00e44c1801901aa021c165937f007d00d6011803380ca00be00480748047008c00e849a8047004400e835302a602ec05e8009000a008c04f82cf05a205a46288af50036295482d84331f620e2c0a380951dd5008e0048c51002200741a98153017602f4004800515ea0034011802526fe4d54133905b08660e2c03780950131009601183531f660234532843f07ed008e54d805f145500760028369001200740368545017a0014008802300d611d406984070112130c012809f05a2138c04d915704720e5c8544025954e0074036802300d611d40448545080e034c0048011002602f400282d301361274012803326fe00bc2718b8708d5008e00e806d0a8a0304004804d0566004417d81f503de00d404f82cf05a209a4202816914aa3da45af802305f204bc19f87af0ea20eb40764035954e00740f781f5001201b42a28011002602f4159800505a6009441a82511afa4c8c069840718060a7c37984c30a1607042718b8704e10096004800500223da40128051007a034c0998034807b0574073403587020fea018ca2b16ba2ba40218b7b030e2d0a017c05b14550076553801c804f047402881d70a3a0cf200ec00924fa00440098f690431006e5198a2900820312004c01100120ccc19c8337024a27f400d802700e6499408880c702e2007405f8cff02ea09844e8829319f50076039800900220ce400d833302222f4419a8027076206cc66c8031000a4a7c003926518c6153c05e8c1f064e007468140278036002419c8333000a00440398111004e330c052402786720ccc0888d2313fa02f460f815302e2318c0bb89db12ee02544e7401b8012000c37b8705000a004400d859d004e1a4c2a98eb126164ddc0ba84450a0e1b4c36b876c804f001494f80070022167403986f70e0a0ce4199869b017a004c9458201284602ca00dc00900060cdc19c8333000a0044039801b198602dc013802106d2001a010c43b0041009e66180030dee4c2c0be8f410a0e1b4c36b820680430cdc1998a491ae1006e0028369003602f40398009024a1bfc08f83370666004400982070402508ca1582d30dae4f5425b802680370024199930b024d00260028011001201cc0388021253e167406380a909a20c240308cb509f600d4022803d0d121a3c2a9825300361aec93281a50196036413a8429005e264201ec02100e200442ce80c70152018465a803524ca002401e404582ce01e42ba8045016900f62768011018e02a403084d1000a4a7c0d288232572143401e4061816201ec2804035806a008403080110b3a1a242a982530d1e006c065818080c30044010859d052e00d4038800901520c2400784d1018e001494f84ed096a4ccc0af803d89f606941518f69051200de5638b13140a00dc5814035a51600860388009000a0084058803c8043008401a8073000a00441bb837b079e0da4030814501d501860048021000a0ddc1b483cf07e64cac01a807301c2104422282e6804301c4004800500d2008405890db242a300c0689377068a02fc37886670126495c2fd807b01ae0cbc43b402180e200240028021015e00f60d280be804301c400281a5001201c4034815307ca02fc056811b000a004400080df004248c494b875d00c20bd401e82550e36060a01ec1690222104401e827b1405018608d832709ba193c3cb814109be06bc18440218022)) (q (ReplayFast.packedGroup 5 0x31aa005c00113fa056408f833300120374002800d020e013402c816706d2001c005849302ae005a006c001000a003402692ab0209003600081250666006c27283e5017e054c0b889fd02b2059c004811f021212ec15983370e0a001416993210dae202c0e6929f1f6500060048005001a004c0078009001a014c0008011015213d2007c009001a003c03581bc801f003400480f900da1512006c00100220064054800d00ea00240918063095602fa006c0090022000405480c90b3a001405e80bb059e041c084800d039e2bd42598029102e01f414b800e803300040048005002202a4063859d253e01c4064875d03a6064490a83a90176041c27d92b9251600640b380110b3a032c27682a30512143401b4019864a002200ac19527e500060048019000200740de40018032002400080b9014200541e2801d827e04f404740018002006411e4001801200140388001032204dc07a810c800300240b2807100320014008801b02a60074064858d0752485436b8000803b050405181c50daa40f200dc01b0011006600480bb003201b40de83f500d500660028369001202f400c8c51021212ec03a806700ca05949988005002200740a986d706a60acc0128fb305a2113a00ec009017a006e1928164803302ec05e8009000a01cc03881d302ca04b407e80cf01920544291836700120014008832524f64c841188429021d004e0508012802b040c14d80f6802703fc079896b0535003e1198090801300140088009001e1bdc09280030a16004c2c1929f018e16740038015182e02fc2a98eb1052e4ac422289fd066e0ce4199802d0586009c2418423168a0aec6b140158026003c002929f001202f494581388027002400786f70a16000c00280110026330c00a4013801e002400280bd00264fec9859355027100567a089fd066e0ce4199802d051a12240184013817a003c19c83330012001400884e5009a0da400584931ed24c2c015400f801e0194004820909fa004c05e80230611004e004800f0032019410484fd002216740098823002a00d41844015803200442ce8823001e082427e83b1002602ec0e7840701f61012009c00f041213f403280190012001400881bb24fa0d8402a80ad010e007c0448787253e0c44184859d07be48cc3498673013e125494582a3072e095a007c019002216743ae800f0022044400980090032167404f83b124ca00142c181a507fe0474033806d1dee00ec26e807f20b62d4406d40138026006499980110b3a057c0548005253e003c05f80ad002a13441ad8048802b004c05f8123005d004e00c9333002216740af8009013e02a4063800f24ca) (q (ReplayFast.packedGroup 1 0x4c840ba8444801b000c661817d26423d02003c001066a0cdc00593990666001400880bd0006305c2ce8a49009e38d46988d7100422c9400382731aa2) (ReplayFast.packedGroup 0 0x11000a0024000800b000e4c2c05e8003001a154c00a8eb1052e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31490 : (runProg 6 (evenMask 217) (s31490,get4 s31490 0) p31490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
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
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h38 h68 h72 h76 h88 h90 h102 h108 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z7302 u108 108),(R u1 Z3 1)⟩,⟨(R Z1125 u88 88),(R (R Z5224 u84 84) u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2104,Z6091,Z2104,Z2104⟩,⟨Z2884,Z6659,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z437 65),(R Z4226 u84 84),(R Z7491 u88 88),(R u65 Z437 65)⟩,⟨Z1304,(R (R Z5353 u36 36) u100 100),Z1304,Z1304⟩,⟨Z2241,Z6203,Z2241,Z2241⟩,⟨Z3094,(R Z6955 u88 88),Z3094,Z3094⟩⟩,⟨⟨Z715,Z4486,Z7587,Z715⟩,⟨Z1503,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1503,Z1503⟩,⟨Z2478,(R Z6356 u88 88),Z2478,Z2478⟩,⟨(R u127 Z3257 127),(R Z7082 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z983,(R (R (R Z5063 u36 36) u84 84) u100 100),Z7739,Z983⟩,⟨(R u38 Z1873 38),(R (R Z5774 u36 36) u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2645,Z6512,Z2645,Z2645⟩,⟨Z3553,Z7186,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,Z7333,(R u1 Z43 1)⟩,⟨(R Z1177 u88 88),(R Z5263 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2137,(R Z6116 u88 88),Z2137,Z2137⟩,⟨(R u49 Z2921 49),(R Z6687 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4276 u36 36) u100 100),(R Z7512 u88 88),(R u76 Z486 76)⟩,⟨Z1371,(R (R Z5378 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2321,Z6226,Z2321,Z2321⟩,⟨(R Z3123 u108 108),Z6984,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4558 u36 36) u100 100),Z7646,(R u79 Z750 79)⟩,⟨(R u126 Z1541 126),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u113 Z2528 113),(R Z6388 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7107,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z1053,(R Z5104 u90 90),(R Z7759 u108 108),Z1053⟩,⟨(R u38 Z1929 38),Z5841,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2700,Z6544,Z2700,Z2700⟩,⟨Z3595,(R (R Z7210 u88 88) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3868,Z7395,(R u65 Z232 65)⟩,⟨(R Z1207 u8 8),(R Z5298 u84 84),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2153,Z6148,Z2153,Z2153⟩,⟨Z2981,(R Z6887 u88 88),Z2981,Z2981⟩⟩,⟨⟨Z618,(R (R Z4332 u36 36) u100 100),(R Z7539 u88 88),Z618⟩,⟨Z1405,(R Z5419 u90 90),Z1405,Z1405⟩,⟨Z2352,Z6264,Z2352,Z2352⟩,⟨(R u126 Z3211 126),Z7007,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4632,(R Z7678 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1628,Z5606,Z1628,Z1628⟩,⟨(R u49 Z2544 49),Z6424,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,Z7135,Z3412,Z3412⟩⟩,⟨⟨Z1079,(R (R Z5155 u36 36) u100 100),(R Z7810 u108 108),Z1079⟩,⟨(R u38 Z1946 38),Z6034,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2769 38),Z6566,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3644,Z7235,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4164,Z7427,(R u15 Z320 15)⟩,⟨Z1287,(R Z5328 u90 90),Z1287,Z1287⟩,⟨(R Z2185 u108 108),Z6174,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3049 127),Z6916,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z684,(R Z4410 u90 90),(R (R Z7558 u88 88) u108 108),Z684⟩,⟨Z1471,Z5457,Z1471,Z1471⟩,⟨(R u126 Z2393 126),Z6306,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3227 126),Z7032,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z934,Z4685,(R Z7707 u108 108),Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5714 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2576 113),Z6468,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3493,(R Z7166 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z1095,(R Z5204 u84 84),Z7850,Z1095⟩,⟨Z2028,Z6060,Z2028,Z2028⟩,⟨(R u127 Z2841 127),Z6616,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,Z7269,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R Z7309 u88 88),(R u1 Z9 1)⟩,⟨Z1129,(R (R Z5231 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2110,Z6096,Z2110,Z2110⟩,⟨Z2896,Z6667,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z447 65),(R Z4240 u84 84),(R Z7499 u88 88),(R u65 Z447 65)⟩,⟨Z1308,Z5361,Z1308,Z1308⟩,⟨Z2254,Z6210,Z2254,Z2254⟩,⟨Z3099,Z6960,Z3099,Z3099⟩⟩,⟨⟨(R Z719 u80 80),Z4498,(R Z7624 u108 108),(R Z719 u80 80)⟩,⟨Z1511,(R Z5521 u90 90),Z1511,Z1511⟩,⟨(R Z2504 u80 80),(R Z6363 u88 88),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3261 127),(R Z7087 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z1023,Z5075,Z7744,Z1023⟩,⟨Z1886,(R (R Z5779 u36 36) u100 100),Z1886,Z1886⟩,⟨Z2669,Z6520,Z2669,Z2669⟩,⟨Z3561,Z7190,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,Z7341,(R u1 Z102 1)⟩,⟨Z1183,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1183,Z1183⟩,⟨Z2141,Z6124,Z2141,Z2141⟩,⟨(R u49 Z2932 49),Z6695,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z512,Z4288,(R Z7518 u88 88),Z512⟩,⟨Z1388,Z5393,Z1388,Z1388⟩,⟨Z2329,Z6231,Z2329,Z2329⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6990,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4565 u36 36) u100 100),Z7650,(R u79 Z754 79)⟩,⟨Z1553,(R Z5561 u90 90),Z1553,Z1553⟩,⟨(R u113 Z2532 113),(R Z6395 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),Z7114,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z1063,(R Z5112 u90 90),Z7764,Z1063⟩,⟨(R u38 Z1933 38),Z5855,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2719 49),(R Z6550 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R Z7214 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3882,(R Z7401 u88 88),(R u65 Z239 65)⟩,⟨Z1248,(R Z5307 u84 84),Z1248,Z1248⟩,⟨Z2167,Z6155,Z2167,Z2167⟩,⟨(R Z2991 u62 62),Z6901,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u79 Z645 79),Z4360,(R Z7544 u88 88),(R u79 Z645 79)⟩,⟨(R Z1418 u12 12),(R Z5428 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u38 Z2359 38),(R Z6276 u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u126 Z3215 126),Z7012,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z885,Z4644,Z7683,Z885⟩,⟨Z1645,(R (R Z5614 u36 36) u100 100),Z1645,Z1645⟩,⟨(R u49 Z2548 49),(R Z6432 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z7151,Z3451,Z3451⟩⟩,⟨⟨Z1083,Z5183,Z7817,Z1083⟩,⟨Z1989,Z6040,Z1989,Z1989⟩,⟨(R u126 Z2790 126),Z6576,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3680,Z7240,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4178,Z7436,(R u79 Z340 79)⟩,⟨Z1292,(R Z5333 u90 90),Z1292,Z1292⟩,⟨Z2189,Z6184,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6934,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,(R (R Z4432 u36 36) u100 100),(R Z7562 u88 88),Z691⟩,⟨Z1481,(R (R Z5466 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6316,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z7037,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4700,Z7715,(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),Z5747,(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R Z6476 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z7171,Z3500,Z3500⟩⟩,⟨⟨Z1107,(R Z5209 u84 84),Z1107,Z1107⟩,⟨(R u38 Z2033 38),Z6068,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2850 127),Z6624,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3729,Z7276,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R Z7316 u88 88),(R u65 Z29 65)⟩,⟨Z1153,(R Z5240 u84 84),Z1153,Z1153⟩,⟨Z2121,Z6102,Z2121,Z2121⟩,⟨Z2906,(R Z6675 u108 108),Z2906,Z2906⟩⟩,⟨⟨Z455,(R Z4248 u84 84),(R Z7504 u88 88),Z455⟩,⟨Z1341,Z5368,Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6215 u108 108),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3110,Z6974,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4516 u36 36) u100 100),Z7629,(R u15 Z726 15)⟩,⟨(R Z1522 u62 62),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u49 Z2511 49),(R Z6371 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z7092 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z1037,Z5081,(R Z7749 u108 108),Z1037⟩,⟨(R Z1919 u102 102),(R (R Z5784 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2678,Z6530,Z2678,Z2678⟩,⟨Z3572,Z7199,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,Z7351,(R u1 Z200 1)⟩,⟨Z1189,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1189,Z1189⟩,⟨Z2145,Z6132,Z2145,Z2145⟩,⟨(R u113 Z2947 113),Z6703,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4298,(R Z7523 u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1393,Z5399,Z1393,Z1393⟩,⟨Z2342,Z6242,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z6994,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4574 u36 36) u100 100),Z7663,(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5572 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6402,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z7123 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z1070,(R (R Z5138 u36 36) u100 100),Z7768,Z1070⟩,⟨(R u38 Z1937 38),Z5890,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2733 113),Z6555,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,(R Z7222 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4126,(R Z7407 u88 88),(R Z268 u8 8)⟩,⟨Z1273,Z5316,Z1273,Z1273⟩,⟨Z2171,Z6162,Z2171,Z2171⟩,⟨(R u126 Z3003 126),Z6906,(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R Z7548 u88 88),(R u79 Z656 79)⟩,⟨(R u76 Z1439 76),Z5436,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2375,Z6286,Z2375,Z2375⟩,⟨(R u126 Z3219 126),(R Z7017 u108 108),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z889,Z4658,Z7689,Z889⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5653 u36 36) u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2568 113),Z6442,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,Z7157,Z3456,Z3456⟩⟩,⟨⟨Z1087,(R Z5195 u84 84),Z7828,Z1087⟩,⟨Z2006,(R Z6046 u88 88),Z2006,Z2006⟩,⟨(R Z2802 u102 102),Z6592,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3690,Z7246,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z4200 u84 84) u90 90),Z7442,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1296,Z5340,Z1296,Z1296⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨Z3068,Z6943,Z3068,Z3068⟩⟩,⟨⟨Z697,Z4452,Z7567,Z697⟩,⟨Z1494,(R (R Z5470 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6334,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z7042,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z969 u67 67),Z4714,(R Z7723 u108 108),(R Z969 u67 67)⟩,⟨(R Z1789 u36 36),(R (R Z5764 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),Z6490,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,Z7176,Z3519,Z3519⟩⟩,⟨⟨Z1111,(R Z5214 u84 84),Z1111,Z1111⟩,⟨Z2064,Z6079,Z2064,Z2064⟩,⟨Z2866,(R Z6634 u108 108),Z2866,Z2866⟩,⟨Z3756,(R Z7284 u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3816,Z7320,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1168,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1168,Z1168⟩,⟨Z2133,Z6108,Z2133,Z2133⟩,⟨(R Z2910 u88 88),(R Z6682 u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z482 u12 12),Z4266,(R Z7508 u88 88),(R Z482 u12 12)⟩,⟨Z1363,(R (R Z5374 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2304,Z6220,Z2304,Z2304⟩,⟨Z3119,Z6979,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z741 15),Z4528,Z7641,(R u15 Z741 15)⟩,⟨(R u126 Z1530 126),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2524 49),(R Z6380 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z7100,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z1046,Z5090,(R Z7754 u108 108),Z1046⟩,⟨(R u38 Z1925 38),Z5826,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6538,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3585,(R Z7204 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,(R Z7378 u108 108),(R u65 Z221 65)⟩,⟨Z1197,(R Z5292 u84 84),Z1197,Z1197⟩,⟨Z2149,Z6140,Z2149,Z2149⟩,⟨(R u113 Z2956 113),Z6710,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4308,(R Z7528 u88 88),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1398,Z5412,Z1398,Z1398⟩,⟨Z2347,Z6252,Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6998,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4582 u36 36) u100 100),Z7670,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5581 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z6410,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z7129,Z3325,Z3325⟩⟩,⟨⟨Z1075,(R (R Z5151 u36 36) u100 100),(R Z7803 u108 108),Z1075⟩,⟨(R u38 Z1941 38),Z5951,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2744 113),Z6560,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,Z7226,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4142,Z7412,(R u72 Z287 72)⟩,⟨(R Z1282 u90 90),Z5323,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2181,Z6167,Z2181,Z2181⟩,⟨(R u63 Z3024 63),(R Z6912 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4396 u90 90),(R (R Z7552 u88 88) u108 108),(R u79 Z660 79)⟩,⟨Z1456,(R (R Z5444 u36 36) u100 100),Z1456,Z1456⟩,⟨(R u126 Z2384 126),(R Z6294 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3223 126),(R Z7027 u108 108),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z917,Z4668,Z7695,Z917⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5688,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),Z6454,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,Z7162,Z3467,Z3467⟩⟩,⟨⟨Z1091,(R Z5200 u84 84),(R Z7836 u108 108),Z1091⟩,⟨Z2016,Z6054,Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z6604,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3696,Z7254,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4210 u84 84),(R Z7481 u108 108),(R u1 Z414 1)⟩,⟨Z1300,Z5348,Z1300,Z1300⟩,⟨(R Z2236 u108 108),Z6198,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3087,(R Z6949 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z705,Z4470,Z7581,Z705⟩,⟨Z1499,Z5503,Z1499,Z1499⟩,⟨Z2466,Z6348,Z2466,Z2466⟩,⟨(R u127 Z3253 127),Z7052,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z975,(R Z5058 u84 84),Z7728,Z975⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5769 u36 36) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u113 Z2633 113),Z6496,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,Z7181,Z3538,Z3538⟩⟩,⟨⟨Z1121,(R Z5219 u84 84),Z1121,Z1121⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6084 u108 108),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2878,Z6648,Z2878,Z2878⟩,⟨Z3761,Z7289,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,Z7305,(R u1 Z4 1)⟩,⟨(R Z1126 u88 88),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2105,Z6092,Z2105,Z2105⟩,⟨Z2886,Z6660,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z440 65),(R Z4228 u84 84),(R Z7494 u88 88),(R u65 Z440 65)⟩,⟨Z1305,Z5356,Z1305,Z1305⟩,⟨Z2243,Z6204,Z2243,Z2243⟩,⟨Z3095,(R Z6956 u88 88),Z3095,Z3095⟩⟩,⟨⟨Z716,Z4488,(R Z7613 u108 108),Z716⟩,⟨Z1505,(R Z5514 u90 90),Z1505,Z1505⟩,⟨Z2479,(R Z6358 u88 88),Z2479,Z2479⟩,⟨(R u127 Z3258 127),(R Z7083 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z985,(R Z5070 u84 84),Z7741,Z985⟩,⟨(R u38 Z1874 38),(R (R Z5775 u36 36) u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2647,(R Z6514 u108 108),Z2647,Z2647⟩,⟨Z3555,Z7187,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7336,(R u1 Z44 1)⟩,⟨(R Z1179 u88 88),(R Z5264 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2138,Z6118,Z2138,Z2138⟩,⟨(R u49 Z2926 49),(R Z6688 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z489 76),Z4282,(R Z7514 u88 88),(R u76 Z489 76)⟩,⟨Z1375,(R (R Z5379 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2326,Z6227,Z2326,Z2326⟩,⟨Z3124,Z6986,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4560 u36 36) u100 100),(R Z7647 u108 108),(R u79 Z751 79)⟩,⟨(R u126 Z1542 126),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2529 113),(R Z6390 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z7108,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1057,(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z7760 u108 108),Z1057⟩,⟨(R u38 Z1930 38),Z5843,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2706 49),Z6546,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3602,(R Z7211 u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3875,Z7396,(R u65 Z233 65)⟩,⟨Z1235,(R Z5299 u84 84),Z1235,Z1235⟩,⟨Z2154,(R Z6150 u108 108),Z2154,Z2154⟩,⟨(R Z2986 u62 62),Z6891,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u15 Z621 15),Z4340,(R (R Z7541 u88 88) u108 108),(R u15 Z621 15)⟩,⟨Z1407,(R Z5420 u90 90),Z1407,Z1407⟩,⟨(R u38 Z2353 38),Z6270,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u126 Z3212 126),Z7009,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4634,(R Z7679 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1629,(R (R Z5610 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2545 49),Z6426,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,Z7136,Z3417,Z3417⟩⟩,⟨⟨Z1080,Z5170,(R Z7811 u108 108),Z1080⟩,⟨(R u38 Z1950 38),Z6035,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2775 u62 62),Z6567,(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3647,Z7236,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z4172,(R Z7429 u108 108),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1289,(R Z5329 u90 90),Z1289,Z1289⟩,⟨(R Z2186 u108 108),(R Z6178 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3050 127),Z6929,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,Z4422,(R (R Z7559 u88 88) u108 108),Z688⟩,⟨Z1478,Z5460,Z1478,Z1478⟩,⟨(R Z2396 u102 102),Z6308,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u126 Z3228 126),Z7033,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z935,Z4694,Z7708,Z935⟩,⟨Z1712,(R (R Z5715 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2577 113),Z6470,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3495,Z7167,Z3495,Z3495⟩⟩,⟨⟨Z1096,(R Z5205 u84 84),Z1096,Z1096⟩,⟨Z2029,Z6062,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6619,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,Z7270,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R Z7310 u88 88),(R u1 Z12 1)⟩,⟨Z1130,(R (R Z5232 u84 84) u90 90),Z1130,Z1130⟩,⟨Z2112,Z6098,Z2112,Z2112⟩,⟨Z2897,Z6671,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z449 65),(R Z4242 u84 84),(R Z7500 u88 88),(R u65 Z449 65)⟩,⟨Z1310,(R (R Z5363 u36 36) u100 100),Z1310,Z1310⟩,⟨(R Z2263 u36 36),Z6211,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3101,Z6967,Z3101,Z3101⟩⟩,⟨⟨(R Z720 u80 80),Z4502,(R Z7625 u108 108),(R Z720 u80 80)⟩,⟨Z1512,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1512,Z1512⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6364 u88 88),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u127 Z3262 127),(R Z7088 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z1025,Z5076,Z7745,Z1025⟩,⟨Z1911,(R (R Z5780 u36 36) u100 100),Z1911,Z1911⟩,⟨(R Z2670 u36 36),Z6524,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3563,Z7191,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,Z7342,(R u1 Z103 1)⟩,⟨Z1184,(R (R (R Z5270 u36 36) u84 84) u100 100),Z1184,Z1184⟩,⟨Z2142,Z6126,Z2142,Z2142⟩,⟨(R u113 Z2940 113),Z6696,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4290,(R Z7519 u88 88),(R u15 Z531 15)⟩,⟨Z1389,Z5394,Z1389,Z1389⟩,⟨Z2330,Z6232,Z2330,Z2330⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6991,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4566 u36 36) u100 100),Z7651,(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6396 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),Z7115,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1064,Z5127,Z7765,Z1064⟩,⟨(R u38 Z1934 38),Z5857,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2727 113),(R Z6551 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,Z7215,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z244,Z3885,(R Z7403 u88 88),Z244⟩,⟨Z1256,(R Z5313 u90 90),Z1256,Z1256⟩,⟨Z2168,Z6156,Z2168,Z2168⟩,⟨(R u126 Z2992 126),Z6902,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4374 u90 90),(R Z7545 u88 88),(R u79 Z646 79)⟩,⟨(R u76 Z1426 76),Z5431,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2361,Z6280,Z2361,Z2361⟩,⟨(R u126 Z3216 126),Z7013,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z886,Z4652,Z7685,Z886⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5615 u36 36) u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2549 49),Z6434,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z7153 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1084,Z5184,(R Z7823 u108 108),Z1084⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨Z2792,Z6580,Z2792,Z2792⟩,⟨Z3682,Z7241,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z4190 u84 84),Z7438,(R u79 Z346 79)⟩,⟨Z1293,(R Z5334 u90 90),Z1293,Z1293⟩,⟨Z2191,Z6186,Z2191,Z2191⟩,⟨(R u127 Z3061 127),Z6935,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z694,Z4440,(R Z7564 u88 88),Z694⟩,⟨Z1482,(R (R Z5467 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6320,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7039 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4704,Z7716,(R Z965 u84 84)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R Z5761 u36 36) u100 100),(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u49 Z2598 49),Z6480,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3501,Z7173,Z3501,Z3501⟩⟩,⟨⟨Z1108,(R Z5210 u84 84),Z1108,Z1108⟩,⟨Z2038,Z6070,Z2038,Z2038⟩,⟨(R u127 Z2852 127),Z6627,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,Z7277,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R Z7317 u88 88),(R u65 Z30 65)⟩,⟨Z1154,(R Z5245 u84 84),Z1154,Z1154⟩,⟨Z2122,Z6103,Z2122,Z2122⟩,⟨(R Z2907 u88 88),(R Z6676 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z459,(R Z4258 u90 90),(R Z7505 u88 88),Z459⟩,⟨Z1343,Z5369,Z1343,Z1343⟩,⟨Z2295,(R Z6216 u108 108),Z2295,Z2295⟩,⟨Z3112,Z6975,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z727 15),Z4522,Z7631,(R u15 Z727 15)⟩,⟨(R Z1525 u62 62),(R Z5535 u90 90),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u49 Z2514 49),(R Z6372 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R Z7093 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z1038,Z5084,Z7750,Z1038⟩,⟨(R Z1920 u102 102),(R (R Z5786 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2684,Z6532,Z2684,Z2684⟩,⟨Z3574,Z7200,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3858,(R Z7357 u108 108),(R u1 Z201 1)⟩,⟨Z1191,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1191,Z1191⟩,⟨Z2146,Z6134,Z2146,Z2146⟩,⟨(R u113 Z2952 113),Z6704,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4300,(R Z7524 u88 88),(R u79 Z550 79)⟩,⟨Z1394,Z5400,Z1394,Z1394⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z6995,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4576 u36 36) u100 100),Z7665,(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5574 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6404,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z7125,Z3319,Z3319⟩⟩,⟨⟨Z1071,Z5145,Z7774,Z1071⟩,⟨(R u38 Z1938 38),Z5914,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2738 113),Z6556,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,Z7223,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4134 u90 90),(R Z7408 u88 88),(R u72 Z275 72)⟩,⟨Z1274,(R (R Z5317 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2172,Z6163,Z2172,Z2172⟩,⟨(R u126 Z3008 126),Z6907,(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4390 u90 90),(R Z7549 u88 88),(R u79 Z657 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5440,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z6288,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3220 126),Z7018,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z4660,Z7691,(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6446,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z7158 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z1088,(R Z5196 u84 84),(R Z7833 u108 108),Z1088⟩,⟨Z2007,(R Z6048 u88 88),Z2007,Z2007⟩,⟨Z2806,Z6595,Z2806,Z2806⟩,⟨Z3691,Z7247,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R Z4202 u84 84),Z7443,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1297,Z5341,Z1297,Z1297⟩,⟨Z2229,Z6194,Z2229,Z2229⟩,⟨Z3071,Z6944,Z3071,Z3071⟩⟩,⟨⟨Z702,Z4454,(R Z7573 u108 108),Z702⟩,⟨Z1495,(R (R Z5471 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6336,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z7046,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z971,Z4716,(R Z7724 u108 108),Z971⟩,⟨Z1808,(R (R Z5765 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6492,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,Z7177,Z3521,Z3521⟩⟩,⟨⟨Z1112,(R Z5215 u84 84),Z1112,Z1112⟩,⟨(R u72 Z2065 72),Z6080,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2871,(R Z6636 u108 108),Z2871,Z2871⟩,⟨Z3758,(R Z7285 u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3817,Z7321,(R u1 Z40 1)⟩,⟨Z1171,(R Z5260 u84 84),Z1171,Z1171⟩,⟨Z2134,Z6110,Z2134,Z2134⟩,⟨(R Z2911 u88 88),(R Z6683 u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z483 u12 12),Z4270,(R Z7509 u88 88),(R Z483 u12 12)⟩,⟨Z1364,(R (R Z5375 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2317,Z6222,Z2317,Z2317⟩,⟨(R Z3120 u108 108),Z6980,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z747 79),Z4534,Z7642,(R u79 Z747 79)⟩,⟨(R u126 Z1535 126),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u113 Z2525 113),(R (R Z6382 u88 88) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7102 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z1048,Z5099,Z7755,Z1048⟩,⟨(R u38 Z1926 38),Z5833,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6539,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3589,(R Z7205 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3863,Z7380,(R u65 Z225 65)⟩,⟨Z1200,(R Z5294 u84 84),Z1200,Z1200⟩,⟨Z2150,Z6142,Z2150,Z2150⟩,⟨(R u113 Z2958 113),Z6711,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4324,(R Z7529 u88 88),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1399,Z5413,Z1399,Z1399⟩,⟨Z2348,Z6254,Z2348,Z2348⟩,⟨(R u126 Z3208 126),Z6999,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4584 u36 36) u100 100),Z7671,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1606,Z5591,Z1606,Z1606⟩,⟨Z2541,Z6412,Z2541,Z2541⟩,⟨Z3326,Z7131,Z3326,Z3326⟩⟩,⟨⟨Z1076,(R (R Z5152 u36 36) u100 100),Z7806,Z1076⟩,⟨(R u38 Z1942 38),Z6030,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2745 113),Z6562,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,Z7227,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4146,Z7421,(R (R Z298 u66 66) u102 102)⟩,⟨(R Z1283 u90 90),Z5324,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2182,Z6168,Z2182,Z2182⟩,⟨(R u63 Z3025 63),Z6913,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,(R Z4402 u90 90),(R Z7553 u88 88),Z669⟩,⟨Z1464,Z5447,Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z6298,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3224 126),(R Z7028 u108 108),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z922,Z4676,Z7697,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5709 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),Z6456,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,(R Z7163 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z1092,(R Z5201 u84 84),Z7839,Z1092⟩,⟨Z2024,Z6056,Z2024,Z2024⟩,⟨(R u127 Z2834 127),Z6608,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,Z7255,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z4214 u36 36) u84 84) u100 100),Z7484,(R u1 Z415 1)⟩,⟨Z1301,Z5349,Z1301,Z1301⟩,⟨(R Z2237 u108 108),Z6199,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3088,(R Z6951 u88 88),Z3088,Z3088⟩⟩,⟨⟨Z706,(R (R Z4474 u36 36) u100 100),(R Z7583 u108 108),Z706⟩,⟨Z1500,Z5504,Z1500,Z1500⟩,⟨Z2467,(R Z6350 u88 88),Z2467,Z2467⟩,⟨(R u127 Z3254 127),(R Z7054 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z977,(R (R Z5059 u84 84) u90 90),Z7730,Z977⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5770 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u113 Z2634 113),Z6500,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,(R Z7183 u108 108),Z3539,Z3539⟩⟩,⟨⟨Z1122,(R Z5220 u84 84),Z1122,Z1122⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨Z2880,Z6652,Z2880,Z2880⟩,⟨Z3762,Z7290,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R Z7307 u88 88),(R u1 Z5 1)⟩,⟨Z1127,(R (R Z5228 u84 84) u90 90),Z1127,Z1127⟩,⟨Z2107,Z6094,Z2107,Z2107⟩,⟨Z2888,Z6663,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z441 65),(R Z4236 u84 84),(R (R Z7496 u88 88) u108 108),(R u65 Z441 65)⟩,⟨Z1306,Z5359,Z1306,Z1306⟩,⟨Z2245,Z6206,Z2245,Z2245⟩,⟨Z3096,(R Z6957 u88 88),Z3096,Z3096⟩⟩,⟨⟨Z717,Z4490,Z7617,Z717⟩,⟨Z1506,(R Z5516 u90 90),Z1506,Z1506⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6360 u88 88),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u127 Z3259 127),(R Z7084 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z988,Z5073,Z7742,Z988⟩,⟨(R u38 Z1879 38),(R (R Z5776 u36 36) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2665,(R Z6516 u108 108),Z2665,Z2665⟩,⟨Z3557,(R Z7188 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R Z7338 u108 108),(R u1 Z45 1)⟩,⟨(R Z1180 u88 88),(R Z5265 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2139,Z6120,Z2139,Z2139⟩,⟨(R u49 Z2927 49),Z6691,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z498 76),Z4284,(R Z7515 u88 88),(R u76 Z498 76)⟩,⟨Z1376,(R (R Z5380 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2327,Z6228,Z2327,Z2327⟩,⟨(R u63 Z3136 63),(R Z6987 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4562 u36 36) u100 100),Z7648,(R u79 Z752 79)⟩,⟨(R u126 Z1546 126),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u113 Z2530 113),(R Z6391 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),Z7112,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1058,(R Z5108 u90 90),(R Z7761 u108 108),Z1058⟩,⟨(R u38 Z1931 38),Z5845,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z7212 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3880,(R Z7399 u88 88),(R u65 Z237 65)⟩,⟨Z1236,(R Z5301 u84 84),Z1236,Z1236⟩,⟨Z2155,(R Z6152 u108 108),Z2155,Z2155⟩,⟨Z2989,Z6893,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z622 15),Z4344,(R Z7542 u88 88),(R u15 Z622 15)⟩,⟨Z1409,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1409,Z1409⟩,⟨Z2355,Z6272,Z2355,Z2355⟩,⟨(R u126 Z3213 126),Z7010,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z864,Z4636,(R Z7680 u108 108),Z864⟩,⟨Z1630,(R (R Z5611 u36 36) u100 100),Z1630,Z1630⟩,⟨(R u49 Z2546 49),Z6428,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R Z7147 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z1081,Z5173,Z7813,Z1081⟩,⟨Z1978,Z6036,Z1978,Z1978⟩,⟨(R u126 Z2781 126),Z6568,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3672,Z7237,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z4174,Z7433,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1290,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1290,Z1290⟩,⟨Z2187,(R Z6180 u88 88),Z2187,Z2187⟩,⟨(R u127 Z3051 127),Z6930,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,Z4426,(R (R Z7560 u88 88) u108 108),Z689⟩,⟨Z1479,Z5461,Z1479,Z1479⟩,⟨Z2401,Z6310,Z2401,Z2401⟩,⟨(R u126 Z3229 126),Z7034,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z939,Z4696,Z7710,Z939⟩,⟨(R Z1736 u36 36),Z5735,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2593,Z6472,Z2593,Z2593⟩,⟨Z3496,Z7169,Z3496,Z3496⟩⟩,⟨⟨Z1097,(R Z5206 u84 84),Z1097,Z1097⟩,⟨Z2030,Z6063,Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z6620,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3725,(R Z7273 u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R Z7313 u88 88),(R u1 Z18 1)⟩,⟨Z1141,(R Z5236 u84 84),Z1141,Z1141⟩,⟨Z2113,Z6099,Z2113,Z2113⟩,⟨Z2899,Z6672,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z450 65),(R Z4244 u84 84),(R Z7501 u88 88),(R u65 Z450 65)⟩,⟨Z1311,Z5365,Z1311,Z1311⟩,⟨(R (R Z2264 u12 12) u36 36),Z6212,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3106,Z6971,Z3106,Z3106⟩⟩,⟨⟨(R Z721 u80 80),Z4506,(R Z7626 u108 108),(R Z721 u80 80)⟩,⟨Z1514,(R Z5525 u90 90),Z1514,Z1514⟩,⟨(R u49 Z2509 49),(R Z6368 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R (R Z7090 u88 88) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z1031,Z5077,Z7746,Z1031⟩,⟨Z1912,(R (R Z5781 u36 36) u100 100),Z1912,Z1912⟩,⟨(R Z2671 u36 36),Z6526,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3564,Z7195,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,Z7345,(R u1 Z104 1)⟩,⟨Z1186,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1186,Z1186⟩,⟨Z2143,Z6128,Z2143,Z2143⟩,⟨(R u113 Z2943 113),Z6699,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4294,(R Z7520 u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1390,Z5395,Z1390,Z1390⟩,⟨Z2338,Z6234,Z2338,Z2338⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6992,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R Z4568 u36 36) u100 100),(R Z7655 u108 108),(R (R u79 Z757 79) u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5567 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6398 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),Z7117,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z1065,(R (R Z5128 u36 36) u100 100),Z7766,Z1065⟩,⟨(R u38 Z1935 38),Z5869,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2731 113),(R Z6552 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3617,Z7216,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z247,Z3886,(R Z7404 u88 88),Z247⟩,⟨Z1259,Z5314,Z1259,Z1259⟩,⟨Z2169,Z6159,Z2169,Z2169⟩,⟨(R u126 Z2997 126),(R Z6903 u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4378 u90 90),(R Z7546 u88 88),(R u79 Z647 79)⟩,⟨Z1427,Z5432,Z1427,Z1427⟩,⟨(R u38 Z2363 38),Z6282,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u126 Z3217 126),Z7014,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z887,Z4654,Z7686,Z887⟩,⟨(R Z1655 u80 80),Z5636,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2550 49),Z6436,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,Z7155,Z3454,Z3454⟩⟩,⟨⟨Z1085,(R Z5193 u84 84),(R Z7824 u108 108),Z1085⟩,⟨Z2001,Z6043,Z2001,Z2001⟩,⟨(R u126 Z2794 126),(R Z6584 u108 108),(R u126 Z2794 126),(R u126 Z2794 126)⟩,⟨Z3684,(R Z7243 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z4194 u84 84),(R Z7439 u108 108),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1294,(R Z5336 u90 90),Z1294,Z1294⟩,⟨Z2197,Z6188,Z2197,Z2197⟩,⟨(R u127 Z3062 127),Z6939,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z695,Z4442,(R Z7565 u88 88),Z695⟩,⟨Z1490,(R (R Z5468 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6330 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z7040,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4710,Z7717,(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1763 u66 66) u102 102),(R (R Z5762 u36 36) u100 100),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u49 Z2610 49),Z6482,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R Z7174 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z1109,(R Z5211 u84 84),Z1109,Z1109⟩,⟨(R u38 Z2044 38),Z6072,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2855,Z6628,Z2855,Z2855⟩,⟨Z3735,(R Z7278 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3811,(R Z7318 u88 88),(R u65 Z31 65)⟩,⟨Z1155,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1155,Z1155⟩,⟨Z2130,Z6104,Z2130,Z2130⟩,⟨(R Z2908 u88 88),(R Z6678 u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z478,(R Z4260 u90 90),(R Z7506 u88 88),Z478⟩,⟨Z1355,Z5370,Z1355,Z1355⟩,⟨Z2300,Z6218,Z2300,Z2300⟩,⟨Z3115,(R Z6977 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z728 15),Z4524,(R Z7638 u108 108),(R u15 Z728 15)⟩,⟨Z1528,(R Z5538 u90 90),Z1528,Z1528⟩,⟨(R u49 Z2515 49),(R Z6374 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z7094 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z1044,Z5085,Z7751,Z1044⟩,⟨(R Z1922 u102 102),Z5824,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2694 u100 100),Z6534,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3575,(R Z7202 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3859,Z7359,(R u1 Z211 1)⟩,⟨Z1193,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1193,Z1193⟩,⟨Z2147,Z6136,Z2147,Z2147⟩,⟨(R u113 Z2953 113),Z6706,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4302,(R (R Z7526 u88 88) u108 108),(R u79 Z551 79)⟩,⟨Z1395,Z5408,Z1395,Z1395⟩,⟨Z2344,Z6246,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z6996 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4578 u36 36) u100 100),(R Z7668 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5577 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6406,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7126,Z3320,Z3320⟩⟩,⟨⟨Z1072,(R (R Z5149 u36 36) u100 100),(R Z7798 u108 108),Z1072⟩,⟨(R u38 Z1939 38),Z5915,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2739 113),Z6558,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,Z7224,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4136 u90 90),(R Z7409 u88 88),(R u72 Z276 72)⟩,⟨Z1277,Z5319,Z1277,Z1277⟩,⟨Z2179,Z6164,Z2179,Z2179⟩,⟨(R Z3015 u90 90),Z6909,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4394 u90 90),(R Z7550 u88 88),(R u79 Z658 79)⟩,⟨Z1447,Z5441,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6290,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3221 126),Z7020,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4662,(R Z7692 u108 108),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5660,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6448,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z7159,Z3460,Z3460⟩⟩,⟨⟨Z1089,(R Z5197 u84 84),(R Z7834 u108 108),Z1089⟩,⟨Z2009,Z6050,Z2009,Z2009⟩,⟨(R u63 Z2814 63),Z6596,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3692,Z7249,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4204 u84 84),(R Z7469 u108 108),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1298,(R (R Z5342 u36 36) u100 100),Z1298,Z1298⟩,⟨Z2230,Z6195,Z2230,Z2230⟩,⟨Z3085,(R Z6947 u88 88),Z3085,Z3085⟩⟩,⟨⟨Z703,Z4456,Z7575,Z703⟩,⟨Z1496,Z5489,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6342,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7048 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z972,Z4724,(R Z7725 u108 108),Z972⟩,⟨(R Z1812 u100 100),(R (R Z5766 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2624 113),Z6494,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3528,Z7178,Z3528,Z3528⟩⟩,⟨⟨Z1119,(R Z5216 u84 84),Z1119,Z1119⟩,⟨(R u72 Z2066 72),(R Z6082 u108 108),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2872,Z6640,Z2872,Z2872⟩,⟨Z3759,(R Z7286 u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3823,Z7324,(R u1 Z41 1)⟩,⟨Z1174,(R Z5261 u84 84),Z1174,Z1174⟩,⟨Z2135,Z6112,Z2135,Z2135⟩,⟨Z2912,(R Z6684 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z484,Z4272,(R Z7510 u88 88),Z484⟩,⟨Z1366,(R (R Z5376 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2318,Z6223,Z2318,Z2318⟩,⟨(R Z3121 u108 108),Z6982,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z748 79),Z4538,Z7644,(R u79 Z748 79)⟩,⟨(R u126 Z1536 126),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2526 113),(R Z6386 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7104,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z1051,(R Z5102 u90 90),Z7757,Z1051⟩,⟨(R u38 Z1927 38),Z5835,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6540,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3591,(R Z7207 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3864,(R Z7389 u108 108),(R u65 Z226 65)⟩,⟨(R Z1203 u8 8),(R Z5295 u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2151,Z6144,Z2151,Z2151⟩,⟨Z2961,Z6712,Z2961,Z2961⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4326,(R Z7530 u88 88),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1401,Z5415,Z1401,Z1401⟩,⟨Z2349,Z6256,Z2349,Z2349⟩,⟨(R u126 Z3209 126),Z7000,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4624,(R Z7673 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1617,(R (R Z5598 u36 36) u100 100),Z1617,Z1617⟩,⟨(R u49 Z2542 49),Z6416,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R Z7132 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z1077,(R (R Z5153 u36 36) u100 100),Z7807,Z1077⟩,⟨(R u38 Z1943 38),Z6031,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2750,Z6563,Z2750,Z2750⟩,⟨Z3641,Z7231,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z4150 u36 36) u100 100),Z7424,(R u15 Z315 15)⟩,⟨(R Z1285 u90 90),Z5325,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2183 u108 108),Z6170,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3037 63),Z6914,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,(R Z4406 u90 90),(R Z7554 u88 88),Z671⟩,⟨Z1465,Z5451,Z1465,Z1465⟩,⟨Z2387,Z6300,Z2387,Z2387⟩,⟨(R u126 Z3225 126),(R Z7029 u108 108),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z925,Z4678,Z7703,Z925⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5710 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),Z6460,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3489,(R Z7164 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z1093,(R Z5202 u84 84),(R Z7843 u108 108),Z1093⟩,⟨Z2025,Z6058,Z2025,Z2025⟩,⟨(R u127 Z2837 127),(R Z6610 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,Z7256,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z7489 u88 88),(R u1 Z426 1)⟩,⟨Z1302,Z5350,Z1302,Z1302⟩,⟨(R Z2238 u108 108),Z6200,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,(R Z6952 u88 88),Z3091,Z3091⟩⟩,⟨⟨Z707,(R (R Z4476 u36 36) u100 100),Z7585,Z707⟩,⟨Z1501,(R Z5509 u90 90),Z1501,Z1501⟩,⟨Z2475,(R Z6352 u88 88),Z2475,Z2475⟩,⟨(R u127 Z3255 127),Z7057,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z979,(R Z5061 u84 84),Z7732,Z979⟩,⟨(R Z1817 u67 67),(R (R Z5771 u36 36) u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2635 113),Z6502,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,Z7184,Z3546,Z3546⟩⟩,⟨⟨(R Z1123 u88 88),(R (R Z5222 u84 84) u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2084,Z6087,Z2084,Z2084⟩,⟨Z2881,(R Z6654 u108 108),Z2881,Z2881⟩,⟨Z3763,Z7291,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R Z7308 u88 88),(R u1 Z6 1)⟩,⟨(R Z1128 u88 88),(R (R Z5229 u84 84) u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2108,Z6095,Z2108,Z2108⟩,⟨Z2891,Z6664,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z446 65),(R Z4238 u84 84),(R Z7498 u88 88),(R u65 Z446 65)⟩,⟨Z1307,Z5360,Z1307,Z1307⟩,⟨Z2248,Z6208,Z2248,Z2248⟩,⟨Z3097,(R Z6958 u88 88),Z3097,Z3097⟩⟩,⟨⟨(R Z718 u80 80),Z4494,(R Z7623 u108 108),(R Z718 u80 80)⟩,⟨Z1508,(R Z5517 u90 90),Z1508,Z1508⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6362 u88 88),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u127 Z3260 127),(R Z7085 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z995 u4 4),(R Z5074 u90 90),(R Z7743 u108 108),(R Z995 u4 4)⟩,⟨Z1885,(R (R Z5777 u36 36) u100 100),Z1885,Z1885⟩,⟨(R Z2668 u36 36),Z6518,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3560,Z7189,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3832,Z7340,(R u1 Z100 1)⟩,⟨Z1181,(R Z5266 u84 84),Z1181,Z1181⟩,⟨Z2140,Z6122,Z2140,Z2140⟩,⟨(R u49 Z2930 49),Z6692,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4286,(R (R Z7517 u88 88) u108 108),(R (R Z510 u66 66) u90 90)⟩,⟨Z1381,Z5392,Z1381,Z1381⟩,⟨Z2328,Z6230,Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z6989,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4564 u36 36) u100 100),Z7649,(R u79 Z753 79)⟩,⟨(R Z1547 u90 90),(R Z5560 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6394 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),(R Z7113 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1059,(R Z5111 u90 90),(R Z7762 u108 108),Z1059⟩,⟨(R u38 Z1932 38),Z5853,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2713 49),Z6548,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3614,(R Z7213 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3881,(R Z7400 u88 88),(R u65 Z238 65)⟩,⟨Z1247,(R Z5304 u84 84),Z1247,Z1247⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,⟨(R Z2990 u62 62),Z6899,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u15 Z634 15),Z4352,(R Z7543 u88 88),(R u15 Z634 15)⟩,⟨Z1412,(R Z5424 u90 90),Z1412,Z1412⟩,⟨(R u38 Z2357 38),(R Z6274 u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u126 Z3214 126),(R Z7011 u108 108),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z875,Z4640,(R Z7681 u108 108),Z875⟩,⟨Z1631,(R (R Z5613 u36 36) u100 100),Z1631,Z1631⟩,⟨(R u49 Z2547 49),(R Z6430 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,Z7150,Z3420,Z3420⟩⟩,⟨⟨Z1082,Z5179,Z7815,Z1082⟩,⟨Z1983,Z6038,Z1983,Z1983⟩,⟨(R u126 Z2788 126),Z6572,(R u126 Z2788 126),(R u126 Z2788 126)⟩,⟨Z3675,Z7238,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z4176,Z7434,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1291,(R Z5332 u90 90),Z1291,Z1291⟩,⟨(R Z2188 u108 108),Z6182,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3056 127),(R Z6932 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,(R (R Z4430 u36 36) u100 100),(R Z7561 u88 88),Z690⟩,⟨Z1480,(R (R Z5465 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6312,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z7036,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z940,Z4698,(R Z7713 u108 108),Z940⟩,⟨(R (R Z1759 u100 100) u102 102),Z5736,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2594,(R Z6474 u108 108),Z2594,Z2594⟩,⟨Z3498,Z7170,Z3498,Z3498⟩⟩,⟨⟨Z1098,(R (R Z5208 u84 84) u90 90),Z1098,Z1098⟩,⟨(R u38 Z2032 38),Z6064,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2849 127),Z6623,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3726,Z7275,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R (R Z7315 u88 88) u108 108),(R u65 Z28 65)⟩,⟨Z1142,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1142,Z1142⟩,⟨Z2116,Z6100,Z2116,Z2116⟩,⟨Z2902,(R Z6674 u108 108),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z452 65),(R Z4246 u84 84),(R Z7502 u88 88),(R u65 Z452 65)⟩,⟨Z1314,Z5366,Z1314,Z1314⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6214 u108 108),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3108,Z6972,Z3108,Z3108⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z4514 u36 36) u100 100),Z7627,(R Z723 u80 80)⟩,⟨Z1517,(R Z5529 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2510 49),(R Z6370 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R Z7091 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z1032,(R (R Z5078 u36 36) u100 100),Z7747,Z1032⟩,⟨(R Z1918 u102 102),(R (R Z5783 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2673 u36 36),Z6528,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3566,(R Z7197 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z194,Z3849,Z7350,Z194⟩,⟨Z1187,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1187,Z1187⟩,⟨Z2144,Z6130,Z2144,Z2144⟩,⟨(R u113 Z2946 113),Z6700,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4296,(R Z7521 u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1392,Z5398,Z1392,Z1392⟩,⟨Z2339,(R Z6238 u88 88),Z2339,Z2339⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6993,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4572 u36 36) u100 100),(R Z7662 u108 108),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5568 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6400 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7121,Z3317,Z3317⟩⟩,⟨⟨Z1069,Z5135,Z7767,Z1069⟩,⟨(R u38 Z1936 38),Z5887,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2732 113),Z6554,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3618,Z7220,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4122 u84 84),(R (R Z7406 u88 88) u108 108),(R u38 Z267 38)⟩,⟨Z1260,Z5315,Z1260,Z1260⟩,⟨Z2170,Z6160,Z2170,Z2170⟩,⟨(R u126 Z3002 126),Z6905,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4382 u36 36) u90 90) u100 100),(R (R Z7547 u88 88) u108 108),(R u79 Z648 79)⟩,⟨(R u76 Z1430 76),(R (R Z5433 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u38 Z2366 38),Z6284,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u126 Z3218 126),Z7015,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z888,Z4656,Z7688,Z888⟩,⟨(R (R Z1656 u80 80) u88 88),Z5645,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2551 49),Z6440,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,Z7156,Z3455,Z3455⟩⟩,⟨⟨Z1086,(R (R Z5194 u84 84) u90 90),(R Z7825 u108 108),Z1086⟩,⟨Z2004,Z6044,Z2004,Z2004⟩,⟨(R u126 Z2797 126),Z6588,(R u126 Z2797 126),(R u126 Z2797 126)⟩,⟨Z3688,Z7245,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),(R (R Z4198 u84 84) u90 90),Z7440,(R u72 Z383 72)⟩,⟨Z1295,(R Z5337 u90 90),Z1295,Z1295⟩,⟨Z2198,Z6190,Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R Z6941 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z696,Z4444,(R Z7566 u88 88),Z696⟩,⟨Z1492,(R (R Z5469 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6332 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),Z7041,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4712,Z7721,(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1786 u36 36),(R (R Z5763 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),Z6488,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z7175,Z3517,Z3517⟩⟩,⟨⟨Z1110,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1110,Z1110⟩,⟨(R (R Z2055 u8 8) u36 36),Z6078,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2859,Z6632,Z2859,Z2859⟩,⟨Z3738,(R Z7283 u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3813,(R Z7319 u88 88),(R u65 Z32 65)⟩,⟨Z1167,(R Z5256 u84 84),Z1167,Z1167⟩,⟨Z2131,Z6106,Z2131,Z2131⟩,⟨(R Z2909 u88 88),(R Z6680 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z481 u12 12),Z4262,(R (R Z7507 u88 88) u108 108),(R Z481 u12 12)⟩,⟨Z1356,Z5371,Z1356,Z1356⟩,⟨Z2303,Z6219,Z2303,Z2303⟩,⟨(R Z3118 u108 108),Z6978,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4526,Z7640,(R u15 Z731 15)⟩,⟨Z1529,(R Z5539 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2518 49),(R Z6379 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z7096,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z1045,(R Z5088 u90 90),Z7752,Z1045⟩,⟨Z1923,Z5825,Z1923,Z1923⟩,⟨(R Z2695 u84 84),Z6536,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3579,(R Z7203 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3860,Z7374,(R u1 Z213 1)⟩,⟨Z1195,(R Z5289 u84 84),Z1195,Z1195⟩,⟨Z2148,Z6138,Z2148,Z2148⟩,⟨(R u113 Z2955 113),Z6708,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4306,(R Z7527 u88 88),(R u79 Z557 79)⟩,⟨Z1396,Z5410,Z1396,Z1396⟩,⟨Z2345,Z6248,Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6997,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4580 u36 36) u100 100),Z7669,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5578 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2539 113),Z6408,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,Z7127,Z3324,Z3324⟩⟩,⟨⟨Z1074,(R (R Z5150 u36 36) u100 100),Z7801,Z1074⟩,⟨(R u38 Z1940 38),Z5947,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2743 113),Z6559,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,Z7225,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z281,Z4138,Z7411,Z281⟩,⟨Z1280,Z5320,Z1280,Z1280⟩,⟨Z2180,Z6166,Z2180,Z2180⟩,⟨Z3018,Z6910,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),(R Z4395 u90 90),(R Z7551 u88 88),(R u79 Z659 79)⟩,⟨Z1452,Z5443,Z1452,Z1452⟩,⟨Z2381,Z6292,Z2381,Z2381⟩,⟨(R u126 Z3222 126),Z7025,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z4664,Z7693,(R (R Z915 u66 66) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5669 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),Z6452,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3465,Z7161,Z3465,Z3465⟩⟩,⟨⟨Z1090,(R (R (R Z5198 u36 36) u84 84) u100 100),(R Z7835 u108 108),Z1090⟩,⟨Z2015,Z6052,Z2015,Z2015⟩,⟨(R u63 Z2815 63),Z6600,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3694,(R Z7252 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z406,(R Z4206 u84 84),Z7472,Z406⟩,⟨Z1299,Z5345,Z1299,Z1299⟩,⟨Z2235,Z6196,Z2235,Z2235⟩,⟨Z3086,(R Z6948 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z704,Z4458,Z7577,Z704⟩,⟨Z1497,Z5491,Z1497,Z1497⟩,⟨Z2454,Z6346,Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z7050,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z974,(R Z5057 u84 84),(R Z7726 u108 108),Z974⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5768 u36 36) u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u113 Z2632 113),Z6495,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z7180,Z3536,Z3536⟩⟩,⟨⟨Z1120,(R Z5218 u84 84),Z1120,Z1120⟩,⟨(R u72 Z2076 72),(R Z6083 u108 108),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2875,Z6644,Z2875,Z2875⟩,⟨Z3760,Z7287,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3826,Z7331,(R u1 Z42 1)⟩,⟨(R Z1176 u88 88),(R Z5262 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,(R Z6114 u88 88),Z2136,Z2136⟩,⟨(R u49 Z2920 49),(R Z6686 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4274 u36 36) u100 100),(R Z7511 u88 88),(R Z485 u12 12)⟩,⟨Z1369,(R (R Z5377 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2319,Z6224,Z2319,Z2319⟩,⟨(R Z3122 u108 108),Z6983,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z749 79),Z4542,Z7645,(R u79 Z749 79)⟩,⟨Z1540,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1540,Z1540⟩,⟨(R u113 Z2527 113),(R Z6387 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7106,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z1052,(R Z5103 u90 90),Z7758,Z1052⟩,⟨(R u38 Z1928 38),Z5839,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6542,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3593,(R Z7208 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3866,Z7392,(R u65 Z227 65)⟩,⟨(R Z1205 u8 8),(R Z5296 u84 84),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2152,Z6146,Z2152,Z2152⟩,⟨Z2965,Z6884,Z2965,Z2965⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R (R Z4330 u36 36) u100 100),(R (R Z7534 u88 88) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1403,(R Z5418 u90 90),Z1403,Z1403⟩,⟨(R u38 Z2350 38),Z6260,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u126 Z3210 126),Z7001,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4628,Z7677,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1627,Z5601,Z1627,Z1627⟩,⟨(R u49 Z2543 49),Z6420,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,Z7133,Z3378,Z3378⟩⟩,⟨⟨Z1078,(R (R Z5154 u36 36) u100 100),(R Z7808 u108 108),Z1078⟩,⟨(R u38 Z1944 38),Z6032,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2753,Z6564,Z2753,Z2753⟩,⟨Z3642,(R Z7233 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z4152 u36 36) u100 100),Z7426,(R u15 Z318 15)⟩,⟨(R Z1286 u90 90),(R Z5327 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2184 u108 108),Z6172,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3045 127),Z6915,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z683,(R Z4408 u90 90),(R Z7556 u88 88),Z683⟩,⟨Z1470,(R (R Z5454 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u126 Z2390 126),Z6304,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3226 126),(R Z7030 u108 108),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z926,Z4680,Z7706,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5713 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6464,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7165 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z1094,(R Z5203 u84 84),(R Z7847 u108 108),Z1094⟩,⟨Z2027,Z6059,Z2027,Z2027⟩,⟨(R u127 Z2840 127),(R Z6612 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,(R Z7267 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4224 u84 84),(R Z7490 u88 88),(R u65 Z434 65)⟩,⟨Z1303,Z5352,Z1303,Z1303⟩,⟨(R Z2240 u108 108),Z6202,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,(R (R Z6954 u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z714,Z4482,Z7586,Z714⟩,⟨Z1502,(R Z5510 u90 90),Z1502,Z1502⟩,⟨Z2477,(R Z6354 u88 88),Z2477,Z2477⟩,⟨(R u127 Z3256 127),Z7071,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z981,(R Z5062 u84 84),Z7733,Z981⟩,⟨Z1871,(R (R Z5772 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2636 113),Z6504,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,Z7185,Z3547,Z3547⟩⟩,⟨⟨(R Z1124 u88 88),(R (R Z5223 u84 84) u90 90),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2095,Z6088,Z2095,Z2095⟩,⟨Z2883,(R Z6656 u108 108),Z2883,Z2883⟩,⟨Z3764,(R Z7293 u88 88),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31490 ok31490)
