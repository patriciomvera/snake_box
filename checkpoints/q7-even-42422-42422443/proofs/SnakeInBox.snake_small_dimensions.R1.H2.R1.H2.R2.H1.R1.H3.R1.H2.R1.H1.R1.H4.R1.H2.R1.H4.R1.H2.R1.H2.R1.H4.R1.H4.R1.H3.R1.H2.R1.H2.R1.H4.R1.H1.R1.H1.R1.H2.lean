import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 1654858) (lf 57349)) (node (lf 86322065875085) (lf 927848737165393964) (lf 86322065875085) (lf 86322065875085)) (node (lf 1876165) (lf 7084306414808068325404) (lf 1876165) (lf 1876165)) (node (lf 13282160193960349040680) (lf 8855419045659984740416) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 22541666164743) (lf 3195205) (lf 129757136912476) (lf 22541666164743)) (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 130855776895118) (lf 6420241649148895789096) (lf 130855776895118) (lf 130855776895118)) (node (lf 16175194287) (lf 97865662087176) (lf 16175194287) (lf 16175194287))) (node (node (lf 11611119757) (lf 3482023) (lf 11611119757) (lf 11611119757)) (node (lf 95119232770189) (lf 6862891436130552741904) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254360342726) (lf 8855220876281263800364) (lf 135254360342726) (lf 135254360342726)) (node (lf 8121147495) (lf 107762072190996) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657349) (lf 774708756306296856) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 9298113855443775946768) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17181712544) (lf 9298023799943902789678) (lf 17181712544) (lf 17181712544)) (node (lf 139104664527069) (lf 97867675353126) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335431) (lf 3440927) (lf 134155183489116) (lf 1335431)) (node (lf 1319067) (lf 878307492130979886) (lf 1319067) (lf 1319067)) (node (lf 15637979273) (lf 8043555121041219354652) (lf 15637979273) (lf 15637979273)) (node (lf 7315742795) (lf 9150666037728258162766) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342520453) (lf 3244369) (lf 11342520453) (lf 11342520453)) (node (lf 1384489) (lf 963886881576763476) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 8043600163634562908200) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 7231790286609372577804) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1360147563759878158) (lf 8264898028930557345808) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 121510733439131) (lf 9297996777246626889772) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 111060607123476) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 1008913529116033048) (lf 5838921751) (lf 5838921751)) (node (lf 16711688345) (lf 8264843990133075312664) (lf 16711688345) (lf 16711688345)) (node (lf 1990891) (lf 9150593962542034059310) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 8707773021182350671910) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 111063828348996) (lf 2483200005)) (node (lf 6509830161) (lf 963877534855512118) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 7084387479601361141788) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 9298240000213807661152) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 15637749925) (lf 1117012567442522202) (lf 15637749925) (lf 15637749925)) (node (lf 51132995624981) (lf 8855301938875533361192) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 8117333081340843999244) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 878285499884830736) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 7084333429808762830864) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605853) (lf 8855392013067104190508) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284712) (lf 7748398213060121411620) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1261021641035644936) (lf 878307490923020316) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1126002723126591642) (lf 8264916047727113371672) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852564517) (lf 7822284280641524072506) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 7748434245155675324458) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 8117513257211776352326) (lf 2617319431)) (node (lf 417827) (lf 1008908582051905594) (lf 417827) (lf 417827)) (node (lf 1062970471896088716) (lf 8265069172313467502620) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091565) (lf 6567788562548890320904) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652997286160605188) (lf 3260771) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 6862972516324592599178) (lf 6198790635077291409424) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134705007206549) (lf 8855401018067335692328) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114419) (lf 129751768203276) (lf 16712114419) (lf 16712114419))) (node (node (lf 1220629) (lf 927848735286345744) (lf 1220629) (lf 1220629)) (node (lf 2007189) (lf 7822284257551779889168) (lf 2007189) (lf 2007189)) (node (lf 15101305045) (lf 7084369475098456277038) (lf 15101305045) (lf 15101305045)) (node (lf 16846119099) (lf 8560172045895129923620) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 878296496611885096) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 8043645190834743672856) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 8265069192104676802624) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 129754318340146) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548869) (lf 3326229) (lf 134153975529546) (lf 548869)) (node (lf 121506572181645) (lf 981891932693938220) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 8043537106642709839900) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 9150593972437638709312) (lf 16712016103) (lf 16712016103))) (node (node (lf 9739988966106397196292) (lf 3342661) (lf 134156257230956) (lf 9739988966106397196292)) (node (lf 88859811120682653817520134) (lf 1116999922857476160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510206993) (lf 7600833269868454576168) (lf 6510206993) (lf 6510206993)) (node (lf 16040911023) (lf 8117450172732132589576) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3228021) (lf 5301739535) (lf 5301739535)) (node (lf 95119165653132) (lf 8264843985735028801552) (lf 95119165653132) (lf 95119165653132)) (node (lf 1108003719927611542) (lf 7600878308063751618604) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798647) (lf 127553281785876) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235077) (lf 878301993096364056) (lf 117108257235077) (lf 117108257235077)) (node (lf 2039991) (lf 9298140877041540218896) (lf 2039991) (lf 2039991)) (node (lf 942187) (lf 9298086850338686091310) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 1359910) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1597579) (lf 3178789) (lf 107764085456946) (lf 1597579)) (node (lf 1269903) (lf 1008913530592428078) (lf 1269903) (lf 1269903)) (node (lf 15570878600) (lf 9297933718055750565916) (lf 15570878600) (lf 15570878600)) (node (lf 7181262891) (lf 9298122900026426048596) (lf 7181262891) (lf 7181262891))) (node (node (lf 6198790635083801870468) (lf 3277139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 1080980466318344259) (lf 57727112224777) (lf 57727112224777)) (node (lf 133604958691475) (lf 9297978760649094119464) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541480) (lf 6272631652368769122316) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140957193) (lf 3441021) (lf 1140957193) (lf 1140957193)) (node (lf 131403384971407) (lf 6420241635954756255760) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855771) (lf 8043645201829859950636) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259515496) (lf 120956211920916) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159251) (lf 1135014318682636312) (lf 12282159251) (lf 12282159251)) (node (lf 3959840795) (lf 7084306412609045069848) (lf 3959840795) (lf 3959840795)) (node (lf 1990819) (lf 9298276001523035996206) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 8707854085975643488294) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 9002956971651933814852) (lf 10000343173)) (node (lf 12953329821) (lf 1080963977066709046) (lf 12953329821) (lf 12953329821)) (node (lf 13624713357) (lf 8855274910680699322396) (lf 13624713357) (lf 13624713357)) (node (lf 13429734148749317144620) (lf 76974940848136) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3490139) (lf 13624369291) (lf 13624369291)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 8043708250025619996712) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 107761535320076) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 774708755769425936) (lf 5570256915) (lf 5570256915)) (node (lf 16308920467) (lf 8264925050528321617936) (lf 16308920467) (lf 16308920467)) (node (lf 68725718556701) (lf 8855401020266358947884) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255332443) (lf 9002776810074652622884) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268893321) (lf 963877533110681628) (lf 10268893321) (lf 10268893321)) (node (lf 3959791645) (lf 7084333434206809341976) (lf 3959791645) (lf 3959791645)) (node (lf 15638241477) (lf 9298023806540972556346) (lf 15638241477) (lf 15638241477)) (node (lf 17249018081) (lf 111062083518506) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3244349) (lf 9003002008747719229510) (lf 10134560903)) (node (lf 1466531) (lf 1116999922454822970) (lf 1466531) (lf 1466531)) (node (lf 7449731147) (lf 8043735265026314502172) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 6567806576947399835656) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049483) (lf 3211625) (lf 95118293049483) (lf 95118293049483)) (node (lf 8633913991695749628042) (lf 6862873421732043227152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9003002017000365523092) (lf 9298140890235679752232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 7231862348601457147924) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182728842672787832836) (lf 1008895936393117712) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 30239992635415) (lf 8855301925681393827856) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 7084387489496965791790) (lf 15101304989) (lf 15101304989)) (node (lf 8389615725) (lf 115459727441956) (lf 8389615725) (lf 8389615725))) (node (node (lf 12550627467) (lf 1008898686447255592) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 9298023787849274884120) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 7896161332227578953792) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 115461874925636) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 129756465823826) (lf 77978150488493595035746308)) (node (lf 990879889489084556) (lf 1080971124496269356) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503843527) (lf 9297915703657241051164) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 9298276011418640646208) (lf 16712016101) (lf 16712016101))) (node (node (lf 9740061028098951421956) (lf 3260743) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 100617059360903) (lf 963883583041880142) (lf 100617059360903) (lf 100617059360903)) (node (lf 184725470445584) (lf 8264916056523206393896) (lf 184725470445584) (lf 184725470445584)) (node (lf 62129856946281) (lf 8117513223126915891208) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 3375481) (lf 9731956871) (lf 9731956871)) (node (lf 1062944631225090188) (lf 6420223621556246741008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 67626072694859) (lf 9150404810258172526636) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130775) (lf 7305793440084505690132) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 878307490654584856) (lf 14295474325) (lf 14295474325)) (node (lf 16711606425) (lf 9150666003643397701648) (lf 16711606425) (lf 16711606425)) (node (lf 1925349) (lf 8855392014166615818286) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 134151559610406) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3309861) (lf 120958225186866) (lf 1089541)) (node (lf 2214830105) (lf 1135002774548742190) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 7600842270470639566876) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 8855446078252865290324) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 1333122667058069512) (lf 981902379597906006) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 8929206034056162730178) (lf 8855274917277769089064) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 90169349013516) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 3408255) (lf 88520417976457) (lf 88520417976457)) (node (lf 130853629116558) (lf 7600833256674315042832) (lf 130853629116558) (lf 130853629116558)) (node (lf 1126020867820175514) (lf 9298023798844391161900) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1693423836756607080) (lf 6272640672762163413028) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 14429905047) (lf 774704902311346204) (lf 14429905047) (lf 14429905047)) (node (lf 67623924883483) (lf 8855193843688383250456) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315726437) (lf 8265006136212335362102) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 111062083518506) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 134153572876356) (lf 11074117765)) (node (lf 15100813465) (lf 1135014320695902262) (lf 15100813465) (lf 15100813465)) (node (lf 15906611397) (lf 7822284264148849655836) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091627) (lf 81372987424776) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559947) (lf 3375457) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816082665643) (lf 1135030264486920288) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308438262509879364) (lf 9298086847040151207976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 129751768203276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 878301992559493136) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 6863008529720864587792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218715) (lf 8855419034664868462636) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 111061680865316) (lf 16980599027) (lf 16980599027))) (node (node (lf 720660063086346376) (lf 1008913529384468508) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8389140525) (lf 9297942723055982067736) (lf 8389140525) (lf 8389140525)) (node (lf 15906676901) (lf 8855392020763685584954) (lf 15906676901) (lf 15906676901)) (node (lf 9482761497348356702400) (lf 134151828045866) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 129755928952906) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028197556295) (lf 9298113862040845713436) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211051) (lf 107761266884616) (lf 7584211051) (lf 7584211051))) (node (node (lf 95117487743109) (lf 3195245) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964965) (lf 8043465042451602014224) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834326425623) (lf 9150666016837537234984) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114389) (lf 91269397528596) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182981046450943836164) (lf 1080971122617221136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1396180759362289686) (lf 7896134284241535614992) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 16980353181) (lf 9297996778346138517550) (lf 16980353181) (lf 16980353181)) (node (lf 8389501021) (lf 8560280132286187012132) (lf 8389501021) (lf 8389501021))) (node (node (lf 1286173) (lf 1134999476013858856) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 8265096191712208519192) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 9150539929242110165056) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 129755526299716) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1933420) (lf 1335429)) (node (lf 221207) (lf 1135014320024813612) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 7084324429206577840156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016041) (lf 9298113889528636407886) (lf 16712016041) (lf 16712016041))) (node (node (lf 11342520455) (lf 3244363) (lf 11342520455) (lf 11342520455)) (node (lf 8486322024707362447522) (lf 1080977171206242382) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 63228026216531) (lf 7822203205952626606120) (lf 63228026216531) (lf 63228026216531)) (node (lf 8657969261) (lf 9003001974662858768392) (lf 8657969261) (lf 8657969261))) (node (node (lf 13892706443) (lf 3473785) (lf 13892706443) (lf 13892706443)) (node (lf 61026049810447) (lf 7600815242275805528080) (lf 61026049810447) (lf 61026049810447)) (node (lf 12765696388745191374874) (lf 7822257251347178405932) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16577781975) (lf 9002893894868871446548) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910035) (lf 963859940656201752) (lf 1677910035) (lf 1677910035)) (node (lf 1384601) (lf 6420169582758764707864) (lf 1384601) (lf 1384601)) (node (lf 1925351) (lf 8855401021365870575662) (lf 1925351) (lf 1925351)) (node (lf 1720445434587955310) (lf 8707745999584586399782) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 7748524331441874059332) (lf 4630585349)) (node (lf 2214797329) (lf 864791194952532022) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 8855220867485170778140) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 9298276022413756923988) (lf 16846250155) (lf 16846250155))) (node (node (lf 80396297311661228071944203) (lf 3408215) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11342766217) (lf 1117010368419266646) (lf 11342766217) (lf 11342766217)) (node (lf 8929206034056095482002) (lf 7822284270745919422504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 91268860657676) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170764) (lf 3539327) (lf 87970662170764) (lf 87970662170764)) (node (lf 11289920815357227327522) (lf 9150359758868735950864) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725987057755) (lf 9150512896649229615148) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 8707610890496253411364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143619751945) (lf 878301993364799516) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 6862963498122637312024) (lf 102816283967642) (lf 102816283967642)) (node (lf 7852630117) (lf 9298113876334496874550) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 127554758180906) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 9003056050843736145988) (lf 13221798021)) (node (lf 8265006124671490523280) (lf 927848738104918074) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129757137682628) (lf 8855301932278463594524) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906726061) (lf 8707601867903835865096) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887580933094851559428) (lf 3514795) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 1135039060579942512) (lf 129205167038635) (lf 129205167038635)) (node (lf 134705007206611) (lf 9150539916047970631720) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 107761535320076) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013756563) (lf 864780748316999696) (lf 12013756563) (lf 12013756563)) (node (lf 12013838485) (lf 7084387473004291375120) (lf 12013838485) (lf 12013838485)) (node (lf 121510733455517) (lf 9298167914032467279916) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315739) (lf 127554355527716) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 1116999920441557020) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656265326620) (lf 9297996766251510611992) (lf 1423205656265326620) (lf 1423205656265326620)) (node (lf 9003074085041038983332) (lf 9298276008120105762874) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3219847) (lf 115460666966066) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 129756465823826) (lf 7305658333200028598407)) (node (lf 15369314469) (lf 963875884313002048) (lf 15369314469) (lf 15369314469)) (node (lf 113813078204559) (lf 8855446047466539712540) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 127552476479496) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611021453) (lf 3342701) (lf 11611021453) (lf 11611021453)) (node (lf 3020201997) (lf 9297843639466133225488) (lf 3020201997) (lf 3020201997)) (node (lf 1540295949585891350) (lf 7600842279266732589100) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16443547861) (lf 93468420816916) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235091) (lf 1135014318145765392) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388723) (lf 8043735258429244735504) (lf 16577388723) (lf 16577388723)) (node (lf 17181712604) (lf 8043645202929371578414) (lf 17181712604) (lf 17181712604)) (node (lf 139105067180253) (lf 9003074047650059616292) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 837764099630121004) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 8855446045267516456984) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642343) (lf 8855401031261475225664) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 120959567364166) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 120959835799626) (lf 90117)) (node (lf 121506572230797) (lf 954870334929666092) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613957) (lf 7600815248872875294748) (lf 1613957) (lf 1613957)) (node (lf 13282196222757368004648) (lf 9150566950839874437184) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13745036271621) (lf 3227973) (lf 134155183489116) (lf 13745036271621)) (node (lf 30239724216359) (lf 1008913531800387648) (lf 30239724216359) (lf 30239724216359)) (node (lf 130855776862350) (lf 6715389554328785485864) (lf 130855776862350) (lf 130855776862350)) (node (lf 16040943823) (lf 8117369107938839773192) (lf 16040943823) (lf 16040943823))) (node (node (lf 6346382602072256233604) (lf 3506545) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 7084252365015470014480) (lf 130303739125925) (lf 130303739125925)) (node (lf 118211594469526) (lf 9150368781461153497132) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147479) (lf 108861583835156) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537345173) (lf 878296495538143256) (lf 10537345173) (lf 10537345173)) (node (lf 1581239) (lf 8855401004873196158992) (lf 1581239) (lf 1581239)) (node (lf 876645) (lf 7822347324439237607470) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 107763280150566) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3473695) (lf 129757942218856) (lf 1597575)) (node (lf 1319063) (lf 927848737299611694) (lf 1319063) (lf 1319063)) (node (lf 15570878660) (lf 8264916049926136627228) (lf 15570878660) (lf 15570878660)) (node (lf 7315742763) (lf 9298239990318203011150) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268844169) (lf 3293521) (lf 10268844169) (lf 10268844169)) (node (lf 22542605918217) (lf 981901280086278228) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211795902611) (lf 8264961092519480180776) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837160) (lf 81373255860236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 1360147563759845390) (lf 8855193839290336739344) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 138003542139083) (lf 7600923344060025405484) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393833) (lf 115458653700116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893331) (lf 1080953530968047640) (lf 10268893331) (lf 10268893331)) (node (lf 1116998272919339160) (lf 9297861658262689251352) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1925315) (lf 9298167915131978907694) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 9002920926362240368678) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 9002920942854914785348) (lf 4630683653)) (node (lf 6510092321) (lf 981891933365026870) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 7600896313666168111132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 9298276037806919712880) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 1135026963804553306) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158341) (lf 9150449844055423057960) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 8707628891700623392780) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 734172510832263184) (lf 1812111379) (lf 1812111379)) (node (lf 16308953267) (lf 7600842263873569800208) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057749) (lf 9150539918246993887276) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 93469494558756) (lf 2056315) (lf 2056315))) (node (node (lf 1261025489527685128) (lf 927831143905607708) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4362559533) (lf 8855211858086892765208) (lf 4362559533) (lf 4362559533)) (node (lf 6778560549) (lf 8265006138411358617658) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 9002812842170206535722) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 9002956972751445442630) (lf 4764803079)) (node (lf 1351843) (lf 1008913531397734458) (lf 1351843) (lf 1351843)) (node (lf 129757137633420) (lf 8855364982673246896156) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175177901) (lf 8560036922513145774088) (lf 16175177901) (lf 16175177901))) (node (node (lf 86321394720907) (lf 3309923) (lf 86321394720907) (lf 86321394720907)) (node (lf 8633913991695816810658) (lf 6346364587667236257808) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1098999269653364932) (lf 9298122875837170237480) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549875) (lf 134149814779916) (lf 16980549875) (lf 16980549875))) (node (node (lf 46730922074131) (lf 954870333050617872) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443023509) (lf 7896071233846752313360) (lf 16443023509) (lf 16443023509)) (node (lf 139103322218709) (lf 7822239238048180518958) (lf 139103322218709) (lf 139103322218709)) (node (lf 9298289549712696230074) (lf 8707745998485074772004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 783718705078321192) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 8265006119719660945432) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 8855365002464456196160) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 134152364916786) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3375385) (lf 1720402) (lf 90119)) (node (lf 720662262378037388) (lf 1008900885470511148) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 8264898035527627112476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257833) (lf 9298167925027583557696) (lf 15638257833) (lf 15638257833))) (node (node (lf 9740061023700435124228) (lf 3162439) (lf 9003074085033454960744) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 1135012670153392192) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583948817) (lf 7822194198753371848744) (lf 7583948817) (lf 7583948817)) (node (lf 16040714415) (lf 8560172030501967134728) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 3277173) (lf 5301723147) (lf 5301723147)) (node (lf 129753983303844) (lf 8855139796094808195088) (lf 129753983303844) (lf 129753983303844)) (node (lf 1794139) (lf 7822239236948668891180) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 129752305074196) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295441557) (lf 837759151089598488) (lf 14295441557) (lf 14295441557)) (node (lf 12953510041) (lf 8855446040869469945872) (lf 12953510041) (lf 12953510041)) (node (lf 876611) (lf 7896161322331974303790) (lf 876611) (lf 876611)) (node (lf 1139548161054703836) (lf 120957419880486) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3195173) (lf 8707746006181656166450) (lf 1335443)) (node (lf 1237135) (lf 1080959579020197934) (lf 1237135) (lf 1237135)) (node (lf 15570862216) (lf 6715398554930970476572) (lf 15570862216) (lf 15570862216)) (node (lf 16040960235) (lf 8265123246295321624660) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3293523) (lf 1138699) (lf 1138699)) (node (lf 1333088032240467976) (lf 1080980471888609364) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 133605361377491) (lf 7084387486198430908456) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663525096) (lf 90169349013516) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 2214731785) (lf 3506557) (lf 2214731785) (lf 2214731785)) (node (lf 96218677297294) (lf 6715389541134645952528) (lf 96218677297294) (lf 96218677297294)) (node (lf 1126020867820241098) (lf 8265006130714777223212) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1693423836756623476) (lf 127553281785876) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14429642899) (lf 756694358065217564) (lf 14429642899) (lf 14429642899)) (node (lf 8254873651) (lf 7822176175558769311768) (lf 8254873651) (lf 8254873651)) (node (lf 1597603) (lf 7600923349557583544374) (lf 1597603) (lf 1597603)) (node (lf 8658067577) (lf 9003056034351061729318) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074084997) (lf 3440943) (lf 120959433146436) (lf 11074084997)) (node (lf 15100813469) (lf 1080971125167358006) (lf 15100813469) (lf 15100813469)) (node (lf 15906611403) (lf 9150422815860589019164) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314407980) (lf 6051198663690790535176) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 32438747504683) (lf 1117015863829921888) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995510293) (lf 8265069178910537269288) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 1146892) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 878296495001272336) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 8855220860888101011472) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492372788973043740) (lf 9150548925446248644652) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8255332411) (lf 97867541135396) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805780629) (lf 981874339434151964) (lf 10805780629) (lf 10805780629)) (node (lf 8389091373) (lf 7822203197156533583896) (lf 8389091373) (lf 8389091373)) (node (lf 15638241445) (lf 7822347331036307374138) (lf 15638241445) (lf 15638241445)) (node (lf 17248952545) (lf 9002920928561263624234) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 115462277578826) (lf 11208302727)) (node (lf 1351717) (lf 1135009371618508858) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 8265096193911231774748) (lf 7449731143) (lf 7449731143)) (node (lf 16980484269) (lf 7231889363602151653384) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537246859) (lf 3309929) (lf 10537246859) (lf 10537246859)) (node (lf 1417261) (lf 7084234350616960499728) (lf 1417261) (lf 1417261)) (node (lf 1098999269653250196) (lf 8855446054063609479208) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980582645) (lf 90169885884436) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980732527781374738436) (lf 1008913528579162128) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 9150449830861283524624) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218653) (lf 7822257252446690033710) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 120957285662756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 1008913530189774888) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 7822347312344609701912) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8043735284817523802176) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 1605700) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 134154512400466) (lf 1106053)) (node (lf 990878240020267148) (lf 1116987276527599660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13893165191) (lf 6420241642551826022428) (lf 13893165191) (lf 13893165191)) (node (lf 15638241449) (lf 8043735292514105196622) (lf 15638241449) (lf 15638241449))) (node (node (lf 92918464454791) (lf 3293511) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875364007) (lf 981897981551394894) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 8855211866882985787432) (lf 1728595) (lf 1728595)) (node (lf 7584211053) (lf 120955406614536) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745239183) (lf 3408249) (lf 11745239183) (lf 11745239183)) (node (lf 129753983254668) (lf 6715371526736136437776) (lf 129753983254668) (lf 129753983254668)) (node (lf 67626072694811) (lf 9297978762848117375020) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130743) (lf 7748515297854340235284) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 927848735823216664) (lf 14295408773) (lf 14295408773)) (node (lf 1581225) (lf 9298239956233342550032) (lf 1581225) (lf 1581225)) (node (lf 1990885) (lf 9150539919346505515054) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 7453286337776762372134) (lf 1007735) (lf 1007735)))) (node (node (node (lf 872488965) (lf 3326245) (lf 129754318340146) (lf 872488965)) (node (lf 2214830097) (lf 1135014320159031342) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 7822203199355556839452) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 9298167936022699835476) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3424597) (lf 5033271307) (lf 5033271307)) (node (lf 11342766245) (lf 1008923975214694486) (lf 11342766245) (lf 11342766245)) (node (lf 8043744303020015894674) (lf 9150422822457658785832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896947) (lf 8117306059743079727116) (lf 7986896947) (lf 7986896947))) (node (node (lf 720655664502898824) (lf 3441023) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1071952929991475342) (lf 7822194185559232315408) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1126020317460381850) (lf 7822347323339725979692) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136905775554793) (lf 91270471270436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7896026202252887867526) (lf 783715955829489692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 9150341748868272947224) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 8855301946572114755638) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 115460130095146) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 8560280149878373056580) (lf 13221601413)) (node (lf 12953329809) (lf 864793393975787578) (lf 12953329809) (lf 12953329809)) (node (lf 14832672909) (lf 7896071240443822080028) (lf 14832672909) (lf 14832672909)) (node (lf 16175177963) (lf 6125057697579801018376) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944059559941) (lf 3408225) (lf 15944059559941) (lf 15944059559941)) (node (lf 96218878664843) (lf 1117024659922944112) (lf 96218878664843) (lf 96218878664843)) (node (lf 12544308438262509879316) (lf 8043735271623384268840) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306045013) (lf 134149814779916) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161191059) (lf 837759150552727568) (lf 14161191059) (lf 14161191059)) (node (lf 1466533) (lf 7084369458605781860368) (lf 1466533) (lf 1466533)) (node (lf 123709890977949) (lf 9298140892434703007788) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 115459727441956) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 1080953531236483100) (lf 1269787) (lf 1269787)) (node (lf 8389140509) (lf 7822239225953552613400) (lf 8389140509) (lf 8389140509)) (node (lf 16443547845) (lf 9298113878533520130106) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 8707854088174666743850) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 134153975529546) (lf 11208417415)) (node (lf 10773348921001831055364) (lf 954868685058244672) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 43435743043599) (lf 9298122869240100470812) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 115457848393736) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940485) (lf 3244397) (lf 9731940485) (lf 9731940485)) (node (lf 3020251149) (lf 8264825971336519286800) (lf 3020251149) (lf 3020251149)) (node (lf 65426780905495) (lf 9298239969427482083368) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 7231871355800711905300) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981046451145187332) (lf 1116982327450206224) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1396180759362191382) (lf 8855364976076177129488) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 9298167940976811344028) (lf 7600923345159537033262) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658419804) (lf 8707854084876131860516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944730714125) (lf 1135014319756378152) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 8855392002071987912728) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 9298113881832055013440) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 134153572876356) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1998964) (lf 1597573)) (node (lf 221199) (lf 819750800632234030) (lf 221199) (lf 221199)) (node (lf 15637995717) (lf 7600833263271384809500) (lf 15637995717) (lf 15637995717)) (node (lf 9150666052579048063144) (lf 8265123242996786741326) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 92918464454789) (lf 3293515) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 1080977173353726030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438002440724053245970) (lf 8264925063722461151272) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242088) (lf 9003056017858387312648) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3506553) (lf 11745222791) (lf 11745222791)) (node (lf 61026049777679) (lf 7822176171160722800656) (lf 61026049777679) (lf 61026049777679)) (node (lf 12765696388745191309338) (lf 8264979109117012951084) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16577781943) (lf 7748524305053594992660) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910023) (lf 963877532842246168) (lf 1677910023) (lf 1677910023)) (node (lf 2039977) (lf 6862891440528599253016) (lf 2039977) (lf 2039977)) (node (lf 1990887) (lf 9298122879135705120814) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 9002893904764476096550) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 108864805060676) (lf 1409392645)) (node (lf 4362346521) (lf 878307492667850806) (lf 4362346521) (lf 4362346521)) (node (lf 15772377291) (lf 9150368772665060474908) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 8855446081551400173658) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 15637749927) (lf 1135024766928781398) (lf 15637749927) (lf 15637749927)) (node (lf 1744981) (lf 7896071247040891846696) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 93467883945996) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170760) (lf 107214866432035) (lf 87970662170760) (lf 87970662170760)) (node (lf 11289920813158002606098) (lf 9297933711458680799248) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555816989) (lf 9298086849239174463532) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018101) (lf 9002758795676143108132) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330320810210796666888) (lf 837759151358033948) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 137451504287914) (lf 7084324427007554584600) (lf 137451504287914) (lf 137451504287914)) (node (lf 7315693637) (lf 9298122883533751631926) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 129753781469226) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7231862348606289805445) (lf 3326259) (lf 9003074065242245660740) (lf 7231862348606289805445)) (node (lf 303139) (lf 954870335869190202) (lf 303139) (lf 303139)) (node (lf 120959836651660) (lf 9150449837458353291292) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104396091621) (lf 9002749773083725561864) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652990688889487364) (lf 3539297) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816082649227) (lf 1135043456478969976) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785941) (lf 9298113868637915480104) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250566740) (lf 8117477196528920117260) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161240211) (lf 864770297789153296) (lf 14161240211) (lf 14161240211)) (node (lf 16443138197) (lf 8264979093723850162192) (lf 16443138197) (lf 16443138197)) (node (lf 16980353243) (lf 9150666019036560490540) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 129753378816036) (lf 16846315707) (lf 16846315707))) (node (node (lf 85232590957988797898440714) (lf 1134996726765027356) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1581121) (lf 7600923333064909127704) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7822347334334842257472) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 1458226) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3522881) (lf 134154512400466) (lf 1122313)) (node (lf 11611185285) (lf 963877535526600768) (lf 11611185285) (lf 11611185285)) (node (lf 131405532684431) (lf 9298167905236374257692) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 129751499767816) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234853) (lf 6198808649475800924176) (lf 7315234853) (lf 7315234853)) (node (lf 1540295949585793046) (lf 7822203208151649861676) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 9298276040563618513108) (lf 93468420816916) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312403) (lf 734172511369134104) (lf 10537312403) (lf 10537312403)) (node (lf 12282290327) (lf 8265096187314162008080) (lf 12282290327) (lf 12282290327)) (node (lf 15101296800) (lf 8265006131814288850990) (lf 15101296800) (lf 15101296800)) (node (lf 141304224719085) (lf 93469628776486) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6241361941) (lf 864785697394393132) (lf 6241361941) (lf 6241361941)) (node (lf 11953940565910645915652) (lf 6346436651858344083484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500754985) (lf 9150548936441364922432) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457297) (lf 127556637229126) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 127556905664586) (lf 155653)) (node (lf 88521223348365) (lf 963864889196724268) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295801989) (lf 7822176177757792567324) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803303) (lf 9298140903429819285568) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 22541129293829) (lf 3260741) (lf 129757942218856) (lf 22541129293829)) (node (lf 56628003282983) (lf 1080969474624847936) (lf 56628003282983) (lf 56628003282983)) (node (lf 1071970524325265550) (lf 6862963506918730334248) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943791) (lf 8560090965708674318344) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3539313) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 7600761199080276983824) (lf 130303739125901) (lf 130303739125901)) (node (lf 135254360342678) (lf 9297942734051098345516) (lf 135254360342678) (lf 135254360342678)) (node (lf 8121147447) (lf 1212436) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525703317) (lf 783715955561054232) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499305) (lf 8265123208911926280208) (lf 1499305) (lf 1499305)) (node (lf 942181) (lf 8265069182209072152622) (lf 942181) (lf 942181)) (node (lf 1153060609606975724) (lf 111061815083046) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1204363) (lf 3490079) (lf 134155988795496) (lf 1204363)) (node (lf 1319055) (lf 954858789453594670) (lf 1319055) (lf 1319055)) (node (lf 13289160840) (lf 8855211860285916020764) (lf 13289160840) (lf 13289160840)) (node (lf 7449960523) (lf 8265105231896812109908) (lf 7449960523) (lf 7449960523))) (node (node (lf 11342585993) (lf 3162451) (lf 11342585993) (lf 11342585993)) (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361361107) (lf 8855256902879259574312) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124990184) (lf 8117234002149041668108) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1140973581) (lf 3391869) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 9150341744470226436112) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733373595) (lf 7822284272944942678060) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926621122665) (lf 8117513229723985657876) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893319) (lf 1080971123154092056) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 6346436649659320827928) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 9150666020136072118318) (lf 1925283) (lf 1925283)) (node (lf 2023663) (lf 9002956955159259398182) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3260715) (lf 115461874925636) (lf 4630814725)) (node (lf 10805813401) (lf 1008906383028650038) (lf 10805813401) (lf 10805813401)) (node (lf 14832722117) (lf 7822257242551085383708) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930605) (lf 76974940848136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3440987) (lf 13624270987) (lf 13624270987)) (node (lf 15637749897) (lf 1135026965952036954) (lf 15637749897) (lf 15637749897)) (node (lf 46734814781461) (lf 9298023796645367906344) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 9002776796880513089548) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 878287698908119056) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 7822203192758487072784) (lf 12550824083) (lf 12550824083)) (node (lf 53332555767837) (lf 9298113870836938735660) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 8117333094534983532580) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261025489527668744) (lf 927848736091652124) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4362559517) (lf 9297933715856727310360) (lf 4362559517) (lf 4362559517)) (node (lf 15906709733) (lf 8855301948771138011194) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 107763548586026) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 129755660517446) (lf 4765048839)) (node (lf 1368227) (lf 1080966176089964602) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 9298086840443081441308) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 9002758780282980319240) (lf 16980484325) (lf 16980484325))) (node (node (lf 95117487743115) (lf 3342691) (lf 95117487743115) (lf 95117487743115)) (node (lf 8633859947400709554314) (lf 6420151563962208682000) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990909030104334484) (lf 8265123222106065813544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662549) (lf 8560280119092047478796) (lf 16443662549) (lf 16443662549))) (node (node (lf 46731190542357) (lf 963877532305375248) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152365310100) (lf 8043645186436697161744) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709890928797) (lf 8264961095818015064110) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 9002893903664964468772) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 837761900606865448) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 8855301930079440338968) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 9150512907644345892928) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 108864805060676) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 120960372670546) (lf 155659)) (node (lf 8117288054694580748428) (lf 1008913530458210348) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 8855193845887406506012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803301) (lf 9150666030031676768320) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9740061028098481635332) (lf 3211591) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96218610196615) (lf 1135014321366990912) (lf 96218610196615) (lf 96218610196615)) (node (lf 7584096273) (lf 7895981175048344272936) (lf 7584096273) (lf 7584096273)) (node (lf 8855513644349823500462) (lf 8707745983091911983112) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3309941) (lf 5301985295) (lf 5301985295)) (node (lf 1062944631225090188) (lf 9297861653864642740240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398278219) (lf 8264961094718503436332) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130803) (lf 134150351650836) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312389) (lf 878304192119652376) (lf 10537312389) (lf 10537312389)) (node (lf 16711688375) (lf 9150593946049359642640) (lf 16711688375) (lf 16711688375)) (node (lf 106994141370981130044981282) (lf 8043735274921919152174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609204256988) (lf 127554489745446) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1597587) (lf 3227941) (lf 111062620389426) (lf 1597587)) (node (lf 87971266216078) (lf 1080971124630487086) (lf 87971266216078) (lf 87971266216078)) (node (lf 1663051) (lf 6862972507520915324956) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 8855419056655101018196) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3342675) (lf 1006739467) (lf 1006739467)) (node (lf 1333122667058085924) (lf 1117009268907638868) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 120410953375891) (lf 7822257249148155150376) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 7231862344203410636812) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 130853629149350) (lf 6862963493724590800912) (lf 130853629149350) (lf 130853629149350)) (node (lf 990912328639266970) (lf 8855301941074556616748) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1693419988264583272) (lf 129752305074196) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282159239) (lf 774704900767768604) (lf 12282159239) (lf 12282159239)) (node (lf 3959775259) (lf 8043537104443686584344) (lf 3959775259) (lf 3959775259)) (node (lf 8929278100447367282850) (lf 7822284278442500816950) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 97867943788586) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 127556503011396) (lf 13221568645)) (node (lf 10805780625) (lf 1116999922186387510) (lf 10805780625) (lf 10805780625)) (node (lf 14832722061) (lf 9297996768450533867548) (lf 14832722061) (lf 14832722061)) (node (lf 13429788191944845590572) (lf 81372987424776) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 1117015865977405536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045589) (lf 8855364989270316662824) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 120955675049996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 783715955024183312) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 9150368766067990708240) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709890978005) (lf 9298122878036193493036) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255266875) (lf 107763145932836) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268876937) (lf 981891931620196380) (lf 10268876937) (lf 10268876937)) (node (lf 8389091357) (lf 8264925054926368129048) (lf 8389091357) (lf 8389091357)) (node (lf 16443613413) (lf 9298086856935755857978) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 8117513241818613563434) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355786375) (lf 3326269) (lf 8117513259410799607882) (lf 13355786375)) (node (lf 10773096719422698307588) (lf 1135014320964337722) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5302181903) (lf 8855392004271011168284) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368016167084) (lf 8560054936911655288840) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988683) (lf 3342697) (lf 11610988683) (lf 11610988683)) (node (lf 3020251173) (lf 7600743184681767469072) (lf 3020251173) (lf 3020251173)) (node (lf 1761367) (lf 9150593959243499175976) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 8117306064141126238228) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10182981046451145187346) (lf 1080953530431176720) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1396146124410372118) (lf 9298023783451228373008) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16980353237) (lf 8264979110216524578862) (lf 16980353237) (lf 16980353237)) (node (lf 8389566573) (lf 129753378816036) (lf 8389566573) (lf 8389566573))) (node (node (lf 14698373275) (lf 1080956280485314600) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 8265069170114444247064) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 8265096213702441074752) (lf 16040911015) (lf 16040911015)) (node (lf 3391755) (lf 120959433146436) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1802332) (lf 1138821)) (node (lf 990879889489035404) (lf 1116999921515298860) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503909063) (lf 6715389547731715719196) (lf 15503909063) (lf 15503909063)) (node (lf 16712081641) (lf 8265096221399022469198) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731907719) (lf 3162443) (lf 9731907719) (lf 9731907719)) (node (lf 127005875298439) (lf 1008919577168183374) (lf 127005875298439) (lf 127005875298439)) (node (lf 50033618231379) (lf 9150359772062875484200) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211049) (lf 129751499767816) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892722831) (lf 3424633) (lf 13892722831) (lf 13892722831)) (node (lf 1433647) (lf 6862945479326081286160) (lf 1433647) (lf 1433647)) (node (lf 12765696388745191374922) (lf 7084387488397454164012) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16577880279) (lf 107762072190996) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822122132367603810436) (lf 954852741401444376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581209) (lf 6198808653873847435288) (lf 1581209) (lf 1581209)) (node (lf 1876163) (lf 9298113871936450363438) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 7748515307749944885286) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 134152364916786) (lf 1409359877)) (node (lf 4362346525) (lf 837769597188259894) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 7895990175650529263644) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 9150666041026793046100) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3539285) (lf 2885902347) (lf 2885902347)) (node (lf 92919941079177) (lf 1008923977362178134) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929188018558074372242) (lf 9297996775047603634216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332435) (lf 9002749775282748817420) (lf 8255332435) (lf 8255332435))) (node (node (lf 720655664502898824) (lf 3473791) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 8264916043329066860560) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 8265069181109560524844) (lf 1810525) (lf 1810525)) (node (lf 16712130805) (lf 7453232293481722200100) (lf 16712130805) (lf 16712130805))) (node (node (lf 1253401) (lf 878297595318222876) (lf 1253401) (lf 1253401)) (node (lf 138001260109979) (lf 9297915701458217795608) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 8265096208204882935862) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 1392682) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 9003002007648207601732) (lf 11074183301)) (node (lf 15100813457) (lf 878307492936286266) (lf 15100813457) (lf 15100813457)) (node (lf 15906414733) (lf 8043645193033766928412) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 90169080578056) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740957921293) (lf 3440993) (lf 24740957921293) (lf 24740957921293)) (node (lf 129204361732267) (lf 1117024662070427760) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726246480931749908) (lf 8265096200508301541416) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724936103172250681444) (lf 97865930522636) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 878304191582781456) (lf 12013723795) (lf 12013723795)) (node (lf 1466517) (lf 7896026197850478526480) (lf 1466517) (lf 1466517)) (node (lf 14832853205) (lf 8855446056262632734764) (lf 14832853205) (lf 14832853205)) (node (lf 16980599003) (lf 1343524) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 1080971123422527516) (lf 3959660571) (lf 3959660571)) (node (lf 8388976669) (lf 7084387477402337886232) (lf 8388976669) (lf 8388976669)) (node (lf 16443547813) (lf 9298167921729048674362) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 9003001993354556440618) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 120960372670546) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 954870336271843392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920480632667160590) (lf 8265123215508996046876) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584210991) (lf 1114120) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293082253) (lf 3260781) (lf 95118293082253) (lf 95118293082253)) (node (lf 7315234859) (lf 8855121781696298680336) (lf 7315234859) (lf 7315234859)) (node (lf 1540295949585891398) (lf 9298275998224501112872) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16980549861) (lf 7748380189865518874644) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657363) (lf 1116999919636250640) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388647) (lf 9150512881256066826256) (lf 12282388647) (lf 12282388647)) (node (lf 1843297) (lf 7822284274044454305838) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 8707908128071660404772) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237069845) (lf 783720904101576748) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459221260487139394) (lf 9150539907251877609496) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870068535266164902) (lf 8043744292016778559552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 115462009143366) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 127558113624156) (lf 1138823)) (node (lf 188431) (lf 837765199141748782) (lf 188431) (lf 188431)) (node (lf 13356277897) (lf 7822194192156302082076) (lf 13356277897) (lf 13356277897)) (node (lf 1925227) (lf 9150593980134220103758) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 3457359) (lf 9731907717) (lf 9731907717)) (node (lf 8486322021408760414342) (lf 1117005970372755534) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020455122562727954) (lf 9150368779262130241576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107241) (lf 6051198665889813790732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706439) (lf 3539321) (lf 13892706439) (lf 13892706439)) (node (lf 1360112928808026126) (lf 7895963147455695224848) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 121510733439179) (lf 8855274919476792344620) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 9002902902068126203924) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 981891931351760920) (lf 3691192343) (lf 3691192343)) (node (lf 2039961) (lf 7084252369413516525592) (lf 2039961) (lf 2039961)) (node (lf 1892547) (lf 8855419035764380090414) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 7748542329347709157414) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 8707755023276515573828) (lf 2483134469)) (node (lf 6509830169) (lf 927848737836482614) (lf 6509830169) (lf 6509830169)) (node (lf 14698504331) (lf 9297942725255005323292) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023324234301610) (lf 9298167939321234718810) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3490135) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402121) (lf 1008926176385433690) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995625029) (lf 8043645199630836695080) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 7231889365801174908940) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662154376) (lf 138551552344099) (lf 87970662154376) (lf 87970662154376)) (node (lf 11289920815357025861650) (lf 6715398548333900709904) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605909) (lf 7896161321232462676012) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114409) (lf 93469494558756) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330320810210796666888) (lf 878304192388087836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 137451504287898) (lf 7600833261072361553944) (lf 137451504287898) (lf 137451504287898)) (node (lf 7315693605) (lf 9298239977124063477814) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 134151828045866) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1105927) (lf 3359031) (lf 7748542346939895201862) (lf 1105927)) (node (lf 319523) (lf 963877535123947578) (lf 319523) (lf 319523)) (node (lf 129755929673868) (lf 9298023790048298139676) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 6272640657369000624136) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652997286160605194) (lf 3162467) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129205167055019) (lf 1135043458626453624) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470319301) (lf 8043744278822639026216) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 9002920912068589207564) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 878307490117713936) (lf 14161436819) (lf 14161436819)) (node (lf 1351829) (lf 9297996761853464100880) (lf 1351829) (lf 1351829)) (node (lf 14832853149) (lf 9298239971626505338924) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 134151425392676) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 10537361555) (lf 10537361555)) (node (lf 175930450911264) (lf 7822284261949826400280) (lf 175930450911264) (lf 175930450911264)) (node (lf 7047274567) (lf 7896134310629814681664) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 120958225186866) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 9003002015344788996178) (lf 13745036271623)) (node (lf 15369347237) (lf 981890282822516800) (lf 15369347237) (lf 15369347237)) (node (lf 130855776895174) (lf 9298239962830412316700) (lf 130855776895174) (lf 130855776895174)) (node (lf 16175194343) (lf 134149546344456) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 3375473) (lf 10537246853) (lf 10537246853)) (node (lf 59926403915789) (lf 6346382602065745772560) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 7895990184446622285868) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 8117333085738890510356) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 878287699444989976) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577388711) (lf 8855391997673941401616) (lf 16577388711) (lf 16577388711)) (node (lf 140752589652128) (lf 8855301942174068244526) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224719069) (lf 7453250308979743342630) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6241361933) (lf 878307491996762156) (lf 6241361933) (lf 6241361933)) (node (lf 11953940565910645915652) (lf 6420223628153316507676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642341) (lf 9298122889031309770816) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 129755660517446) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 129755928952906) (lf 286725)) (node (lf 121506840682637) (lf 981879287706239020) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369674949) (lf 7895963154052764991516) (lf 15369674949) (lf 15369674949)) (node (lf 16175145191) (lf 8855446067257749012544) (lf 16175145191) (lf 16175145191))) (node (node (lf 22541666230281) (lf 3293509) (lf 134155988795496) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 1080971125838446656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7584096335) (lf 7084324435803647606824) (lf 7584096335) (lf 7584096335)) (node (lf 16040911055) (lf 107761266884616) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3178869) (lf 3154255887) (lf 3154255887)) (node (lf 130303739076749) (lf 7822122127965194256400) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254360244374) (lf 7084369473998944649260) (lf 135254360244374) (lf 135254360244374)) (node (lf 7986798679) (lf 120956211920916) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268876933) (lf 878297595049787416) (lf 10268876933) (lf 10268876933)) (node (lf 1499289) (lf 8855419019271705673744) (lf 1499289) (lf 1499289)) (node (lf 876647) (lf 8855364992568851546158) (lf 876647) (lf 876647)) (node (lf 1153060609606975708) (lf 115459861659686) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335435) (lf 3522847) (lf 134156257230956) (lf 1335435)) (node (lf 1269911) (lf 954870335063883822) (lf 1269911) (lf 1269911)) (node (lf 127556637982856) (lf 9150359765465805717532) (lf 127556637982856) (lf 127556637982856)) (node (lf 8255266891) (lf 8855401042256591503444) (lf 8255266891) (lf 8255266891))) (node (node (lf 11342651529) (lf 3227987) (lf 11342651529) (lf 11342651529)) (node (lf 57727112241161) (lf 1080980466318344227) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410819158163) (lf 9150404808059149271080) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541484) (lf 6125057699778824273932) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973577) (lf 3416479) (lf 1140973577) (lf 1140973577)) (node (lf 131403384971431) (lf 9297915697060171284496) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139035) (lf 7896071249239915102252) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259515496) (lf 9002956945263654748180) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429659287) (lf 1134996726496591896) (lf 14429659287) (lf 14429659287)) (node (lf 3959840811) (lf 6862945483724127797272) (lf 3959840811) (lf 3959840811)) (node (lf 1990851) (lf 9298239972726016966702) (lf 1990851) (lf 1990851)) (node (lf 140754267586798) (lf 129753513033766) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 8117513256112264724548) (lf 9463472261)) (node (lf 10805813393) (lf 1008913531129298998) (lf 10805813393) (lf 10805813393)) (node (lf 15906463941) (lf 8264979100320919928860) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314408036) (lf 7231754255613330292744) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3473755) (lf 11476885643) (lf 11476885643)) (node (lf 1044928033423917192) (lf 1080987066810892384) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135158293) (lf 7822347321140702724136) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 97865930522636) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 756694357259911184) (lf 5570207763) (lf 5570207763)) (node (lf 16308986035) (lf 8043564121643404345360) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057693) (lf 8043744281021662281772) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 8707628904894762926116) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893333) (lf 954870333855924252) (lf 10268893333) (lf 10268893333)) (node (lf 8389140539) (lf 6715398552731947221016) (lf 8389140539) (lf 8389140539)) (node (lf 16443580645) (lf 9150449853951027707962) (lf 16443580645) (lf 16443580645)) (node (lf 17249018097) (lf 8117450191423830261802) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9597689991) (lf 3178813) (lf 134153707094086) (lf 9597689991)) (node (lf 1400995) (lf 1080971125435793466) (lf 1400995) (lf 1400995)) (node (lf 5302214727) (lf 7896161312436369653788) (lf 5302214727) (lf 5302214727)) (node (lf 139104127590573) (lf 93467615510536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731940491) (lf 3178857) (lf 9731940491) (lf 9731940491)) (node (lf 8633913990596238000266) (lf 6715299469142098378768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1098995421161226388) (lf 8855419032465845207080) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028069) (lf 90169885884436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46730922074117) (lf 981891930814890000) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499191) (lf 8265006115321614434320) (lf 1499191) (lf 1499191)) (node (lf 16980386013) (lf 9297978763947629002798) (lf 16980386013) (lf 16980386013)) (node (lf 68727732084845) (lf 111061680865316) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111123) (lf 864783498371137576) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 9150449835259330035736) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 9298086860234290741312) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 111063828348996) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3490073) (lf 127557442535506) (lf 548875)) (node (lf 990879889489084564) (lf 1080958479508570156) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14430101703) (lf 9150341751067296202780) (lf 14430101703) (lf 14430101703)) (node (lf 16175145189) (lf 9298239982621621616704) (lf 16175145189) (lf 16175145189))) (node (node (lf 9740061028098951421958) (lf 3227975) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005338443943) (lf 954876383787122766) (lf 127005338443943) (lf 127005338443943)) (node (lf 184725470298128) (lf 8043555127638289121320) (lf 184725470298128) (lf 184725470298128)) (node (lf 1974385) (lf 111059801817096) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 129753983303820) (lf 6346436645261274316816) (lf 129753983303820) (lf 129753983303820)) (node (lf 67626206978131) (lf 8855256905078282829868) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130791) (lf 97866467393556) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 864780748853870616) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282306713) (lf 9298167898639304491024) (lf 12282306713) (lf 12282306713)) (node (lf 1892581) (lf 8265096203806836424750) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 129753513033766) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 8560199075189475590194) (lf 7158066364012550996100)) (node (lf 1318945) (lf 1116988376039227438) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 7084333436405832597532) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726091) (lf 9298140914424935563348) (lf 15906726091) (lf 15906726091))) (node (node (lf 1812045835) (lf 3375445) (lf 1812045835) (lf 1812045835)) (node (lf 1333122667058085896) (lf 1135023667417153620) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 133605092909203) (lf 8264979106917989695528) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 7748371178268217606156) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 130853629149326) (lf 7084324422609508073488) (lf 130853629149326) (lf 130853629149326)) (node (lf 1126020867820241050) (lf 9150449846254446313516) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1693423836756623464) (lf 9003001981259928535060) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14429642887) (lf 774708756574732316) (lf 14429642887) (lf 14429642887)) (node (lf 8254873643) (lf 8264898033328603856920) (lf 8254873643) (lf 8254873643)) (node (lf 1876069) (lf 8043645207327418089526) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 107763548586026) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 129755526299716) (lf 10000375941)) (node (lf 12953329817) (lf 1135007172595253302) (lf 12953329817) (lf 12953329817)) (node (lf 15906463885) (lf 7600923335263932383260) (lf 15906463885) (lf 15906463885)) (node (lf 13429788193594314358828) (lf 7231790284410349322248) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 1135030262339436640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 9150512894450206359592) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 819744752043212816) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 9297942718657935556624) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101305051) (lf 8265123224305089069100) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 108862657576996) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805780617) (lf 1008895937198424092) (lf 10805780617) (lf 10805780617)) (node (lf 4362444829) (lf 8855220865286147522584) (lf 4362444829) (lf 4362444829)) (node (lf 15906676933) (lf 8265096210403906191418) (lf 15906676933) (lf 15906676933)) (node (lf 17248821441) (lf 129753781469226) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 127556905664586) (lf 11208351879)) (node (lf 10773348923201055662114) (lf 927847087293972544) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7449731087) (lf 9150539909450900865052) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 97865662087176) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 3178861) (lf 86321394720901) (lf 86321394720901)) (node (lf 24741897609229) (lf 7822104113566684741648) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426781003847) (lf 9298167911833444024360) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114405) (lf 8707601874500905631764) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981044251920580612) (lf 1080943082922860560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1396180759362289702) (lf 7822347307946563190800) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832803997) (lf 8855274920576303972398) (lf 14832803997) (lf 14832803997)) (node (lf 8389566557) (lf 134151425392676) (lf 8389566557) (lf 8389566557))) (node (node (lf 8043618171440365453450) (lf 1116985077504344104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 8855364980474223640600) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 8855392024062220468288) (lf 16577781959) (lf 16577781959)) (node (lf 3457291) (lf 127556503011396) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1900648) (lf 1204357)) (node (lf 270359) (lf 1135001675037114412) (lf 270359) (lf 270359)) (node (lf 14430036103) (lf 6862963500321660567580) (lf 14430036103) (lf 14430036103)) (node (lf 16175145129) (lf 8855392031758801862734) (lf 16175145129) (lf 16175145129))) (node (node (lf 10268778631) (lf 3195211) (lf 10268778631) (lf 10268778631)) (node (lf 6715398561535624495238) (lf 1008919579315667022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 63228026200147) (lf 9297933724652820332584) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584194665) (lf 134149546344456) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 25841409253391) (lf 7084306408210998558736) (lf 25841409253391) (lf 25841409253391)) (node (lf 12765561280206010400794) (lf 7600896322462261133356) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16577880247) (lf 8117450179329202356244) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 954870333587488792) (lf 1237015) (lf 1237015)) (node (lf 2040001) (lf 6346382606463792283672) (lf 2040001) (lf 2040001)) (node (lf 1876131) (lf 8265105211006091182126) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 107763280150566) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 8560280139982768406578) (lf 2483101701)) (node (lf 6509830173) (lf 878304194132918326) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 8264925057125391384604) (lf 15772278987) (lf 15772278987)) (node (lf 16846250187) (lf 9298239993616737894484) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3359063) (lf 5033517067) (lf 5033517067)) (node (lf 128104447402149) (lf 1080981571400237142) (lf 128104447402149) (lf 128104447402149)) (node (lf 8929206032956583854226) (lf 7600923341861002149928) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 6272640659568023879692) (lf 8255332403) (lf 8255332403))) (node (node (lf 79724123619464) (lf 3506559) (lf 79724123619464) (lf 79724123619464)) (node (lf 11289668611578869858322) (lf 8855211853688846254096) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555817045) (lf 8855364991469339918380) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130793) (lf 91270471270436) (lf 16712130793) (lf 16712130793))) (node (node (lf 13745439023113) (lf 819744752848519196) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260044443) (lf 6420241640352802766872) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 8855392018564662329398) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 120957688315946) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 8707908145663846449220) (lf 13221666949)) (node (lf 15101075617) (lf 927843788759089210) (lf 15101075617) (lf 15101075617)) (node (lf 15906611341) (lf 8265006121918684200988) (lf 15906611341) (lf 15906611341)) (node (lf 139104127639725) (lf 90169080578056) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431499) (lf 1135039058432458864) (lf 102815948431499) (lf 102815948431499)) (node (lf 12544308438262509764628) (lf 8855392010868080934952) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13724918087124272316500) (lf 8560090967907697573900) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161207443) (lf 864770297587589136) (lf 14161207443) (lf 14161207443)) (node (lf 2007219) (lf 9297978747454954586128) (lf 2007219) (lf 2007219)) (node (lf 139103053766869) (lf 9150593961442522431532) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 120957285662756) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1116982328255512604) (lf 6107144219) (lf 6107144219)) (node (lf 1423205655862673436) (lf 7822257240352062128152) (lf 1423205655862673436) (lf 1423205655862673436)) (node (lf 15369543845) (lf 9298239979323086733370) (lf 15369543845) (lf 15369543845)) (node (lf 3195139) (lf 107764085456946) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 127557442535506) (lf 13356032135)) (node (lf 11611218085) (lf 963875879145439267) (lf 11611218085) (lf 11611218085)) (node (lf 131405532717255) (lf 9298140883638609985564) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 120955406614536) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537279629) (lf 3309933) (lf 10537279629) (lf 10537279629)) (node (lf 59926403964941) (lf 9150269686876188377104) (lf 59926403964941) (lf 59926403964941)) (node (lf 1540278906820018198) (lf 7084333445201925619756) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980549845) (lf 9002758786880050085908) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876947) (lf 1134996725959720976) (lf 10268876947) (lf 10268876947)) (node (lf 12282388631) (lf 9298086833846011674640) (lf 12282388631) (lf 12282388631)) (node (lf 1585337444088905760) (lf 7896071250339426730030) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 139105067245789) (lf 9003056033251550101540) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946329101) (lf 819749701120606252) (lf 1946329101) (lf 1946329101)) (node (lf 1459212463387459588) (lf 9298113859841822457880) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1908841) (lf 8265105220901695832128) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 1622086) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 129757136912476) (lf 1204359)) (node (lf 1288047087359016974) (lf 864786796906020910) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15637995657) (lf 7895981168451274506268) (lf 15637995657) (lf 15637995657)) (node (lf 7449976939) (lf 9298167932724164952142) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778629) (lf 3211601) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 1135020368882270286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953392339) (lf 9297942731852075089960) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 81373255860236) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892968591) (lf 3187075) (lf 13892968591) (lf 13892968591)) (node (lf 1360147563759878182) (lf 8043537100045640073232) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 138003542139091) (lf 9150422824656682041388) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 7748542319452104507412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 1008895936929988632) (lf 5838675991) (lf 5838675991)) (node (lf 16711688361) (lf 7822122132363240767512) (lf 16711688361) (lf 16711688361)) (node (lf 1892515) (lf 8855446057362144362542) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 8117477210822571278374) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3457321) (lf 9002902928456405270596) (lf 4630618117)) (node (lf 4362346513) (lf 954870335600754742) (lf 4362346513) (lf 4362346513)) (node (lf 15772246155) (lf 7822239228152575868956) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 9150666047623862812768) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3539287) (lf 11476770955) (lf 11476770955)) (node (lf 11342749833) (lf 1080983770423492698) (lf 11342749833) (lf 11342749833)) (node (lf 64327672045651) (lf 8265006128515753967656) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 7748398199865981878284) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 734170311808974864) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 6862972500923845558288) (lf 12550856883) (lf 12550856883)) (node (lf 51133398294557) (lf 8265096202707324796972) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018089) (lf 7231889378995314442276) (lf 17249018089) (lf 17249018089))) (node (node (lf 1261025489527685140) (lf 864780749122306076) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 137451504222362) (lf 7822194189957278826520) (lf 137451504222362) (lf 137451504222362)) (node (lf 7852564549) (lf 7600923351756606799930) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 7231925411090868355114) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 115462009143366) (lf 1006706695)) (node (lf 352291) (lf 981891933633462330) (lf 352291) (lf 352291)) (node (lf 129757137682572) (lf 7822347314543632957468) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980517101) (lf 91268592222216) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997285959254020) (lf 3228003) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129205167022219) (lf 5756068777307456864272) (lf 129205167022219) (lf 129205167022219)) (node (lf 134705007206597) (lf 8265105207707556298792) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 115458116829196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7748434236364146507923) (lf 927831143100301328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2007205) (lf 7600923328666862616592) (lf 2007205) (lf 2007205)) (node (lf 139103053766813) (lf 9298276000423524368428) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 107763145932836) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 774711505823563816) (lf 10537361547) (lf 10537361547)) (node (lf 17181450400) (lf 7896071238244798824472) (lf 17181450400) (lf 17181450400)) (node (lf 7047274535) (lf 8043708263219759530048) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 127555295051826) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541129293831) (lf 3178821) (lf 127558113624156) (lf 22541129293831)) (node (lf 8412490009117514285188) (lf 981891934036115520) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 113813011087502) (lf 9298275991627431346204) (lf 113813011087502) (lf 113813011087502)) (node (lf 16175194319) (lf 7453286321284087955464) (lf 16175194319) (lf 16175194319))) (node (node (lf 11610988677) (lf 3457393) (lf 11610988677) (lf 11610988677)) (node (lf 7315234829) (lf 6420169578360718196752) (lf 7315234829) (lf 7315234829)) (node (lf 118211661586583) (lf 8264925065921484406828) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 97866467393556) (lf 8121147507) (lf 8121147507))) (node (node (lf 14295408787) (lf 878294296514854936) (lf 14295408787) (lf 14295408787)) (node (lf 16577388695) (lf 9150539902853831098384) (lf 16577388695) (lf 16577388695)) (node (lf 140752589652128) (lf 9150449847353957941294) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224653533) (lf 8707628905994274553894) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127537679366701088780) (lf 927836092177694764) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1745093) (lf 6862945485923151052828) (lf 1745093) (lf 1745093)) (node (lf 66528037642281) (lf 8265123235300205346880) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 134153707094086) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p38978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10661f68418896f0fc425b51cd8cfe42928cac3ed2399464e2e89194a2db099c8b645ab8b56464a8f7c2492291192e132864aa3db1a043545143828a0cec8a18170a3d704ec8f4c06f0535479e0df91e591aa203648b880ca3c70a5c14e85ed065d4786195811b022602a240fc81f043d477e0b891dd9d320fea41ec91710793e960d38fa503a122f646c88bc90bf245c42f51db8d021a8a8ecc2d10771475e126813aa3ab078410551d38dae0fec8e8c88712193bde0a291a29de73bcc77b483ba24e20ea127c24f07bd473e403890ca39b01dc2f98418a397046c08b802e87f70f8c1fd51c98036165413f51c78b3a008c14d51c58f7a15da8e1cf0703ee3b327cacf95098e130c78a4f959e46133c8224ef58eaa157c3c344b587e212d2779cef31dea133c7ca4ef3898e130c77951c1822643028dfc1a7233946f62639046a3771ed48dc84951182230c497892711a222e42bb821709f1206e43e881aa37307643a791b7892a14628dac757077546ce16e83baa36319f433d85aca35f1ed42bb8727235b235448ac917122946ae11b85450aed46a66f78df9092a38028d3c5e90c353a4603580490151175e2eb8e90a34b3cbc82a84c520f9468e1f1804302de3a641fd44b58d9612d28d0c3f107d6139a8bcd17918b6312c1e18c26a33f1f043308784a33b1c6420a85069f4b429c8bf8f9b8e32141a77bcef71f4a13147cd519b9fe63c342629012896b057425a519983ae125428b519787de18ec2d65179a2f234bc1e28d1ea32b0144183827ea3271674011829ca323012c03580a8a31f12dc25881ab0a0d15f6128857ca31b054c25b518b8036008c0545189a2fa45fa8c3c049032a461600f80a8a3073da425e8f5ea30307a41df517f80d60a728bec5f10bda1e9a8bdc2d107750cee130833aa2f30f241e78dc6a2ef0fc40a984b4a20b1d5c1de50438f824412475c3f109691fae47588cf0fd53ffe7ff8467201140fe81f84672085223613285e9053121264468848a2eb041c1915173848e15c48b751718eae0efa8b7c1e1042145b631d80cb05cd45ae12380f5027145a675d82f51da1459e2da8602a2cb0cb48b1c6890d0a16b21fbc3e307ed458612f80b1059d457e3e58580a2bb069c28247e387ce18a43f19156a2b7088411381d0a2b31af436083baa2af097c05b82ce910f233c4435155a19a05ba403c8cf100d3a66444880990de2022748c05904fd3a267488e9909863a228a9c5990b361d8a853c5f3214d45463e7857ea29f1f143c4514d8cea041c190514b822604e28a4c7c507bd451e12983dea28b0f8c2dd83f8a15f16e48575143827a1ffa8a0d1230f7e1e9a89fc255223d44f63e7913c90a31cdc39f87a6827b247c4284137827a089409b513d84ae160289dc11502693d967b285c10b7a416a7b2cf630b723d9289ccf4d05463e0a89bc15d097144d63f48880a267172c13f513180720fe2897c3ed00e2047c20c512d86ea429a895c3012253014413f5127925e2122892cee705463bc240bc927102d448e3a987510b594486129911f822604ea88ec6330d1909fe131827e8537099414d50a784ca429a88dc5c70e7a186a88cc7550abe1e2288bc253027923f608f88fca22b1d64252852ea227044c09b511190f2235e46c88d6a21f094c09d510d84860f72885c2830cea0c8c10e8372a213013c859802ea20f1d7c882c67b0f4d440e3b087a6a20318243a042158dd21e1a109c21304420852873c58d21ce193287fc4cf028a05c287ec5b704e543ee063859f0b3a166417481e5005d43e615190f784e2022c87ac82b0fd324843f450f38d021a9a878c58321df23cc41650ed916e24bc40550eb855209c2874c0330252036a873c8ef123e2372872c76b099a1b6286bc25b007a435a871c6210c91438612d82ed04e9437e0818201040a08b286ec3f90c9a436e44188f3921e23ca86cc76d0db11f7e3ef890b0db1435e17e8274912b225448f887e87fb16fc02184cf07f94356263814702e1434e38e81b10a09434611b821f0aee207449788d0a19f05c4866c82f100b23ec40250cb912a247c3f850c9833e1c0c0e1872f218f203c46c891aa18b19fc35350c38c6216b401482e6a1831a0419850bf833a1c141b990bd8e5e217449789108d571d54297464f817e040a325c5e905760dec039829c8b07193c2c1864a8d4b1a943cf86aaa177188432650b98ebe0eea85bc5ad0d1a1af43d350b3829e05341164835a16620d247ec68b0901211e34584848f1b0bd47a2478b8f161e6c3c640098012000c42348399072224e4678892911b24bc47e488b923e22523eac7d51115001e0038005111942d644590b3923e239a420c91f108142c64298896a15f1db432650ad8eda410a454c7df115123a62ee840a8fb31f64474488d874e1ac419e48578fbe215a429c7d91119211e3108430906f20dc49088528fc710c43f188469137248441b47e38fc6226a421c8550ff7243c42141af92021fea0d6c1ab035e00ba0d4c1ad035200ba855c1a5034600ba854c6a70b8a1aa2853c0770539429621a8480a14709241ef409b8126026c01750a181aa04b284fcebb05fa3eea84ec223044e084284dc22504520842138c25b04e142663cd909783c20ef284acfe10d2e3f7a849c06f00e608b2848c2b30625423e17f82f51d75423617a82fb1e79) (ReplayFast.packedGroup 6 0x44c2982c79b0f3e4c0e298822909014c0640687eea5ff013c32752fd809e040a97dc2d3065d4be60d390e0a5ef075c28c52f5845214c2979c49f21a54bc616891fb823e47ea977c7f911114bb644483f8a5d71f6444052e98426426c10892e902694a261259288a27703dc89d52e98092025495a52e7a4d20f72972c75f05b20efa971c049231e00ba970d18f01514b7e114813aa5bb203496dc87507b94b6631d8480a5af124c27352278eaa489a96ac6610d4d4b4e209847ea55b08dc0b292ad23554b4644692cfa14e10a22a9c1e30aa60842966c1ed0779494617282e10c764942965c8bb11a94b262098482a58f45b422c52c582ca07fa961c8c311a54b0624a8514a57f1f8c28d526ba4d60fea946d28f05a20f7c110822525194af63d19254a57708941ef52b985220d2c01752b78f9a451a04dc1dd03be026a95ac1dd03be00ba959c1e504594ac60ce81c2a293094c8a452af83c245c2956d1e503894aae3ce87a10f114aa63fc88f8a54f1c543d352a58eb60ef4362c6c50f4d4a8e12492a18f9a0f7a94fc67906414a76124916ea537180c94cc7d910554a5e3cf8330a52b1d7c1df5293893e14bc3d085048aa31d542a88788a5231f14127528f85a21e6c3cf83bf04524952946d25525171e8c1df52898f9615fa943c63105c54a163e591d2a5071f343544181830205d401752818f82482a93fc3ff085549f607b92468ad71f0c2b5527b8ad2092c8a852798eaa49de0f19226a4eb47940e1418f81fa063c10652738f86159c901527186560cc434282e6a4df197c92552238ace1f0c911526d8b8601141fa827324d720cc4445269a402070a933c7610a65499630b86a8a4c70294890526182ca06fa078c0f101ca00ba92fc70b034213ea92ec6630d4949663ad9258a4b7044409d525983ca0d3c1e0525782264956168832ea4a7230440a525183da14c2927c817103d4936331924b8c2e1a92924c44308b9491e0528136a1bf185c86f5245822a04ea921c3ff084949060ec851aa47f044c8b5523d844a08ac0e8523b8146475a91cc4110b5948de035829aa46b17a414d5233833e070a2b5c24b0ad615fa918c5670afd48be0f18530a45b08a409a522b83ae1504914c7450a35489e21a8530a44b43bc326522384ae15fa908c0f7048e4842910c43511f9487e07b8138a3a7092c8e9521d83da1d84298521b881e11fa90cc40f0906485e3d28506a42b03e409c5213837a20444655211822a04e2907c7fd10f14836089832e8de719943798782a417197c8625209822647f28e8d1d10db5481e07c8462a40b1d54298490590f62412901c2550afd48064078878a3ff075c3a291b6a3fb1a0419751fb8d160cba8fcc6790645466e7ca919aa3ef22a444251f58e8a14628f9c2a71eb147c61288580a3c703dc10651d38ad215fa8e2c3f9110e20828ddc8dd11a1463e0338069045946262e2861aa263087c47051018cfe120a87fc01d015143f62df91d2a1f317148d350e58cfe1a82870c40f0a0d437e33f86a8a1bb3d342df8f5ca1871ebc850c5470aed410e33190f29f4b010c8e949398d020cb249bc04f21bd24d61f8918e87c70f8c86e493384ca478a498c2651f4924be38191ba925b09948c44927806e43e2492c7b50aed248613390c2923f16e48724917846642823a9c75320851f8e05b87e2921f0f8c89849018f9a1a9a474c3e511d123662e090e0919f096c87e48c9808643fa43ec70f220108563df8214866f098419b426d84b609b2167c25f059d0b3612f82cc881b0f94206428984ba0a22143c25d050d10c61f3843084e7096c139426f84b609ba13ac25b04e90cf6130833c8673098419c43f987c60fe21fac3e307e9126e1f4849a88170f94205481390fa204a43dc87d10f5219643e8864909f21f4427481190fa204210fc8d9043d206646c881890df236446447fd91b21ff2407c8d9101d0046437801090db21bc436483390de20ca3fcc86f0ff1216e437885a8fc3233c3f048a3919e228a3fbc8cf0fed22ae46788aa8fcb24043f248ff920223fa44ec90111392136480884c907f240441f48b3922e22ca45dc917117502e649380b89217249c49248c3924e230a458c9271161237649788dc8fdb24bc3f648c1925e230245bc92f116d2176497885c91f723ec485486b91f621aa0edc90f03b5233648788cc9143243c4504899921e2262434c90f10d11fce48787f2913f248444f4825923e20923e9c91f0fa5229648f88a48f3324d43cc48e592721e62471c9310f31238649b879891bf24cc3cc48dd925a1e622c6c8e10b19209e46f858c904b23742c6482391ca1632410c8e30b19087e412821e903b208c10f4813904e087a3f7c821043d1fb640e821e83b7204c0ed40b98fda02e23f2c7ef017100463f280108fc31f8400847dd8fba00423edc7db00211f5e3eb80108fa71f4c008443387ce10ca217c3e7085d12761f4849ca323090c8e242b5856a46428bfc26522fd465e1339196a2e703dc8b9518d87e24632896c5f3225944363de910ca2af18a48ab514b84a6452a89bc6cb226d0ff61f183fca1af16f486b42e184ce0b82172c26705c90b8e13382e288870fbc22144b187e212c214ec26505390a661328298853f099414f42e784ce0b9a25cc3f1097112ce1f884b2852f099414b435184d20d42174c26705d1)) (q (ReplayFast.packedGroup 6 0x50540a587dca5db1fe497654718c6219b2a37c5b7007a09d2a0ac50d282951361fb944d111151b648a88dea8d701942f0840aa8d31abc8e790d48fbb22a43ee54678fb62264a195465847a518e3da857728c346b4397545f91761fbaa2ec19f047a1ebc8f38576a8b716ec1fa545986c207423efc7df110913be277816ea8af168425c43e38b760f8a278c0cb0c76110a277c805110a0fda239c4f109de11cc2389130a8ab00740815453922a1cba8e7d1cf0db14a7e086929ea8a3197c351416b9d3205aaa27c153096551364048170a26f0fc489b544b98e214e463454498ec207b41df4bd587a60f345ea54478c424fe62dd93f8a88b150c3688925235a1caa975d2eb0c0148b6110922ca8870e94173544180ca0a1aa1fc5e9286150f62c4849ca77b02cc31093bca8770be413a54398eaa14aa9f7c5b127de4a6413854378252038206dc0b301b550d60f1853289370aa4357814b09364f2aa19c0b30c4210c286cd0d903ee243440390d49123127444888e8a8630dd414e542f8eae1e1244dc5dd0c051f5e44d87d6a85b455486b542b8f421e74a14c6f50f09509e06480cb077d4d4e38e9352a84b1064036842aa84709d41eb88691059508616b81e90771506e0a5833d283609d2a0fc041074e051416788451082215c414833d0b0a09d28fbd1f707f54d9e0229366a83b0b140e8541b827a20a2912d22504e550560a59414a833170c0228274a82f170c935c04524d5505635c849ca8274f144705411801a0cf2a07c831110e50362e1804507f1502e311864c923b21ec48e4823867a216c4115409827a219aa03c7b70e562474a02c87b07b9500e3db83dc9a430f4c69054018c7e0c2a9ffc59127fb168437d53b986764ee442c53fb8c4619229fcc3fb21b619229bfc06105464dfa9d1c0452745436626386af21b14fde059850d08654fd613793f3a1de19229f8c50709614fbe2ee93ed8d2e18023f5c08b0fd618029f5c7d508154fa640988bf26dd4f9e05b862908ce10c29d4c3a727514f962248426a7c7177430050b1a16210c29f0c6bf11d54f7e3b893bea7bb168417453db80720fec89a808aa7b30c4c184863105d14e869d08270a7af217c3f753d5833e4d3c9e9d0c7037d4f4644286b111f61b5a77bc4cf1ded459e022827310561f648b353cf817e0ba29e6c0b101b522ae31d80cb05d1126e455849aa79700dc46753c9a53218029e3c629086122464548890a53716dc94d88cea1eb43d413853c5821a087a455c8ab10614f0e2f98077053d4f0630a8740a77f16f413a90ef21754ef64148831105a222c3fb88f30862036c2458648a76f170c02293b6a4d749ac13a53bb816e18a421953b9910e0fea9dbd3a104e94ed6431880f037d4ece41788fb0da94ec635f86faa75f05743658350a75b09b49d5d3a501b54ea60018005059e210c19e484f8cea0c7c42788e4a74f0e9c3119160a74b1fcc41653a384e64e86418888707f14e7e05f82e0881b1774031840ca2cf17748b3539d84ea1b5c47d882ea7371ac436b539980d60a5a9cbc74711b94c76112822926394e5643d88e4a727099c132832ca72312bc28446c58d921b1297dc02f23964bea9c7c04104d94e363e59202a7171e7c2c0538984aa457a9c3c22509014e160d381d0a7071e743d286a2818b031405d845ca70303dc1238210a6ff02349bed0f504e54dee2fb8426a6f307b43b0852ea6ef043c088802ea46309443e19230a41f483c1ee515184ae45429bac71b07014dce12a8580a6e31c2c0d08372a6970cc43cf90a2a297044c8a5934b22414dbe0cf870309f14db64198822a6d70cd43678364977b121c5de53698a8e336a9b3c5c307f54d8e9af886590ca236a8a5c3832295498e198879f07bd452e931914b017e099c089825307be1e6c3cf83310b564484023806b22fe00bc2cc936305ce07949b2c34507794d8e07c914aa21302fc1339108a6c3150429f8e32a6bf06743828372a6bb3b3c17e8f58a6b707ec0fe8ea2a6b34d5c6a9853b18514d5e29c854718414d567aa901905fa3b2a9a9c1b10a114d4611e81c2a69f1c0c395534d83ba082a0abc15b02ae08b29a5c32f06561a241c9838322fd22d612585650af522be26988af116a23044088519043206f296cc1e104594b2608e867f259142a60f1843b0a6138863cd875b0ebe42a42d64e1d8452102423c84f7092614b20c7c18503a105f62b7818f02fa00ba5c8c2e50d064b625c6c0f7026d2dd65ba8e3f172212247104b7596ea12342458e1c96eb2e342438b74a6931a2c08f8482a6834d046ad534781fa06341095345883a106c163530f83424c3a9a1c0bf26794d066ab848d16714cfe052813aa67b18c4172533b8e9e490293cc55b24f14ce62b88788a66f040499ac27706254cce0f09104a66308fc8a687bb224e4cbe43883dca4a34c2c0f69251077d48e61ff856d0eaa10d491386f30a56116411484a50caa48e423f532d85a20efa995c11b05220cc2994c179031200ba993c04702054c9624f8504851301841445323894e1392988c68b26214c861158380a63f04048b7417d83ba05f4106531d8202082a98dc1b10a0d4c660d38506a62f21944725315a3960cc2989c3f107de14b2988c11f06614c3e3858370a61b23f48b691faa61710f40f58530a61315842bd5305886a4c12983c1a10e16) (q (ReplayFast.packedGroup 6 0x1a32a42c26129094ce63d1879f267147968f28576abb30ffc27555d7881e1402aeac4a5086a14aaae9c23d28895746315866cab9f0784ae6c33f0779572e2b78212ab9318d4a4655c7a35a1cb2ae2c7a30f3e15b43c355c38f461e7c3c255c1a6de134c45888b8ab7f47fc3a295bd9186238aaddc5e30c3556e6207958ca9531a1ca5455b78f3e1e9430c8740ab6b0d1c1de55b3984a0f4c6ae55b18f561b4439555afab3a16b2ad6c569240556ae25294c6ab53431ca5855a7814a44faad2c07b2191568e1af8784ab431e8c3d284a10dca1b32acfc04f032920de41b833cab3b0fc41f68500ab3709a41f886cb0b59260e4c089830b5956665098a150b5928365058a0d0b59565e2a7852aab2b0d341de5593847a05948f391aaab23106403a8380aa07099c1329502ab1f06b4283473189424572396c7310f221cb2ac6c4a10a01562e25090d2ab131bdc3c35577aaee3602ac3c25122bd4b5e0b092d6ab0b04841165583846e2c0aac0c55b0a6155fe2e7842aaafb028c09b4ef385063bcaaa7c5072a9e1402abdc0c305c955e68769350aaef35fc3688d74aaeb15bc231547380f651caab9c3d3184555c6307956aa3d748dc8f5556f8abe48baab6d3d30e55095e12b915eaad71974352556983620e02ab3c283217d55960d084f88c03180493855638f3e1e943a04b31891a121c5985561847a08e4590555f8f6a33c2aaec06d08fd487e123921eaab71ebc2a18576aab30cfc1b255578a9e15e2aaac2210a5d554e24a84f8aaa315842bc554f835612daaa6c33f2209552e19f91052a93089c1c05547833a0dc2aa2c5310a56079c47555438e0613eaaa0c19d037d54c6a98880aaa7f03cc0d45301a60206fa203c6f9080d54f60ac822caa77431c0e1553983da079425b55378f6a070c863872aa74301149d05535806e011473554418bc2510285ed0bd26e154ce1118506aa6321741b9552f918621caa96c487192154ae1238138a6fb00dc030808ba6fa022aa94d13d1aa90716398891b101e07060e282170381549e2679416aa4b4654897832aaa47032c22e55218a0a465258ccb231632542e2438b20880f101c2ec490f80ee0a6a1f1c07307c520d6030890e8c03045ca8542878bbe0a1c41a8600aa3f378c2448e06aa3b247439747db8e0a51120edc1db0fb5546e6f78e010a7a383a3f3c7e701155466382819d2261545e325822caa2b01ac0348380a8ab004ca2a5513889211faa88d0a708490f8e1bd829c807300e41f153b98d6205149dc550f8c460f8aa86c56122a1542e05f832a826708ac09955098e9e46eaa83c025020554162b68782a8a71c1439740e191aa1c14a2940dd81c2000c06e513586aa082a487c039121d34de2448d36921f022c89a890ea8db51b4397550382260caaa80c3270d1953fe08994fd848e04ea3eec0b30fb953a6382885d29d153ee123820aa9f333cc1e88cc0a9ef1ac40a2833ca5d74bac1fc54f58bbe1802a73c5910b1e539aa79ccc507aa3002a78c353077953be0b8800d01bd53b60a2833aa9d7325c5fd83d3190d53a6488872aa9cf0c9c14d801d05c9539606382e4a8531e8c3cf9428a9c707740af548587d252123eec2610fb94fd62de93f4a8371ae4a0d542d807a50b297dd39325f538863d18e20a57309a495c54d38e2a534a9f7c03d27dd51a62609468a90302c4a4053ed8b624fb2a70c03f07f151163d59444a1b316e486c5437806650da8b3c5b522cd4d769ae9022a4a31d8492854bf8bc652fa4cdc2371335537e2dd90baa74f0bd49d3418f848a063a9b0c53b26c11bce2b686f2a3ff14fc8ff51998a7e4662875c03721d54e4638a9390a153157485445538496154a913c55b244d49de2ae9276a3671d7c8d9510b8e0a442aa64c04b29914d0e1829342a9bb045488054db844208a409c54d9a9b2536c53583c513b5536e1e383d3137553665298a8b079a26fa935c5c3099649aaa6bc5bf07f5535693882e0a9a716a42d381ad005e105c28352e9848e4ba2a68c439023211fa98dc71d2635533e2f185e50f4d0dc63828370a99b02fc05d832ea9971a9422a8136a9930b0c89954c783c614baa62c24b0af5530e3d287a30d9a46c2a60c633088552fe31585c50b5901c6038822ca97b043433c8474a97739d40948ecaa973091c088822ca96f0e241cd8298a96b0d5410754b3822a08b2a58c23b037d52be13283ed0be6448a4cdc53b0aed26664cc899b0b5952b611a823f04762b7aa55c5451e5152a634185aca94f153c21a93050afe088411285310f461202a52c6c10df5528e05f82e6a9431e7c3d18782a93f1efc3a0521584aa04e289dc11504a648525c1c24722752dc65b88487170552763da934e86771ac419d549b8d7e12e2867c041219e09ca9f7c2fd27dd52666638cd5090e335aa25d44b18d5525e60184871815525645b8910a87b385c718848916f94fde286943d27ed524e4498830a9234f241395443827a0984412833d0c3a510aa34c1fb0ede51a29e5c2a92795523e15c917ea91b02fc172548b88aa108aa44d4250845521e2ee90e6a90b052c35c8822a907122469d548185e607f406f547f87fe1392a3ec375052d249e0308926a8f7119ca3542878bbe01841538286a1d716dc87554798c620b9aa3bc7f901bd51d612187bd07ba44468889190a8e7102421347dd87ce) (ReplayFast.packedGroup 6 0x590c18551c7a38e5b9cb7e86a50c2a0adcaee91490f4a570c1ab836107020e8c12681d0a38f0adcb7396fd0d0209948e396ccadfb197cb7356fb828e13148d150b78bda0c2c19391c7216d5be6a0b8e70adef104c21256ed86ea0d92b73c7a30f3e5bb4b7384530f115bd62db908aadcf1e7cb7696e7056e1e8c3c286eb2b7610aa7bac5bb0b6a3dd2b79c5b70b7a170c82b56f1822647aa14dc5ed05355bbe81384cf1e155bb6b7382b708aa10ac2f1861b0dd65812b75c2a52535437686e85c10b863fca9bec2a326f95ba634b8e7aadcf1994a1456e5a036133c78251f3a3e639e4b728e54a3e75b9c8f98f32adcf0aa41518f8cadcb0aa41528e5eadc723ecb70c6af0db1225644a8430aa6b0a8ca9a56df9cea3e241518f54adbb07b488256db9cea405c1538f88adb332c41e28c0cadaf0aa404556d59fde505c7ac56d387020e8ab68c02b04d206541b256cf9cea3d541549016ad971bd4b6556cd8f461e7c3c294292d971b8c8d856ab997e302c1e28caeac83279c4d583c513c9581e375949e856f029415b8136a13f18d417196ab0b590bc6178909eaa6b0184b6642b7814a1e7cb0387a30f12581cb6580e72c82588c150876508a6113421582b7200240647f58f550c4216eca9a5623864e588ab20d6072d7a581c150812308a639d480c8f892c823faab66c5bd011700dc0455079a09e42242619078ad9703e499a56c98086133c87e56c786ae1e12a9ad6c704e609bc1789534ad8f20c4416888711e6503432682f11f5d5b163659664a75b02c417793ac9c9f010472742738b7a09cab61c5bb1ec95ae6b5c8c56aa0b1bdca8256c19eb23ee41789022ad7f42347dd82ed1eb558c631a868ca11f0bcc8478fba97432e84b1856bd8f461e7c3c456bba85242dab5ccdc3079234aab1ec343295158c6b1e9630ad0b1edcb4283dcad6b055c259569fad3e30941e18c48ad67090c11d899eaca33c942618f16ac0f5944a818665014a04dcb4b960722c5594632f80a52bb604dc22a96b32be65944a5f842aad67029409b865f2bb61994b5982632d695ace0528385026e113c08a847f0826587c22a82a102465acab5bc6f709c55ad6b0394a8ad673d547c48feb1cea170c41a56038f461e94b0156b18f760f72b57cfeb27423d52b56c15103295aae1a395e8acdf0dccb37831ea9570594a5556a984624b12b53c8bb09ed5a7647f869a988f5a7462383c318455a9622b8134ad471eec34d56a1886a11fab4fc3cf078a3472b4ec3cf078a346aa9fc0e72a7d5a6e20484932d3157a68da95e922092ee61e783c517715a6638184f4ad2f0fb41f58424974358f411d8235174137566ea83c707a6311a6eacdd5078a31eab4ac0f908b95a4e0ae84e6ad231d140eb85410a315a3e168830aad1b1e8c3cf878528521b8c8b1568b81f20c4a6eccdd9078e0f4c6254dd998fe0f146ec55af8e6256bab44cb0116d9594e31a82e92ca6030c11656878aae1e0ab42c91d0e595a0e331962ead03099cb3fc263061154ee0cf953b269d59f60c88212acf70644ae550a18f564282b3cc703226159de0b081be96032c0458183cd16b159d68ce85acace71b8c1b2567184ee0b1ab2bc7b72cad59be426886096030f1c1e98b00acdb24749a7566b847608c45814c558a723152333c6670b5959a64858772accf19ac2b6914eac671e8cb198661285246c2b32c15d096d1d9e46e87670e4d54cea998580a743170c9d056638ac2116287ac2210afd42de3d1879f0f4a0c2c3c282670dc652a431a90b6811b43d404656618aaa12e427355b98f4a56e4a54565f86160f7c05f82212c8559760a984e2acb7104c03c565982f6082ab2bc7ab1c15595619f9420a26b078489a83bcaca7031cb1d56518b3e169434655db87da576ab27cc571b860f347054dcd878a3732b26c15303290db60ce836cac9717ac20c55db87de576cb24c11508fd5806b008576ac8f1ed43db8e06ac8b044403c56438f460ef4b1d56418b7620d287bc03721ed58fe2de93a0ac7b090c11b823d173958ee31a82e88267088c099563989b212dab1bce0f18b20f346e2563598ba14ec70256338dc6467aac7d59d2b1d577611195dcac632f8c1188c56ac371b04b0d562f84ce098c186562d860e04dab15c0f9026d58a618783bd05d1576e2ce95daac3f1e8c3cf961eac4f02f405d822cac4b014c08156238c6a0b92b10c0c70459587e8be829eac3b0684868561bab36139ab0cc09d026d585e0d8959b0701585600a82e4ac2700940ca52df84424b7aaf3c2232bcd57d6afa880aab831254ae05509aa12266a99fc115267d58462268136a1a314ec0eb90d0ac1f0fc49bc8ac4ac1b18d4171560b917a21e29e9c703033e4f4c39756098f5608c40b286d12ad94986118926080a3014432756078dc658163d1879f0f0a115c3c35097868e425aad5c5592b55580e37186ccac031c0ca3055ff86e2218c42e88d7101e244449281bf099a1caaafec1372bf7115421555f98f3e1e949e055f7889a13aaafac1d70fd957ce2cd85a10d1955b60ce87052ad957c61118504abdf50241eb55ed8d824412a50c57129414b361a392ccabd744a413f804b026d528632f94a0a9cb0eeca7283bcabd307a417255e7845604e2af2c22107bd578e3da95e1833a564aaefc65f0d495776115813a8d57089c35555db8b46)))) (q (q (ReplayFast.packedGroup 6 0x199e387870d0b59195e32b8666aea71c0c39745638ac615e2ba8c7110e815d3e38890cb881e4384115848281b7036c8659432ae9b1f2c354574b810e5d269a89201a4024432ba3c19f0e061edc1ee8875101a22ec48a94b126de131c3955543833e550aba2d2012d615d0e3049742aa9f1d543a887a1293e1ba4373954f082a448aba1c611224523363df87828a97103c9a440918cf221d443c887111764f1446e851309f1023e388850680030244000808e87fb13341fe88cd0a955d062df88c90d62473ab9fc7c90af15cf63178442ae7717bc3d3573982523b4ab9bd393005e472c0358330ae6b0994199549b89d6526c27257338306084ab98c53d092a41f2866d0cd02d15cbe11f9684a7fb17349fe866cae5b0fbc1f585a30b2a19b422c572b8d7e12c2b72d6e51fd55ca62b494c4ae2f5c5c7f69021099e3c1ab93c4cb1fd15c962c785990cd9403e8078fef098a3c22a8ed51d07b95c8e7f6900d098a3c1ab90c66b0f155c7e112822901ea53ecb2c818d26ed5c76316866cae271e8c3cd86a2ae0f181c3079122ada71bdc2b6878aada3040410956c786be0c2ab61c79b0f421d02b5dc7a30f361a9ab5cc25102e71f242c0416d8f8e1aa2002c173000a05b2b46c5c50b3218b4428861aacd70f1c5ff4f4187da3d02b32c0cb11564d940175657989e36fc1e68de69957300466283cd1955593e1e38c7c9bab3754b275647864e3b12b21c7b90f5e383ab20c2ef1f71436601d90d8925f14dc497518185ae4602a80c6352a013dd62e18f74ac1b18fcb6155db8f6a595aad5c2392cd5568e3d99646a59b1d84966558d8e2a5632ab7c7c926e5511e3ac95aaa12f1d6c84b54298eaa55ba398c7150e61243e2f9890ea72306ac9c850a98eba42a2411c2611045471e0219446a33f062c27550b787de5a527a0c5eb0b59278686d83f48bc7012cb8c42b7856e471c2f186811d8a4adc3d187a501462784330919f2b460c2c18986eb2d7202fc113964293c3178c34092b713c25af4ad1960d0a6a4e2485b86f50dc65afc33e867b1e8251d450650b78f461e7c4f087849e8327f44fd96cc93c3197c2f145ed8a4207ba2f1cf412b46178c34595db0bda1a1c34596ba8bdb0adc2f186871e821e8c3cf96410bc61a2c7a0960d056e471c76296bd0a6a568c3cf937322925c1a2f1d1c7012a028c7a096bd2b460adc3d1879f0f4a178c8a49429216e1e1437596b92b760e8c0d8964b0846114c18945e3a38e028c7a096bd056e1e942f685e30842581c4f084532292579cb5c49e18f3e3d043d187848bc71e8c3cf8f41056e27842f1964093c33d043d296070bda471c04a80a3056e4524b8983a30362592c21145ed856e1e8c3cf8f410bda2784b20d11b0f092846157883d10e9278615b87a3238e1e7c4968389012a0a6c7a096c704ca568cb5f968d202e285450885ff13c158f655b8abf092a2aaa754c2ff05ea0bec7545617ac2e434a84fc1c904593d068a491c7013a0adc7a0909eab8b1fcc42a5271881e4c6a84fc66b0c5658f42f191c7083e5c7422587810ae2115c15b91890e42114484f9271056e178c8c487210eca536c80d8feb220a47441aa8f04a4e359243468113238e028cae2809d0eca49c480d8feb004a47440ca8f04ac7b5c7484f91c701460adc3d29607074615c415b87a52c0e5994aa595db08a21e048e3809d014618ac21185eb0d1a19942b696412da258f4b6957079eaa405c7da8f8905da0a94b83566588a2471c05181130d161a243d2954b2c0e0adc30084232bce5094b69856d0ab6434c1a19664ae3b427c8e3809d0f3e028c15b87a30f4a1e1c37a86eb2b760e8cb5c954b044e4e04b20c22b2bce180407395db03525904a96cf55202e0a947c455219bda314429d8deaa13f471c04e80950f3e028c15b87a30f4a24b42f683e305360dd484f83890d164624a96878108a20d94b8e857108465934a90571d8d161e9426d85052a4a108aa96c2b70bda1e8c8e3879f125a0e248c48095053609943c386f50dc6458c1f783ed07d6522c22d4f418cd65c6275ac1f71d693b16035829a9d7f089c29748cd919a220a75acc3f050630ca449c89312193abe75e8ebf1e820bcc75784c31d693afe17c82ed1d7e130c76253a38b864e8a79fd52d19253cc66b58d75078a30ca753cea705e63cc275ecf3f05da0be475e51d18b7e010c26791d0ae373b3c1528eb8ae33174413f5717ae2e3c342648f00ae2f13342658ff29dc3151429f8ce485e30bc477057158ff223e42c157138f461e7c3d287852d735ae41d157118bda0a62482c9052d615c3e19f91b4adb35b6466055018bda5402b63c3272c193b0e17c8ec2811716dc031808aad730d5c1c054e78b9656ea84fc267056e17b4a7383272bb6427ab51d42d2045568e3d1879f2b4558363d1879f0c6a5834b6395e8a85b39ec1548f5a85ef0514a1642f185e23d0c17b8eb0aa5b54b46444ee19f9e3b841778f6c988f311cb5c4905920a5a8ab86ccbf18160f3c64855c58dee57129e3c0b7278d5c2eb4f8d2c9e7f3cfc1798eacae13349460e83c51a313ade17c82ed1d6d3d261d3941a9e833d2479f84c31e815c1e64394751921471e8e38136ae0b3094b81c487183547468e883f8ae03350469f84871a655bfe133826306155bf6b7683a2adcf16fc7bb551187125442b21c35f06ae) (q (ReplayFast.packedGroup 6 0xb5418546e7ade63dd47b185b11ec11b7636e86e70b5960b6a669326b0571e742825829a14e0cc2c13c0c9045943b60cf81c321da13dac12c4a309cd50be3e2942eb0470b9417098218c720ef2c0fc5ef0e221062c0ec4190b32110ac0dc8f30b0560663b691d0b02f15b427557c18f8e5f02c0ac7c72bf21aa2c09c79d07015ffe31897fe9def16fc77b51658b424592c08c3ed082a562c2d6473187da105439885acb01f0894198580d80860fe2c05c04b04ee02a2257c3ed082a06ac28284af0b5960263e086a8acc35984275580781f244a2c02c313017e0c2a5eec30129190dbe1b78bdcb0071e743d286a8b00319841855411874e504416757ffa8f20b8c0618330affb5334b9b57fb83ee3b5a8efc0430996477a5f7c48917dd55e60cf95792a855fe6ab796b901515fde33f964aafeb42143b69086aa1f1db4a8757f382260cc2bf8c1152f195fbe3888504afdb18c418294a2afd71f1c30a91eca3bb197c3e091daa2d34774002508fa11e45a2ab4c71d2ad15fa6207978aa2cb0b548b257c9af924652bf3c5d504fd5f9614e888d00de0cba0f9c1f302595f8e1158225013e06240e853d7833a4f5caa357e185de4edabefc2f9282d4e9e9d388411052435ab4ec38305395876089921eab6b1b141a8543b82264854905c7cb271a115c353513b8f82185c3514f6f8b8250ea5fac1152432103c099842517d71124b244bd3833a204a458cf6b099a3dba26bc57709ae22c446949958e2e0d0c1c048618f6a58723e7c2a70e5d0dbe4ca8b9f0f9e2efc430836f15de2fac5f9848d17a52fae3e28bf524162faa5fac36f15de12245e9d22317e11f3e3e7836f15de2fd45f987cd0cc643145e94bf586de12345774bd389122faa5d5c75b2b690dbe1b792b717e50dbe1b787cfa27a2fc21b7c36f177e121c89d8bea86df452c3e78995173e2f2c1658bd706de21861ea8bf686df4adc5f98675072e2fd43d987cf05921f14b878757236a0e4c5e9833506ae2eac14187050f0a17fc1b7863f2d3a2182885d7252311212603589328f9f0e0c3e7914917ed1f3e1cb92b717e621245df8995173e1f3c1e68bd68f9f2fd43e78bd3132a2e7c9468bcb227a2fc411b892511aa234442f91270726442c5d55203814a58aa3e7c995173e151c90187cf17e121265e992b717e60e4c5d586450f5a0e5c8a58bf5179617fc1418675063e212434d52038a6a151c9018bf0a7b701842da93daae3f5c4444686a8932b47bc5fb8995177e5c7c1e58bd6ae3f4a8c1248bf3214644f43cd8bf1226a123407b8aee932b44f412497df15de03d44ca89972e3e04e2befc24925422fcc2468bf0afbb15c43c557db85c258860619620a77b16f49de57d98bfe0ababebc1c125bb08ec96e574784765d1a977d2ef01b15f5622d973d08c55f4e97780dca11716ec2da85bf21155b9e2da96e6afa316d42df9086a5db00fc97680dca77b00f417e93bcaf9f16642c8861aa0bf417c81d57cd8b3a165430d57cb8b3e165c30d573584ce5cd2be4d0d3214d5f1e3e586810f4d56a63db819f2b525d4abe2d2b50415037e01d81f701bd503611d823f15e523a643a89151176203424687b52a86067cba9949d2e964d442d9806311d1419e1819718912b2254a06505fa0ce130c82f52998d5e127244dc5b7055243ac94c889aaf8714f48dc52f78a7e4bda3c7c7910f1e125427c85192beb230c45c46edabea06fa36fc6ed0dbe16b2be0d1b10d5145aeb8f916aaf7f1afc26e86faaf7b1afc8ae57bb8f92555abccc1eb2f315de60239778af73069cbdbc24503a15ed62b0860caf671584bd8c2550af55ebe21a840f25e911063ac85ad088214c2bd6c43508b15ea60f69267096a5ea2bd5c1ed2f531d841de57a78ec249dabd2c71121c15e8e1128580af43171c37d579f881e1402bc8c3ef2f2122861f785cd1141432e3cf879d21955e7630a86a8af37103c97c87a508f95e660f3802eaf2f15542714479845211e429945018a06140411587a5090557c60b987112be15e563e185670af1158e3e18562af2710443438482af2310dc2d6578f88fa11fc3d2822b0a114bd623e847f0f464bd29ded3bd21ad499e0f692668ebb156c29547598eb21d742d6578d8cfe1202bc5c11509055e2600c802b0329584e00a9612af0f179438a85acaf0b1f0435357838ab612ca450c62f0b59223e450888e9e930bb47a4578181c654aabbfc5870c8d225e44f8896aea31f1cba8577d803e0652bbdc06d08455de6060802eaeef02ec0608480aceb0fac2009674881b1f5420657758f9615e2b90c5712e415dce181933c88671884219533f84a64cfabb8c6dd0dce52a2bb7c7130f4d1836128857a8c0b183430285acaedb1e7c2415093a1260a7abb1c68121825d8c196576b86fa1e9a9cec5c127395da611c80872191545ea8b90c0aecf1b1c36187a6aecb1c543d386c70a115d8e08b82e6aec317a414e575f8d7a1aec3d3575d847e59b63db966d07b957563ac95d4aeb71d1429e8772aeb31854350574982f606348e551f9877a057c3b0875b0961224608691f88d6b19e414191748d2b1ef412183dd10ea2454381872f2e8e067cba487030f7a090c243869528ea0f7443a8871101a22ec46e94b12a864dbc35a850f028e018c44848e990ea22ecaa1848927c642d4474575782ca06fcbaad0ed09f1) (ReplayFast.packedGroup 6 0x252e1f683ef30d516ae4a59263216e452c54689c102260f341ea8a5513fa495c168832b0f460eec19f85ab04ee626607c8308a8771a04a1d569db12a627c4ee50b792964524b4e8a83216e61e4538987f8cbe121c543576b814a109ab4ed273129542de1f583ef216e29d42b68458a16f12ec85b83eb07de11644a581133132498c1f583ed056e0cc421282b7005a008c2ce801b014a028c8e4829d032a5bb43be976aa16f252c1f590b6a8630adc92b5263ac3a252a4f5c3eb07de03dc2b88460929761fc4f59431129661e4931913d2546271424489d0a4c7252cc3c98b324c6628c4e2526392960e5c0da836730f2008c2ce83ed07e244f4851989b07261e7414e92630a12629cb4e58b392960e544d2913d091a2682a18c9eb30fe252c1c19879137228f4124848b2542292a500c37d053927aec3f894b13d62804c3c913d28620f3489e928d30f229642448a62a8632a7c2448ad0a6c70fb41f885029403252c9b185a70b2a168c2ce943130f212245005431a27a28329b1c94b30f244f49b183d515a14d8e24483d5153d410e4ce926713193a261f583ef08b927ae0f8987f1d12252c014801b0ace410c081943101aa0e4c948918b26c626844f580871c894d8ec3c894b26c6629aa18c94b0ace4d8cc3c859d0b4616542d398a714194d8e1c987c507be1a04112989921821e9c1be85aaa08761fc821987f25224a347448567129614d4c3c9363019e15b4c5392c584662a5c53189a1154a04240ea934b249f493c962536387d60fbc335845ca6970fb41f8819d033e4aee52391fda6a62ad24a5c94b227a25aa4a5d36312e2410c9b189710f9a00a42d1894b05ce4aec8fe494ba69625149b189711296008c2ce83d5254225e411295e5072650c4860495192a24d4c4b25363b0f2121c4b0534bb0f22584951848712e13a26c3f8e8907062544c59839712ea4d2c8f79897128a259c89e896b0f6a1f34950824f044a2504860828126c6266ac59c951072e25d49a5913d12d61f344bc92a32542093c4a2822f044a250485090c111aa0a0442f935eb1630fac1f8907f20ee12f4826534b92e261e44b09151090e25aa744d87f26963a22c4dd89b159a1ee456a589b8f661ed4564569d93d62b3456489a131362ad2a5ac3eb07e20644272534b8726008c2ce969d316200a49a582290492168c85194b50f3e4264173832cb1630e4c08090a30f3e008c2ce909b31613a26c3f98790052006cc2e810322a262a24f9c9f307d60fc48c589a9010e3a22c58d69d0661627ec4f8ad0b15f1bdc3c558ad87d60fc4c55c6f109c5410e3e69042b1530fac1f784590cc6629c564848b152d629e244848d153562964dc93531391628e24589d4b1431e6c1ef589f8a762b12c4ec7b3313717fcbb458998052168c3d1875705ce0cbac4bc3ef07e250e2af2c7c52bca4412c4ad8950a82151c55e589593a214e44e65893b12615242a38aa4b127271c2a189d0b12319ac22c588f87da0fc43828703311728ec9a98a7ab0ff61fc4ae987914e2622c2448a82aeb31f1cbac588d8ada29d2c45c7cb310e43ccc44c567151a4a144e0866307aa27f2c43d28500520fac00d83ef08b2116c3318102b10b0fb41f89883834e140ac40c07b2d2d61fec3c8a71150e122c4ae559d8e2256723aec3ef07e21d543ae587d8aba53a2c3cc68b30f161ee52a874524ce29fac3cc3ed07de047c2425877844e088c107587587d60fc47e9d0752096130c841478d9fa61e347b9587387d60fc4b914fd385da0bec7e9587182021182c35c67f08f953a60f1931288df271cc2e846f03c2296ca74986b14e953a695180f712c653a4552986f891a2aaaa74c46f03c2296c89e8a750ad60f1c557484787da0fbc0838109108d11be2378aa530ba53a4c32d28530bf0404b9654e988de15ac552446fb0c2265cc2f846f14b655348828a3f30da29d4c3287bd29d161963ab87870f822aac246917312c553a636786eb155a53a4c32586d849252d2237d861132e617c11e986926262a8c1f683ef03b21d3cc368a750f8a0e5cc2c8aad02c20e0c1b087b5037e28fc3c3880b101a1c143d187ed11be11f42378a8eb0db6174c35c1010786280ac34c3ed07e206740cf8aa0b0bf6174080985f14b62abc1e58a02b0bf4c4c5518aaf0a7261844cb823d30be29d41cb8aad124a235442f986530cf42648515865866a0cfcaa38a3eb0c752d41dc585fb0be2abac30c2450306083ac2fd85d02020f44501585d87d60fbc22d4aa1947e4d4c5504847951e211c513585b83ba05ec10757518c2a5d42c2cc249041d219611e90a110ca551ac2bd0a72621615612292d88eff1dfc3bc87a6b0a7112c2405851847a090c5f2584faece12dac26c0c90885612e28f8762b09317343a058478c5618b43d35845833a4d42ac2d6272b09610e35f8364b01f603c1ef5263844608ac9315617882a1c74b0b58418cd219642d6583f8ae65f52c1ec325256651e2c1dc4d92fa960e61e78b0cb06f458c2d68631065d60d66368def30670f4c71b583186ba0c22071d2b5048e08b409c80e3035122c64588eeaac9f14742b956378c5618c49064dd791fa5f22624d6372c9e31241e98dd6ac9f0f14b274d37966e34dc6aa582fa61a5f22666cccd091233aac15c17b06c95bce0d58157305616027bac56109c93d8e3e491d29ec3))) (q (ReplayFast.packedGroup 6 0x61e45144f4387d60fb49c484250846185c8c54f218ade15b44ee4eb18ae22742744c56913b12b062118425014e5f3255cc8712d612ab64a58ad895132adc95b896494f70f3c5064a4da27a065a453c585114e29d42c28eb105e63d0a456cf55114f3ed41778eca90b70bec80c449d94e229d42c282eb0052168c1f583ef07e229347b38f691ed6052c35c850d2306127445688a710b6226419e93bb074a0b9c7a14a4d949a0fc480a84bd2015293680a8a8907e2402c4e0c0450b863a220e0cf21038216141f583f113820d842728aad072e1bac0cb83d1155d27061b0899d87d60fc4543987309825c9a0e0cf212d2e00b41f5801b07da0fc42718a7b20be2704c3a8161039a0654a7481c126a60e2455c8ac1092a4114264907a83835a5c53a83eb07e2460c4ce918b0382290c52685372ade291a0e0ca7507d60fc48c181c1133b5a5c1f582a1058a62c48b38fea83835a5c8c581c115820e8c29b915115990706b4b807b2b3a0e5cab781970382267429b89a0838306740e097d710161e443de88b7157a554c55a4a7bad2e01ec53d8aad132e0e5c1cd9869032e462c11d956f038648045524a7bad2e07341ce8a7aa06b29d41f5804300823d7a790ca751eaa161417d82f92032115c7654a8787d60fbc1f88f1509ca3c847918f290a1a12f45434e89a3ee505253ad6970b0a0baca648a7494f727048d08aac8b0b0fac7f58a890dae02cc2c294e111121fe453d80df151b0d74782458594f65a5c2da85850586405a2c2c5bf0b0a2a3453d801b07e2419c826907b1fa2417481a835913823a2282ec14b10870e9c19e884322ad413653d836320ba3a2636b803f01660fdc44487f901be3c12546c6d7019e3a2236bc3f120162a3476590b714f6464c1f583ef0dae410483890730b76130c3b686af1d5f1f7c1fa46d7a16e406c5468ecb14f6464c1f5904d1d5e1b5c4868909110e23cc1fa904d209e41dc85d4eaf87d6130c7f546d787d629ec5468ecb232641343578eaf0b2a44ac1f696e10dae1c84be6868f20ee0fd443f8883111623cc871906527ce3f3a83bc76d209d41362df85b9209d3abe85b8a7b151a3b2c8c98eaf07d60fbc1f8904d20de41dc84297f52fa2421ca6f84c321eb5b8c47a50b786be29ea835c1e1077141761f88f0514e213148054eaf8bee29d2546ca7b2d2e0b0c53a4a8987de400212dc25b0b7a18849b68274950f0fbc1f88aa3312e4c4ca74852b155e08843cd857f31252a0e3d790d094f729c49db8f54801316ec310864911de23dc445888700120fe253ac3eb07da108a538c3eb1fd528ee15b920c94430fac1f783f12082130c83549c187d60fc48cd499186c6084a4aec5f70d45207e5289353157520562b884588ee700a41f5801b07de12244a58a9f249a197c22c845d0ae2040a0cbc81f15061dcc0cb8a8d0b5628841f583ef13fa29c40868a87102a29fc4e0823730fe28ec22c845d14f615b4067988512ba29d4927899094ff1d7401483eb0ae203dcbea4a3b902a2a244688a3a902b065c54680290ee627f43ae8a7f103e2a0c1f585350a762054bea4a3b903e2a0c51d8991033e1dcc4fe8a87032e2a343ae8a7f14e20fac1f7987f0aee11643c7988c95131dcc4fe8a870b562884538810d14761fb40cf8990950f065c546875d14fe1dcc0e981d7138215c49c04a3b8ee6028cb4b49fd87da0fbcb24495d87da0fc49a998851475207e3b9819724e62a323b9c197151a00a41f5801b07de2a243b9881f3122040a40fc81f1506065c2b58a8c8ee71dcc543895d13fa12345414a89832e2a3440f8a830ace61724fec1970ace2a3240fc81f12b91dce4ae8197151a1dcc2b3881f15051dce0cb8a8d09e7197c27941978ee618fc82e8a8307d60fbc40f819712b9207e2468489150e252c538419788ba065c40ac0f713811dce40a881f150e417454187af032e270487a85ab0052168c1f583ed07de252c538848912ba49f407b845d08b6198c29a856f05ca27f48e48a750ee6248c46e988f216e2a223b9c3eb07e21dcc3678eaea16f1854211481fa0ba2a0c85b83ed07de121c40f50b7891a257282ec19713821d9452ac3eb07de15a4c32845a89e70fac1f78458832f0f340cb8231132213ccc428a7a89e7065c11784f315121eac40a988f07e20fbc52a926714fe42dc54195bf261229d20cbd0f507e20fbc52a926714fe075c2798a890f56623c40a88e5216e2a0c82e8813032e29ec0cf95bf13225ed453a4197832e4d8a51dca3b033a264287ac3ef07e21d1cc3d50b7902a13cc54487ab311e0fbc1f882370a8e15dc46888d711c24e5cc3d48158b5628841f683ef0cde19e423e8a7089e741742798a830f5e205453f959d14f643440cf839d132141762d58a2107da0fbc083810d12ba207eb248a70902b20541f583f10aaa62aa40ac3ef07e2205493383cd14a9205653a84f3150629fc40a959d14f520562a382370f5e47fc961857689e72054543959d14f6207c53a905d14fe13ccab7895ca0bb1f242a790f52625207e2b098ac89e7075c11985ab1442041c33a87ad07da0fbc1f891ff092a56fc46388c3103e21341e684f3229a122c82e83d50fc520562d58a2107d60fb41f783f112965ae45388991021a08c4ab798870a6a153cc44856114fe117453a81d7019e05940ff881511821fb48ff819d3115) (q (ReplayFast.packedGroup 6 0x258455e8487152627f424689668e9723743a5874d21cd25d6335933492c3626c279800507da0fc43a789611eda2a9482688e10f3221bc426897514d2291c9a98ab5092a4bdc5264a69b13641342798f6d11c222f446e880b000a2a945118ab5149a62144d0819d24c129364e88a9714fe122c4b54a23892a55924bac5a70b2a168c1f5859d07da0fbc1f8987913fa28a44b5914d05962834335978f08b22ad429a91b892c30014246896113fa25d43398675151e288c29b94750b5528563818705154125d6c4d848d12c2121c4ba49d987d60fb4bb5497593fa13cc0028a8f125e28f4382950914fe27124b0c4f3000a0fb41f783f112c624bc4b284872f1e2582279ca4d159a13cc56a848d12ea121c4fe8a9c89e70fbc1f884f324ce1d745348add142a15744ec4a1589e61d7456e83f107de499c53494e913b30f344ec44f3929600a41f583ef1e3e13cc56e8f750b56065cbea84590cc64d0c50a83d507962764534824903c2618a7bac4f315ba3dd41e88a149eeb13cc56e8f1f07d60fbc331846102023dd2279c4f31e3f3c7c2b889d912962a745268acd0cbe0fac1f7848908ba25d407c92b7142a0f3c0cb4f1188ce3c4278fca4d159a00144a58a9d0ae63c7c56e83eb07de03dc22e8663142a40c61e892b7032d3c7e24489749e374e34c434f1187d60fb478e84c31e213a261f683ef07e23c7c2338f1a949b2934818856715ba0f4c744503187d60fbc8a8819708b2116c7a18add30ca3dd61e989d89e8700a400d856b24e619ac0814a718f824b5236bd291032d0016002856d07e200141f596b686e325ac7b3885d0fda1b5c1b881d9066a4ccc53148058f6a266a36bc9d112d6075c7b387ec8acb08c411c894489c30fb41f88703206111ae0cf94b086b7169c2ca85a30b3a0fb41f887030e0a26649a98988800b0fac1f8835b03163dd42b2835b03160fac1f8800515ba1ed4b4b84e509ce028c29a86cf12f209048b3400586b6062c0da84bb07d60fc423584e509ce138481a8005100a22141fb8a708acb2b442b2846b13a115962b794b486b70d6c2b286d713a215bc7a14f6d87da0fc4381870525753d0e1ad85650dae52d44e845658aca158485b45658dae421c7a184bb0b2a168cb4b858523160bac150866d1eda19142b289d49edb29d41f58f6d24da413a843c6d713ba15962b294b48daf0d6c8438ad10ac242dcc4383eb07de116cb9680cf05d61b5a85bd38d23ed421e1ad908713422b348e4896b234228a44fe8a97021a19e485b51f787d60fbc22d80f92e5947267b390b7209a2b244a58a970cf228a48d0c3d30b5542de3d5823126960fb41f783f1216e2af42aa93130a56074c11387a10e861424b3c8ab4a16f1eac118934b07da0fc43a281d7043e54644708a470e0647f27b3c109020e3d9a843c1f10b2a00a42d1801b0b0a29d41758f430cda421c0819354a0870fbc1f890429e431f2c35348a78bfe5d4a1adc8a708d60d6a51ec3ed07e228f49a98a9092a30fb41f8895088d70f542c2435b86b60fac1f8846b1e4225f2235c35b07d60fc42358f2113b111ae11e88a70f5e0d6c2ba83eb07da0fbc1f890b71016203445b88d50aee14d427481911e2e625493393130a564bd44de82270f4227149cb850908d6550c4e450b7914e0d6c1f583ed07e242dc9a98f21047a1ebc1f583ed07e23c5c4e4819f26a206fc03d816109d214d42bb88d5122a4dec39750b7847a0fac1f890b709d26204c22856f137142de0b08191037e06744dc4f21832215bc27448a7914e3c841f783f1216e075c0ea8ac524ce29b285bc9a9047a2b743da88a70a6a15dc46d887b11a226a440f823d216e28cc88685aaa16f1fb4083810d216d229e4d48add06b60fac1f884e902c206444ee88a711a6205c8d0985c903f0fb41f8819f033a207a8d0c9dd239208f42ba802900360fb41f783f1019e07fcb4e91a1262614ac4bc810304521e8c24298a8a393074c0eb9313158946864ee853b2c1e29b407c83c91431229e3da823d07d60fb41f783f113362b14b0793130a564bd40e982270f421d0c54f845908b6142424484872fda2aec4bc8ad9033e1c0c9048efd14650d6e1f583ef06b6229c2b7845b020203dcb9689792307252c2448a9e914f0d6c56e87b5135208f436789dd114e14d48b3c57711aa245485d48a7914e16ac5199167123642ea8b3c7b5047a0fb41f783f111ae266c56293130a564bd40e982270f422a7c9e28509033e2aea85dc7b507da0fc485d48a78f6a0fb41f888a721771caca4e90318e0a207a453c91b11ae266cb0783c514d90d6e1ad88a707e205841f584e49e2f0fb41f887030e0a629277ec6792825229e2c283d10b0a0bac01485a30b560b947758457114d3bae2c28a752d7d12760f0985886b712ec270835b03221272558c3ed07e24f54ab68ab126a6290a24ed4e90f5e1b3c01485a3093a0bac1e583d10b56065c172985903c2297c4c687450a7208f477e857705ea2a1eb3488d2893b53a4b68835f07d6282429c849d1e2d138601485a309c2161453a8eeb05d60f4417685ab05ca3bea24ed4171dd90d6e2ba83ef07e2161424e8a8706b640c42a398950796499c4de50b792f227f454f4ac187d60fb45604f43ab0e3d0a843c3eb07da108c21280a52f9941de4e883c514c5417635c905ca09b19cc33a8f67952e) (ReplayFast.packedGroup 6 0x169c2ca86fb07d60fb440f894b88ce417a40fc9dd07da0fbc4e28a9f1576592423f847d12f204143cf823323e226a440f93e889c324f42d38595000a1bec2708511097a61d2270c5a70b2a001437d84c930e911a649e874f0b4e165400286fb07da0fbc1f884e112ca11a412592890afe1e7c23e894b08ce418c25e9068929711c44f98a5888d313844b8896529d21d3c2d38595000a1bec27983eb07da0fbc1f8894b157a116429e97310c7e41f455a84692f1e27aa4a5c4e112e22594a74874f0b4e165400286fb08e213cc1f683ef07e2150c834907d08ce27ac4a5964908fe5e3cb1e8225091a25544f9d31f2e5927ae5198495152525c61f583ef08b603dc080986512f25cb48c18ad092cb138423884f30da227cc53644e1927a11c427985350ad2138436884c3099e29b456881e112ca26a412281831d12082c54f80f714a1259611e881f12a3479c4924923901a06fa288c3f1202513862d38595000a1bec1f8907b0aba15a449e874f0b4e165400286fb09e613142708a37092a2592270c5690a6a0fac1f683ef08ce3c74104845d0c7e11a45628abd0912121c4b38abf256e198c0cb83d1141111a62348511092a248c2708ad115761ed48dd897092470fb41f887ab2eb624ac49188d711ba1c147b68489090e46444a88197256e2a249a98a4a927b27ac510855d144227ac3a785a70b2a001437d84f307d60fb41f88a3d0da22b142b48ad1127a40e42338a9f13fa29464a58979091a2b6249ec6d10a6a0fb41f783f1098e125455d978f127a3c4454f4a3d8b4e165400286fb07d60fc482489eb14420fbc1f6903f146e1254279856912cb25944a58a3292cb13cc002896514672a7c51e8a91152e2044c42899292cb0fb41f783f113fa5e3c4b28a33156928de00283ed07de0fc4549856913fa252cbc78abd12ce28ce246963c944327ac3a785a70b2a001437d83eb07da0fbc1f894e9144227cc82a903f20921434549845b1296617a4f9c1e10b4e165400286fb09e60fac1f786d12c1e116cc309381020261944bc972d15a21dcc29b89f29443169c2ca80050df611c427983eb14da297c368853d20a927ae1f583f113d6411250cc9fd129625542468a6693d70fac2d38595000a1bec4f59050938b0fb41f783f109da5e3cc428a3d153e2714b04899293d71d3c2d38595000a1bec23884f3005a006c1f683ef07e21b442638a6d24ce2b1424a8abb2f1e621454f81951e2124f62b4818315a226a44b8823d103e479a408c7052ba51d3e51085a70b2a001437d83ef20e51d36382872a8da70784c30467985ca4aba33bc3ed07e229749a98a368c4b0adc353449793fa252cc37896288e311c41e5858488e31d3440889dd14a21d3440889dd0e9e13cc2708005155e1ed45348ac503b214dc4978abb12e2234446088dd248214642388a9f30f227aa238c4970c4a14dc4978abb12e2235448a893d07c20fac1f686790ce619dc2388a3315b216ac1e18a192176198c36984c321ce40f2534c74d102261f44ee4a51ae522b424f5c9eb146525c6492823d310a26a23a7c3ef07e21d0c3a79435158920462d38595000a1d3437d83a509e600b401485a3079a2abc534881115a21ed411b857711a225c41e285ab05d229441a883eb07e20ebc1d58fbf1f86130c7e04a51878a0e0c0cb49718f6a138446e897113d719e433a88e5955a2a7a408c4f30e9a0f340028aaf14d2075447288110f661edc56c85ab032e252c78d8a33153e153c0868ac513d62aecc4289a9103e08c40b2930093d71e3c0d0881f14a20e2c4d448e587de0fc43a1874f2b2e2b12408c4f30e9a0f340028aaf14d213841f683ef07e2204454f98791296529c5198ad92f1e2b1433a89eb15752046279874d079a00145578a6909c2204456c8f1b0a9e2b14472897192e228ca472c1d507da0fc433c810d11ca238443791b915764d4cc428a51135208c45e9481189e61d341e68005155e29a4270867311ca2384408886f153625e485b854f158a46e455d98851352207c9304a9b89e61d341e684e10ce61a3c0ea8233021244c440f8ac1135129a61f783f10a6a14fc2a28ac515a24c4c29582210f3615fa526c3ed07de11f43379130945b2a3c4fe89628e9b1d743a64a15a21a065a4f5d5bd237127561f583ef0cd661c24dcc23b2d612586279800507da0fc450a474d8e9a20561f583ef0ace116c7a184588e9b1d3440a8abd12c216124dac9671296122454949618cbe252c549848912ce27ac1e489cc92bb3adc75348158e9a205432f83a507d60fbc22c857120ee0fbc1f5865f08b215c422e80050052006c0cb895d256e040a4aec3eb07de197c22e80cf08b23ac429a894b01f20e54962896a902b197c1d280050052168c4ae8815138e0f241e28a030b56065c48095c305d25b1a40ac65f07d60fbc40a495d8cbe0fac1f788150a6e13cc49787b51296197c3a787c107da0fc44b08f17138a27249a989b912ba16ac4da867911ba2344492823d310a25f24aec7b523222354468891511ba514c337895c92c325844b8c3c50b55258632f83a50052168c1748eea8e9b13cc002989b0e9a2aac5648abf125e2adc4b083ed07de0fc4bc78a9b314e19e44b88a2d14fe16ac1e289d492c30fb41f8892f156e4d4c52587050e9e14dc1f7950911ba2754468892504825e3c53f89708e9b))))) (q (q (q (ReplayFast.packedGroup 6 0x170c2da8f5882d7010c0b544d38e1e17d20b5c16b07f513463e3979c88e314fc2a485451c7911be9ad91c287e308dc11a823316cd0fbe13482670ec20f021f5cc0519720f4c66d43e184765d14a58435b90b63d520e0d25504524762002c0050e42070210ac7c72781065e331830a821b1c2c511402d8f461e1a014c757004715b410a401b8f5e15da002c3f107de0d6c933810d004600a411e84f30f6a06d42b28005005a0fac00d8197032a271c78b84e1124a235448a8f950e55065e0868197000a0f842b8846e87c30d6c0cb9333066a1d5c1f883ef24ce008c014823d09e60dc4ae783e1148621e429b83ed91ae24921f0c35b03c2065c99980290ae261b450a4371847a1ed4382819d2bfd0d6e0868023005208f4279819708e2001452d89bd06b61d742b88a5f0a6e249446a880d037e05844ce410d89e600a43da802308e200140868a5b2b260d6e0118471033a067c33b410d87e20fbc933810d06b613cc01181f100521ed40028aa330d2134486888d50a2220341e7896326a2280c03d962a821b0fc41f7926709e600a43da8023000a16ac1ad8aa330d2289c8688107021a28b21adc4f300521ed40119881255900a60118565032e0014552934b0eba2af41ad896b04723d9c37683710b5611c42b28a63032e00a42d189d11d62275433c43718aca0d6c4b58f67004608e40cb875d157a11c45318757269613cc0028aa50f6e1bb44e895cf148e0dc4997435b8aca065c3ae8abd00464d2c2388a63000a2a942d385950b4616744fe9173152e2744118816503ae0d6c980810d14520f3ca188a0c86b715940cb875d157a11c4531917313a2075c0118005154a059411889fd152e4d2c2d58a29021a4c02011c565032e169c2ca85a30b3a008c4fe8a7f06b626844e886d707c219ac53d43e18b4e16542d183eb0b3a0fbcb4a8a7a86b7008c0cb84f307c20d6c2fb89d912fe17fcaef89a486b700141f0899709e6008c0cb89fd14fe25f411b85650eba1384016801b032a0d6c1f583f11f2a46ba1f0c4f30f6a008c0cb89fd14fe1d741f583ed0146109c2fb83e112c2518426843e1832e008c1f086d707da0fac05184270bee621427987b513fa29fc3ae856509c2464446a891528a6134c52092df2a99134e27987030aca065c3ae802313fa29fc27083ed07d6028c21385f70f6a51848c886d687c3008c0cb89fd14fe1d742b2847109e6001452d8a63137a297c4c684d314b21ed48d5988511aa234452e88bb11821c0c27a84672331008e0cb875d0aca11c427980290b460fac1f683ef07e2008c2b889d50b0a189c49d8a6314be25544c684d305ce1ed429b8241310a41b483090471f9a249452e862911aa234438188bb118213e410c85190e920f8426781831e49189e01181970ae215940f0862730c22682313c197004615c44ea80290b464abc17298790da6250424489928b0b07c4002846e8047065c3ae8565000a008c2708aa3138e14ec55244e189c214dc2a289cc89c3274429f8abc8047065c3ae856509e6008c26885851eda26844b589d1157a3d9c27081d704660e1c5238a230342517a2c2c7b5124a46ac120894489a3159427980051546271c4028aa48047065c3ae856509e6001401184d11546258c4e38997154a14444308387147d1446082884689a3008c26884950aca065c3ae8abd08e2410c46d887b0c4d008e46a89150a2213cc2b284e10f6a00142d3802d0b2a168c2ce801b07da0fc401145118aca1442269c1970eba11c40028a5b14be263424a988514b9134646d887b032e159423884d314c6189c4c643e1922a22cc27983e109a1134e46a89150aca13cc00285a7005a16542d1859d00360fb41f884d309c21ed42c2802393320d6c0ca93530e5625040028997032e1d943678023074612343b989a48047262401183eb0b3a0fc41ed83930b560a744bf8ef3130d16162b284d30a23138446d887b0c4e065a270c4e11341134e46a88bb0aca13cc38184f9034214444d08387148d134639384d309a217742da80432389144646a88bb09e61c0c27c81a1032e1d7423883ed07de16142888a432a9a08a44da847f314d189e9488a148b0b235445d84f30e0613e410c88d11182145c28c86270e9e13d4014801b07e2161453a82eb1ed2119c081889501663b7a3a7c3eb07e24112376c1650dd9159640a81968a230fbc1f8896724ce2552270d8851569130e2a19474892f1254234c4f9043247d20cbc471000a0fac1f783f1032e296c557926708d22a9424b8a8f0912130c4b189c70ae6116c07c83d51405130e1f783eb0912121c4b18aab01ee11743319031140511a60028197155e29544e3800507e20fbc2388a5b24ce2a8c0eb874509e61eac4b08965132e61a41188469151e3bf48d08a2688d308c4c3483ed07de11fc0828a4c832f169c2ca80050df613cc3a7893d08d213842618511098a207c2a7894b08ce27144b281970f661eac472419788e213cc1f683ef032e2a4c82196490aca2ac20cbc5a70b2a13cc2d1859d092a2aec4e4899907a658240cb838314812596ac38ac092970fac1f683f120bd207e27084690e9e169c2ca80050df611c41f583ed07de0fc42b9926714c628644a58a588a23130c2d38595000a1bec28844c388d213cc36889dd07e20fbc2388a6d24ce2b140eb800509c215cc49e84c30e9e) (q (ReplayFast.packedGroup 6 0x21144e98675078626fc948839707260e0c4bd89d7135626dc141819d0e0a59ba422c2eb04d2099c00391b5256e24f44df474985d6099c0038263004e00640818ea90792273c4a1848d13a6197c13182671d863d1a369c2eb04d2099c00391b51279001e3a4800705d61b4c134826707a20f5449d906b137d1d2600386d304d2099c54583c3079e29ac83589da800f1b4c1348267108a001c50b88d907a60ee40f089ae800f2114003826304ce0c2cb4086d30c4e09a41c283990736257c3d883d310b61d24a6c897b13ae26dc1dd83b9033a1c1422787430f46074c1148efd0902270a4afc263149e269c56d823b0f6e0f7449fc59d10e9216e11f823b127e03d44bd48458da627ecb4086d312ce1b4c422826304ce0c2cb40826907760ee422787a30452198c240885b15092556134826504ce3dec1d38f80928f5acc540823d131d250607b80f9135d23664a089fa800f001c36988d913f6250450b48d9800e1b4c422c74929b10fbe08089ba800f1b4c134826707de0eec1dc87430f36074c11081e1108a2a2c56189db046a001c46c851b0a6a14ec2bf8ace91b3232c43d910d2d622b3c8af8ad6800f21144f88963149e0e94313828304d2098c1328267000d211613482670772078411081d307761e6c4b183a50da6189c1318265128e2554141895f137e259446c80079e663dec7c091570c5202dca0f884510823bc442b882906c2001c7c848d98c4e0fbc4e5828304ca25a44b5844d11b125ae1f783a50b5209a4015826304ca099c7d08f351efa3e4c3b8876d0b7a188c7cf8fa312ba58e47ce4969889e3e124b2c26904ce0ee40f0895f2cfe26ba46cc57f139e14e4886952f2451001e00388d892bf189c369826904ce0ee40f0894712c6255414183ef04c60f4c4fd8a7d0a82257c184826512ca115c7c5496781f225624b2c3a504c609941338f391efe3ea42268fa122ae2104414845328323e624afc6d307a627ec13382632801257635c93a92835255651c83d3136d251e4f383d313551b4e1348267128e1b4c1c9896512aa257c50b87ad12ce0eec3a1895c92cf25944a386d312be285c3d68955072627e43a3895d8c4e277c1418675072e0e5450989810e0a4c5c9af4955928e1b4c134826712ba41ac4b189b712aa293a4aec5970b4a251c95b86d30cda257431389650cea0e4c4a386d304d20994ab4895f13be285c4fc8a050f5a1d1c1c68a130e06237c48a88a692bf165c2d28947256e1b4c336895e92cb165c2d28947256e1b4c336826304ce5afc507496384d2099413383bb07721e84aa4495f84c6099cb5f495d84c6099cb5f89f692ab0f544fb4947872625744af8947032e098c13283972f9647ca4a3c95d032e44f44aa8947091a27b24afc02100320e54054495da27a2554313826900420994133801912be25744ef8a171292258c3d78107048206d4054896513ee0a0c0ce8e611cba0e9c4fc83ef20d6281c86889ae92cb16a413485970b4a09942cf9569140a25841c6959892c3067c3d787032a6e4d443b791e492bb257c3138021003225741ca80a9070625844b2828312cd259652783cb14692586131826504ce394c1768e5c92bb189c1348263004e0994133801920d60eec1dc81030f42089c4ae838112c227c41418a4e92c3189c4b083d5050626da4afc26904ce25944a4897707aa0f2c4af496592ca259e4b089f092cb021c4b18965072a269a4b2c3d5079625941ca897a92cb09a4133906b072a262a4b1c5a90b2e16942cf83951305254e4dd80d512a52586134826713be0f541e589e520d626aa4afc95320d6250a4aacacf12d227a41ca899f12be021c505819712a9257e134826707aa0f2c4af4955959e0e5c56589e912d2008400c8ac70f5a0e54054899f04725f2c4aa495f94c241ac4e7495584ca189c13485ff2192398c55982832ad229120cbc26304ce065a4a6c1a7011d207e29b8a728c4f189c13282671272207a4a2c3ff08b9207e31388472a06207c4a2896d09122a6240fc6272a06207c5638945903e189c423894d128a25a24a6c81f0c4e211c246848b1529252e4a4848d14152516243895e92830f1c4fc493d927a26bc1e289f8927b0f0c1e789ba927727ec54583cb14a523964ff83c314ad22565078a850786299242dc48b14dd211e08f868b2e69207e313939304ca099c1958815844a4e2a36bc56f03225762313c6d713ea189c50f83c307a228742d58a308ee70404b41475d87fe118a3a7c61521c91d2608096808ddb04042a946d78c4e287c33b8a3107a60f1c4d98a1d04d2099c835467784c6099c335830a8c4f189c50e826904c60e5c1ca83930706261450d86ed146219dc4d983c913ea1b5c0b0816506ca1bdc51246778cee1bb61c989e3072a26141cb8a2f0c4e2874134802104ce00641e683cb136627d412486d3254225340548a2b2f96021c2ff8e6d074e3a1236bc985033a28bc4f18627143a008413380190da6253405480870cf2202c42e9547074e399a369c26304ce626233cc239010e06ea33bd1ef1461189e134826707720884c5083ba87df07b41f745ab84d2099c8da45a78f6a514a2d1c00522d51676382819d101a217c48a81bf2a8e1cac0b0936a8b2b17a415e917e8b0b001437487a12e86527a2b2c3bd077218e4a464511aea65254aa144f38bbe16dc152860289c3) (ReplayFast.packedGroup 6 0x14dc6a94a2796f2150c5c44a2583226162495c6cd0b591d4625b86bf0ea21e1a41bc70b261e288c27d86b9106e5102494cbd517360f1c5ce4497925621bc49488bb092d288e38595649443194c32e85ac943f0adc37587bf0eaa1e0c3d38a1d8caa19943334a1b802a007406380a91433073c84f4a158912122c7184a13808e4b82507c6ef0dc216b24cec7c10cc226743534a0d8f9a5d9a505c90f2635282635885b90eda188c36c8907108204f4a084a078582175a501d44906a127fe2b095d893fb10d422f49f9893e140a4f5c96d03a101d62ae81e313d501c603a807093ef184430485ac928707b43b095cc90fb07b43b09379096a0ef2379c3ff0eaa1ba43df894310fa138c3798655094a16b24fac7c52b1127ce4da820c93e3032c31d82e48033573c19f81a9003127b61a2802e93d7091c8f149e9823a00ba2afc1e30abe61824bed30512f903be07794fa8caf195c16c942b0b59279e1e0822d064a47a24f2c0f729f51aae24f93250aae1aaa4f1c48b2a15167e2cf85e90bce01e401749dd8eb20edc0f749db8eaa1e124ecd379089a499a4ebc7450a722374468801a93ab16fc7d249d38a9a15fc111932493a3039c09a49cf8d7e137447549cd8bd65cea41cc8392881001600297c093970014b3249c9800a60da071c00501c51b7600286dc938f0014c204657800a195a4e2c0052629270e00291648dbf001436f49c1800a5de2220c00508811d660028758937f0014bc349bd800a5e624ddc0052f8926de0029736936b001495a49b3800a5d0a4d5c0052a9d199e002866693530014ba449a7800a5dc24d2c0052e0d1816002860493470014b6549a1800a5b324cfc0052a7d267600296328137001404d4999800a56e24cbc0052951264e00294c2931f0014974498d800a52fa4c5c00525f526260029376830300140c04987800a4ca20bec00502f926160029108930300148b1497f800a38824bec005247125ee00292b892f3001497140f1800a03c24bbc005236125ce002914092e3001489141a9800a06a24b6c005215506b600281ac805f001401745ad800a16b24b5d0cb23e125a6a6d80cc92cf001404e97fd0271147e363851f097125963b5858292c73ee41528f7a92bf0104358939c8e9f1f1c3a74959828a1ac4411475d8ade1d724aac52f2fa9254e3d186a88e93164c3a4494f847e0f724a5c4bd1381252601f83f692871d54b43493f8f92554249ec7552b0124ee01e8f6e91cb170cb7348d98f9a43ca44ac2432819216e11f96b0903f1ef4b21478d8aaa57523b9c005062a189c8e547498b36586a2a8c03d2759022e154808a87df08c485043ad83ba596218cc11d2cb5009e8fd952480331e841c04007804e006407b8019004e001c2b881d9a9b64e020cbc1150901006618c83ef0e9200641d683c30aa207640cb823f0c4e041c134826513be0e641cd898114261edc1ee8879043e06740cf89f72ad228122a8c3ef075a0f0c18c80070f82009c3b9865f2232281a1d6c551000e0c643e08027075a29f432f9118875b154418c819713f60eb45408027000e098c133865f0ae21e2c3c686f7103d0eb69428026803315441f7862710b6006444a8a38803309a41329569070e216c2a88a790542189c3a4810707de008400c898f015208e4043819f075a1fb440581c2875b09a413383ad075239a242dc85b0e92122400383190f82009c1348267236a1dcc32f90c511c92256141895490b70c641f783c3004e1dcc9428a0a8e9315441f780070632098c1338959078660044a446d38506397a1f7c26904ce001c8da831904c60fbc4fc865f2d7d0fbe01381f104d2099c00391b504c619841f783108cef021c0964319804e001c8f783188aa3001c8f78026830b0614b6843698b3a235218cc551004e001c2b5831906d22a04246895886d3009c003856b04d2099c8da826304ca1b4c1638399070a01ec4a396b110ea203433b826904ca099c7da8fdb1f120e9c1b48a6126a2262a369c00704d2099c8da826304ca54b47da8fdb074e279233bca45091a253a2a8c027000e15ac18c826304ca2a142a8952d13d9154656383991346090c3de826307360e148868ad3127e29221d7c7112c0d0c660138269000e16a4015802104c6006418c87bf0dd63bd41b2819103060e6c25b80a904d2098c1338e751eaa3ed47ed900b203600dc2e08f48863317dc01380070c4e098c13397cb0ad60e644a38319075e1544134802704ce001c8da972111290c6600380270ad60ebc00386cf004e15acbe58399128e17dc18c45518cea241431f908d0616252a18cd68506310ebe5408959091a2a1218ccacb12e612345694027800e5e5401342cb8f861542013c027000e19acb7f80278cee009c50589af046e09a41338007236a27e40ea862704c624f41d383af13f64a441cb898114261ed41c189f70e0a16749eb831911bd009e33b826904ce001c8da8627059626ec131802700320f3c17682f314a645240818eaa8cef001c01380190da61d243e29149049e19dc08189af000e00ac13380191d7607f40fb8fb71df215b40ca48458bee5da23a4c6d304d2099c00391b50cee24f44fd46778cee001a369c26904ce001c8da8749108a1b4c529484585d609a41338007236a009c00c88450206254c75d474987921d22422d149000d1d263a480070c4e))) (q (ReplayFast.packedGroup 6 0x46863e082b70d51462e2da85b11fe1460e923924b014a11548b5c617085545a60218ee6a2cf06749da935ea2cb027c0e787732a2d458e115864b0661450632581d0a2630e1cbb051239efa118a88cc54f2491442631e85aca20f031c17345038946140a87ad4d3095e4e42873c75f0eb627da86cd4cf2235434604a925a9f3f172c8944f798f661cba2e1c5bf0b8658347bc43c187821d6c7cf44858182121285ed75f2ece139a0bec10f02f942ee92c802ea16f179c7cd50ab8f4e3f068838fc0a14318f44df50878f42421a84fc6670e8131562a38c54a11b611c33650878c7a3dba83ed3af09d11a8e3e086a2a0ef4cf4318957b1435169623e95848b2f16942cb866ca0e719ec36f95f8a0db10e424049538f36254a831d063058d41a6123820ca0c74f0c213505f844a417a830d5450961417eabd85992125279e7b787a68d0b0cfc4f343298d0a0ca450d82e69d870074761505581520134211504d941e558a823ca0f0e81410e3df976ea07f0c5431387a706623dbc2f8829ca07b0c941c050398d020c5431387c70cce1e9a81ac23704662c82818c25907460dec1164fd58996133c7ea501389962a3a7faca8f099e46927e6c7a130923f0e3168fc18eb616b2761c0131d853efe95387190b593b8e2678ee29f532c1c5b083d317013e9607e805a944f289c29b853917013e8e11e8aea9f4331bc1e98e389f3f1d7c2d64461a2da11825b7cb6f090e2dea7cec5a115353e6628e84f09f27055c4754f85a32e11627bfd34909e13df6b27845c9eeb133c266904a9edf1c6c38b85ac9edb1d647b4c9bd0a613d9e39a873b0f4d397618a8627064a0b6c72e4f49affe0cb27a3c6310b593d0e18a86270c620c9c72f4f39818e51e25eecbdd0b2244a279ac3d517d13cbe15b95d09e4f611c33682b71cbd3c9606181209e3f31641e48dc49e3b09141054f1ba39e05c278cc225252d3c5e91694fa84f30efc3af82789e2702fc2b282e09e2302f40814ef5800e1f044d287849de7001c4d4c229044a26a41054e898ba251c2500c5f1140139a67448e689cbf397c3364eebb08e16b276fc6eb14a71efc3c24279800e09e45294ec3803e26da75bc229044a083a758c207040608b2754c4a31d4f12b42b94e99800e044c74c89c89d0b3a141e883cf18e13a66340920925be4a94bf64e8987a260e2742cdf307aa3142736c2bb234d01ce05f807325f939a658183d516d9398e34094cd008e26dc00397ed307a07940d481550b2a0ef43cd86a893b302fc31d916d13b2110a4c2d4f3079e0f44608488f911e123a49bc69f0c2e5d9cbe44073817e24dc102807313090d3e1a785ac9cc303cc22a897b214e109a72fc66712e539764b698549ca71f14c074e3d8ef65d7a4bfc00712fd38864ca83a299975d7c2d64c098b6a4baa5ebc1cf0392589a5c4c5c5000e181c3e6869d17112f56129813897370e149e147eb80c2177c3f54b91abe626321a5c04700d6523405f859906960b824bfc97f077d2e2695285ac8697001c017829f03ca0d2c2b24add936a08b2302c151005d13deaf585cb2ad5001632e86530c0a001227ac8d511a222ec46084f509ee1e4c56e4b798e8a006c46a88d11176230427b8add8432146256dc92525965a6256cc0672ab91e0e4b8878295af1d645084ad5868a589c0174ad3835a1422568c9bd0a5d2b3e33382b712e52b364c480cd005d2b2e16c863c95931d642954ac78f3a1e943534ac58076201c3fb94ee958701049ce4ac19d96406c80c8abfa1b2402a55ec3d910d61fd255dc1ad0a052ade073802e956b10fc01743e987ca0fa47fa4aa38e0a2a8a006cff71f1217840064a4f8cf6293a3eec03d0fb9284631b84428a5314a43d3496594220f72454c7590a6122962dc876b21ea259244cc3b705d11abe0a381f9007622943ff8170801b406480590011f124054006901a84bb1884a42400d84ba16e431083e70a1a1abc413858d113222a40064ab388ce036a558c35306252abe0ab802e955b07a4555c1e5005d2a96862844f2fe12a8e14190bc954305dc0c38772953f021c11c926910b52a764df958e9537465c318845c95330b6c0f4928b065d2a5e2438af2952b1364b954a9380d2025403389369523012cbf348c9899e232474c94d6951f2a3c5488f2709923c4a548c4bd097e3c62547d6511e5d2a2e33f848111fa55ea544c11f22012a162ff872c95033d7481282a91cf929fe193963a94fb198c9034a7b83d208b253cc5bd04dd29d6664853919a129ce0b2956c94df23f45c84a6d84ca1dd43bd865522fa16b2535d1050df510c62c3843085870b0c8c94a69807e43f215ec06b057a48d2533d3ab28dd29962468cca94c7067c93a892494c30dbc5fb83c717ad297e11e870328c5297641587d927c5296e21285e70c3529662c9861a94af00dc94d408b8252022a52ac03726fd294e5d585ac94a3469c1c04a4f8ca61a9a526c14503ee28f2525c2bb287d229644588a527ed29262f3841892bb0e9c4ae4a47828a07e48ef4a45a8ae110a521c0e71471290629c8c08947f010c8b44a3d80865132219c03d27390036219800d253128e60bf802e946f0bec137882f105a23ec47986d98db216248574a358c1616b250aca151c2928ce32a8a318dc616b2517c5370a7a14fc63d865f18f128b602096ea9457025c0174a298a86) (q (ReplayFast.packedGroup 6 0x5b7c303860f01ee4b7c4b09209052200bc4bd923908b210948ca8ea92f91258638982a109ee5b7c1508947921e109249bc98f0e260a8427b8137000a2504b6f86070d3e288422a8aa5126e10924a0c9fb142e0f4c4a04713931e251c38991e712c21a9c3d482bd287658744808ba12d76044c9048265084201ec2fb8005013a107ca6e931b130604c44cf8967045a079c0f284f108b214d452f9179177243246a64983a9b611749b5916c92c3263c4a382bd2c3a044ca1d920900d617a413282a10e2610842fb91e7000a171434f8a212c6e3dbc855841f207e5fb48b6931b0eb22f5422d85730a6a42f452f816122f22ee4ad48d4c928f263c03d91e7012a027420f931b128e2b1c4808961026204bc0738007262d2586389800527122b1c8f395e729b60e048ef835513ca25824a3d1e70706263c20f868f0246251c227888e928f263c34f80050e264e248f3841f2636181c307807b0bee579c4ca8a4f144256644c18947140a576c864496197422582517d4cb084d263e7d086a5159a5d3494182a10bc654b42f9948b0be61a942cd89530d1e579c4c7842307fe11442238f9b2a8a28ba4b0cdd522f24d5c5dd8d3112c2349a4c7c98f08452b36ba69283000e254c35291e7054202745669237241258dc8e5936b2fda0a8491b92090d4a479c4a9809d2c6e472c9b5916d12f6001c04a811301c61a3cab593a907fe11444548a2f945e40529d4c45b2626108a5e2cbc5177525eebf8930d284e25ec1de4acd8d4a027404a980323ce55ac4908131025e039c98b4921abce536c4ca91df070216b449083410c5e2b32389c6150d4a479c3e386150d5219f43899847042a001c507538b9eaa4dfea0b8feaa3cf4adc9c58397000a4dfc4fd91e6a73b1d5ca3c53918cbe18929bfc3db26fe4e2e15083a2a7031854c0a537f800e479e3e3861523ce1aa29bdc23507b934561e68d149abf309c1e98d5e9a430f1469053778812550a6a6cc1f07a635329b4c17b031a00ba5dccbb9172d4d5e9ab8bc4a5cf067c9735357a21a21d440694750f7a5f5c9ab9350978b2f141e98b96a6af067c0fd8c1ea1431e848505297830e05dc01751e78cf619f482650bb89ca13f421249e18b762784324443f83565634017843f0b593a666438c95174a3234ba38c8a94534d5c5148d449cc355cc6ac4a0b941655a252fcd2b1a4e34bc52f8bba800b0bac8c184f700090d2e2d987ea800b479c32f91e71cc20d2c96f869f0b8a001495b86071d324d0c4bf9368869739841a5800523ce011c95b8007012a181c07b80e7144242ec6204e61a52e00148f3918305d6254c96f93770c624d0ca5180bf238239841de5377a52e4b7c4a98005256e0efc9b4c0f718814a5e94b834b800a04c48f382eb26860d2c8e05297812a00144a98131008e4adc07b800718820efc1dd822715a9001609b929723ce22b431892b7000e0baca6d80050b8a1a7c34e86070b5a4da49528c40800b536caf3957d23ce22b431892b723060bac4a9980326d231041de80052c8e1aa43e3833f0745001695b800723ce460c1a3800526db477c1d1536b877a0b6c4bd5369ac3a55ec90f53138be645fc8ca97c90b5a60442558572a597499c2b952c5882a105c7b64f45937a14b2517ca2f2a424c4c63892c518d13b0675982f31e8931de17c82ed1d8128be517847118ee4b2a357c4c10d5d149e9b48c0483d7166c0f58527005e07948a95363844e03340d452ef807e4bbc4a4498f800e11444c7535b867e0ee29a5c365265f12d48cd52e98e6a4ba2994c5cd0df50ed61da815906a107ae0f581e90ec54c5e0d4802f045a05641c050478846607cc239046a62b0d948ea835082fb3e2c7db9003016e3fe2099c0f7048e04cc9168135297205f2989d36107a638ba63bc54318ed41a607b922d20d14bee7788f832d923e42975c0a308554ba6c238a0ea5c742cc0ca48918506224296ac5450a863042965d2cb145e11c463a52cb9c6638ac962c5390a8228bc63552c3933e04ca95dccf5176a331466d974719c54ae6baf86fa9f43532c2154eafaeca3e6c2d64e9d80863a72281cfa11be106ae0d5850291cb239475752b58d023b12957c90f08454a9e8538422a5335c6c7555139a27239c294bc65f23cf479c35246dd800e1b743c2528b972a2ed41e98ba8a51314dc63b527d86a60e02931c58f0b32585413f525ba166055c273524f877607ba604c0450bbe0a946045249835225b41d147eb854e1faa920c58f0b361bea292c4430a4a118a064c0c9137a110a44bc467091e225c9e351e7a3ce406291cd16d2b2a465a217c48f112e10ba447cf891fee223c800520782ee0742858c0f32161479e17d91e6a403105c01751e7a3ce0bac8c18f9f1ea9223ea3d8467111d42c6073896d133e0e8a05bc629016e119c858947aa3fb3d3417d8ff0989b0bec73d4c419b92313462083cb18b947de31c87a6a3d3119ca198897091d479e175813729924d528f2c267038e42cc02b822d00f2478e063802ea3bf0cfc1c0451f8a3e139a8e7c5e50e3d472e06382e705ca079434089b696f314e45bc4c4d87860f4462651c992522e8a6e4c3cf07aa0f246e451c58f821e128e1cecf05e63ee2731d4cb014a45aa516c5df14590d2e731834aa3775d7c36283648cb7194432d897113cd46e67aa91b1a7463faa312c7c10c49) (ReplayFast.packedGroup 6 0x4edc7f5425b800e267412d43fd817e4f3c1f4c02f069f07941a7425b84b60d74352825b05d610841f4830106a60d7cb7289e487d30c3c1f486a50d72096c1fe804b012e561c21096bb000e073c4dd84630ae611744de89ca87d31a9412d83fd0c1e025c0da82eb0842181cb5d80070d1e12ec4e1830107d21b942d68a170c3a270409f8feb13c23cb4277c04309dd0fa6180804b000e03b41f4802e93871a9430784210c0e001c4e186a50d72096c1fe809700961084b5d800709ce0c3c65a9523005d32d60ad8cb487fb1a9435c82bd04b6012c1758421083e183c30a8ac72d760014003868f3016007400f958f06a60d7ca8a83a312024a8433d897713260884b1486ad06023f24259850b07fa11347df8a7d1f4e16ec77d862327f623bc420813d111650449dd902c9df73bec2678fd087fb0ff478a96ef0b763f5431193fb11de23dc420813d110e50441fc80431e1d3f567ea8efa9e2b412c82884cd1e290ff67e783fd0b760fd444188f327f6160c3b68fd087fb42048448f2d03f61dbc1fe4fcf9f8a41448278a0920513f2625d89e49f7f29f47d385bb07ea220c47993fb21c63f227d3cfa720e2419405b8fce94fb3f148208f97016e40ea4f2d0191fb6406c5048fb493871b941878a9b0b5924e69d782d92b351ae612d804b0d4a10843078607158e5aec00280072f8e1a04761898b0152068c1c38595138624e486085ad060208a41128349269a057c254912284b71a94210841f0c1e181c30a89e5013e025c7df82bd062607340e781c904b516967a78f511e6602dc79e43e989d6139c22684a9142d096e0039627005e096c18583e906ca1bec35f85a102be079417443e9800a001c1a4815912ee465c2d2425b89760bac347901306ae1b94185919708b2136412d941714f9096e1f48f011f063fc47a68fe51fae3fa47f380410bc21ae412d501389ce05741b24a17800e285a50dc0c314353efe35289e5012e027c3078607000e1a044c581a3039a3efc4e190c10b5a08a41a4984302bd3efe4f286a5070e165253ecf511dce471c7ad49e58d4a183c0038a7d13ca3aa6480867b12ee4a84189830b04422eac9e749e59d5227943524ea98d4a108456380051d513c8627384eb0ab212e2754c2eb0626011c054951506ae0d545384a7d800a1a0476180a9008e0c4a538d6e52715263e25986cc92bf3fcc7eb8f4d12be3c02292c52508b925ee22e84430c4b155423144f78d8225ea002c00524ba00143318625000a108407c800509ee4e343e590c51e42485408796950a9e530227bc00501f2001492e8625131e579c8c184211f7e13dc002962f2d762b1c1c095150bd24ad491b8a711d5248fc80985cb00960d7c2d6898b0d9a12a47be8a7ca0270c4c0024ff58982404c8244fbf800a03e44c78ab100093e86bb38504869f001c1a783be89ef13dc07c80049d8b0d1c1dd44f789ee1892754c00505aa482227bc005131e0c4c02584f708420c3c003859523820254b5d94db196b272c22e4cab9d5232ac1e983c519693aa6608966b1801398e1a283b89cc356844bb4bd599de32fc1e98c0a97730d74b0993d8959b38cc6e783c71bd90d3e16c834f07792a9683e836494bf168431c91cf0f4d28be4558bab232d28a60d68504912f225c8ae4a1792ee4422502c0c705d112be73b8f8b05463d5a015c02b095d27ee8d28ff5237a2a3a28fc51f09d5263e33180049243055cc274625ac56001227bd25d0009063eb048d0681c73efc3d34005831e001427b82b905760e3c8eb811301c513de0c7800509ee17a44c744f7831e0014051898f0be628ba002d2b7000a49bc0c7800504ca468431289e4800b063c00282b90576398a071d3c3145d00160c7892104ca13dc0028c87074653ac12390d113f6044ca7f809d01c527ee27b8005192e063c91a8953140924863e3838907365facb8f418fa72224841ca89fb124213dc00283870732320c64b84f7000a325464389210146561caee8c9104861f6c1e98c8b031e2fea4fdc9210c2a1a94abe845525d5196e3e0865b0d4d24869c889208c4b0adc3e086070cb618924f2c6150745248600284f713f60e141c194eb048e43444f286070c1e325c4ef8c8701ee281409b87a12d76027449049fb93ca185c30a89fa93cb3e844f28253048e1a9432f84f7000a0294a7549e58d4a197c4f280a509ee001464b84f7000a254c1c18c87140b001427b83d317f603dc89a83c71909279605289fb000a13dc5d28c83033a01ec4f249fba56e0e8a4f2c6a5000a13dc4ef87c72ade1aa4648867d20e608f46459351101a2354aad865f192d263e12696f12475260e3e0878892cf1a7c3298a211ede1b141c044f792ce577427b824d2afa589c86880f3000e481c017497b8d7e057a4b3c0a309ed225e3d08fbe8e27199c84f87750f4d13de9c884f70d021c4c09b95c92bba479c150868f0246259c4878425089240047fb88971f69259e33e867b0f4a0e0493e899504d247cc4b0c60f0b592506af381390702043c1348341005d1c4e8f3838323ce001438995e71282267a389c4f70d020a8476287a523ce26541c082692ae225da27bd1e70e2604dc9058383131e181c3078713026e03dc96f8005128213dc22483ff08a622a449b8a29202924de7308d2a89ef24dcb5d91e7131e1c4c15084f7026e039c07980051282)))) (q (q (ReplayFast.packedGroup 6 0xd944e786ae9f37166c7cd88eb0d5d473e22386692b361abe76590011e0a4054357900aa38f3a443e251c1932e120a8dec98106614686764803b1e013a4617586b88f8b1a247d3862f0706001c99e9479234219943e28e912bca603c1a38980a3433e9c99e825b22165c94a38917f0b9e4c4489e825b22463e348d09340a34b3b3c17c8f589df70be4b8d484988421ae2317c689070618bc3e283df044a212477d91a3883a40ee2238f2c8c5f1a241c1830904b65c948bf88ad234619b4317903b0d71468e45685cf0d71468669b85ff13c63222748c7c51f4e24b49ce87c518123a449cc9647125a4a34ada877506c9461629d8ce893db27b4a3c5183867e0ef43d091dea07f084c2378c25184e17fc5fd50399f060a947a64ffb9d864f627c6cfef276e3d6277dc8ad0d7124ce0359399022624ca4a0c2930b591a2612d83a30d12462421085e50bd22504af3937524fa0d5c1aa90389283096c34485c52092108477d903e8d130e8c34489410d120e8c0038fa72f2a5ca47c68401009a11441ff80a9249215e48c3806b0f3a26544e18e998df63a627c6c42300da02a4025903e9283095490a85810af6019c089879d08a22502625d0d32d8a282a4a0c09d0846243c4a040b79ff63e347dc80b72009302600b91848d13001c604825b0cd61a248c1830306ba0d4ca6d85a30772405c7658fb51e0a3f6c6558c49074e07dc2ff8c4aa3071a240918c09226b0bac5334e99adda54b48ef8caa8d13001c6048659074619a41758fa71df644d419f834306824f642d686891d863a644c54d33a1ba34ca89ac0071ede54540548e99809a1ae2013c90f0be6009a604c3a304b6178c8918c0906ae44d437b86e314da55a4a968e98a26b173489183a30fa24ff4336967b308e53ac1be952c9813178c8918c090246299e7aa90171d961ae401e844714ce02cc80051239eaa0be4765503f9eaa3b2c17c86b8a0733d547658feb2dca5f7a604c5e318123d54765901b1f6a22b401e893b0d7220c422887f729024052699cf5520363f6c7828feb2dca01049dc4c099f4e178c1d1907728f20cfc1b28049181202a43d2932a95af1ac47a5495989764cba314cf831e9a28b478043e59fca3f9c7d78fd71fe60f943148958869b34fc59984891a65096e12d834d088e2b5a1a6c34d12aa600c4a9825b205a194c32e80051f4e40fc99e94790d0240e4860928304564db281fc34d15ae40ee20e8f2c92c7258c9db4c09809202a41aa951495af25541a6902d04b6178c523c68f15ad0d364aa825b205a178c0028fa71d2201ac60480a9267a51e4192804d207e112c81d91010822429c364834d1d96405c80a8f551fb63c147f585b7148d40ee12d903b207f001403580a9009a25544a992b51f4e40b412d8c09267a0c94a3c974d0ca6197c32e800708b6120481f8422a213088c1054a93803a2a4a539c23114e529b63328a6c94af0aa452b44978a7a125a4b4c10f12d1272600389c89377001c4dd5073846241ca82fc32520bd3cbe0028f2e97231a745c848c9808623223a6c7b70e99280e3608a0293a3043c4e849c5a72627124d5c9b31355430e26797408e9316843a44ec58eb63b12028c30100a13a2611b90c297bb0c045ee4a9986063a2208bc117153128863da91aa8d93001c51043b58d920ed287fc0a1013243b6003802ea113001c2d6507d83ca47e2839c19f2ead41c611e90eca0cb585c98d45b58b6a4bb2824c62b2d190a1e15382869343001c4d0503fa14e573c9894c09800a01ac054840312aa30248fd92aea077001403580a9080625547d3973d0846001c2f991952f9212ac510500991fa243a177c2ef1dcd3ffe8048fff278e3ef2177cef905de3a7a604c00500d602a420189551d22096c81685e3000e108c2f997c9214e288435f96ec92c73af49d1971b05de258a56bd0171eaa3fac6048f8892ab096c81680051f4e001c2e2869d0c2a181c4aa8047264e02a4951806900d6259c1d14955800a108420f86070c2a096c34e85c50d3e40b42f18fa7000e288432f8a4f15ae44f4506895508b640ec17282bd115a29f653e93b70b4940ee2108ec30152012485e903b1e920e0c2ca503ba1464b2a4aad03b000a001c303825b14421a7434f902d0b8a18542108a4f15ae28347d3895504424a8281dc0070c0e096c510869d0d3e40b42e28615083e293c56b9101044a4a8256bc5e3000a001c1d18f6f06865d7ca8a80a900920d924aac44b15ae2552816c66304b5404e103820314253f564bb85f49fa308141008a129f93461c1b249598b660e9c4ac4f2d9fee3ed480080b71f113bee00383a31ede270e1d18fa7000e012c15a924924f9096e002800704b63cb43e090c521e63bec04f80971386073c0e496272b0a3efe4da93269f4f005487f4f2d8d4a096c20f8005000e3bec04f809713863cb40e681cf0392589c99389b5041e5614226986a9e5b270c352841f158e3bec98c8097013e06d412d94c90842183c30a8005000e1a04a66982d12da00bc1228181136a04fc107856f0aba3e9c79686b89f4f529454a815e9e5b5b9486e91fd23463c3e77382fb1e1535366af8d2e9a4f35346934efb8d4a096ca648421000a270c02380a9003a01a4033806b264e43044e58cb5ad7e1ae24e5d39f13e24b64103845893871a9412d94c9084226769aa86b99eaa) (q (ReplayFast.packedGroup 6 0x5b0c76f83bd18825c2c63c90951f9324349cd4963a6aa258c54d86971a1e35546968bc330a244340ce92689f3316549534f279a7e12346a04ad795ae22aa5d3c029174e108479382eb15620c4c1af835d1f320f6c7659019202e406c78286970eda07dc2c183d910da23e27ccc31306be0bac21083a306ce406480b8fdb20363c1434b94ed0eda3e1ec0d88549e4f2e9c21080290bae3c9c1b0893ba6aa3b2c80c901720363d5449d86970eda43c2793c029174e108412d85d726aa3b2c80c90171eaa4ef481f844520013bee7d380a900ce5352778cecb2032405c7fb952d27de3d525d3c0290b6a2ac4189835f06ba2e9a75ec7a50f461b344cb4ccd98f2243436d939b0eda3f8263cc88707ea3b247808bb983ee2b12526ced31e1a3f8c5268ff2974f3b2c7f58fdb20363c145c8c1f711912c666488b0f14cf12346494443af9e110a2daca6700962a441ae913306a629940149019084601b42da80a895af5eac2784a9b9eb64edc7f845b5824616d417f8eca94cf00a44ce4a598b42166454d498fa77a40124b9c45d1f32118a4b1d35d1f1922266048fa7015226dc3d2951490fb446423147c58b3629623a0c4bd20f51c3e1e38cae8d132e9c1e38bb48c5f32b465c83c719b513167788f83098a3e1a314cf4d1ea6131477342b588de1c4a055d01b1fd6132480a409d891a37b2014c2b500520bac0558123013a1cf41af8a668aa341f4017409d856a0e240558029013a0c0c49991a3056a0e240558029013a0c0c499835306ba419c04e80ab00520d4c1ae8a6502460bac2da409d8156027415a838900520bac39085510b8a108430485950e6e1cfca6d9847000e168c2d686ad175610cc25d96e517720d54b2697f30f461b322a8c0ab024644d401444d384ce05749d782d7005d02ae15a8389005202ac20f859509a60d741a983030e7a2c62269c0ab08423a44014443388663aac7ae8a691e9910ce9db8ec908663fca055c0290cd6001c15a825b0156163c2cd8551153218a431784d3132e1e7c12d842308a215e47cd46298052096c2a88a9905d6107435c455181560ad438786290d12134c2a8879f06be1d02389cc4518e20f1c62846898c5218be03590548c530ad41c480290e4201b4853980b0c5102ae6048fa7000e0ad431780ab0c62283c21195630b9e013422885ad0cce427c4db83ff21ea1e6c174887d068e263a055c007056a18bc3188a0f04b62a641c4917f00520bac390806d083a02a47c6803100925b944e386ad25f602ac7ae90fd1e9918be15a838922fe00a42a8980b00da33322cbcb6128ea2dea2a8c309005102ae2ef82a5145a4a6c01e8e9e8053096c05585c5056a1cfc39b86090052001c793402984b6178c05582b509c21cf40038fa70aa218c4a3c89f700520d1c84b8fc88aa3096c05585c5083e108415a85e30e7a31e41c4859509c2001c4d986090eca437439f87370e4241244b989f70d5a1b5448688870aa202a48f08067172211fc22587868aa331e486e803100920fe4b728ec91e9a3af421944e18b8a412433641398b2619b2055c2b504b602acbca87c90b02089400385792e4a112c22892e90846558c3a0806d0902607a055c2b501561efc37581390aa2025415b97f309c2099c31897ff13e21d5c0cb87a70e261c3c2e7904689c30ad405586eb0272154409185e309c20adc2e786550f7e001c3894551856a02ac37581390f7e1d942f1872104b6001c2a8863120ee4c442cb85cf213d165e35790dd20763bec7558f5d29c247444428ee711f60d5456b86d48aa3001c15a80ab0dd604e43df85e30aa2173c32a909e8aa30ad43908629084504e63df806b14021d02055c68904b65c942cb82b507120e5c8bf85510c6251c450785cf0156558cbf989f12af6065c09c8247130a3cfa055c2b5071245fc04a85e3207618c450794db02464134bf997ff267a27c40558197208e1e6c1de83551df65b9475587c51dcd154612d9725056a0e248bf86890246178c8d184e18c5e13847648f4d1f5e40e42a844e189c2258c7558f3d007e538444487f9115a4f3281dd0391fdd3bee77d93b68d13096c3449725056a0e248bf8fa7267a4c442f18f9baa5a1aba344c25b2e4a0ad41c4917f0bc61c84666862980da1074054862f00620124456862909c2258c1fc8eab1e7a3b9c44480b103ee51da15ac689056a45248a5825b07064e647cd835f06ba0d4c54c903b20cf107c58c503b8d123e6c2f182b504b6452454c835306ba0d7c8a5838305d64e6481d841d163140ee53281230b6b3b2c7f58f0503ee16d27cdc689056a094c8a4914b04b63e6cbe5910b013a536c09c91471312043c3cd936527b13fee6458c97174a3254641960917f53e6e34482b504a6452c7cd91470f36001ca6d8139021e4f641de8345013a26227cdc689056a452c1298139021e4cf409188ad14cd333681d842298f33d747de8ed32fc23fca631c229115118be7678f592c823e3215ac62f0bc6602c036804b20ce0d4c1ae835f056a2c6680d8ecb1fb63c1479681f7088e23247f54a659d9e3c240fb8fef1fbe40944648f08939f318c585848918f11abe58c86af19991f160fb92ee8d5f2c644f18a648c5f471c3e286891f4e18bc3188c09000e1074026845107fe02a403486af06aa461c85198670f3e3fea357c3ff088e3e6c4e391cf29a6) (ReplayFast.packedGroup 6 0x16bcb5f8ccc8bbb00a4028812f0262025402380e7000e00bc286c15506c913ce441805086f71bc4275405186f600a402380a900da108c00c80670e42040422484f300a23cb21bdc029008e02a4033806d00321c841bd442fad7e2a3a1bdc4230bae097622484f280cf00a4023806b015203e4033415b9bae243a05bc49520e5019e014804700d602a400c80670846175c0978131000a09945008389126645fcb0380bf0b32176cb92802f05ce11240ab8155074a405c7aa8fdb2016400480c85b704b9019e097813100d6011c853837b121e0994b13822d005e07940ad982e803302dc00c806702461074217802886533c9c80b4067865200a400c812f0262025405b841d008e019c8a59398885f112422a901720321a5c44743298052006407c8329016e10740148019025e04c404a80470892039c2008455110a099c7964329816e10741d18029003204bc0988095008e019e132837b2c4e08b4017815b024611242298455202e40647fb90012016405434b862108ce14342174019816e006489e8029008e02a4035841d00ce40b42248ad91e5a0c047cd40678052011c054806700d601a47d3841d264e092422492d91df63cb200cc029008e02a40358069000e02dc1d18019205a0ca422483ff080211542298ad9230e17744e180510f4a421a2eec9951f3615e43e1879d1d310ca605b83a31296006620e8029008e02a40358fa7000e4c9c194801908924e7c79643df972639042448e22816f02dc00380290db604bc0988095008e42cc55b40b78db600a407c86db016e452c8a48029025e04c404a8047000e0f7c3cd85dd107e0d7c1a98bdd01ce00bc0ab919b1233279480c82f51f6920fe0038029025e04c4002804701ce03dc0178155107e3c4c0f2939e907f5afc2d783bb15361a5c6128d1d079a35722eec007025e04c404a8005008e464c0738457005e055c0aa836509ca4ff20aac1552a7916beb608f8c8a0744f42b943e589fe108a05bc6db005203e405b42abad3e3c7cb8540b78db602544418029025e04c400280470746001c07390b1005e08b40ab81e5068229b486982ab262e4dd4a6a87a5107e57ac1af85af2856466c05b844d09d20facc1a85030bfe405a05bc197083202dc1f28c410bb920feb5f8e2085570e8c01486db026204bc0238095000e001444180e7005e055c86990b1045a079403d82811f5a09acaf5858f0b2248dc173920d056e45e46248c411a4e32ac3d982ab107e24644534fad8db602541d18029026204bc0238007000a220c073802f02ae434c8588a6d045a079471096bf273e0a4c963844d14de5222710cf8d1536333634b970a94db011c00380e7005e0d040978131045a07940ab919308ae113cbf683650b9a3cbc0cb832f14da55a49ba84190b4929b62e680051c4248dc336859b14d922161d19249262e00bc1168ccd0f421e947b781e5273e18f2441c0f70051177644183f487cb3f9478085dd07c9220e43f888511061f5444588fb11e63ffc7d6876d0db13eb67fe8f8f28f6401a547cf051fd640549358f5493f711b43f645f58cfa17d24a5c10100511b6e01480470db5169653e817d0b4a0bb47d78fb11f66252c7d6463793f62a3c2668ff48a5314a449046338c6618dc42897cea08f19bc482503fabe65d7a802cc6d160e12346354fc98aaa4c8a74fce9f2e2d3e7666a8cd7091a2c6a74fc51d233500fe8d08043007e3a7a793c697203113ce8008f89202e3d547fb947b216a13ca576c1512d252a5e57a8a9715d93abe23f847d2692089411596529d4318e431a8f669d3b3c9c59943fba1ba0fea444d2171d5d0ca6054806b1d864784194833f111138862cc9637246d33368a58e212379096e022825a98f31efc3c34ba7867e5b725c8d85726912b5e89b84e6958b0ecc9ee835092830b544a04abf8b3216447ce4a65888a4052517c27d145d29363e297a0936f465c18746dbaef602a22dad3491155154601f8e9c84b700f40208ea0805300a42a885b506ba0d7c55882eb174e1c8412d84212dca29344db85b90eda31e448686da936f3b447f88f0b17223f8212dc029174e154455885b506be5b0c76f962f072e096c80c8ccd005216d41af835d158a40645d385512c5e1c841758ab114ca107402584bb200a5b0c76f9563061e096c7d38c09301626dc033848315ae117c7e4835d0aba12cc765901b157e3c12666c5a329b60ef480b869718912b165d387210aa20bac0148ab10b6a0d7c1ae8ccd2d863b7c12d8ac51f93405c765901b1e0a1a5c0fb876d18f92b163908ccd03e2405c7658fdb20363c142d88ac4999b3b4478581f719992b165628fc8999b408c76890271e163f8456285b31f9129961af96e514ca29348c58ccc9de31a5c1528a2d99e633044b1c3d318190fee4af941707f63d749e88f4a8b6b00a41898551974e00a42a885b5083a108402685d72ff201ac778493ba0463c2c7ad8a2d1f1d15465d383890052001c4b1841d084201342eb90051de23b2c80c8f55127601ac9cc93bd0dc21bbc378835706c202a40898981065e4004af38550a00b1c44047958f2bce3e9a4b1c02912c653244ce4963974e0e5c1c4802904b601ec4b1804b15220d741a9827f0b5e40142114551800e032c2a8916ca077349481cd4751a7d40165d38721072e00a412d806d01525b94a6d8a4d29f6))) (q (ReplayFast.packedGroup 6 0x2ada549d4cf0b592a3e2e491a694db1a2c5364337828a0cda536c11f0665290e2b7819109d528e62f497e49427139c2758555226d28463d389cd0e3d17b600e801f0bda01c2500c0fd005d27767f882ff1d9117562ea912893b3171c30d49d582b610a24e5c15506a1270e859959e935740248ca495f92be46224cfc193147126362448d388e6b0ffc39a495f8bce10924aac997032d252e089957a9277265c23e493399da24662468b2485b70eec1de82db15551c366558c490e1a17fc078451d89ce14742754893ad620f74ad18e3e911f11c42a19288910b439c1dd488384623bf2078c0f11b8e0f347084849acaa2aac1dc483f8dd65b0c76f43b58e765d7c1da4763a2da23f2291c46308ba148c50841398b4204e239cd053282e3dc2389c56108c51b6e36d87131be60f346e047358ada118a399ce0f0a723802386ccab189217fc6ec46db8e260f4c1e28dd28c532e3c1e38b5a8bc316dc15285dd8bbe52422d2cdd51892123458043df87be16945c7848b1c3d1696243848d16ed143638882b70f7e26ac3d344f38faa51aa252c5c50c12397a1fdc3d31b990ed63b18f6687675084881983e83df3a14098cd451a4a0f4c60e40f19bb2316a072c68b2c9501a6208979080cf12246914051844e4422014c8fd23290066003801906be0ed200cc02900ce01a40988019040a03948c340198052006402882eb0842143400c842100a20bac014804700ce01a4098841f181202a4b72806b044a18443908955072e040412c87c92e7e03c4226847f14fa0e240f783b32be61b121d9c9f705b20d420f7c2eb237a1ab40f78f5d1e9a275477341efa82e3c045618ff281cb24fc1cb825880d300a402880f900520064033805101ca107c2108047181202a4970805d00d201ac04784f31fa2461c1ae86090c221c8417583fb0b421c342d2830513ba12941d9959b2f2e07ba252d0dd09761b3426d84a508b2291423285dd282e0fd47a78f3310fe17849f545dd9fca3e0c7f98fd70bc2102c449939a8b4b0bac185844f14f90fee304861113ee271c18582d9232e07bc2aa845881e3257c1fd941722d1019e0148067026213cc10280f08a4319acb6940958f3e15e2033c02900a2019c27990b3012a3f44078c0f1230d13ce014801900a20bac21084f30a1b0b0c180850c81cb03947d3450d9fd63c1480d8fb52032010ca8744f38032108412e805081e30064014805105d612ec07884f3076a0b0c180835913c913ce0148047026230247d3801912aa1f14be7805105d6107c2109661153a172c538442f952e12345f740f181e20d741dac05105d6212400c40f18052011c02880190842019c92d809525c23e9c4aa87c52f9e107c27584e70a4212e454e85cb04b9025604a80f084bb0bac5384051800e006402886090c2200a47cf8421008e0ed4111822502623e9c05493271fa2404c035825d0e721ccc50786e109e6611c8de89ca84bb00a41da813100a23e9c99390131fa200647cf842112aa182430887370e7e143412e842f232e425c8b6450db08e4234b028e5e876b0064028873d076913ce5079847085d0ed61da80950052019c00c8f9f008e039c01790b30a190ed60148067008e3e9c054932725c201a403592d929aa006402880291f4e4c9c8098fd11f3e10844aa861106ca10bc39b873f071242341da878684bb3e9c993901308b1014600c80291f3e255420f8421008e5f3c02881311f4e02a49938fd1202601ac12e948d085e113c796425d84ba00a40238051026202a40358fa7264e00644aa90131812089411197cb0f8a107c21091e126920cc43d2898d0a0e116447589d884bb0064014805102623e9c99389552026092402380a91fa2108427585c70c3617941d183572a29014600c802912aa5f2c3e2804700a2019c12e85c70df6186c8d385e509e602540739149262e0e8a279c01900522554be787c500ce5f2c12e85c7234e46f4a46841f2382011c7d3932725c23cb40f1984c84bb00a40238019083e2554be584f301ce019c04a802f02ae055412e97cf1f3e10842ee948d196a113c22b85a48bbb00a400c895500ce011cbe584f3012a039c0178421083e055c07b825d00a21f148f093490c020cc44ec92670f3e26349b98459056e15ca279c0190052255402887c51f3e10840238fa718124c9c9708fd1202643740f184b71fd63c147aa901b20164054022946884bb00a400c895500ce5f2c7cf8421008e01ac2ca80a906ce267c073822d005e053c0ac8d3280cf08a40978a1280a300a4033812f012a014400c89552f961f14be78f9f083e108402380e7005e42cc0ab925b09ca171c2268457237a5234b5f8a7c80cf006401489552f965f3c0238fa7181202a4993856f083e10840238a93231e13ac0f185c7153a526a028c01900522554be58421008e01ac8d382bd0152171c089925b156d006600c839709e6014401480f90bae107400c802900ce1c8412e44f380a200a407c84f28a5f1d6429745af8d2e407a279c4f30b5e00a4028812f0262025402392e3000e290a2d7c01900a200a403385af15220d4c8c995632dca5fcc5ee89188b5f00a400c84f300a204bc098800500ce1c842ee873b0e6a1bbc37086f10dd616bc7c9908d12761b6c314900f1de2131236dd52d07d516be39d800706ae108c390841525d2283c49d8ea12172) (q (ReplayFast.packedGroup 6 0xd5c85382a507d25ed43728185138e10441ef85a503825084017812125650fa62e680070df649049d886bd0d764574a1292170db650841f442a58b9a12ec9d896af1eaa403c15284c4a4df3bdc74851a19fe6505c7ae4ef78b2e029c0e6809f039e06d4036866b072a097418385d106060d4c4dd8ef70e1a42e40f591a09def3fbc78490251dee3f7a809d01316d149a69888331138a0b4c114822b02be4ec47e4983a9d23165c00c82bf1d2149767f793a11eb1493e34580070f461a1c757c309249e11fc757834f13d146060528e5f814600626e3cee7282e3c026ddcb9b2ce126a64d48393070660a24afcbab23020d3c72f48859b764b6a2cbc8852e52165a442d62b1109136626c93b0910b10ac442873d12bd221693785971b8e10ac2cb866b24de44f430487c9000e18fc92e8659138e5ae4aa88173045e0884934830306ba18641a98884a4d32eac36d93d92c265b9292ec42b0b2e49bc92e82eb02e6089419583032471497630c951092bf49744af51cfa51e1b6a4dfc9bf263129f61cc839d21f2462422785e714f9165e2cb83071d2141aeb6f8b148b2f165c1cb842b12be0e4c2cb4de192763784a67504791563aba809d01316cd165e937839d0b2d29a687383bc8b2f04dc215926f0e7e1cf4934866b0cb23a441ae830306a629a40f8967b2da241ac29a96e5239e3e7453080870b2d29a631f8ba1110b001c39085f713ee221435696e51956312449486db14d2021c85e90472d1149be934911895430cc4550923c9ee30c0c93e827b1ee149ae15096ae8d1b11dc34646c58d8a4c84240525d85820a8492e526988560b0415d82eb2471497617596aea49f001c45580cb07d148fe3ba877b21b148eeb2e84eaa4735b7cb574ff59fea00ba849d093058d485e98e98532da148560439578a4174b5429352098ee60caa5c2cb8516f5481e2088426a3fb3bdc7644b8f88de40125c2cb8f0a7a2e128fdcf33282e3e0a395c7b50e5515a689783308497092c2b4931ea3f30d54bd5516f8ad2084a502c21122de28128f3d3b723cd477e182832723bd47de7f48ff3097e3fb2014c029084d12f6b91900b097a3faa8efd1df0425479e7a68fef055239c28f0c3271735477e0bd818d1315476e07480fb005d060607480fb03012e6e5cd890e830309140c089ea853711fc23e811d0535475e8bb944f0b3622a28e8cbcd010e326a8e7ce4d1ce239bc4648e7c94d339147388a691cf9472611482250415471e3b9832ea3473d5c9d08fec9f573d5c80e82a91ced3a6e74d82a31f55399615482a51cc9404e243848d16bd06162b781849bc3001c21a91c12026454a5fcc48b1bc12fb654b8bed09162fe28d0c45b000e3b14a24942100d25f528c7c67511c1462e1d6931493d304644f4402d8f3e00b23a4c3550e912c162438b04a30f1c14a035179a6ea0e8a89bc0b101bd44d60438b80a23b1de4363984aa233257c2155109891660d2878c3d318d9033606681aca1df17049d98274a1b7533c8c450458426001ca27917703c6166c2c986c7115249dc88e9044a16b06a41c04de78916379a6ddd7470b3a36ea822d76722ed3f4eb0595428e831d047e94a519ede29423a0c741099241123a0c74120a1149e2938cd4a12b1e7484a470f99de1c3c65f4f77a8925b141dd83b90d8e54e279dc1e30a5931d663d853d18e9396e009977c93f3396c7bb82a71e75147e1dd83b9284207944fc851ea16357cc8dd49f98a0e27e43d0924e952b027c8df802f1f92057c54a97d4a13f0e7400c41eb800e0eec1dc81eb1f8531864e78b090916318284ac7a10f4a038a536d349214e29b2843c3870031411625f9044a0e727342d644b7ad8a610c25b46499a76348c1e38d1687f30fe432445338eb214ca833c5491815414e1ea83cf1bcd404e11483b8926f404c49b504d87a632da816cb6d0a8e2c0a809d0131c160f5462b501387a20f3c63d5009834e5d927ffd48d2d7d3ff6038822d018600ba4d0c7c113421a9a7fac96d00f13f46226978c9f631514a3a4a798b0643bc53c4fad802e541a5ecc46317b211727d0c0fd01d625b27cdd62725f93cd679a8f9b17393cd61e78f34950f1ebc543801a9f370f445d14ee398462bf42448c1a890b090400d40bb81761212751cee31d4539860038e608c5318a45b34b1595f62c9c1e68b149dfb3bf46484839907251aa7c9cb1715f60f4c5934f8da3ee528a4bdc01d28aa25ea1fcd0db07f13dc611593629e9f300c1ea8cd09e3f289c5bd4efd8912322277dcc0b07aa33ba53aca751482122459344a7894e531a778c1010eb93a66120823715bd2ffe488872687970f541e58bfe9483151c5204e5f805e3906113822900f138fe3e595508bb309f42ec46898d122ea2711d0b70b5a26fc7d04e218b7a4fcc13a4e1fb00a00ba6ecc3bd1955375e07f805a97b310d42b948a5897e2292494c92923922fa41e28bd881e337640784d339a6604da6e6d197254a45b26e3c4572e7d370622993549aaf1144bba4d398f96476a699c2550af63336229842a996b069c07188890f4a5ef47a04c098cfe0014bbb92fc97df106c22e48978d3a1a7c2e281a7216e001c3648653112d2f76a5d8b0e912f5d9c44b4bc1882e01e25dec48d19212ddeb7c8e5496b742f43644ad997822ef45e1498d9aae263459c4ac38906047491a4a9b81e6) (ReplayFast.packedGroup 6 0x3eb40d9959f06ca0e1458080e50af25e542bd879b0f3e04e4110822506a20cc49a183be81cb02ac80280e503f640520d9c31900da3b0477b83932bb2064c78892ff09c651547d68e9104b23e6c1c281b307ca13fc16284249d23001c2bc97950f361e7c1df81c108f7310474843199d823bdc00394c5268e1b5c07590dd015623945808319040a08040bd89791f8600ba18cc2a130ee039423d80990631403e87f842496df103c472d43d11ca2dba7e1c071084928d62e28a349ee31a2c79dcd370381147e28f859322ed3bde2288ef71e330b0415f842a9def115c2288ec18542448cb574eb58c16109c2f982c69d333fb478388c91fb93a464428c490916192269bc413024134d63cf9386966334dc5988b35091634d26f0ca8f1249376621390a723e531de63b8ec0819b089c11580cc9b770f0c62241b3a8aa05fc0d98f9a98c300b4ae84b0588de273e4e78c61091a273c5828c60942b0cc47a48229220924ae32a86650ef224aa472c48d142913267a68f5d1eae3d2c3b784c90d62239265ac3490b592e3eb92813913912e167868fe3028a3c3451eca3d1fe511ee0f880fd01d600bc09f8a3d08f529ee2738aed275e27a453d802e96e3308c6128b5d891a2bf25aac6312bd24a1a580c2bb057210aa557cf5d05f23b4a54ac15d23352a3e11e8e9894fb025c4dd4a5b813e28aa513ca5b085528161688f76938f0904ac149599f860efa442d68916022d741e28b0c90931b6c624892901e21eccad5888509162124b444885acae22141e383fb188521263d996b12e8e21d42ce8b548fbb0f14636408f88221a1c23e402b80da114404796d100565cfc363845108aa0ffc5c7402b80da0ffc015806d08a2183404796d108aa1c3623790050d8f3c1480d84cd202900ae03685cf0cb2001c01583a31ede114404796d10cd6115422383ff08061b1c18183531ee22a3c3868ec510920a542d6470d8e1a1b6c80e8f09099a409214dc8fd121e0a6a363c3a300325564b7696df195518a64cb8480805709dc036802b268a111c04782eb054218a2045cecd203a3d5c73b808b1ff100ae15c82bb08520acc03684510b9e17cc0038447080601dc7b689c707fe19643358455011e0c24361879d0f3e1f44015857a8d8747848dd402b844608942408419005612dc28246299e0a3fdc7c48f5520024e3ca49947a898f39dc0948ecc87673ca484184c720e907ae1ff806c811f01b41ff862900da173c003808f0cb2106c4df8451088e11540f5839d06ba43e43e2917706aa0eca314c06d08a2023c22a97330c511a3650283088c5301b4047866b08aa07ac1ae81cd0b2f10a41c390a707d747cc0a7d4bb1f25023e03685cf0cb219ac223845503d61144003814f083618a4b94859713ee001c84e808f0a3e3cec84d847f0032058484b94bb07d62a5a2cbc06d08a20d5484e85968c5301b402b814f083607ac223845506ba11440ca964d1cb65ab40a6859707125d841d94597a31243e48bc451fa89e078c8eb43eb87be0b4c1f58628829f01b422884550b9e07ac1ae84470cd619640a7909b0612165c7b180190852558c240851f0b4b47cc357459780da173c22881eb06ba1154223866b0cb2053c00c800730620e8c1aa8f6f213a0e04214851f921e01dc8ef414f8032015c0ca964d2d5a053428f964d032a053cb5689d52d8647cc6ec451f8032001c1d18f6f13aa0e021f5d45d16e10b4e5138b8483d701b41ae839906aa07ac15d805708a2001c305841b088e0ffc22a89c70766593436186c7213a141c917944e83d70d541cc839b06ba01b402b8451000e173c0f5841d0572111c1ff84550cd619641f5982b2e52427416987d1111241141d943ebac9a0ece80d8fdb1f123fdc7aa901520163b2c8008065097e1f7216bcfb520023f6c82e900a858715e478c857a83d710a41ae82c7073201b402b8451000e36ec2f98077088e0ffc22a89c711fa0c248ca91df0e2a0fa2036c59700da0b1400c81cf039207340da85c5083e0bac15283952302025c04f97cf23125f2c87c95bb0f8a07ac1af835705861a34bd0830509764c24b3d926921f647ec01f8dc707660b5c0178a95027e1194277816f1fca13cc3ff43b38b4a0ba4a6883de85871dd43bd94ce83d701b42cb82c5054a46243e285c52b765f2cbe78019013e025c8c08395039e07240e6841f07d60b0c181835313765b9433583b30c1a27fc0f586da876717943e88de107be169428f83b287d7165c03682c5003207241529189216e1f1487c809f012e0e541c381cf039a06d4175836512b243748fd866b1b8e1a3418284d32316139c83686db07d63b241688eb48d1b165c03682c500320bac53e83088c570e5400c45eb800e286c7928aae88f7433c7a6406d80da108a152c39b213d04864f4848281cb3b9c9d18f0080db001c090862b0f461e7c748806d0cd232d477b406d8b2e3a44053809f02421e7c0e781c9000e17ac315806d01ca592c487868d08f608b44da89bd138e3bdc1ce859706be47c40e6866b05d60a94372900ea0db371ca0b96fb1ea5403e1ca857308b60c148ac86da9def0484ab18ef685a7028487f82d3241104862cb91810241131613381c109e10fa6b09964d14510486748839d0241070601789e920d904862cb926f06be3a44053809f039e07240e6800700da19ac1758395070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf400c83e30bd648c401581cd2dca027c04b81cf0bc60edc1b245eb8ada467a1f1c71f004e00ac1be80190bc6073452f972522fe027c04b81c9039e001c1b283e315da29ec9d789ff138a17ac59886dd11591c7e1be8019039a139c1f1444b8f3a47c21f1c02700560df400c85e3039a5b9404f8097039e0d941db860d08ae0d0c53843b78056001c4728e9d1e760d0c0ac8457041e3eb21bed119004f001c01385cd06fa1e9433f867d0d3a25dc35f83b700324574a4443b786fa1a74215437d804e0df41db8a5f1f32009c1af8a4685df12ecae588ad05de53ac77181f725310ede013842b06fb181c34f975f0d91009e32f802681c3319463d84891619009e01380e1029f073400c40e1804e297c07083a3013e025c0e481cf0056178c1b28007029e0d0c22b9627005e616c08143438bc6001c4568a1b13d9053e013802b0bc629c2070c62b004f009c2158897004e0e1c1ca802b084a429c070835d0396071c0c18f9b2dbe053a070c027085600ac1c384250c0e1a742e2869f01c2561c91e915b06865c648c9835300263c74524978d089610d423782db1d310d0e003822fa3761c7c77540e183162d6a033c0671a5502ae5968b2f078e2cea013c42b0d3a1a7c30385c5000e009c055865320ca0e8c95082231c4502ae2e283e306fa388a013c42b0d3a1a7c30385c5000e009c21286530d9203841d189671ede0d0cbb3822b16ae5e34227844b0155038621586070d3e1094013869d0d92194c2fb802b227a0e0c85192a1141a08bc11082251712038422794552f1a1062070c8490d925c641ae8013217a466c20c91cd29763c7c5bd8b7f01c22c1a013c42b0d3a1a7c30385c50056001c1be85ad2ece1094be490a7121e26ac01389e7261a0edc6e6437d8c62611c1be8a389d333a648104f47926e2f146939071010e2cbc57e83d316753c465998afd16562cec59c960915c50bbe1778dc69d5f52b45ce49d587be1b44472495fa416419c6774849a97641aa361c09713d51af6331806c8d77181c903402b8cd600aa346c025069e0ba22cbc01908550faea5d82d3202900ae331806d088e00ac2e6835f06c207ac22a845108065b441f5838507320e6c1c986fb27621aec2cb857b0af2088411182250f3e2eac28284811091165e1cd92410df61af41c9835f06120d5c1b087d10b2e4d1495c868d0132493c7e190b08d1b001c4af85a5a97622122cbc2b90d863c421f5c02b0cc60d7c03681eb08aa0c243188451088e173400383eb0e7a0a94b9f8a0f0852023c2f985a487d70d84b68835f0df64ec43e2868d07d618342bd80190746088c4ea899487d70d7c1b096d127621bec3e2868d24821af4201830906ae1f447a383eb0b2e025c20e8eaf1f8745ec7604eaf8d7a001c757903e87d700641f54f4785365404baf468d87060e5400c89d50d1907ae33181ea9e4b0ae45cd8f11857610a277bc7ab2a752d5e86995908057198c0154b51847e483c0964aab8772508455540e196a21ed4070857696a32d441e68b56856b5fdc941402b9dee0ad41ca802a9def198c1cb802a9d8331246ea848d11093a461928f249a9f29242124c759252021c4424b7188224702467c8cf0b6e4f224aec9b502bd19a63b6866885db0bb44ae4b01a12a56ba447c575111d2b160638ac49413001c8de462d85ea282208ec11d25a51566316911c894f15642534ad58452417a54cd1812c55297e1c290868c0b09a43024a3784ce3d1a41bc1a1106d1d9e3d5876687fb099c1fe4967800e259a50fc1cd23c9272625d934a9353164c87a49498f4a4282386c63514bd1bce3cd8fcc8dbb09a456a46698b7228da32bc55b0de516ae2ad8a1e89ff16ac32b43198f7e1b7216dd44b111e31d216bc34705b5084607280190422115488c421181ca006415a82d707fe173c22884470bae318418c913d0422448ca5d8b3515fa2ccc2a290148423426c1248481042222b45984319856a0b5c22885cf18c203942eb844708060ffc00c83a3063215e4b9497950af61e743cd97250272442ca388221044608941df89c9085222b4b84890f0d8e5ab41c0431989fe426c18c465989022cc216bc0e50032446215ac0e5003219a415a8455144d0ad607280190cd60ad4181894907fe0b5c01583830cb21a36a5d96df16362c9c57d8ae1164a58245894659a1f24b3a1accb1b15f62c84a558ae085af0ad418180e5003219a416b8659000e426c01590a304921e7c3468331135243e421442d788a2289a15ac2eb061225241ff8403088e2a6415a83592c9a0b5a15aca99129211441ff866b056a44f438642b58e1a15e42bd879b04420efc36382b495330c244a4845106ba5b424a4c66901ca1f7e00c8a2684234a7410881df28f109e66ac8d4f0a82308a0d9c93b08fe0d244f440e5872616fc07287df1dee0ffc0d9894904f20d7436349498b7e039422a83ff03663bdc1ae870c8fbf09dc0724279af2a15ecb928a99044209e436d41b381ca3bdc2df8455036516fe78c80e483670d7410940ab81563fac765901b202a3f6c4a485bf0ede1ac43ef40e59dee03942e78455088e06cc1c9802b18c213fcbca857b0cda51c41108225252a11ee240847a89ff448c5b88ecb03fa40520d9c0e5088e11542e78ef7298a426c0d98c61063312048918b3083670e4c01540e59dee0a84760806d0632) (q (ReplayFast.packedGroup 6 0x7424e2d57b30425f6a4bdc7c30f091cee2e9873b1d42332a4b3d3551e7222b220cd56926ea10624acc6092c6221424a4c7b919d9251e07c9116919300d455948a1868a41f244cc0c70f4e18e444c462d9f7240947ef8fef20463c24267862c8ec71d8c536489f800e5afc4c48f13068a4e7a440c8810a8a150c61447498e9237b22e1c5c31ec9225e62397010e925a7c1e184871b9509961328077005d22066ac854918451de6a24942f0ae51d4e00389588e93376c2438dee8d5b348c60d83c51a2d19263aa95448c4b228473d45eda11617b482c85b920ad17b62d885b320b5123e85c848e8a3b2d54a3844db9abe0f441e78c7e85db188c176448f9d8a16b213cd35904f110fe40688bb246651ccaa14433912a10ca1fbc89512ce08e45b343c19fe2409c7f088c91e150de67f98faf1fae18b47f843398456057c4f442e79f023e3c7c8862d1ef50af62a0854719c9080e16c830a83270af44a340e9934a5c4a018c6d70326062c3bc860f0c0e08bc0038203304a00c420f8097013e4c6421f802f08ba02fc4a4403181d21d240c98399070e062c27387790c1e181c0038203160218740d398172b0e06d434784bb045e48f48ad84252432429c1738f9f06ca4ebc94a864f0062437419c8937130a39a489c848920a628fc8928e4c86732ddc8fd8feb14aa225a173c1930316080c2128417034e48f490c915b01d21d243bc860f0c0e001c5809825302e561c11783f714b20d4c1e0908f126e19242448884840703a40c983990316139c8cf85550ef212ec1178a1306ca3e7ca649133128a456c00a8017148a598421b8bab05ce423c4f241938dae1d2411786a50c2a185c1d18019084a03a4101835502fe064c71f8259067206c48698f9b09b6118a19cc60f0c0e001c19c94551812292219cc46309b6264c79d9195158e2d5a101c3390e9208bc35286150c2e0e8c00c860f0c0e03a434784bb09ce5bb41b28379067e566c30e87531882080ca7543f780b62ad44a243398e9208bc35286150c2e0e8c00c84250c1e181c074868f0976001c7cf835d06a6605c4a283392b16282cc08919723661874847851c86731d2411786a50c2e006421280070c2a0e8c30780e92266004c7cf89450c4a0d74c0b8e3f09ce124c018835308120d9c34784bb149217b423286ad12f6423c4ee916d07ee0e9443f8881027a227c19c848f1d8e04a4737497b9e8e53aa3a4c97b045e1f341ca8393000e1de43078748898b2cac59c8705098a2b8a3a4c0190d4e109433d8e610e923d024bdd2a3045e1f341ca839301d2006435390c5084a19ec4bd97f692cf22542198be292bb2d945b3853916d9080e1019138925b3154b1a477f9a0e51d468645ed84fe01a400980153039131659a9465167112a66118d59079a346a074c0e90326062c0bf8355098a08bc0039805158e4e04017924d2ae200643bf84250746492403b8380840f01047104203a82e278463a8e5881d3139c262822f0d4a181c307892d01d20e1c49c836481d324b4003822f098a1a94307877f0c2e4e042758019084a12a418980e9040e080c07d836524922bb47fe44a9898a08bc3528617000e183c3bf93810746556400c8425125a181c27384eb1c7e375c12c85ed0952117405f836515da00ba254d197019612a2496c22f098a0c2a254c4a9005d214e42988008a3b3f3c4f08e9518ea32aa262c35d125a14743bc860709ce09ec13e822f2bee0c3c2789197259219fc25484c4925b0d4c25d822f08ba0c04117892b85d62792450ce671cfa18b47374897a7f23d6a424c62509e225123bfc8d91d511de611786a48e3f00942518a288dbb3564a418b3a8b7f4ff4108422f845e009c15f8597854246e223dcb5511590df632a8a34845f08bc2df837d0b2e009c37187750ef617340038655146a16b48be82c6845f0df4013839b072600ac00381392e4a16fc2e6835726522284a38866d2ba242e411788b52612089423d422f80560df4013839b0b7e0d842cb83850726001c3e886dd0b9a574433681392e4a4ca411790bb308d1b76015837d0b7e1734a3883570cda42e409c802707364ca41c984570ade16922dfc37d004e0e642df45eba026547c2468bf88b2f009c1cc835f0b7d10ce1208fa2876f001c017895d02050df68b5802686873fac9368f54807f00fc7f642ef8da2344a01fd26d1ead009e01382a5004e0d0c30a80070e7a1cdc39f83b7136618241c48425214e00fc1ae835518f215b4bca892b0ab6513c20796df0d5d00fe0138343000e1cf439b873f076e26cc3c380270e420d0c39e8425000e171439f8737076e26cc1be86ad2dca115c01f82ef08663fac87e8aae85df00ac01383430c2a1cf439b873f076e605cbca96e5084a001c5b782ee87c715c463c43b78c2a1714015908c86fb611c8394343804e0e742cb42ef86a617443bc89cd308e1dfc2d683e32c05009e1778343004e1dec3ba90db06860bbc3bd87750b9a001c21186550dc641ca177c02700565c941be834314be45fc1b085cd2e3a51c4ae893fd0272442c54880192f6a0e5421187d100561e9c50884fd081e139422b82ee868700ac1db802706fa00640e696e50bc61e7c3d190db14be24b48f8809f012e0d0ca968f9c868707340e481cf233e115c52f85e3000e0d9453d834316610f8eb8c85d1002e5e0c63043b7804e) (ReplayFast.packedGroup 6 0x2e5c2048411183e08f40cf857711aa13d440688bb09261254aa18c1d184e1b7cb3b84e68233308c0cb848108fa2bf408c848d184a009c201841d020652ea013cc23000a3b8c3a98027172d0e2e216843518421d1496040278cfe001457e82410d76009c2fb8615184e1e0c20f847d085a10d421b86ad1841009e33f80050856108c053840f004e307c204800515fa090449288d511b622ec43d925f221a30541c58c188d5b19fc0028afd048226bc2fb86150c0e183c61385ad0f06027c20f812109062a24abd9259124a305c35688d08f071ed4212840f2c02307a35dc67f000a26bc29a87352eee4bf4993923d0d7610ac11790a52f1a183c9ac84370b5a1f04baf87828ea700147718afd18461d1c39a87528f0b23a488647538cfe001457e82410ea6185c2159283084601ec60c840f183e067c93a91908ea719fc5fd8753183e5d3c2a5840f24e2309c6098423182a1ed42fb95668ea72fec0028afd0ea6108c2fb8615184e1ed4bb4475397f619fc0028afd08124854013cc27004e5d623a3c67f02465ddc9938103080610ac21286150c2e10242078c2717f6485460f47358a6a19fc4d7873508b710d422d9303011e10043ac473598424d6429b865f0e6a3072126c49321a505fe05192470f0904c63a38007026205fc4c48253032b028c00c813a826304c43a380a32c9a06540a687530a0a09323a9c79d228d09361c180a304a61d1c09881952166396c1ae8753022a452c14b8123025e220c22a824c826304c407b81d8826304c41048752826344f4098489f913e1ee4aaf489f99d61ecc6764131829e04c43a3800702fe26248874897847a25421e5c369124904c61cb83830146001409883cb176233c46758c0d19ae578c65243cb87961ecc4a443cb814645246778bb519b63044af08ca882630e0c051839704a61d1c0ca90b3022a053c8a587650ae647e41e589470261220e6a7842a906b028c3c2c019026d1d4e0518019222d1d1e0278049026d1c364d98a528aa3096c2a846ad91824cea31bc5b910aa215c09e88f30b1a241c32385f90da9149e4af8526857b18dc6058cef19be127c15e46378c6e151c29d8ce3093e33a231bcc071822127c52046138f825aec3c245f18572053a2bfc54d093e274c2bf87a12aa9142636895c72ab5135e01e827080e70c94039408d806e023224dc3030936175c26b84ed800a08ba26bc3030936175c117830309365c6400a947906a61744a3891050bc6464c916449b89ae0afc160835d06be0d4c356849a89af0acc160863106064304bb1822912a653c2264c5710425126e1af80e5873203921e4c45118c10d0e7ef8e6f05523d2a19cc22906710b9e660947519d504c60518005174a32546428c83192e2fec6408c9319121ecc382874703aa06744414029873604c4014813708aa115c07b804f06ba0a8405182e72c9a1d041a142e789760d0a014c02902620aec1ae81230499063e2268196830f1ed44584029a48e04c40c3835d08aa113c22b80f7009e028c0c796ad2c9a0e1483182c7054200a427684c9274647dc7eb8fe91ce23fcc24d8fee831f0d740c74187a48e0e4c0c3813106ba0d6c17342ef85560f2462342e786ba05840c78385058e0a0493580f9014603dc5d0800507e60dc45e281ef0c5a24dc6a688810f72459c17784d6831f0b1c073804f05cd061e098804f01ce095409d81110c0a577496f913f24e603dc07c80a3070a0d740c38007138a5afc16385f30be200bc4cf81530a12063a172c63905c90b9e0bf8265085104c6173861905ce04c492382bb08ae00142e280f918c25fcc9a1844f032e4b7c22a80f705820e141c983650c2649cc8b893af154a18dc44b461386ca17140028753275e2a9431b86da8263491c173813105825a2c15d82a102460e141c983650c26182c38685c310691c36aee92df01ee03cc0738007000a1124229837107fe106c45481b30fa25914b62802f15760d242d6835b0e1a5c04440817c826303cc00382550276262496f911f227a49cc07b82c12d160d9444f815d2f665ec4229919b026122c63dc8d5a911f001ca4f96c3143a294a1b8c45508a61e2a173c13706e2039c079888f08aa195433286ad05ce109c13482c71d6a32d4132488f999a1e2a1b8c3710eff03dc78b4371826e0b9c1c2839b07261ab4699962b054249fc0f7837108ae115445893a31e290dc6b15927f03de24dc19a842b0892114c458837118820bec90e888f21010dc605183708ea75c94a38875286e324dc5e28d4d11020dc43bf418f831e04c226dc4db1c220f5462d418f978a353469397471832063c6984835906a4e8c7cb937d1d0d20d67af8f37106a395a356c2e706c918b6ad98d2c8793121c35683c918860f0c62743c987920f3c6df42e7826e57ec09b82b3054209dc1a992df0c5a286c1ff84bb25be3c4c09182e6943704dc13b835325be18b42b283930856114c07b878b14271b1c36d462d84ee0acc08997f30c021e8ca7842e786f218b417393db0c492846051800515b128363b78771204d282e80f876d204127b668a8d3093c316e42d89024830f4b7c84940a38146061c4f0424d9cea3d547c495352031061e1268005073a0e64be5813b247a05dc0c3898893c3028c4f049e788a61b1a4f0c24d085604dc02989e1038e05dcb13800721a200ba4f0c24d2bba))) (q (ReplayFast.packedGroup 6 0x103c211847d2b1a183c303979089eb22b427a4513853a4c4227dc21309eb11bc01144e78f82171c3ba86510d3a38f4549441989ea1062018c00500610ec60e3805085133cec598420983ae46da05ac9cf0bd60f3c59840278412270a011c0b51846008c5cb802705110466393891b117a21bc2344027804e307405a8c2300462e5c0518afd227a306411f8118804f008c5cb80a315fa009c612848d0761009e0118b972b0e009a1d8d7b518450a26ac38c248233008c5cb80b518465ae461380a315fa122c60d9231227a25ac6148c19183e1b44b3640b580462e5c0518afd0aea009c2468c24814b1a443a5409584a6024608981948047029461280230122308c04a848d090e2bf460d8119022a42949ac40a58122009e0028c23012a26bc0138ee30806046496481c11f5a1cd2011c091184602540118c27014a307c14480052fd25c12052c0a517f6024461187b5012a0a240028c250bfe121c2888c1b08125e2a011c0b5135e161401180b4814b02941c98c18814b02941d88c270122308c04a82890c2e3094243869518365fa460f44158d62051478d43b18c32029605a8289014a49fa05ac0b505132bf40488c23012a12347718c2502321d1c39a40b5812230740028c25184602542438c1b0232045429b90a51841024689e8c19082a307c04886cf0716309cab78afd0f92025405a885b129e30943d897750c2a1a843c08c28816b105460f80910d9e30641c58c27016a55bc57e823b033e21d440688bb246613ec03d808708122fec30c8428816b15646098415183e0244367838b184e55bc57e81070476067c4d889ad0f221e5c383870b129e21d443c8871101a087c8939175064202d411d819f296248cc0a1807d010e020c3eb8288871708ecb364091882a307c1c58c2701221d4a1c5c4e7073606d45fd81db810e052600c8e7481230e2c0488bfb082a307c04a8239010e052489e8563183230a4ba693810f6217dc8648c2682932fec20a8c1f184a62743414091af662bf42ac8c13082a307c0cf823902925dd48af913d0ac615341128c19185230843d8839b184e1c0c4a78875012222ec60d9543081244020a4c6830ab230946098415183e26c44d686bb0f661c0c33a81070472067c4dc933110ea21e4438880d1176087c46e81c326de02d42898149076201f404181da8ab3105460f819f012a44f460c855915fa1a14343867d184a0f84ba3975d02c2307436789fe8d0f1a141cd8c268d0b156457e8bfb010e44f460c823b082a307c0cf8a9f03863094405880d116e21d41ee87910f6e13ec61384090c2a108cbba84511a711a0e49f8c268ab344f460c8415183e001461287bb2b4e2fec4dc8875122a55bc4538c2689cf55bc57e441589ce309420a8c272ade2bf404a84190d0d139e20a8c27135e02543e4861522be5d44bba86a12be2088c7b38559233a1bca20ac415184a1f2c9b98afd0472025420c89af227a16042bc8c1904461edc1ee887510e624544858415184a38fcbca854f09ce30746148c210dfa0f1c36885050f4e305cbad9767309e1d7c31f80251f5a59d443e467d8c2e5d32273ce3f2f2a3074ad88c288833103c86597a30905105620a8c150e0a44f460c89b910ea2454bca8c292b623074aa897b321961a1c57e4415a27a30644dc887910de4c6c93881b121a6105420b8c1b0926122c57e937304aa1e6c3e197b1185214d4bd9854f18425b141e391f50832305c0e983850d090e2ebd98afc812b0254051838b09ce3094ac38ee289cf1ab404ac79f09ce02543c6450f8e061d1424a936f1176237a04ac095184a1a0c273409589ce1e7c04a95511839025627380950ace2e5c273850f18521b4433e8257183119f6614800515fa08e4340867b0f46501c38283c7182a305c19f94e4812b0254273450f8f4a26bc613850f0cf619f450782148d5b028c57e868707171e9497c838a8a1f30942878c268d071a0c343c48b1835143e273850f18361a0e27a838a8a1f139cab7848b15f9139e61184e70d0e3092273cb5d0f4a26bc0028c250a1e121c60d840f29a2139c0d690e08a1f5c0c1c5cc1f0cde19fc61286df18461ee42468afd014604545cb838b0d5a309c5fd87030bfe5d4ca3285111236244420488bd11ba5a849b7850f18410e2e1c586828dbf1e7c8f88b97183e1b7c3c18c268f1b4dcc57e47838f3e55443a9cc1d2e8e1aea36fcc1f0f3e47c45cb819f0cfe3094ab7913d2e7e2bf460c854f2aa2308460e849520162a7cb9595b717f513d620784f48d7744f460c438b847a15d43438c25091a121c57e8c1b022a0adc61488812ab60e2c46a9649243622ec2048c1f24be0e2460a4687800a19fc7714683983a001461289af090e306c343868307fe1b7cab18611230227dc4cc92430f1a307c20482b7184208f4614935916f24b5ca2e46ad800a309424380a518364cfc60c86ad184e1a545fa8c1e8d5b0014612848718364cfc60c80a50aea26bc30c927f183a00a4a3a89a7110113d63cf87a52a65139e07996188717028c1c580a500310e2e21a8c21085a19fc61287b901462e5c11e857711a2230499d8c170d1627c423b87a30f4a139c079838b056e30a21c5c435184210e421689af0e8a0e2c28a8c1f09262b4a273d22d077d04666118119086a308421b89af14ca009c61287b9091a2bf4051978b2fd2) (q (ReplayFast.packedGroup 6 0x175c1a9835f06ba098c43f81c9012e073c3a3825f264e0edc3d88eb72e5211342ae84b12f3655c4b7288e484bf1d1c7df822c82db0d741af8353057e012c2eb816d151a00640da8097039e26ec01181f702e33b4c8fe8ec682db00541af94c9057e175c2f68a8d06a60d7400c89dd036a5b9451f84ef03ee0514763401582da005415f85e2802b05b41af81710bae097c00a8a8d06a639f47338e6f074e53dc42c87f708aa3914179913682e30d7c51b816d0ba257ac117416d860e0c0a06bc019039e1602058c4ed02d9005605880d7106a005411740d7802a0d7c51b40b1802a0d7c51b9192802b115406b839907360e4c05882c9002a0d4c1af835d0e6a28d413b845108de008c10885f712a60eec62087c10f0d02c605880d7a32605c2058c015151a00d41af839b07320acc12f84550e6a08443478ebb1f7a26b47bd40158162005406b825f858209dc2e883530ea6126c063851d250e254c1de40d785823ee200ac0b100f600542208fb88163035c058817184be175a058c07b08821d2c058835f04ee1f84546874b01ae01ec22083532ff605c206bc74b01620d7c18380d7140e1f8635890248e970b241758a0708aa470a181c27704bf20d401540b1951a01ec1a980b101ae110476b81f70e9605c61ae8a350045035e1a98307140e3f7a058ca8d006a01ec1af8145074e0cf442c8855100e1fec8ab80b101ae05c40fd84550882114477240d788aa11442238edb099a3b72058c7f7100e097c01a81f70162458406b81690b1601f43f040158606005251bc735045d28d62288212946313b45134a2fa2da27c4bd58f7e9457084c094846f1619287e72f8746943b1db42dc8623281623bc420813d0d62504250dc909141f23cc34b858290ff0afc00c4825904a21fca2d4a0d85ea39aa213c90f246a109a505c675064525c60eb96a88fd3021cbeb429d8b360e1c14e440d80c61032044c5ad12e2611c3c44001806605a440188010fe61fa400080890542002c2eb82eb01ad0bb62de82ec9087051435888428b5316842d449d7826a41da4e1c09123d514fe11d83dc841314fc1044559800e1562010c0211385274e8c0842a8dbf46045fa41a38a861b7a0bac1a302e915461f985508867079473143f787ee15d421949d180de3a420acc1591589271e8c089d0826b001409a49a9848615d45d080a3138d20de41b937091270a846ec4717a21a224a252c61509490ff61fe948c84d3072c50f41b384d206ca16bc00705ad1b1638b86c487d35e241f44529844214a22d4c5a9135127163d789d69387004c69b49b1800e29a24a0cf351789099e1338940935f28bc4f849558e8a14e428a49278cfe46fcbcd840f25f2432c21b9009212a1b243079382919b2e940518b0e911f10d40cb45198a3257d49b748818b5a10ec50b46e98dd223323ccc005062604d418446df847a006a2f7c7ab0e0a1e62182c231046608d457541358c6204d412a91811532252cb5297b0826b46042f7813501ce04da09ac305153251c409a888f005218c44a580a3267a51e48a586df044204ea00ac0152e3104d654c94710c62099c44d8a99060a00a4a3886311296028c13387c5223253f4440813506e20e8c916954d05dd17be2e2957e826b44841299343026917368c0913e88af115c0bf4305a302249c3bd8775060a173431882670bdd249e2e68a9928e117bea678a30860b1734182947104ce17bc09b93432fda4b7caf689808bdf0c142e694710ef61dd471e87a7146e17bc2144305860a04da467c1131411226e3048ace9103173c223895481c719944b880e28fcf0a8400c47c7825239e2333c023110235142a38d3e88b709144f943b5842607ba10ac67f0f8e1d3c117865d0ca6111c22a84510cce023c22d821521560ed23d8c56f1d6d1e3647283df0a8614f41698e1b091638ea279c2c10f611106503962d005509c601b8271124e20a424584f288634454220440d816600cc09484310fcd0aa61548063006e023413890f711361e3411c88290f664f5420645df8bbe233a4d6c129069513d610984f4841b08a4112820c91174e1c4f944678426008a218c88b0faa018c23384310815269e32e8fd50d9126665068a0a931317ac1ef83d1166125ae7ee83a71f6d257e48c8cf08c4b00646558c750c4925461628018929f13b4353494988aa08ba4a3ca99005506060038180841f3c14265901483bb09140038f1d269a296c8ad40bd848a001c107821322b602f40ee8047145523a60038f3b0d5d016e201805a91bf5edc458c0071f41229e95e917a90fb1edca8e40b78e0602da439c0cf06251f5e3dd8705272a216a34fc6a1107d1a760cf82310a7e08240b292128ce319c485744c5a9761312276c6170d3e293c002802b09da175c20d86070d3e1a742e280070b5a5d9cbaf845108aa5dd41ff844730d6448c1a6901b201612fc80a47b18bd2172ca5b91a68f23297ca47478d8b6e0aa452e90ea8f071fdc8744015802a1d4e24d97728e9704dc01543f98b760fe23a3cbd71f4d1cd615f80288e53188c3108fca8e3f563c386c71f240105d60ba94e28e0f22541ee46f3800e1c3236fd54d07451aee01583128d5b1df43bb86eb299e186a350c00713663b7a343c68702025c841b184c88d0f19ac08083128d0b1edc3944683847e04b2328c03d006e39122acc3ff0cfe) (ReplayFast.packedGroup 6 0x202c3f688dd015a1a44b8a80de80233a0c2228e7e800300040b680151cf5000600a8353206604a4546807f002a05140008011200e111480f4011837206dc0a28261007616cc1f380b30022036447687f1027a1f4ca7b94ed00c2017c04083a9043e218c1b9935f0e12180a12fc0151da205b472483531daa1a5c546803500fe01f41a5825f05d6175c1598eb884bf1db434b858311ee23e4451886d092251d41ec424985fe188405990af2552037a095c043017101fe021807f017305b4215407f802a0d7c8138a8d06be01fc0fb8ed3151a01fc0fd835f025501fe1af80b900fe04ae229902080ff010c00a86a5049204ac05c83ff00fe2a341a9835f1fc60514130816d06ba097c3bf916f042615747698769006a0bfc094800116fa037459b896f17162e1c3f8827703462c8c468808111821f4c05980af0a35097e095807f06be05b412f4249825601fc021816d002a0d7c12495c32fba1a8c12fc1372e722c2a124c12b00fe0d7c021816d002a1a9409b9739172504ae1af8043025502e61af8043002a0d7429a87710f1602e410986a5025631f205cc01506be14d43c5807f008605b41ae86a5025631f43bf81010bae0e4c1cd8385017104ae34b902481732e4c7078e431b7a04ac8c3407f86be05b473e407d828a1a5c3b680350b66049c095807f02d206dc043807d0172239c47780cbaefe4fb205cc6b1028a09843b685b3027a53dca7683a70752087c40e88630172191c47a88f111f61f6436a94f526bd02e62c586210fca1f4a03fc1270d62051413086970eda00d42d987ff10062004403813d11e61f6448694f70c8e1b541d583a70752161c2c586210c3e1c8c39293ed11c601fc05c87d280b31a5cb8a943680a3241c48488f30b06191c17582ff141a161c2c58e47017e510a008c8090ff205a4008807d01b1010e02c841b06be032c0f080151dea172c1608a8d06a60d741318051227a010c231824913262402124d2a31ef9010e347912b22520bac4f28303089a097c02196ef099e1ca41fc405180b2106c1af80cb03c2005477a85e70b960b040b68a8d06a60d741318051225644a424782f3044f5b9436d405183c23bd4231845d00a25eac24791971756425c110915f0ae50146193846303c23bd430a80050d1e089c0f880512f6e0e8c1b382490c5e2984187837920663a043b6913486f31ac48a143278076126a187cfe3028a28f2124c24920a2010c75196ef228a3a5c09482ff2fa5092626790291db20f0482794ed05fe3e1a113c00519561b6c8cd8f7d2b0e31d41138e811d2e14a48618e868197172c160816d0196601c09b40cb8582172c02c85e70c360e241af8353002a1cdc39f841b0492098c8958abf08ba16b40658477172222644d740cb88ba032c4b985230d99092612482c10b9601642f3861b0e7e474c1a98263091e106c00a86a1072e1c84546835f06ba0de2179c101061d09ee63283c7188509261a982630b9601642f3848f0582186c20d80150d420e741cb835f06ba5b94312405980b205b41af835d0492279c212424986be0d4c00a82c100b2172c894912b125507861ff803080b3016400a82f306be3bd4503800505d605b4546835d1cea13cc80d8ecb203211143b68a2a80b30bcc503816d002a2a341af80590f16111417584f280b30bcc1ff82c103c2281c2e5816d002a2a341a9835f06ba098c187813700b20e5c1ca82490f8a186c2f283272f56476413d8503096205c4a5d846f160d0c9e3e2913d07fe0c9c49d94bb026e273c4728165152d0c9e09b844511564d24582405985e605b41ff82c103c2281c02c85cb06a60d7c1ae8263064e164c22282131425164e0b682f3140e005417584f3151914a674b876d1d2913cea5d8e751fee3b2c80c88c920010c9e1ff89b117564b94a10861b234e4924b3a937520fa0e8c91e859e844f24a40b286da83c30bcc16081e10442281c02c816d002a0c3c2c9817302da0b04179805903c2281c00a830f0b261a84113873f0e6e0ffc1148a8d06be098c2d2807909e60c9c2948ac08b4b26d455689bd0ae6117c31985b53099164e11482270b96186ca7391a700f20cc487d41e1845208842e582c102da0054546835306be0d7413192a10b26185477a86072202456c8af83a3263607842d281e32d6a2b022d2c221254200142d241e1af56078424785d18ae613c422f459387fe0bca24dc0350086391a220caa107450f06827876d20a10de676096e503e20f045c298191fd509ee13183b924c609eca10958e8493092410542f3884a05b615f862b02d905c61d984cd098241ea0b6c35f06ba0bccb7282f3057e00640b68015151a0d4c1af835d02e10c1e11a940282e306d413e82eb012e0de40b881f717722e141e088f7121a0c1a1bcc04b04c644ac076802f027e13bc1bc43039e2a3dd4265908285e70afc00c81cf02da09f4025835306be0d7413182f3060644ac1b88453012e0ffc5558a12860f1db42dc86d886070d740b682bf0032073c179804b083a10840e4839d04fa00541af8263012e0ffc18184450c1a1e2c18786a5019618ec3e8802f11122284509430382da00541a9835f200210747fb83e708420bac80c86211fb6406c80b89e104c21ac43b6948685e7012c0808a7c84bf40a4828904110863f12054d181015105b615f8e5f02da0afc025827f0b26)))) (q (q (ReplayFast.packedGroup 6 0x487c6f48c51133623541c488bb24be36b223bd2111d09113e0ca846f072e11da0cac44f22960e4c1298195093744f46c7449180020c4a0cac0051b22121c6c181150329113e6ba9181092237a42278cb9093644fc6f6449b81460dbc0028def0f6617fc28884090aea4d2424d444fa30200146f787b30226028c1b795a70e9253fc09b868b269223f4204844f214a113428895210b5d126e0028748892300146f7854b1bb617342438dec88ef2a64692446f9be2452c6c9446188421724bca835f07fe1184305800708ee28cc2379355026e1cf436785f729762ccc59c872d122a2cd446a8a2088ef0d7c248866b224611da248c35f08de4d5423bc02308e30d84264446f86be0c4a230c46f08c21ddc3be89a121b1019e0338b2e88df197c91f446188360d7c22f835708c20d8418984fa88c30bac51782f0882b00dc9df43b38b7a489211ac023046a08cc597417182e20ecc78684bf1e450fe61788b3087b34c9424f8ebe80e308049b4820500e10f5e16e8364877343c46f743aba02a0b6e16d936108e238bc2a38e2a875305840db42a99dce3c0c7848e4d015a0aa21bcd4a308c10d96620836486cf08ec95843658166008a1a9c981241902be0578f58867716442e585c51ffe4d52193c7a11f810c3e3828305218e3de2182c2312a810c0e89e91f12ade01fa180d5470e9a0cd436781b685ff0cd4aa342f58dc61bd42d642e5848a2b72170d35509f50b3e34780a308ca037c59842c1800254b2131c1f71d910986034862884bf09144dd4003874e16f43b8862307ae219c4358841105e0b3c001827484930104a1141b9928e442a0dbc00106c905b633f9349158505a600385ad05d21d6c346410fa302107411740dfab0e44f406f810f2d7248c4b9497b502d231bc6368c5118e21eac245823f18be18348f894a711fa14d43cd8c69085a0f74638887910de48a499d81d3188a4cb40f7416981be043c91897b5046605a46f98e370916386430694a711fa047c34585351c5e10b41e78d4502da21e4437933b24aa374a0b6d6b11be505a6bda83d323e20f54692810f24625ca48e7412f87a6376a087c0df2d7248c4b9497b5227a18348f8854f0f52043c6378c6d18a230cc6388c69091608fc33a874518be1064633870311ba2ae2087d1f10f525ae4119810f1be638dc6ca8e391c5e122c1ee8e19083238a438181d7020e08cc43c821f034236e41c78cdb0bfe21f2087c10f07a637aa087c10f07a637ba087c48b23e21ea4087812b87a635d2087c74503ae08cc083867507a60e1c6ed8dad08324c1c6f440dfaf6a028c9188b812e522c1c89e83d316c1037602b804f08c503666378c5101b231ac0518b9f180a001463685ff0f6614fc43a89152ea6319c11d937324e6432c6388c5f0ce624143228a990045036663780a3173e30140028c6d0bfe1ecc628853f10ea2454ba98c670aea0014636848728ea317cbf4811524360adc21a82da81730b441dc8229114d02ce69089ec80c30004b5f8061000a044c08a82eb1296043c17280b905c208a40598564817316442cc89590c3502ce09783570051018617596bf0226043c11480611eb63d6434b85b1304602cc1ba8ad4816704bc72a8f590222043c0918f330fd603cc01a86051dcd0186056812f00c23132056c5bd0b6e408a030c2eb2d7e252c2cc822505f602b403080b31f1d02b605680ae8167270c1c28ad4815f0bec81140ad82465b5a052d2dd296102061f380b328cd01fe18295ab1d5d01f63cc86ba80bf0404aba40598eee1df48be40518f764dea021c9e908fd0056382946c802300140518bb08003010c00083f30171000603f804302da0054546835306be0004266801100b217b4746902b0ede07ec0284059802200541af80010a6a1e2c03f8a8d099a010c0b6835306ba0ffc3b781fb18e25b442eb86a5073638dc71c90231cf63f842fe8051806a1052008c00100220ffc03f876b002a0d7c29a878b151a1334021835d03f631c410996d1089203dc2eb8d450d4a2e041c982f51c6e37cc998848b1b2a23f470c401180fe00043b585b9151a1334021816d03f600440a286b1082a247c01a8e8b0d2e0142008c3531fad00060088001002a04ac229901f08a60d4c7ee845300fe0d7c1b880cf00b20bac1808a1d1f6d016634b801500861a9403f816d151a0d7c2eb83930e6a1db45c98d5d1c1e0f3c03e8e768023000400880431fdd0046021800f88a64072000c001151a07dc76540018256010c0008ecf008600548428a8d008601fc1a9876d05fe092400880590fe21fd43fc813d11f623e400786710b05016617f804302da1f1c06e400f8b721db435886d5014a0eaca76800f0e0a0f64a36886b0d3223d42c14011a06e1114817400f8d6202941d594ed0daa1c143db946c800301fc0b68a8d06a6097c000876d05fe016412482ff0eda16cc00881450d62020436a80a50756003c1d4805f01be571419d400f8eda0bfc05283ab0b661ac404086d5028a02bc007805f07b2502419d40a5abde53da007c0af001e16cc3b686b10076020436a87250e46051413082ff0756017c19d885910aa18dc40388f30b0e05a42c180a510e226e2040c2ff1435017e17f876d00761c8c392805f02d2200c3f9886911e603741ec85830d221f5a02fc2ff033a017c11c823b157a037202fc2ff0386) (q (ReplayFast.packedGroup 6 0x15c401684a504210d4ebee865f00020d9c0c1818d029e5f741958571005a0d4c3358355266606440bd856b075e469423d88ad155e3d24986916d11ca1abca14866504223eac7a187210f7e12fc2ed87511ea6295c73943af800e0a221b3c4c906a715c43c5833386562522178d16d05e10c667d097b6841b07ec0c0420b8b8e332a0efc57f0f3a1e6c1ec41dd8812497a0d2c23f10f90656009801d0d85060602090cd04e904ae78e81df03b903660c197b7034a456c12281810415026e0488b450256189c04d8d8f091a12246c88d8301b2197c10a409b813644f46ba40d9825602445a2848d091236443a78d82813704ac04d8cfb07a20f3c1e18d95186635ac375875707c5026e04d8d8f012200ac09583db01b21f243138f630b0230cc11083d317564b946ca89f7107d026e04d81951b21026e0958091168a026c6c7802b0e9e0cca04dc3db02560364106809b1b2908363ab86611dbd0556214890f058104ae0488b450256055411c82411796561c6c7415582aa35d410683951795095e228822e841b05546ba849b041a362c0da812b02aa35d43e68d9301222d143da84891b0619fc964926519325da490a85f708124154214420d825605546ba87cd01222d1412b8d8f06322354406820d010e326486f83338912360a18ccd93025605546ba82571b1e02445a28627091224946c185350cfe103c23e84351b1a14e46ca865f01d2260a106c1551aea02445a2913d1b1e6114244846e82ab04ac0aa8d8f250a5e541998c3282ab04ac106861702aa2f2c6c98091168a12246c1867f30121e14a3a8d951b1614e42078d8d086a61aa106c1551796364c3db8091168a08fc0958c99221a1e14a3a974b010e1fa443c84891b1614d410e81610ffa360c096840f019e07e4880820d18650556048910d10f2235c5a2823f0256364c31384891b0619fc4938d8b0e06249443e85350bee1aa4c0493051b2a14e46c6412b81222d146c883192e5236440488b45063230cc09597951b2904ae0aa812a86670f4c6ca4319891a363a0aacd91072a2f2c0aa8d8f032b02442468b4482ab02445a281550916360a0aac091168a364c20c8d8b313a0e4c64c40d99aea35ac79883c70ad6365204dc3d3250a30ca049c5f70581024654c8093032a024404d83d119b60f3c1e18c0522e632b204dc091032a055406c809b07a238ca077c0cf1069026e0ca8091079e03640ca809101de026c23b81130631026e06c80ef230202440ca8115013653f4619409b81460d4c0aa809b0f760cca1a9c7bb0a7e0f445fb433390f2235c2bb8113243e488416d4319890e487c62f40d98632036431389b3056e214218cc0d9032a024c07781550f76028c1a983671b1e2fc47128113137221d4438885f056e0e246da93710e160a0419981350632385433988dd0e863b7a1b3c32b01b2028c0ca8627012603bc0aa809b090e113c3dd85ab07125ac443c88d70632317c4cd8e1286334d2447e8a6d0ec6104421b81350eae0c621a9c3af01b10cae8c08b8c81b346045c68195012602441ed83cf01b1055693981548277018409d4155a3020f6c09b80f703dd03be002819507b6364408980ef24e60552145c4490a5503be0ca80050c4e024c6c880ef02260f6c0aad21f306903be0028e3101de36dc0aa80a3000a2fcc8868875122a217c40687bd06ce143471a935f0e0a1f3a0aac0a3000a2fcc0ce8e31221a21d445d88790f7a044c11d8e2728ea029492f84092692385c236821f243e07d463640ef800a38c4886887911ae21d445d87bd022651d40778e17243e31b44cd8e2d056e14d43aa930b000a044c90f8c6d23024b0c88688751176203443880a317e6410c71a81551c4e0a2c15980f310690ace01784ad15a10a2e1488bc082ab08ec0cf846b2a8607d44fd40ef814600145f9854b2692389c2049543071238d204dc24304762fc2048c195012633ec04d82550121026e0028d410f76028c5df853f10ea22ec69f80a3177e00146a097010a9634f404d86951a85026e2a593491a7a102492f83891a15024e0ca8627093e480c049809b01de0aec4e940ef81360a3c08985d301de0d4c2d682dd243e1332077c5d301360acc14795a707b6001436080ef241a1cecbaf87d106c259ca077c09b0566569c002868b2a02001479796bf2e01026e8c0835702265fcc3d192470c024b7c1de40938c4e065424f920302260f6c077832b03de055408b809b012600a20aac3db03de044c300952a81df044c140828f05160a342679781013703bc04d802881df091c9b480ef036e055401744cf87b607bc2668757099e0f3c51d81350f1625ec29a9038899f0f6c0f784cd0eae028c0028c6d173e30fc3dd823b07ba28ec43a813505ba217c18c935f18dd13361ed9709079e36ea195c1132fe60cac09a95c2893f0e6c24f444fa30206540028d910f76028c5e5823b0c4e0f7443a8879101a235c2278d8b08d651d40b0853520d230cc1e9899b1b2a16ac6c6444f800a364436f844e893f06540028d910f76028c5e5823b1b2646049018cfb07ba21e446b849f1b1e1a542438d8b1b0604545c1840f2d4230cc4028d8c893f0654939847787a23652237cd8324e2358a227c4871b0506560ca846f2ade189c0ca846f072e35d4002844f0e9237b423b868b2f1610242d58deb000a37bc3dc81130a96) (ReplayFast.packedGroup 6 0x6ce00685c907fe03e421083970c32601c304845301ee028c0d9805325be0bdcb5689b106e20d9217bd7b1000a1b1c0488315296e5b7ca4c40e1800a1f148d388ce801b0ffc006841b0b921154070894d263246fc56383990c350386006839901c10b4e45483aa81c31084003800d0b920bdc229860d06e2115422481b30836014c1a880ed070e0e5400082d3111a5a3c80a8dd50db615142a180e085a7001c4b6841500f208a491e82d307551056003839512da4a5c017812f11421b6a1a8c00705ee1124029864f28aa0e1cbb08f2c85ef060c18c42d3a3ae14b2144d64d05110036000800c810b0b4c2968f450bd23902006c00d05d61154229844908420212169cf6d1592396c144c4b5036d02164cc8e7520023d5420a9018801b0ffc1b8845508a6112400681b30842106c02985d713320214144972907bd0a26144864f025e5afc6a2408593321854bba8ac72d760214144864f28aa06dc5258f2c810b001c07592a3245e563c95d90151cea40047aa835b20320b4c04293be825f0bdc0db400d87fe0dc422984490c2e06cc20d800d036e04bc17bc17102ba5b1436584b5243a4c6c1a8412f91ca4544b948fa9221238640978c5e801b17241ff837108a6112430c86170422182c0d9841b00a60bdcb2682bb202a406c80584bf00190bde00394c504022dd445489d50f1a420a101d6df0a4e05f20d9c41b00a61724101835d036606da101c2f70b92106c24f845504060c2c19882d9096e1124047986b0c3512de20d8331000e4d2402985c921ce18241fe8449023906ce22481b2893f001c02984490366010c0db817b1f59080e305800708364d2402985c908aa60141858331040605a4224804286634d2482342f788362faa170cff11e023f5c7a682f71d91012e30b868109da0b8402586070c1e001c000830b05aa16b4761898b003207341988349869206da198c6170d02181c30780070b5a00640e6916309ee08a43c890c08097011c025831285c3185c00c86811d8610840e6916309da5fac0028007000243cc3e0860f0c0e027c24f8a7106ae0b848b291e3238d0b860e6809f004a0b8426c815f0f220cc2170c0bd02060b8224fc4ed07b1126e1d0801888f75984475433184520cc223bc4ed0d5111c64a786a888df060cbdb446d850645d43cb837285bf013c8598264801704a42de84d721ee20c4005878283d30d940f48bab0b5a0b7c94a444f800e1b9437c89768823040400c94ba87cf067caa943e38f2a0c820f9c087046221d443c880d0ffa087c0f98678878722ec9bb43af8e0a61140ce82832a610c46015831086f3048c01587210d1e0a84091800706f2442c0168210874f0ffc9fe43798bfe0a8409180190f8e252476742078c46081a107c20f1fd50d8e18982e08383001c0e04333806e393a176cf0f1b8d0a7e8e68572852b10ec56442899f5a567a124c6350f4d051e21b893a8113001c4bb40398b7a05140c0400386560a244a48002805b1dd43bd84e721b5000e01683610ae261dc95580390006006401686f50dd61b8c00391ef06ae0e8c1c081470f120224a5785e90851051e01683570ae261dc95580390dd6000c8f783a307024cccb5e82890dea1b8c12486870d9e0cac003856b0f361f048d381470fbe112402980eb053600bc09f8b3100325afca51861d052a0bec057942d0d5d0a561fb8f5b1e963d447ac83e70b621abc5ba85eb0bf6501c1e186ff1045051e00c800726560a5403b939f0b5a4f9431e400385120cac4a4802d06ae4ccc1c3855f030609140da82890dee092401c868703e2051c3be98771d6e616cb1384b70006528ca6a859922fe5eda0a3c02d06ae4ccc2af8183048a06d414486f704921a1c0f885712d7a4aac75b89211f1a000eb5f829f028e3d4c8088fd900063eca0a3d6bf0666051c7738f3d05da3d2a199cf0b1fc23eec176c4c1074e34620a3c5bd028e3bfc0018ef8828f051c0c0429f9eae403480f8fb705da3f72144c4710059092601c8687005a0d8c2ea84c88073092401680390f020d841094249866600e601686f7267244ec1c2856b005a1a1c1f183af051215c4150832b03e210441ab800106c23adc01c8601273e0a7c1248e9c853f0de47f842498eca0a7c2dd844f04923c1a227c4cb27423b9a14fcf0b0996407a01cc571005a0d8400083e30d0e15ac195829f1d3a00e49db8f7309963bba01cc2890d0e00b41f1841103e21d9419586cf05424ce42b883af06ae0d8475b82bb05720a7c2b58e9d089e528c30e80010dce193447b88f9110e20cc1378039301a392a227c0010dce0cbc5cd82a9099609267ab896b04910a7e2b8802d00020d5c1f1868708220ebc14493390542001c0f8829f1fe20de405f939f051a28021bccfaf1fae3d340018fec853f007c827802d00020d5c34381f1053e0de47d78fd71e9a000c8d1429f805a0d8475b86870b320a7c963832e882300b41ab933287c70ebc2b8802d0d0e0d5c0009333258e5afa1d7c3af07b300041ad43af805a0a2419585710d0e15ac224933906c23adc32c42898ae200b499c86870656001c2b5899104264d540bd818d05110d9e1b391691e990d9e02280411e01039630b82c6805b15c43c5832b06ce03940164367805a1f0430b94a128a10d4e2ca914083a310840e8402d8656001c1b381832fba19ac1a9865f2092))) (q (ReplayFast.packedGroup 6 0x14d458781dd19060f4c04a8c86857b0af458780050dbe3cfa15ecc91091a3bf42ac8c9283bb06843858c91046e00146498487003627145418c8911aa19bc08288bb03ba120a04acc91000a324c09188cd012a320433a82bd071a0c5a15ec23d07de271446887030e0a23046468c83049a5a4214ac6f70de20c5caed80070df21b942d6844f0d9e2f544d485e311aa234446d8915118221ec395934f0f261c1414a82bd07ba331215ec9a9000e1b3c543863f19562614193859306660d3c16c82bd067e280a2c9d403190d0af619992e50b260cfc0e9842d0a36328214ac2bd052a29048c28c10852b14d400382948bc700144d485770a6a0ffc3648459087610dc53a45dd87a633ba2ebc07d17b9175611081948633028c0e581c71f35043eb94810f073232fa087c12b0306001c18c83870256072402382a1143e5ca41ce8183000e025c05e8003136a00bc2b784531bda3e6408782c109ee5e822e6c3871b6104ae0c1812a8b97001451645bf981a08161e98cf284035f3c528417b8b8a28c2038c17b06c2001c100820501d601c44bc8425001a10a202dc09f0002016c04f88de8b772b5c0db45b7a69e16d68d68924832b001c0ca445783c6115a2d4c43908b907e606781f88b271d7c565458f8cfe0702181c7c906050cee175833a82db185c0b643278f360c9a059cdc9016515462c7859287771c542d4425b8aa2096a199c75f0775011602283328043007c01045b1800e2202071c65501c513d6308889a86130c2427a42bd857a149a2cdc3db0e2d16561758966891f001c24745938b362dc22c5c8471ee113fe21a829a89030a7437d437f939606da1b6c4810f4648ba18bc31719da44f41b683172e5233b21b6c58b062e5e546764317862e33d42c98c0f06da0f5464a436d8b26303c18b8cf506da0f34659436d8b260c5c2c58a99164a123467892a1044227bc015957112022eac4bb43178b2a257c05185b5192a4524661859519e2164c60782370aea16c438b8871224e0adc92b8c9d0cea0c5c18f82810746552cb87837f0e36265427f4317856e495c64e887510be21e40518bb3059245c48da970f03a60cd4653836d033a0c5a2dac59519e215d44998593181e0f3c8a48cc28b63165467889191966164c6079149078a330a2d7c56d12f916ae3de91ab11b621ec2ba87068b331d542ad914e8aaf1d542ab89f48b2b001459292810912333a2c9c5950b32330c2c983d1192916662ba8599164a24cc2448cf1199e16963e684768b3f0004080807c8b27000c67a85750b3224cc67892a300563bc46618cd90a86164a2ccc00519e2121c9088cce837f2354469880d102e06fc10c81fe8b2b000c67a4593a8ea33b22c5ccf519860f4c607413b827604da2c2c7110d5515fe8ca82c08ae3015c971455f85360b022a6c0bf2c4911de33f8477218914fe22880cc8a5b08fc11c8be48a57434c4414055809e015403e45298b0a15b43744523845640f20c4c057009e06245ec451f8c0e2582218c43129350fe679490831ed6549c82543bb85b20eea188c31107f108b60e381cb0459010e0038042807b27a40179827090100ee01d8041007a3a9201dceb300763bb2286c6bf20c1096e12d8ead00763ba2281c93f2d8a57c227dd6db11d1139e3db87b31a59136e8d082ed0eda3d6ca938ff089af2cc414d82c11631133e3cf965e8997041410f4467921e5c442414317862e087a0fcc1610a6a07e423343eb88fa010c0a88ebc86730894bb642d7927611fc35f86c106710ad64e78165085d093e00180cc80b3016492041e9903a21341904139812e027c556410f952a06da066c4cb0056043c0668139039a10a41cc84e082730334265822f0b9e00ac087971d2ba20d841088851054a10a2087c0cd099608bc1ff84cf00ae111c00384ed12a6600c21485f1039a269c1aa8361021e1b34283851f0511043e111822b213a4b8a066c4cb045e06cc08783ff099e00ac2e78447056a04e4b8e80cd2a8a0faa066c4cb005608bc2e782b50cda5c9409c947107fe133c02b8447000e4b1420b80cd231a14143ce835505ae093c0c181e885af132c1178447000e173c01582b528e2015c26780cd02720ffc962918d2fde16fa15ac4cb045e106c1ff805730060b5c1ca87cd09ae0ad485183e889af428c72d42d78ca6132c117841b021e133c015835d00ae173c26b8007058e17cc2d6895300ee2e6c16b94bb224602aa26bc4cb045e06cc08783ff099e015c2e78447000e135c4d592c507d5135e265822f0836254c0d9810f07fe133c2238203245e0faa267c9490997460426584cd86c200a2265c17f01f2115400284e113a513064d483f118ad12fe114877309ee0d22217c42f17d912de21a979a893f0f3c63641e986ca07a424791b3155a608a0efc54d03bd115e0d39292882b454ca6743519026232a17ec04105f64f7a13fc2fd001506ce13f83510af21f0c0d9435184fe095a17bc4db1a9909fe22b97b0840706cc015865d045e100c13f845107fe1154276868f04060b04766901d1eae3e2c2db803d0bb90b4e4c294ea84070b0429341b3845e1144306973f005606cc1d382108367355c11740e182fe0036210800d25be06cc2e483ff08a65ec407b8449000e0dc4070860b05a503862e484532f6203dc07c8449000a108420d98072f9e469c070948d0405) (q (ReplayFast.packedGroup 6 0x61c6aa80351a9209842fb83ff0f6a08f421f88d51336000c0114261850e35041a58d2d068a354413081871aaa06843da80351a921c0c0528bc3047a001c9e98511219251940b0840900f614ec01183ff02661ec41178b312d7a120a1a5c1871aaa06843da80a5178608f401a8d49221a21d41ff8915087e17dcba94345850e155c6a04287830e35540d087b5014a2f0c01a8d49033e5d1c69691ef2b26008a130c0351a92068438180a51786061c6aa823d0a6a15b42ad89251a82354446a88bb07cd06866ad83971a5a061c6aa9475034234b401a81871aaa14d41308d51000635742a183c71a823474a23967d0ec248749bc81910de21124253847a84c306840c38d550a720d120d0c1871aaa001c01182870a8a151c29d8d411aba195c6a84187af2a0682052c187014a35540d0d729227a18b20c3c0a524623552052c0a51a82028c59b80351a9209041a58d5d2ab6234446081a10046098468e97c3078e3544696855d030d09860d08023014a35040518b37048200d46a4834b1aba556c46888c111aa22ec2ba8b31073a356c38182612f4e35420d0c0a5014600d41a58d5d0aea2cc40d08d51086a0f34bd48d1c8697028c2ba8b31014a00d40038003004606846a8855b086a489c9828649287204744de86bf080608bc4ed41a1814a35042a280a30aea2cc459b8489006a352412081d70696356c1c88d0f034204343c788b711a246aa1a5c1d7006a352424a854514421c0c4978adb11aa234420488bb224e23049a484f90a2e0824680821d0fc60f8a130c4950a8611a20c3c3a11ab65ca46aa8183014a350401a8d49093a618468e81e3125e3542052d7b50149038e13091c0814b062c6aa80a3166e00d46a483951a5a0e746ad94752eba14d436795d8806b02946aa803517860e5469680e32e5256ca071c03524622f0a052c0e31a82061c0528022850f51d469640a58a8a02920c3c003030d038e0c3856d030e0a1c07186650f15038e01a8bc3034e038c2838187000e1cc432a878a850f1bdc0c340e3830e001c3ce87a10f4a1c640719504830f00d45e18d5d014a14d42a385430a72008c6a084571aa1029601a8bc328ea0e546964035814a35540c38b31081e5344143834b1a8200d41a785430a6e357493c8d50869f02941438d5528ea0e4c696434b83560ffc8074287830e2cdc0da81db1925061e1958034814b5ca401ac0350c5a029401a8d5d00460e0c1cb8d0f1ab65824a868d40814b00d46ae80231aaa1ebc1cb8d5b07de2354406885f122a0e0c1c98d0f19264d7c38287cf308900d60118035014a0e5c69640a5af2a35547d88d410b0a354429d9474806b00d4bca8d54806b356c01a8023030e02940b28a2111aa236c406887b221a34b418281f58706343a052cd41014a343c0fa88db10f644341c18d2c83eb20149798d50814b08c43558d5100020da44024035804608c437e871d0e22343c6ad819d069e34b4273830710ea21e4406885f122a0dccbca8d5528ea61142d3872b014a07d401a85b3050e087c083834a869f1c7468787110f42008ca948d5b033a08c40c395931a8227d429a80010795052e9878a23029620da1a2c0031ab90cce1ff8b76864f0a9c1b942d9888e11f4015822f0b9e0f2215ece9b13f107763a2869c837f064405e40ef87fe08ba04ac68f07fe00ac04a913d0d5e048c0778ce5091a2c7a077c52100563bc404a913d01de302c0eb903516421a3c3578cef0f5a1d141e68caf251a0e0c64d8ca30cea041c9838cdf081e14042499691118e232c437884d231e282c1b5881281df1a3c04a913d0d5e00ac77883ff091a2bec2908b2701de25142168437245621bc59387450f722c54003928d07062c44589918f0dfa1c2c3828b1d062e575cbd284a113ee0f92077c3ff00563bc457d853b0a422c9c3a281d7227a40d43dc8007019e03b407f8b15251a0e0c5888b1301de10b4226922b119621bc40d918f03fe1c140b0837b062d03be08e808f005e267c5568433068a4b940b486f9036d025604a852101dd02560158ef107fe123404a842d2cc632fc0df8c0a812b12340158ef1012a32fc60583d30a4233ba0dfc3ff08b215b42ee41238aaa5eb204ac48b00563bc434783ff0976001c06f93092aa2158c49f87132cc608943ce879f062e03b407f8095024606fc204870d25160774aa18ce3180e0f4c65d41dd917222fc461887b137230049158cc4837f120c221842282472eb465e8cc91372106424188750786337204ac48b294e0252077c02b1de23e4a04accd1209a300a00dc535012a15542ad80ef019e006c41a8b0e803703bc0678c971922008c11b848d1dfa324c21a84ff011e61ac33f8409081e323400d88d51176497c1e98c83190e1f3436286c921ca106c5ec40ef992e3244011823701de2c3c2468efd192610d4c358409081e323400d88d51176497c1e98c830706321a077cc97191632440118237024623340b281bf034502560118535191e02540ee8b0f119a03bc2b68c8a81df32440028c930f72075c8d588d3102e03bcb5441dd83ba299c648421584121e4c1f341dd812a197c3e08023192208dc4ef85351dfa439433f85f70e9e269418b87a70dfa46bc3678ef4812b323c2b98023192e025409182bd191a32443d7823713be14d42468efd1926078410a86cf0b6e0c5a04ac2bd191a) (ReplayFast.packedGroup 6 0x2354673820b8a721212077c13100221abc077812387fe048a0fec1fd072e33020fec1fd026633cc008802b1de2258a103c56f020259f20fec035026607d61cb94f883b314a41ff80f482670ffc2b680f5315d04c62b181310a6a45446608cf3116a258a098c56109760ffc000803e802304cc6608011227a33aa008c1d919e61ebc0088131181a08c40998cc1072e0c5c1f788d5070600042ce8ca4826304cc660813123021dfa0f5c003181907660999149198104ce0f58c0d040a07640998cd70dee01b43c541d98266335c1ed85350ac20b9a099c133194a076467581f503fa32c4ae7879b2b5907f60ec8ceb03ea15ac1e38cf2826707646758133062e07d42b58cf30da2004411d918683eb076467583db24e6172a0f5c007000633cc1e885a3192504ceab78ceb0266335c0eccfb106563032099c06d0146006400381330a5216fa0dcc23b1fa6500a0d0d6e91cf105f6225931882f70c2c009412f8626133c48040fb897659343a040778002012c27681a100e61a048b197eb0026001c30b831306160b5428f807708de01c407d4077802613b41898073001a0014003801309da0c2c16a851f300a0c4c0258607034201cc340842500ee01541dd912f0ad20b7c0e5825880ef1a048b197eb0c2e03ec91e90c100ee0a7207dc3a301735bf44ca40738026198c000800700260c2c189802d0d025fac303812f0f9a0d5c8b1836101f65b44009802d2fd61a048b18357000a001c303812f0f9a0c4c185836101f60b5428f86e50d7e1e6c05c86cf0bee01cc16d828b097a1b6a07dc005000e0b5428f80b90d9e17dc29a80fb00e722140788dd5048201ca07dc0fb097e3ac2097c20b00023d82039c5b50e59004e00084ed06b61ae403984ed0c2e181c000835b00261a3c210841b025e0a641ba8f5520323fdc76594bb1fb647a49d3900113e23ed2097c0052dbe175a039c12f0026185c0029455246a01cc20d84490a9a3cb20adca1f264d00b632f85f7005a184a097c15b025e254400084ed06b607c47658f55203205ec73a415ba54604bc00084ed06b6004c30b80710c2a0e8cb5d95cf273e1a3c7aa90191e0a081c7da412f800e04bc7d083b0825f11bc2108073800213b40f54013802613b4340861703421a9c3e08073065a0cbc51c82291de60292039c4ed2d762b1cbe3801300020d6c025861700e604bc1b1801b2dbe01cc27686810d4e1f040d083d702f904be30b80012fd613b41ad81a1158e5aecbe38073025e1a0435387c100960d5455081b902f904be1d1812f06aa148a039c00109da0d6c30b96bb0d021a9c3e081a10026012cbf5800500e6060c1d195cf297602aa039c00109da0d6c30b807300261d7434086a70f82068402591632fd647241b197b721821574b7e84f11e0a5e8435f815b09e505f6039800513a20a0400084ed06b6185cb5d8ac72f8e068403386810d4e1f043d4801300965fac2fb823507ba21d441e81d9206208b41b1801b055a4edc0be841b03c311142798f0483b3031c883852503da0ffc2e8412f800a0d8412c81e10ae21ae2039c4ed00024d2420d81ea8027068434094cd000213b41ad804b22c65fac30b8005158e04bc009844107020d5c0068a708027183c00084ed2d760d6c2f480130b4201cc50b84490d71004e0028681299a04bc00084ed06b6458c003851f00260cbc25f80530d71068627688d8825f01c497e401389da00040038013034101ce192800500e65fac05f96230c9600042c885a10c6218e431d82dd06b65e1447e8ac711b25f1c1b28eb108b2106c1ff86fb025e0d32009c00500e65fac05f96230bd2185c00394a30026292c0ec854d03d70d6c35c41d9a132082c0db4013800a004c14894551cba4a8c1d141a18342147a0dcd1b306c906862d0948d294643041148baa805b00b44d04187805a00044ce417da6aa3d347808ec904c63fc4738817ba1ae4e94a1b413589764e2a016c0f508a200b409a806d0056000422a8ecf234a07e40fe8f09049e008a09ac73d00da13b401583a708aa1182016d01d084239dc20d8ff9000e111c0169003081a1154766402d8e7a0a8401684ed037103d6036822e81c316f4b7a40a5a6b60d92042c403077659d2036c06d230257f2036d181000a001c03680292092021427a817b00da0382042c005230201b401490490002001c2e281350146138407c86bd08a2111c1ff8403222625a420d80cd014a06cc54e96490512021416d80f50e7e42c44fb40f5826a001487c817c80db001439e80f500da446c27081eb248101b607a873d000a01b490183a680db171409a83570c16123c1c980f506c24604002806d0efe0d9207ac007000a48fc371837c814b03d40ec4035814a2f0c01a8d49030e355411e81a10e0609846ae81f5288a35020fac2611aba061c6aa81a1006a35240528bc3047a0d2c69682870a6a15bc2aa89250046354446a88d10e8a075c28c880d1176217c48a88c12a8648ac0fa81d70e8a1ed4381823d10c261149af85a7138a11cc153831b10710a1e1a58d2d04c2357401a8d4903421c0c0c38d55014a2f0c0cf83930706324c687828700460fbc2a388d528ca203442f832730890a1e1a58d2d0706343c00082611aba061c6aa81a10f6a02945e1823d144a078c2ce8d5111aa14e44924261850e35041a58d2d068a35440d080a51786))))) (q (q (q (ReplayFast.packedGroup 6 0x74c9138e371d121214636853506da5ebc97a8e1d1c4d01b606380a317e637bc11d806d1c5a01d471b92731c621ef40018c6d1336501446d40759bde01d41e98c6d000e168a068c43506d903361e88dee81670adc4474075806a37bc195849e80db01b48c09611016501b60369181018e01d46a080f9245a117c49e855d306901d60638def00ea156c1e88e3680eb0bac063800700ea487415540c784a601b48c0813b15323502059c00700ea031c63680b33069031e003807518da01b40638e3715320f5401a40c78eaa453a05ac13b006901d6123921f00ea271c0889368816701b40598dd12f560d5c3c540b3878a37ba058c0b118da02cc0018e3681672df40598e3111ca02d406794750a6a14e400e89fd1c5902ceb948c6d016302c41ed83d3016502c65be80b5016206bc43b83d3060e38dc1e28e3503fa3742058cb7d047e02c404d80870d06042470b93490812041405a82a1000e10642a884131c4e06e471a83890a2502d60438e310f7a2d4410e974a81672df40438def036a0a8471b8aa71552035406980d11a8219acbca8e31221a04940f9819903361f4c4778583003239ea058c1070ced028605083931bdd02865be81070136042470b92f11ba21f7400183931c6e0f1c6f7408b83aa075c6e88e2d12865eac17f8db68077060c12f401d81ea0074001845508a20334109401d816a198c058839301ea031c2238001016a11542e780070162185c34782a1300614fc00e80e5268a026405085f50366022c31891cb08a20ffc45482db00763e2c80e85df1ead022e00088ad0046001c0598aad12fd00760588385016a001406380f507fe100c228801d09a202c433e82b90c2e254c223800108aa173c003839901160a3c1468f6d05b6131c7668f5705f23c42045d3c30116199c16d921d0b2a14c200ec0b101ea031c29f8001016a11543408451070a587c00e96230611031e32f80b581620e6c0368399042201b401580f5000211441b0845503d502c60d9806d01ea00ac2e780b109da1384228923f18c201b405884ed01ea106c01584e1247e0b642e7904908aa11441ff88e51662100c2238001000e129430d91a70f8a179410889bf0c9224d40b881cb038e22b413496212af6046c3028a14816302d407a845508a202c432f853f042502c605a80b100da00ac07a85cf0002001c22380030cda5c94ae8853f21520ffc201845508a2031c357878d058248dc7d540c7823a222a05ac0b100da00ac07a85cf0002001c22a8403088e114405a84d7115a275c99e851d003a0094a3e82c109f61abc4cb86c118c102d6036802b01ea000422884550cbe14fc32980b1088e0ffc05a82db243a0b8c18440b5816a03d432f853f08a211540588001061201b4015800113ae3eaa05ac0f50cbe194c228844707fe01b422a80b10056000429382d3072a0e5c1c183171ff63bec63b8de105922a2c46880b5224e122494f8b10816b3d3c64440b1816a03d400091dd08aa14fc2288309016a08b48ee80f500da00ac22a844711fa194c228840307fe14fc34080b112a604c400082130406274411780c7220e079490e826505b6022a117c53120620b6c1c390a7011508b607a845101ea0ffc0988019012e073404f81cf016a1a04036802b01ea173c00389490cbe02c44f9820309021b1c1da40b580da03d4003844711fa1154357840308a20b0405a8019029e01ac22d8b04816b01b401580f5088e23f41ff81310d5e11442e780011f5608b400180b4845b23f40039725171e318c3c64205824e0d420fcc9470d3d07d61289384837f2e44037c29700de119a098c397037e1f341ca865f09da44f48f680f508aa14fc95183930706006496882c1026106fe0df866b01ea1154228839500da07d41b0821083eb00040f5cf051d96405489181f8837f44f403680f5128e11542e78451074e0ffc000853f28e21b1c4568e9c82630064002927f04ae149c263835881df06749804011837e004401a80ef07a20e0c66040ef81de0c5c0088035037e1d940fa40ef994a06fc0988bb101de335cb048811181a33ac93d8204802306fc0088cc101de335c0f584c319d507ae0df801119820f1c65881eb04963032102c1310e420e8a008c1eb181a06fc0088b2302622ec411c80ef19ae0e5c18b8383194a1f6c93d8cea83d706fc0988bb101de335c1e98cc1070632940f1d609072e0c5a0dfc1bf198233cc0018c0d026203bc66b801103c616ac67541e399e6078c0f581fd8eae06cc76f41eb837e33cc00196d883c706fc09883a319e62ec400880ef19ae33040018c0d062e16ac67587c302ca5d1c6708f0521a606cc1b081530596570cc2741bf872e0c5c6798003181a03bc66b913d19d615140988bb102ca225c0ce8383194904c60778cd702623034b948ceb037e339c29b8011164609041ca8cc103c633cc1ce8317124a1b4446a89150e9a0e1c65241e3826207aa0dfc131181a078c2ae9860826304c489e8cc1040a48c4098c13119e64a446608ceb01de335c2a2919111b621ec0088b2304660e742cd4131872a06fa077c0ef026204cc67981bf87a63302098cc0d0ade04c40df8bb0826303bc66081fd062e04cc679813119d6004459181b50f0a51d4670853919ce4bcc1d140ef83fa0c5c0988ceb026633cc3d78011164609041ca8bb107060004652859d01de) (q (ReplayFast.packedGroup 6 0x31c2e380650d7e139420d951280cb001c07140178b8e0d84063800b000e019400b809f080a5f8c9c2915b0aa210c2032c5c70e7a01cc736846506c2031c25d80010016028c00381b5003a0e6405e861b2b760d8c2ed85e701760ffc79d810305da0d9c09f82eb02de13bc8fd87ff1fca1f54032840a81930d84000801d06c5031e1b0800b018e032420d842122b60e64005860d0e7a171c1ab80731cda00040518007003a1f14be78363141229ac8e093cf06165afc59840c980161cf42e380730192073c1cc8a268193007422c800b018e06541cc80730016001c39e85c70f8a5f3c51380e3013e032450c40c78e7a171c1ab80730002002c051801d04520894115923d283a074420f87c50af6118c05e8a6b02b60c2c198820f11c901ce303800b01a2031c058836100021cf400e85c70142004c03e980500e65aec07f80d727fe1bec17483fd0baa2eaa06bc6e507fe3e1206ad15b247a375c0038ff512da057a068c01301a20bac26f800102690346005958701a202c4000873d003a171c9ff86fb0ae60284009980500e64b3417440d181620d841ab80010016001c39e801d0b8e091406884d902ea016c0ca8e1f0025034600583610179031e3e5857c8163001c3e089a308e101e6342891d280500b611f82431669002e000801d06b600b4005977500f2114c35c40798016185c01683610f96035cbba8079083600740f040798bee061a005c5c70e7a002c03c861b0bce035203cd26b0017171c39e8e6d003a106c21080b1054240647aa8f891cea3fdc00585bd04e23b2c01a8079061502c6016913d000e1cf42e387c507460d5c10082230b0215ec3e180d080f32544016873d0b8e106c02984532eea15ec2bc8e6d044608943cd87c305860ffc03c924127fe0ff2016c73d003a171c000802d06b6004c73680b112a248e2058c5c70e7a00b40098e6d018e0074000841b08420d5c1b080b101d6577496f81370d7e1374bdf844908a64aac90293f081d7001c05895dd25be04dcb22815f00a62ada058c35b000e2cc4a6884032c4a0b5c2228362805b000403e80eb00a6106c0168617000e1cf42e385f706c20e4c54c844905ae1b3c05840eb805a0bac000926a805b000403e80c70e7a00742e386cf0bee006407b80050c0e00b40398357025e5aec08d81932dbe0c5c14a852701d62f5208dc4532f7e0a2c1ff83aa81ef0074000980500fa001c39e85c71cda186cbe785e501ee014c08d83572169046e00c96df003a0e8c1ab811b22424c44357411bb00a0c2c17495e507fe490207bc0190e7a171c51340f5ad7e4e7c9aa40eb8e5a46b46f040e580fa004a06ac9510849034e000807c81a3137c37d40c7ae520d84000801d018e0344069846308ba47242ae921f09e2033418840d3818e5ca407b810101a6185c1c980031311034e08080d10e7a171c00987de81a30d841ff840308421dfc0688453020203acc3b8eb701a61cf400180131499034e20d836106ae1cf42e382bb000601e4bdf83b681a30d841ff84210efe5ca4000873d003a17dc10984c90a6a49046e080cd13b20e1499a84c4819b00742488012818f001c1b085c712a2031c20d840305ae11142248212818f171cb94836100021cf47d284250bce104c0638a270b1e0094050801300ee05a40808abe818f00042cb40b196ea17ac1fb9684814300740bd408b87060dfa03ad355271500ae015800300e900ae0158397159901d61cb8ded0056373c1e28c6a80570e5c01580751c661d5c00e8ede80eb31ac1e98dec805701d41cb8b7b1bda01b40018e3307a234fc01589b910e2449c17982c905a2453404d4075873a2fc2036c06d00ea2fca036c08b002201b40584075872a028471b80750771028605080c7011600440368bf3016302c408d40a181420e5c6f740a180ea31b4c19806d0116004405880d317e5022e03a8c6d011600d41c983cf1bdd022e08d839b1c6a033443a885f10f20e645f9806d16fa01d4636823301160e146db819d0142087a066c075060e31b203ac06d000638dc07a8def2e5238c447280cd17e601d471394750a6a0392066c0cd025501d603697291c62239407a8def000638dc0cf807508d60584a3a85350a723adc0688e2c80eb01b45be880b101a22dc46a807501a9046e07a8dee819b000c71b8101006a0e5406640f581ea0e7c89e801100da2df41d08bf3010e126c472838d1b6e2e4404d806f0da503d61ca8bf31c6a01b407a92231c6223940368b7d0726046a07ac39517e638d40368b7d1c6e03d493d83931c62239408dc01107062e440438db7075e026a07acc6d01ea1b3c89e8bf31c6a38c41f788d5070620346db8865060a0cd41d440f59c6a2fcc89e8e3107de23541c189151b6e1c1439540e58a725ebc71640d5841638b2063c0d5246238c40018c6d01ca14ec06340e5a46238c49488def22224a446f79231221a38c206ac00318da4a446f792311c6201b45be82330a6a034c71a83ed10f24432069c00318da4a446f783cf03f23502063ce2d00da15d44728e35018e12dc21a92f51176389cb4d9438818f15d403680c7086a2392063c55b00da2df4120857501a62fcc47288fd2f5e026c7138107033e031a069c55b28721d540368b7d0912385c25b93050a1a00744ed40c7927a074c3f7407591aa01b45be8241244210d404d81070fde) (ReplayFast.packedGroup 6 0x1c4b64203800a2bba100c00515e907fe0028b3e83fb00144ad41f7800a255a0f9c005161d07be0028b1083d7001458941e5800a2bea0f0c005162d071e0028b3a8367001457141ad800a2cba0ccc00516b1065e0028ae8832700145a3418f800a2bfa0bfc005165105d60028b3c82e300145a74169800a2d020aec005169104ee0028b42826f00145b94133800a2d7a08bc00515f104560028b1a822700145c04111800a2d8207cc00516d103de0028b2081e7001457040e7800a2b92068c005169903260028af28183001457340bb800a2bda05bc005164d02d60028b528167001458140af800a2b7a052c0051611028e0028b4a81230014575408b800a2d8a030c00516cd00fe0028b6a805300145b64027800a2bc200dcb65000b0cac01380050726006a013d181099a001200dc00507364604002802906ae460400280290036174c0bf80f90892000406892df2bba039c07980c91e4a0ffc21488fd04ca13dc53580608037460400280c913a5001600d9181011605540bf80f9007e0014be7800b0146009c0bf808b23024b7c00383a3291a02440528341067e0adc030802115350246045918125be009c0bf801d0aca0d9403082b7031e1e2a045d18125be001c0518027007e00041d1817f016e0c540458375052202bc88297ab1756045c059800b001a5bf44cf918d0ae61d0404840b38146009c01f83a301160dd405791b3000e0a4c8c092df175616b4bd59105003a000400d80b7080e15cc16d8faa815f009c0bf80f9261a0182045c11323024b7caee80a3004e00fc1d1817f230603e4300403f82fe03e401f4061816e071a01fc17f003601841c48001003a460401f86f306e2224a030c3892302002c96782c0807f009c05b801b126e0d941c48001003a460401f82c12d462a0485380f70eda02ec34b8487015e34ea01fd18125be2eac003873f0e6e439c4fb8249077d009e05991812242094c01390d12469009e0bf80f90166002c01f84532302448400283972f9e52343e285f701ce006c1c180270ada06640bf801d00c2001405b80350976001c000801d022a04440b4899f23f6136c1418d04804f0e0c0bf80b7003a1de40138061016a008a013c2530146009c04540b5820a04540ba8170807f4604000803f003612bc8c0912101660e0c44640b382fe00fc8c0912104a6006c000918121a23eac1608453084d00fe8a4918104a6007409d803f02fe02dc07c8278807f00fc29a9181224205fc07c925102fe02dc07c84a8807f46041299149248a4604129817f003a001407c80b502fe03e48c08253003a00fc09d8022807f121c8c08253003a151c09d8d3a803705fc05b80f90036094c09b401b816e0014008817f01f2006c79f970d090e06ca00dc17f01f2000407380b7003a045401f801b089a29bcb5f403f826605fc0ae80b3056e030400080b7003a00fc10783610f1500fe66a8cd3180a14ec01f4133826605760bf80f902ba304464b83cf198905760bf80f902ba02dc1298a99026f064c23281368327094c00e9181032d05763b282d2826f00748c095dd25be04eca598c88816f49cc89e97b12302001405b813701f2064a05bc1e103ca0f4c8c0813701f215840f281e1230204dc12a80070146153c4e380f308a602dc9b981ad085610943ce800b082e0fa428281b702ba2a6a05bd56f01460f544a082f703de349c05b8d2883cb460409b8255003a460409d80f900450786ab79181026e0954003801d0146078462e8ba318fe5ecc07c845318e2008cba3806118e65bcc2128417153507860f09181026e095400e80f9027634c20f0d181026e028c0f080f9128107868c08137019e14d4bd9854f01f2014443c8819079e07bc4b88d5283a3075c915925303fd072e2168954838f001417741b3a92e0f3c65b4199a302443a0cbc00502763cfa0c9c03501760f541e88c58830f2e54125868881d30ffc03640cba7961a5c416882b11e61f6406540b1800e007407480b1238905ee2c393f482eb001450881652e0105c60028035142205a4118830f01de075468f416fa04640943b5901c82d334342438d08818311240cb402f88b2118c06084eb2476138c06e802f082629120afc01d2495056e00e924b003101debe38076826b0074352411b99aa331c2448b1a82070ffc16d40e18b82038207bd34900dd03ae38288e081a3034416340e380025b7a06bc7bb09ce34ba06ac5bd04e903468c080c9801600a2063c23b033a59dc18040bb800a00d463e83cf1c1d01ce2bc83390af501160228274802f19d441c400b802e171c39e807300160e6435687c50df6137c1b080010176031c04f8dd6818f002c1ab8361002e171c39e807307321ab426c801d000202ecc02830b06261f1437d84df0c36179c1ca8e6d0146001c4b685610aaa113406a87d1082a24ec04b81cf02720b44ac240bb802e171c39e807300160e6435687c50df6137c25d836106ae0004051801d017615bc0ad8a26817706d4095935505c2008ca0b8ee703ee3aaa00bc0c706c2005c35f947e802f0d8400580bd0192005c1b080c70b8e1cf40398001001600741cc83950dee0ffc30d95bb09ca17948df80d10616601405d801d08b103460518fad0c1a12e43e8910306c902ee039800b000e1cf42e3844909e2465c07f8fc90c1600bc04b8a26802f032400b822506c2))) (q (ReplayFast.packedGroup 6 0x19e0098c491baa123414540438086054c177405b80e2013c1ae82eb04225afa009c0130269012ea27918d0e2a4c62009c013019900f64fc8e65057900c604381dc802704d40058001002600f40af801d14be056c0a7804b0142025c0e781c9036e05641294013806204d409586070c1e019c0094031844e561c02d8135001601a401886070c1e00f400080b102be1094097915b00ea083cbe4811b00ee0be416d84ae80ef11340544075825e01a402d8135001600f4000825900b602c41139587026a002c034803104ba15cc21286070c1e13f425580fd017e01d407f807684bb089c0978069084a561c02d8135001600c4000803d02be5c5c08d8259082e44c4b6f425991060974146412f844e01a409782eb048b000435c422780b604d400580690062185401e815f0746089c027964d1cb614aa113c15f026a18541d1805b001601a401880b1036e0cfc113406980d204d211ecf5b0eda3d72119cbe3021e315a118cbc9021e30ba116c6d12d09087e15082bf24b9083e215800b233503163d5870307ce031424b975b116e1a445ff41c18f3a45720d4c0b318ae12242468c4f007a31620cac6eb003a294c11896c281cb039400d41898f6a16da0bbc1b505e503f600e80fc82db47440ae40d78d1e035a0b5c1310921054600e8ab0829b007484841478ba65efa097c183063102f62c880bc8257007446c4121803a2f6207ec23d0b6103d6151827081b34e6496840c58f56143a05ec5a1028d009623788b1025500161ce8003001617dcb94801d048a060c0008025007a02f4210800d01b2475406284bb26aa0012062c6d7003a4d5415d40bd807a000400e80312dca016c8ea831308ba0bc415d405b820201da012c0f507321f14be7800100165ca400e82450306065402d823301fa5b940128a190dae031487683ad02025234b5f82aa804b060c3e280fd2dca02f429a805b2e52091406c97b904b20094790903b0676289a07ed729003a060c210841b0b92003406c923d050e4d5412740f587320e1c122818306a603d421085c92b762a8207ac245070e060c005835326225ca4b728a4304d1028605086a4814b09544d480a505cd039624a808a81731ecc34d40ab84d2157c13c40a9852215ca04ec09d022102265d592e5211101d620b82f704c63a9c876406980160032033c01d00020c2c0058383025e240449c808880af05c4001818e80ab03b4876403d80ae4a041708135007a01a402b9587036a015400e8001001648f4880978d083600c42e18075053e2f6421a829705b612cc8258f292df641d201ec1350cfe01a4010805500ae027c01e80672b0e0074210800b00622f6201ec67f0392073c01e813f000206d400e81f10d4a40647828421001658347f596e502d501de00e80130d4901d6237805b0872083a034c135001601d4034860f00ae015491e806480d319fc010807500d201540008dd70692070203ac05700aa19fc04f8135083e61ac090800b086e0d24176406980d2108409a406980ae015491e80e52201015e02b813480cf5ddc10f405780aa00743a7867f0042185c307800b0b4a00044a883a324e2015c018842500ea5ddc03b806700d214d40db89c906820ddc19f82e51d6240ec08f80f480d30e8c000845901fa01a40d480b880cf002c02b8031003a1d3c30b85a5074649c4000806700ea01dc4a884250c1e181c02a80a908b210d416d8f6b21020bec1fc40a9806200742b9829f047a13fc1158479218a12d4c094077aeea457c1128fd080eb015c000801d00160154b72807480cf181c33f826480af185c00e874f0b4a0e8c005841b001a44040b6822b132a019a023c04701510156055815b015611dc00e874f0f9a1e7433f802100aa015c2c7814d02a204d430b841b074605b41c04055815611dc00e874f0f9a1e6c3ce842b084a185c1d18077002600045cd8055300a0d5416e40e5883604d2055c01d08ee1f2c3e080ab0cfe00840bb858e8157060c0c440678c1e0bb40a3843717dd001617f82bb00ce0014368972f01550226000867b0d020224116834701ca4f3c050430187fe598a052c23f0149001e0038a5a805f001c0174005800a263217fc0050db90ad600282b48237001408d402d800a00b217cc0070a5d0bde003871e8057001401541d9800e0762042c00701090bd600382f4812b001404a42f3800a16aa177c00707d50b5e00382d685db001c28f4147800e051a01ec00700790ba600385ae85cf00142604067800a019a09cc00702710b9600391da846b001411a42b3800e0aca171c00705c901fe002807e85c3001c49342df800e4a5a16ec00721690b660028706859700141fb42c3800a2572055c00501550aee002834c856f00142f542ad800e3da2155c0051d3904860038120854f001c4f4429d800a10ba14cc007133d0a5e0028fac852b00145474069800e01a2149c00520590a460038532851f00147c9428d800a5152145c00511090a2600283de850f001c8e04279800a3e72134c00511c90996003865a84c7001c5144261800e3db212fc0050d5d096600389ea84af00144f14255800a0fc2129c0052b09093e0028b308493001c4e04247800a225211ec0070eb108ce00389b48463001c4d9422f800a5582116c007132508a60029340843f00149934213800e261a108c0050c9d06a600381a8841f) (q (ReplayFast.packedGroup 6 0x28146df40158ce602bc3a2850b012217fc00e97290f5a5e5424581fd016607dc2a080f3017219143218641002a231446388cb10de230c459889d103603ac05a931b21a6102409886ff0e021634410882710ae221c3fd814702b610b42788475297a042c16683cd03323ddc25d856107ea3f1a0adc0b303ae150422e9663019e0444b548387004d051e24985410a161c841f983ff028e0444b6286d1079a135419b8fe2826319cc4714015ae5202cc0578745012217fc3d696910926434c00a80b481e71d1448188ff10de17bcb48824d016902bebca80af01e637f2057d79505465e5404880af2f6a37ccb5c8e110e0617fc306854f1c0a47c43cf87a92e52317408b89110e5d045e24a88b711825a648cc8409085a11f2057d79500522fa411c8087015e38443e48f63127e555c62e8df31c0a045c6fe819f0d3a030424a87932ea9045ebca80f2815f5e5405780f388320a8a062c6d1018902ee07c807702060a1c03686d10175039e059811b0916313a064c2532f4103060cf8165037902ee04880f9015201dc05080871ded02be5f48029313a37f2048c0af197e5ca46008091015e32fcbca8cc50176158465c86d1019232f400887b303c2122c65b841919761c0c17691fe8177032465e80c1015e32fcbca8cc5017602440f080110c1a2ea42458095196e32e420c86d102ca570465d40c9815e32fc00881e1294e122c65b40c1815e32fcbca8cc5017600440608c010a92025465c40c1815e32fcbca8cc50176040445a8cb90a7a154c65e40bb8576321a048c091062e0784008848d1ec632fa048c0911956065418b40918022078405d83172f7600440f080910177123465f40918122300415d824b190d024665e9795198a1d1400880bb197207840488ba90472075c2458cb7083232ec0cf91ff040a1a7205dc317015e24fc65f40af853a0042048c39d062d005e00b9396810700d42468d58804f009c13e81172f2a0324013809103da51d2013c2bb036606341308131004e080c057811702b6020c14a80f3032e4a341c180e7018219d41cb82ff017503ce0f380af810602bc0ad9795032a032405d8a2111aa0e4c48a80f305f20e0c06041ed8262009c04180af0a7615040649795022d063615d81b3031a0c1c08b81ed04c344f406441ed81060a540ad82bb0366063494680e70cea04c4013839701760e0c17f80c0831b065c0c681e7822e020c1e680ae831b0aec29081b282630634153913d054e04c40f38117010602bc1308435023a023c1e6819703da51244a197ab24ce0224269840101fe1172153c1e7022e09f604180af07a602420b5c55b003a05aa0f3c55b2f2a0074130816b85d24c140f3408382d6000c041811682d70aec0d9810102d5063615d81b28107020c13082a70106063404883c7032e0f440d99097003a019413e8312854f02441e881010365063604883d1036604041128091078e065c8ea83ad031a0a9c130408381220f1c0cb83d1049606ca031c23f07ba21d448a88bb101a067c9199753071606e49b783e100c6020c2fc840b10a64352184d6a711890c1e3ab966685ff1c144e242f98e0a17fc7bc42f7881e620a0d5c40f0356001c21242f3892a0bca0f3c435244e276c2ad943903ce5ebc9f0422baf4a08ac90d41cbaf4a5e7c207822b0926072c23f42f3916e230423442f181da16a2177c4090a210bb624b88c52eb6245434b872685cf1c2cadf42e580da376c245811085c300fc08194a705bb122c6f2424988b2092423142db803a0ca215fc2bb1e4e00d215ec2bb0069093e7938fee8027004c12742bb803a0f6215bc42100850ad600e90188557003402142a380ee379c014429f806a05fc2468cfe853b12340f0429780220a46605848d03c9005e3398016851b0a3437186f5089a1e044db87810efa1ddc2b3844d0522111414b428d8f021134222877d0eee159c148828d052f2734211428d8dc61bd414642918dc61bd437594cf04f225d4146c2f5232e10dc84782268027004c15a4289802639b2036c01300d900ae009802a8023004c0084035802600d2143c0130a5909e600989d884e3004c44f426980260ada132c0130555098e0098a2684c3004c14e425f8026166a12ec0130e650966009827884a7004c3e2424f802609a2114c01304bd089e009824e8423004c40f420f80263122100c0132b450776009951a82df004c114415f802646a20adc013040105660098d7c82a7004c5e741378026378a09ac0131b0d04be00981368257004c6cc40f9802603e208dc01318b1044e0098db28207004c70640fd8026381a074c0131b8903360098e008197004c6d240a38026028a05fc0131add02c60098d9e8157004c61c40a980262f92050c0131bf101de0098e0e80eb004c6d3405b80263672029c3b3274218847f340438026010c029801d20320ffc229807500b601c41b8899905121834b269017203640548058697114901d6009845307fe010c363807500da09a4bca8e190916044a021c01d0086114c4cc404388a6004c000801d203210041ff84490142010c363806d015601dc1508f590cd24092021c08f00a604741308001003a40644f080710086107405481031eae39dc7d580cb203902a600e878a814315ec69a857880eb007480c807502dd01de00e8f2680eb004c22986c70d2e03a2034c0010615) (ReplayFast.packedGroup 6 0x6ac05081890d9e16ea01ec01501fa024451088d5122a0e1c08985a7037e024a017c0210576167c01a402181220084246803f0bfe0aec0d6801504d200bc1658027007a027410385210526519437e87030e0a022c05a81b121c100f6284802902d6006c29b9465124a1e4c381870511a2000c04580b5118202cc207935309264bda017c0910042123401f85ff057606b43dc801504d20e1c05a81bf0e0a00f4088802f01660014160403d840e1484059802928c23a22017d4611441008600a8021036a08cc70480910bfe09a4017854b1bee1c0c7bc801504d223f4216854b1bee48846ff868b057634ac48d891110de045c915809d0a42382a017c01500c2382404885ff04d235ec33a802f050201bc8ba9271109637dc48a87031ef100be048802f00f6038a017c021002a01840488e090bfe39d40178d7b007a0a0c2e6403d8cea5f6441d9174805f07340e7809f036a08cc087820104d248842a5934911fa1a2c08f858b1bfe37dc20e8a1902ae04e4017809d24b613941468066805f3e540174021802a0184704809104d22f8cc4e8df7003f49c41d14015af2a024400a8077003e0334010806d008e5ca412891f12d721e743cd81030da2019405081a702fa457402a807b070e07d4a2c90a7231a0004129803c80cb046c03b87450412231445d8387021a044a02ad72902365e5403b80cd01f210648ae813709265b140849691070e231c08981af109a1ad448b83cd02b200d48bd80e8808f0054010806d2f2a01dc00f80cd0e8a03e404882870152021c0238f630236075c34e80a1083257c409b849302125a444658bd30712044a023c01501f202440548087050e007cbca802103ba01b403b80cd0e8a040c05d86d107465ca4869811b092605944574021802a007c066979500ee22d41ff97b500fe046c00e85410e26598c067842d03a200640b0842b001627fa00fd795002a01dc07c80910a9e5cfc306810301521eac00c801f00da0ffc0ef842b108a028200fc54f0c1a005407c80910152021c00c94a72f2a01dcb948e930a92039a00ac091015e1eb400a8419294e0084b5c801f1c0637d42ff8387012206fc6d79311154635e200fc0210c1a14d4b5c9729003e005420c80af0f5a02440238c5318b61c0c24a85ff0da20462023c0150832529c00f80212d72007425d80471bf6125479390172016094c2584047815e005400f802101221b44b5c84bb2f2a011c460922b085a0a6c16080c92035011e36885ff12221cb2017c703022e2ffa010c01f002a529c20c8465015e0244010802f0116006c013803f0e8a067c7b18303016605941048923118900be04880af002a119420c94a7003e0084bca802f00622f845f38745003a3d8cb9f8173173a0884112820907aa5e4c4638bbb109a00640a4804717924064093869306460a04071404791fa11142158611011224a2018c1db012100be04880150832076c5ef40218f5a17fc3688021005e29dc5ef8df50472021c54287450a7a071448d891302ce058c40787fd10de242c0e1975b043a08640cd812d0102146a017c6d10bfe1eb4381989d0e4e2f84488853d05e50086045801b018a009a00fc015083202bc3d68091003e022c088893f0ac25ed401f8073004e17fc177401f81be0054a538419003e00bc6f8955107fe4c242b0879f003a08940108462805f005405797951ec624fc0b98c51044208941ea802f1a4a0074018861108021762018cd252f26022436d402f8dc21bbc032401f802a529c20c80910e420de400f836f2aa20ffc98485610e261e7c112802180e600bc0109793008e09e4215401f81220de43908015294e1064c4e8de900320ffc2b08263084a1be40174015802a02bc048801f026637740188ddb01be24fc5ed989d1bc900c6b948c4f02661eb40188de50bfe627438186d117b61c9c306891b0a9e21bc8ff8dde80635ca462781330e425ae402a8bdb0062377a00fc0152e5202bc3d680910ce6122c059808b003e02e406e8055007e006c1738389016903762a4808b0f5a17fc38186d10e4e246c43791ff0036153c80a40b9ae5202bc3d680910222037c49f83ff00fe009c01f84250bfe569200fc0150916022c33980af0f5a102405c85f71492106c00f80dd0222037c49f80270a2200fa06ed7290166007405787ad2f2a12ec06e854f2e7e183422c846304a65e84acf8e9e81bb022c00d874504120b9c46180b511c61c0c1c4803e817302442bf8015802a02e416e803e8173005402a9729015e5e54048973f127e5ae40b995f10a0614d403f8221092603ac17280b90916313c5ed81d72d22232c40d83892d5236ac0928bd2817302cc09983d52d2206b4463884d071202d4145889123b205a202ad7bb05c1005600a80eb03be005407595570f36153c00e80552636434c0d88417095a02e421e843b0566021406e82490856002cb7282e481d7006c2458dde817300742a7955708b21e6c20182ac80ab0054b9480af00aa122c08880b5016602bcb0480b90c1a153c245801a8173122c0134055989e377c6ed8dab0a9e58243068bda802b0074b9480af002a313c02a8dab017248acb48842d09260c046ed960917b607048f840b99b560244462891505f1015600a80af2e52313c1ea8d23003a4c6c869841701720ffc38984a301fe015205cd0d307aa348c2858c4b079a)))) (q (q (ReplayFast.packedGroup 6 0x15e068804702e2000c0c7823701461ecc00a803d057605fc13b838502ea148404d8a2111aa16741cc8026808f011c02b82bb02fd015e023805502d20f4c02b818e808f011c24680ca808f0154030848d02a605643c294750256011c29a85392f5e016a032c2bb19ed018600a83990079017e15d8bb680af007400a93370079015600a83930079011e2468046802b0a8400a404b883230c2023c4890269005600a8395008d008615d823d05564edc1e0401f80c2032a00ac2bb0042015400f809b00960054246829f040e063a00ac04b002a007c04d81d9001201541e9848d02e1012e00a801f013607640048021057633fc6d1820707a630da00fc021003e012c00c816d1ce9012e1ce8014803f0054004801f221a21e446b804b1f62063a025c003073a05c40d18026803f123402a401580aa002401e8015003e018412185ff0a1212347d88056803f005400480550f76008400e82bb007a05746d0823f0bfe500c24588751b0a20f448a97531b2e007c00c816d2fb206841588001050200349db9138803f103c05e94d109764be425b82f7034e1bf4025808500f21b3cb72401580aa008400e8009057600f404d83ff002a33fc0ae8da10bfe122c6c282f1003e06ac0328d96803f00f46d0815d091636145e6989d003e365a00ac09b07fe002402a87bb0042007415d801505b221e446b8061090e123414f805f0276063c09188050325018624680d0802b026c00482bb002a340c0c28c3b07a614846d440158012090c01e940310f2235c02a848701360ffc010801d05760184246829f0276005429a892480ab008400e8009057600f405180b1006a08fc02a80cb221a21e446b806700de026c1ff818501561224030813507a600542b68074802b0ffc231800b01da0054275406faab6288403a80030155019e01e80a30032054c0438e7480ab0aec01a80a300120154055839d082101561e981f900e9008601080092e5202acbca83d300e9008600482bb007a01540bf848b19f2106467e80211a0617fc032c7030349008615d805502fe122c67c841919fa002411f87bb007a5ae40108bb680ab251c79380470c1a037c01e805500c2002cb72835d007d018695782c080ab251c80c800d08a600042228ecf131e3d62023c03d0032000401f800d02a900fe15d86b8807b00f464d803f2e522ff201fc03f001200f489e8c9a807f00f464d979507a6327a01ec1ef0073123400840338a42026a017c3fb04f500b635c800d801600bc0168031001600bc00681508063002c0db402f88361084017800b00020aec01a8227269200c4304801d20320aec73a8ff720363d542dc80f5296e3e22018c41b0b920aec01a8001001600742108289203239d47fb901b1eaa3e242dc80f4805f44f4bca82bb005e071c0d6972907a6008a017d729005e106c15d8023006a122cbca803107a634ea018c073088a11fc40a847c805f0aec01a848b227a106c2108d2300e6114ca5d402d86ba007400683128057026c6bb95772b8235fa014d349044d009618e929f063e041c33a812e8043021c973401b81a6001615d8003000a5ca40108009006a035c16c887910de21d448a88710746000400e801a8043020c0e3401b806a40643498f27044e05bc123801b09760644091856f07fe49c4b6a8459001610b43b3968509d21e4c381876b092614546a3401b82de091c1168264800b001400e82bf003a40640c181b503e20aec784801b06ae0d7c7ef80391eb1006e0c18f09057600d406b80092e5200b41ee8879003a40640da81f113c200040128f59013e025c0e4818105c6050c0a084ca802b05e410980072ded002601580210576002400a848d03f200d200ac1f9035900260158211002a00c4052802f125a15dc46888c10042007404882690352002424681fd03ee00a400d922b2d22072c216808b01ca0a6c47e8499013a05a41ff90191f123fac3218641050a2092004c01504d2119401881a900560844052802f125a15dc46888c10042007415d8077019a48acb4881cb02be0ffc7f58009203100c6017802b0042005404882bb04d200c4120848d073a01dc06680a90416021c46a88d1101a23040e59233014100c6232821101f206b4014801b0586081c3a28111006205a41ce8675059615dc46891271182072c04580e52f8614548fa87e304360c82018c01b0e8a23f49a4854b085a102404580e516f2145410b8308805f0aec0198031005e06b405981011d9500c60158047006200be010803d0122021c015848d005d00c61e681990056151c00a8021006209a421a822b2f5100ce01e802b002a007415d8033203200fc07c8269090e10d406d9000808f01dc2468028807f04a401ec021213e39d2018c555202900be1ce80a880570054134801500c20084048802b010e0e745f1402b802a0aec695802103f2382c017825500c20244018802b073a2f8c0b2803d1b6206740dd83cd1016370c893885d08da4bc46bd403d83f2382c01e92711bed00f612a80c1101622dc4608215079a37fc4a18dc2806300841ce8019000212ec15d8332805f005411981b500620182010c021005e046c00a8103040203f407c8241057600d4134801d012200f40548087255a0e8c036927102461484050825d14c500f600a80fd01f2090415d8035003a00f403683ff024614840c582f104ba) (q (ReplayFast.packedGroup 6 0x3b4229844921fe010c16b80132f2a15ec37d8221044613da009c0131e090066135807c802f00149d18003003a003c127800527460aec15c826b06ce087c2f08f82801f001400382c50005001e00280a7036a00ca002c00704d60074189801d0542406400b82bb006a001c135800f0fce073412d81cf001201ec1c3839d01aa0014414883100461f54443805110ea20f442f80190582024c20f800b055e5b94167914528d63f9200cc03505420a0449897d91a964dc46884017872a1f9a007c04d054200743f3800700f609ac0078281057601ac01d801700120c4c01a8235057e1eec4b24017883a007489e80170706036200bc2bb062600a2007c00d0581001e150862b0542005c0078009143e0064003813f029e3c14020801d015a40640da82bb030209d41e98a0f1059003e00e8017015a0a8450f8019000e04fc0da814f05763c249db81811fde07ec00740178542287c00c8007027e053c006800b2dca003400e826b0016170c0da826b06ce0aec13a91551b8d000e00b8003004e167c14b4017804e00f2001c003002e009c05b8011091a33ba00bc017005600e4008801b012a04541c181e303d500e615d81f28057009c00882bb177a009c00d8003002208a424680950072005402381070055011e0f881d303ae07546728caf086a1d841de92e5011e5ea4933921b023a0efc256959b018643b420080ff024100e694683cd195d00ae00181f1004e004404a8527091a095c00b801b002219d415d822f079a32bc1c1802b194633940ce8bd30e8a07a446592be8057041c0088675045e512416481e9033a0e0c6514027a27a006e013802b0036000c008803919560b4c1688389008e122c5368cd0808f000c65582d3007200ac004801107a64bc4023403980060b4c00a802b0012004400e806905924cc2015c003051e009e00d8f63004d006e0158003016e002400d83d303c900ae015801b800a040400d402b862e005c0048011004e0aec01c802300563014ba38c070832011e2458c028073000c01c802b05a500e600483d30022009c00192bb0832122c668402b812a0042013c003004e2f5401c828e804f007400482bb0006004401580f719221c3c42d8871224e009a015c011057600ac1038009000600442468259098602da013c06905920b448a680148007000c0ca80472f2a005c00883a30522002415d80110096123401381f28097002415d9795002232444dc852110ea21e466a880d1032498410c804b174e5aaa025d79505763244000801d1dc221ccb544047802e5e54117801d0b325b4c1cb838304e20c5c14b804701ee339466a8ca303ae05948b38a7301de0a0436781072b86394c00a4047872e09c41c18011091a0964af081ea804f14847d88114802f00440138017227a00240239795176a0f4c0c3404785762e92019c01f128e004415d8329001a091200fc2bb057a007cbca83990065007e00f83990576002464b83d300460e74002403d80220aec019cc91005712340f9401f872a44f401383930022005e2468bae802b005401e83930066005c04d8561003e5e546c0806502b205a415d8015128e22d41ff8c2f0002468c2a0848b1af2048c6b940178066007c0ac8169002e10640154017803e00ccbca8d8100ca05642ba8d77002e30bc1188f630dda35fc0628d78802f007c6bb803302b205a40238bc9002e35e4a53802b891635ca00bc01f00665e546c085490976005c00a803d073600aa023c01f00665e546c08015007a18341c7854f1ac235e48ff95f50219005e00b809b0066007c00a803d2e5230bc0b283991791005e00b85f7003e00741948158802f007c0308bc900de35fc0238d77003e056401997951b021eb4ba9891110ba246c45e85110e06005401e83851ac242fc00b814a808f007c0b084bb00665e546c082bb002a00f40ef8d790ac222d44ff83ff185e002c78c85410e7100ce0198015007a012c023839f003e00cc02b8168809700cc00f805500e63602019c01f00aa35ea00fc015007a0e64025801f00de00cc5e6404b803e016c025806100be018c1038b9880c7007c030979507a62f4202dd79500de36a4b9483d31875012e04d804b0da2007c00a803d00c2009c11f94070e0a0e145e3404baf2a007c0308bd0803f019c00a803d0096007cbca89b910ea20340318c3d00ea026c0b2830500b501d6025801f2f2a019c0b8806f1b525544984879d0f3e122c11182251b12120c87084090372366a031d729003d016e1c28d66803f01bc0da8033003d012e03781b50066012c00fc067003e26e443a891510be203406380771ac9012e1e9807500de0aec0258d03040e30ea025c05b00ce01d43dd807900c601fcb94804a80ff22d461a40798916019a03ac3d3013601bc03a9729187501de00a8385007901d611d8015007a1b44a0387052e520e14615405b857605fc1e9818f078e092c0ff401f803e3682019c03300b5019e03380752f2a02c4039c015007a0e6c039406780ee0f4c05582bd04960f1c03340778162011c037c015073600f2033c06f00ee016c6b680672e5230b2033c0771ae20154033407780de5e546b6807380c200ca037c06f017e35b424681fe80df5e5489e8d7100ce3d8c616406787a635a202bc48d02b100ce02b848d02a601540ac82bd000602ac0bb803280b7015c023848d00e9) (ReplayFast.packedGroup 4 0x23473a4011801e06dc00580170652004200bc2b5002e0a8417d963e802f006c00b82a1006e00a200bc037004e007c0278071002e113400e802705760d8400c82a104d600840294017804e0d8400c8399003a0a8407d80168053503c1394027801e00c400280190855007e00f82a104fd007e00c8ec880370014738801980320d8415580288033007480c8019003600140068e788037006c00c84530892007a00dc26b001a0014163814d004d006600e901900520064229801a805309ac0068005058e05340118027803a0afa011c00d202d006615d82a1006e09b441587d90031007e0028e511d260bf4747401b801a3cac83f82fd089241ba00cc2a10d2e05ec9f6400f801e00341ab8043001e0aec00e826b0626006401a400f8576001413591b1054200741aa83570b86011441888872dca4d9c89c912d0849001e13591e6800b001c00282bb006a00740078019801a0ca2007c26b007d00160028003001e012413582eb0132251c9d1933700325934162836100fa0adc070826f105a23cc127806d0e8241e422690e3215a29e200cc94707fe0a6407682f110920c3200bd26d203219a47f94013836a007a007c00500260e64008801d001e0ca2009c00f0576004c16d803480270014001801d266e005c20e804d054a003c20083ff0032))) (q (ReplayFast.packedGroup 3 0x2c135834305820a04b5186cf00d20b2415d8017001200641d2968f002a243c1548041028a0354414813d067a162435986b71c421eec4274019802e00241358011001e06dc00582c10d9e01a416483130202601453f80190516083c42d933110ea005448a848b005e4d248538389150a03c200cc017001200440078005036e002c13583432d4616f416086cf00d20b24189810105765e5437585210dea1b8c052825f10e2449c00c82d504ce0bd41d190a700b206d41548fab028a083200cc281002a243c18e8025020a120a008c01704d6000c189980500220d8416f805d0556005c001836104d6170c0da82bb000a) (q (ReplayFast.packedGroup 2 0x14135834315021ac4003876d0556008c32885ff21dd002e1358003001a001400596ce801b004400682bb2dca4dfa008c003000a09acb6740038012005c0098002801300241b0826b06260aec15586b8800f0aec00280068013004400781b700160b0400b80090706429c0028428801300440078005036e) (ReplayFast.packedGroup 0 0x11eaa007415d826b001200d480c800b000600b41b082bb001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38978 : (runProg 6 (evenMask 217) (s38978,get4 s38978 0) p38978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h88 h90 h92 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u30 := (R (R (R (R (R Z7517 u24 24) u44 44) u88 88) u94 94) u108 108)
  have u40 := (R (R (R (R (R Z7547 u24 24) u44 44) u88 88) u104 104) u108 108)
  have good : Claims4 f s38978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u1 Z3 1)⟩,⟨Z702,Z4284,Z702,Z702⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5062,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2670 u36 36),Z5744,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z149,Z3633,(R (R Z7844 u44 44) u108 108),Z149⟩,⟨Z917,Z4538,Z917,Z917⟩,⟨(R (R Z2027 u104 104) u111 111),Z5193,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z2841 127),(R (R Z6813 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3830,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1108,Z4756,Z1108,Z1108⟩,⟨(R (R Z2236 u108 108) u111 111),Z5324,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3023 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,⟨(R Z1393 u95 95),Z4888,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),Z5463,(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,⟨Z3220,(R (R Z7307 u24 24) u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3463,(R (R Z7563 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z742 79),Z4328,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1860 100),Z5083,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2706 49),Z5835,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3691,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z970,Z4652,Z970,Z970⟩,⟨Z2112,Z5242,Z2112,Z2112⟩,⟨(R Z2906 u104 104),Z6891,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z349,Z3868,Z349,Z349⟩,⟨(R (R Z1153 u24 24) u31 31),Z4780,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2328,Z5362,Z2328,Z2328⟩,⟨Z3071,(R (R Z7147 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4108,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u92 Z1439 92),Z4917,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2534 113),Z5504,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),Z7375,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R (R Z7743 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u15 Z767 15),Z4448,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z5127,Z1911,Z1911⟩,⟨Z2755,Z5870,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1011 92),Z4704,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2143,Z5265,Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z6942,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3976,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1264 90),Z4802,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2358,Z5400,Z2358,Z2358⟩,⟨(R Z3118 u108 108),Z7196,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4148,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1499 u95 95),Z4948,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2550 49),Z5656,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),Z7417,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,Z7783,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4498,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1975 102),Z5168,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2794,Z6766,Z2794,Z2794⟩⟩,⟨⟨(R Z273 u38 38),Z3771,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1070,Z4734,Z1070,Z1070⟩,⟨Z2181,Z5300,Z2181,Z2181⟩,⟨(R u90 Z2995 90),(R (R Z7029 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4852,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u102 Z2385 102),Z5432,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3166 127),Z7254,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4192,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,Z5007,Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z5728,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R (R Z7499 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R (R Z7545 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z715,Z4296,Z715,Z715⟩,⟨Z1765,Z5068,Z1765,Z1765⟩,⟨(R u100 Z2681 100),Z5748,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z163 u36 36),Z3641,(R (R Z7848 u44 44) u108 108),(R Z163 u36 36)⟩,⟨Z941,Z4548,Z941,Z941⟩,⟨(R u40 Z2039 40),Z5200,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z2850 127),Z6844,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3845,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4764,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2241 u111 111),Z5344,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3036 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z500,Z4072,Z500,Z500⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4897,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2518 49),Z5487,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R (R Z7592 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z748 79),Z4356,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5087,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u49 Z2719 49),Z5842,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z188,Z3703,Z188,Z188⟩,⟨Z986,Z4663,Z986,Z986⟩,⟨Z2119,Z5246,Z2119,Z2119⟩,⟨(R (R Z2910 u88 88) u104 104),Z6902,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z366 40),Z3876,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1171,Z4784,Z1171,Z1171⟩,⟨Z2340,Z5368,Z2340,Z2340⟩,⟨(R Z3093 u28 28),(R (R Z7163 u44 44) u108 108),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z550 79),Z4120,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1453 30),Z4926,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u113 Z2538 113),Z5508,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,Z7393,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z7758,(R u65 Z63 65)⟩,⟨(R u79 Z787 79),Z4458,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1957 102),Z5135,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2776 u38 38),(R (R Z6726 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1023,Z4712,Z1023,Z1023⟩,⟨Z2153,Z5287,Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3986,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1271 90),Z4809,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2367,Z5405,Z2367,Z2367⟩,⟨(R u63 Z3136 63),Z7201,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u92 Z599 92),Z4168,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u30 Z1508 30),Z4955,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2570 113),Z5662,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3296 127),(R (R Z7463 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3601,Z7793,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4508,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1980 40),Z5173,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u102 Z2798 102),Z6780,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨Z1075,Z4739,Z1075,Z1075⟩,⟨Z2187,Z5306,Z2187,Z2187⟩,⟨Z3003,Z7043,Z3003,Z3003⟩⟩,⟨⟨(R Z480 u26 26),Z4034,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1355,Z4856,Z1355,Z1355⟩,⟨(R u102 Z2389 102),Z5443,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u30 Z3186 30),(R (R Z7278 u44 44) u108 108),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u79 Z658 79),Z4238,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5011,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z5732,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R (R Z7525 u24 24) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R (R Z7555 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z721 u94 94),Z4304,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1797 100),Z5072,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2687 100),Z5752,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z167 u36 36),Z3647,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z960,Z4628,Z960,Z960⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5204,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z2860,Z6870,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z3858,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1127 u94 94),Z4769,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2312,Z5350,Z2312,Z2312⟩,⟨(R u127 Z3050 127),Z7128,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4080,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u92 Z1430 92),Z4901,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u113 Z2526 113),Z5491,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R Z7623 u44 44) u108 108),Z35⟩,⟨(R u15 Z759 15),Z4366,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),Z5094,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),Z5847,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z996 u24 24) u28 28),Z4676,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2130,Z5255,Z2130,Z2130⟩,⟨(R u49 Z2921 49),(R (R Z6912 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,Z3882,Z390,Z390⟩,⟨(R (R Z1180 u88 88) u95 95),Z4791,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2345 u111 111),Z5372,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R Z3097 u28 28) u44 44),Z7173,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4127,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1467,Z4934,Z1467,Z1467⟩,⟨(R u49 Z2542 49),Z5604,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R (R Z7762 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u79 Z791 79),Z4468,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1967 102),Z5141,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2781,(R (R Z6743 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z249,Z3758,Z249,Z249⟩,⟨Z1051,Z4720,Z1051,Z1051⟩,⟨(R Z2157 u44 44),Z5291,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2977,(R (R Z6957 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z4000,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,Z4826,Z1287,Z1287⟩,⟨Z2377,Z5409,Z2377,Z2377⟩,⟨(R u127 Z3151 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4176,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u30 Z1515 30),Z4965,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2574 113),Z5690,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3316,(R (R Z7482 u44 44) u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R (R Z7810 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z887,Z4524,Z887,Z887⟩,⟨Z1989,Z5177,Z1989,Z1989⟩,⟨(R u63 Z2808 63),(R (R Z6796 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z285,Z3811,Z285,Z285⟩,⟨Z1083,Z4746,Z1083,Z1083⟩,⟨Z2204,Z5310,Z2204,Z2204⟩,⟨(R u90 Z3007 90),(R (R Z7054 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4040,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1364 u28 28) u31 31),Z4877,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u102 Z2394 102),Z5453,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u30 Z3197 30),Z7287,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z671,Z4250,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5038,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z5736,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,(R (R Z7529 u24 24) u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z731 15),Z4312,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,Z5077,Z1817,Z1817⟩,⟨(R u100 Z2693 100),Z5822,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3665,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z965,Z4638,Z965,Z965⟩,⟨Z2095,Z5215,Z2095,Z2095⟩,⟨(R u40 Z2873 40),Z6880,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3862,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1145,Z4776,Z1145,Z1145⟩,⟨(R Z2318 u47 47),Z5356,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3061 127),Z7136,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4098,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4906,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2530 113),Z5496,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7360,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7735,(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z4426,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),Z5099,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),Z5852,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z218,Z3718,Z218,Z218⟩,⟨(R u92 Z1004 92),Z4688,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2135,Z5261,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3886,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1257 u26 26),Z4797,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2351,Z5395,Z2351,Z2351⟩,⟨Z3108,Z7186,Z3108,Z3108⟩⟩,⟨⟨Z576,Z4140,Z576,Z576⟩,⟨(R (R Z1494 u94 94) u95 95),Z4940,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2546 49),Z5637,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,Z7767,(R u65 Z71 65)⟩,⟨Z810,Z4484,Z810,Z810⟩,⟨(R (R u102 Z1971 102) u104 104),Z5145,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2789 102),Z6762,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3763,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1058,Z4728,Z1058,Z1058⟩,⟨Z2168,Z5296,Z2168,Z2168⟩,⟨(R Z2990 u26 26),(R (R Z6996 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4006,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),Z4838,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2381,Z5414,Z2381,Z2381⟩,⟨(R u127 Z3162 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4184,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u30 (R Z1526 u26 26) 30),Z5001,(R u30 (R Z1526 u26 26) 30),(R u30 (R Z1526 u26 26) 30)⟩,⟨Z2593,Z5707,Z2593,Z2593⟩,⟨Z3320,(R (R Z7495 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3618,(R (R Z7835 u44 44) u108 108),Z139⟩,⟨(R u90 Z905 90),Z4530,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2016,Z5187,Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R (R Z6803 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3817,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u30 Z1093 30),Z4750,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5319,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u90 Z3011 90),(R (R Z7068 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z489,Z4048,Z489,Z489⟩,⟨(R u92 Z1371 92),Z4884,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),Z5459,(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,⟨Z3211,Z7292,Z3211,Z3211⟩⟩,⟨⟨Z689,Z4266,Z689,Z689⟩,⟨(R (R Z1735 u36 36) u38 38),Z5051,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2652,Z5740,Z2652,Z2652⟩,⟨Z3380,(R (R Z7535 u24 24) u88 88),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R (R Z7542 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z706,Z4288,Z706,Z706⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5065,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2671 u36 36),Z5745,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z152,Z3635,(R (R Z7845 u44 44) u108 108),Z152⟩,⟨Z922,Z4540,Z922,Z922⟩,⟨(R (R Z2028 u104 104) u111 111),Z5195,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z2846 127),Z6814,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z294,Z3831,Z294,Z294⟩,⟨Z1109,Z4757,Z1109,Z1109⟩,⟨(R (R Z2237 u108 108) u111 111),Z5325,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3024 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4060,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4891,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2510 49),Z5481,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,(R (R Z7310 u24 24) u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3464,(R (R Z7564 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z743 79),Z4340,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5084,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u49 Z2707 49),Z5836,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3694,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z973,Z4656,Z973,Z973⟩,⟨Z2113,Z5243,Z2113,Z2113⟩,⟨(R Z2907 u88 88),(R (R Z6896 u44 44) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z353,Z3873,Z353,Z353⟩,⟨(R (R Z1154 u24 24) u31 31),Z4781,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2329,Z5365,Z2329,Z2329⟩,⟨Z3073,(R (R Z7158 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z539 79),Z4110,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u92 Z1445 92),Z4920,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2535 113),Z5505,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),Z7376,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,Z7747,(R u1 Z44 1)⟩,⟨(R u15 Z768 15),Z4452,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z5130,Z1923,Z1923⟩,⟨Z2764,Z5872,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1012,Z4706,Z1012,Z1012⟩,⟨Z2144,Z5266,Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z6944,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3978,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1265 90),Z4805,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2360,Z5401,Z2360,Z2360⟩,⟨Z3124,(R (R Z7197 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4158,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u30 Z1502 30),Z4949,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2551 49),Z5659,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),Z7422,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z7786,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4500,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5169,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u102 Z2795 102),Z6776,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z275,Z3773,Z275,Z275⟩,⟨Z1071,Z4735,Z1071,Z1071⟩,⟨(R Z2183 u108 108),Z5302,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z2998 90),(R (R Z7030 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z463,Z4024,Z463,Z463⟩,⟨(R u90 Z1334 90),Z4853,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2386,Z5436,Z2386,Z2386⟩,⟨Z3175,Z7255,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),Z4194,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5008,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z5729,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R (R Z7500 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R u1 Z8 1)⟩,⟨(R Z718 u94 94),Z4298,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1788 u36 36),Z5069,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2683 100),Z5749,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R Z164 u36 36),Z3642,Z7852,(R Z164 u36 36)⟩,⟨Z948,Z4550,Z948,Z948⟩,⟨(R u40 Z2040 40),Z5201,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2852 127),Z6845,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4765,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2295,Z5345,Z2295,Z2295⟩,⟨(R u63 Z3037 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4074,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 Z1426 92),Z4898,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u49 Z2519 49),Z5488,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R Z3228 u94 94),(R (R Z7316 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7595,(R u65 Z31 65)⟩,⟨(R u79 Z751 79),Z4358,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5089,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u113 Z2727 113),Z5843,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3704,Z194,Z194⟩,⟨(R (R Z991 u24 24) u28 28),Z4664,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z2121,Z5247,Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6903 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z371 40),Z3878,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4786,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2342 u111 111),Z5369,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7164 u44 44) u108 108),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4122,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 Z1454 30),Z4930,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u113 Z2539 113),Z5600,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3265 63),Z7396,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3539,(R (R Z7759 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u79 Z788 79),Z4460,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1958 102),Z5136,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2777 u38 38),Z6731,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1025,Z4714,Z1025,Z1025⟩,⟨Z2154,Z5288,Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3988,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,Z4810,Z1273,Z1273⟩,⟨(R Z2373 u38 38),Z5406,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3137 63),(R (R Z7202 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u92 Z603 92),Z4170,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u30 Z1509 30),Z4959,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2571 113),Z5680,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3298 127),Z7467,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,(R (R Z7803 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z864,Z4510,Z864,Z864⟩,⟨(R u40 Z1983 40),Z5174,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u102 Z2799 102),Z6783,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3799,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1076,Z4740,Z1076,Z1076⟩,⟨(R Z2188 u108 108),Z5307,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3004 90),(R (R Z7048 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z481,Z4036,Z481,Z481⟩,⟨Z1361,Z4857,Z1361,Z1361⟩,⟨Z2390,Z5447,Z2390,Z2390⟩,⟨Z3194,(R (R Z7283 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),Z4240,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5029,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z5733,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R (R Z7556 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R Z722 u94 94),Z4306,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1798 100),Z5073,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2689 100),Z5818,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z173,Z3649,Z173,Z173⟩,⟨Z961,Z4632,Z961,Z961⟩,⟨Z2083,Z5205,Z2083,Z2083⟩,⟨(R u40 Z2862 40),(R (R Z6874 u44 44) u108 108),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3859,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4771,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2314,Z5351,Z2314,Z2314⟩,⟨(R u127 Z3051 127),Z7131,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4092,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4902,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2527 113),Z5492,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),Z7324,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R (R Z7625 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z4368,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),Z5095,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z5849,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3710,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z998 92),Z4678,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2131,Z5256,Z2131,Z2131⟩,⟨(R u49 Z2927 49),Z6913,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3883,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1181 u95 95),Z4792,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2347 u111 111),Z5390,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3099,(R (R Z7174 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z562,Z4130,Z562,Z562⟩,⟨Z1490,Z4935,Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z5605,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,Z7763,(R u65 Z68 65)⟩,⟨(R u79 Z792 79),Z4470,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1968 102),Z5142,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2782 102),Z6748,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z258,Z3759,Z258,Z258⟩,⟨Z1052,Z4722,Z1052,Z1052⟩,⟨(R Z2159 u44 44),Z5293,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2979,(R (R Z6958 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),Z4002,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4827,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2378,Z5411,Z2378,Z2378⟩,⟨(R u127 Z3152 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4178,Z618,Z618⟩,⟨(R u30 Z1516 30),Z4984,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2575 113),Z5692,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z7484,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R (R Z7811 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R Z888 u26 26),Z4526,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1990,Z5182,Z1990,Z1990⟩,⟨(R u63 Z2814 63),(R (R Z6800 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3813,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u30 Z1084 30),Z4747,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2209,Z5311,Z2209,Z2209⟩,⟨Z3008,Z7058,Z3008,Z3008⟩⟩,⟨⟨(R Z485 u26 26),Z4042,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1366 u28 28) u31 31),Z4880,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2397,Z5456,Z2397,Z2397⟩,⟨Z3198,Z7288,Z3198,Z3198⟩⟩,⟨⟨Z676,Z4252,Z676,Z676⟩,⟨Z1712,Z5039,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z5737,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,(R (R Z7530 u24 24) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z732 15),Z4318,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1847 100),Z5080,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2695,Z5828,Z2695,Z2695⟩⟩,⟨⟨Z179,Z3668,Z179,Z179⟩,⟨Z966,Z4640,Z966,Z966⟩,⟨Z2107,Z5218,Z2107,Z2107⟩,⟨(R Z2881 u24 24),Z6882,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1148,Z4777,Z1148,Z1148⟩,⟨(R Z2319 u47 47),Z5359,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3062 127),Z7139,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4100,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4909,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2531 113),Z5498,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),Z7361,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R (R Z7736 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z4428,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),Z5100,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),Z5863,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1005 92),Z4692,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2136,Z5262,Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3926,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),Z4798,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2352,Z5396,Z2352,Z2352⟩,⟨(R u92 Z3110 92),Z7187,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z586 u28 28),Z4142,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1495 u94 94) u95 95),Z4941,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2547 49),Z5642,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z87,Z3561,Z7768,Z87⟩,⟨(R u49 (R u1 Z821 1) 49),Z4488,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5146,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2790,Z6763,Z2790,Z2790⟩⟩,⟨⟨(R Z270 u38 38),Z3764,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1063,Z4730,Z1063,Z1063⟩,⟨Z2169,Z5297,Z2169,Z2169⟩,⟨(R Z2991 u26 26),Z7012,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4007,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),Z4845,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2382 102),Z5415,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3163 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z643,Z4186,Z643,Z643⟩,⟨Z1606,Z5004,Z1606,Z1606⟩,⟨Z2594,Z5725,Z2594,Z2594⟩,⟨Z3321,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R (R Z7836 u44 44) u108 108),Z141⟩,⟨(R u90 Z907 90),Z4532,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2022,Z5189,Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R (R Z6804 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,⟨(R u30 Z1094 30),Z4751,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5320,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3012,(R (R Z7077 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u90 Z491 90),Z4050,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 Z1375 92),Z4885,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),Z5460,(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,⟨Z3214,(R (R Z7293 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u30 Z690 30),Z4270,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1736 u36 36),Z5057,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2656,Z5741,Z2656,Z2656⟩,⟨Z3395,(R (R Z7536 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R (R Z7543 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z708,Z4290,Z708,Z708⟩,⟨(R u100 Z1753 100),Z5066,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2678,Z5746,Z2678,Z2678⟩⟩,⟨⟨Z153,Z3637,(R (R Z7846 u44 44) u108 108),Z153⟩,⟨Z924,Z4542,Z924,Z924⟩,⟨(R Z2029 u111 111),Z5196,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2847 127),Z6815,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3832,Z300,Z300⟩,⟨Z1112,Z4760,Z1112,Z1112⟩,⟨(R (R Z2238 u108 108) u111 111),Z5326,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3025 63),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4894,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2511 49),Z5484,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3225 u94 94),(R (R Z7312 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,(R (R Z7565 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z4342,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5085,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u49 Z2712 49),Z5839,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3697,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z974,Z4660,Z974,Z974⟩,⟨Z2115,Z5244,Z2115,Z2115⟩,⟨(R (R Z2908 u88 88) u104 104),Z6897,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z357 40),Z3874,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1167,Z4782,Z1167,Z1167⟩,⟨Z2330,Z5366,Z2330,Z2330⟩,⟨Z3082,Z7159,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z543 79),Z4112,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,Z4921,Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z5506,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3257 127),Z7387,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,(R (R Z7754 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u79 Z785 79),Z4454,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1955 102),Z5131,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2768,(R (R Z6717 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1016 92),Z4708,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2145,Z5267,Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z6945,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3980,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),Z4806,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2361,Z5402,Z2361,Z2361⟩,⟨(R u63 Z3127 63),Z7198,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4160,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u30 Z1503 30),Z4951,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2568 113),Z5660,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R (R Z7789 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4502,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,Z5171,Z1977,Z1977⟩,⟨(R u102 Z2796 102),Z6778,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z276,Z3774,Z276,Z276⟩,⟨Z1072,Z4736,Z1072,Z1072⟩,⟨(R Z2184 u108 108),Z5303,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3001 90),Z7031,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z472,Z4028,Z472,Z472⟩,⟨(R (R u90 Z1339 90) u94 94),Z4854,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2387,Z5439,Z2387,Z2387⟩,⟨Z3177,Z7256,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),Z4206,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5009,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z5730,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,(R (R Z7522 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R (R Z7553 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z719,Z4300,Z719,Z719⟩,⟨(R Z1789 u36 36),Z5070,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2684,Z5750,Z2684,Z2684⟩⟩,⟨⟨(R Z165 u36 36),Z3644,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z949,Z4552,Z949,Z949⟩,⟨(R u40 Z2050 40),Z5202,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2855,Z6846,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3848,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1125 u88 88),Z4767,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2300,Z5348,Z2300,Z2300⟩,⟨(R u127 Z3045 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4076,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 Z1427 92),Z4899,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2524 49),Z5489,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3229 u94 94),(R (R Z7317 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R (R Z7607 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4360,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1871,Z5090,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z5844,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3706,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z992 u24 24) u28 28),Z4668,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2122,Z5251,Z2122,Z2122⟩,⟨Z2912,Z6907,Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),Z3880,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4787,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2343 u111 111),Z5370,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7165 u44 44) u108 108),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4125,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1455 30),Z4932,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2540 113),Z5601,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R (R Z7760 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u79 Z789 79),Z4464,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1959 102),Z5137,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2778 u38 38),(R (R Z6734 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3745,Z244,Z244⟩,⟨Z1046,Z4716,Z1046,Z1046⟩,⟨Z2155,Z5289,Z2155,Z2155⟩,⟨Z2961,(R (R Z6955 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z3990,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z4811,Z1274,Z1274⟩,⟨Z2375,Z5407,Z2375,Z2375⟩,⟨(R u63 Z3139 63),(R (R Z7205 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u92 Z605 92),Z4172,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u30 Z1510 30),Z4962,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2572 113),Z5686,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),Z7475,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3604,Z7804,(R u65 Z118 65)⟩,⟨(R Z885 u26 26),Z4512,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u40 Z1984 40),Z5175,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2801,Z6790,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z283 102),Z3800,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u30 Z1081 30),Z4743,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2189,Z5308,Z2189,Z2189⟩,⟨Z3005,Z7049,Z3005,Z3005⟩⟩,⟨⟨(R Z482 u26 26),Z4038,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1362 u28 28) u31 31),Z4858,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u102 Z2391 102),Z5450,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u30 Z3195 30),(R (R Z7285 u44 44) u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z660 79),Z4242,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5032,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z5734,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3363,(R (R Z7527 u24 24) u88 88),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u65 Z20 65)⟩,⟨(R Z723 u94 94),Z4308,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1799 100),Z5075,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2690 100),Z5819,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u100 Z174 100),Z3661,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z963,Z4634,Z963,Z963⟩,⟨Z2084,Z5206,Z2084,Z2084⟩,⟨(R u40 Z2865 40),(R (R Z6876 u44 44) u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1129,Z4772,Z1129,Z1129⟩,⟨(R Z2316 u47 47),Z5352,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3056 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z507,Z4094,Z507,Z507⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4904,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2528 113),Z5493,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z7356,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R Z7626 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z761 15),Z4422,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),Z5096,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),Z5850,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3715,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z999,Z4680,Z999,Z999⟩,⟨Z2133,Z5257,Z2133,Z2133⟩,⟨(R u49 Z2929 49),Z6916,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3884,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1235,Z4795,Z1235,Z1235⟩,⟨Z2348,Z5393,Z2348,Z2348⟩,⟨(R u92 Z3101 92),Z7180,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,⟨Z1492,Z4936,Z1492,Z1492⟩,⟨(R u49 Z2544 49),Z5634,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,Z7765,(R u65 Z69 65)⟩,⟨(R u79 Z793 79),Z4472,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1969 102),Z5143,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2787 102),(R (R Z6750 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z261,Z3760,Z261,Z261⟩,⟨Z1053,Z4724,Z1053,Z1053⟩,⟨Z2161,Z5294,Z2161,Z2161⟩,⟨(R Z2987 u26 26),(R (R Z6966 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4004,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4832,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u102 Z2379 102),Z5412,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3153 127),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4180,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u30 Z1520 30),Z4991,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2576 113),Z5704,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3318,Z7485,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R (R Z7833 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z889 u26 26),Z4528,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2003 u47 47),Z5183,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u63 Z2815 63),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z287,Z3814,Z287,Z287⟩,⟨(R u30 Z1085 30),Z4748,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5312,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u90 Z3009 90),Z7062,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,⟨(R u92 Z1369 92),Z4881,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2454,Z5457,Z2454,Z2454⟩,⟨Z3208,Z7290,Z3208,Z3208⟩⟩,⟨⟨Z678,Z4254,Z678,Z678⟩,⟨(R (R Z1733 u36 36) u38 38),Z5040,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2645,Z5738,Z2645,Z2645⟩,⟨Z3376,(R (R Z7533 u24 24) u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7561 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z735 15),Z4322,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1848 100),Z5081,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2700,Z5833,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z180 100),Z3684,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z967,Z4644,Z967,Z967⟩,⟨Z2108,Z5220,Z2108,Z2108⟩,⟨Z2886,Z6884,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4778,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2326,Z5360,Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z7144,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4104,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4910,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2532 113),Z5500,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),Z7371,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,Z7739,(R u1 Z41 1)⟩,⟨(R u15 Z765 15),Z4440,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1906 102),Z5101,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2750,Z5865,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3722,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1006,Z4696,Z1006,Z1006⟩,⟨Z2141,Z5263,Z2141,Z2141⟩,⟨(R u113 Z2943 113),Z6936,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3970,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),Z4800,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2354,Z5397,Z2354,Z2354⟩,⟨(R u92 Z3112 92),(R (R Z7188 u24 24) u88 88),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R Z587 u44 44),Z4144,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1496 u94 94) u95 95),Z4944,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2548 49),Z5651,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z7770,Z88⟩,⟨(R u49 (R u1 Z827 1) 49),Z4492,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5147,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2791 102),Z6764,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3765,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1064,Z4732,Z1064,Z1064⟩,⟨Z2170,Z5298,Z2170,Z2170⟩,⟨Z2992,Z7015,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z4008,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z4848,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u102 Z2383 102),Z5416,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3164 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4188,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),Z5005,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2597 49),Z5726,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R (R Z7497 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z146,Z3620,Z7839,Z146⟩,⟨(R u90 Z908 90),Z4534,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5191,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z2837 127),(R (R Z6805 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3826,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1095,Z4752,Z1095,Z1095⟩,⟨Z2229,Z5321,Z2229,Z2229⟩,⟨Z3018,Z7078,Z3018,Z3018⟩⟩,⟨⟨Z492,Z4052,Z492,Z492⟩,⟨(R u92 Z1376 92),Z4886,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2503 u108 108) u111 111),Z5461,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3215,Z7299,Z3215,Z3215⟩⟩,⟨⟨(R u30 Z691 30),Z4272,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1737 u38 38),Z5058,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2658,Z5742,Z2658,Z2658⟩,⟨Z3397,(R (R Z7537 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R (R Z7544 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z712,Z4294,Z712,Z712⟩,⟨(R u102 Z1755 102),Z5067,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u100 Z2679 100),Z5747,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z158,Z3639,(R (R Z7847 u44 44) u108 108),Z158⟩,⟨Z940,Z4544,Z940,Z940⟩,⟨(R u40 Z2038 40),Z5197,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z2849 127),(R (R Z6843 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1121,Z4761,Z1121,Z1121⟩,⟨(R (R Z2240 u108 108) u111 111),Z5341,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3035 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4064,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4895,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2514 49),Z5485,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3226 u94 94),(R (R Z7314 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R (R Z7566 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z747 79),Z4344,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5086,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2717 49),Z5840,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3701,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z980,Z4661,Z980,Z980⟩,⟨Z2116,Z5245,Z2116,Z2116⟩,⟨(R (R Z2909 u88 88) u104 104),Z6901,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z360 40),Z3875,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1168,Z4783,Z1168,Z1168⟩,⟨Z2331,Z5367,Z2331,Z2331⟩,⟨(R Z3092 u44 44),Z7162,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),Z4118,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u30 Z1452 30),Z4925,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2537 113),Z5507,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7390 u44 44) u108 108),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,Z7755,(R u65 Z62 65)⟩,⟨(R u79 Z786 79),Z4456,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1956 102),Z5134,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2774 u38 38),Z6721,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3738,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1019 u88 88),Z4710,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2146,Z5285,Z2146,Z2146⟩,⟨(R u113 Z2955 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3982,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z4808,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2364,Z5403,Z2364,Z2364⟩,⟨(R u63 Z3128 63),Z7200,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u92 Z594 92),Z4164,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u30 Z1504 30),Z4953,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2569 113),Z5661,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3295 127),Z7449,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3598,(R (R Z7790 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4504,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1978 40),Z5172,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2797,(R (R Z6779 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u102 Z277 102),Z3793,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1074,Z4738,Z1074,Z1074⟩,⟨(R Z2186 u108 108),Z5304,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3002,(R (R Z7039 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z474,Z4032,Z474,Z474⟩,⟨Z1341,Z4855,Z1341,Z1341⟩,⟨(R u102 Z2388 102),Z5442,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3182,(R (R Z7267 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z657 79),Z4210,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5010,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z5731,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R (R Z7523 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3437,(R (R Z7554 u24 24) u88 88),(R u1 Z14 1)⟩,⟨(R Z720 u94 94),Z4302,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1796 100),Z5071,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2685 100),Z5751,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z166 u36 36),Z3645,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z950,Z4624,Z950,Z950⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5203,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2859,(R (R Z6858 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4768,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2301,Z5349,Z2301,Z2301⟩,⟨(R u127 Z3049 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,⟨(R u92 Z1428 92),Z4900,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u113 Z2525 113),Z5490,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7609,(R u65 Z34 65)⟩,⟨Z758,Z4362,Z758,Z758⟩,⟨(R Z1892 u38 38),Z5091,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2732 113),Z5846,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3707,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z995 u24 24) u28 28),Z4672,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2125,Z5254,Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6911,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨(R (R Z1179 u88 88) u95 95),Z4788,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2344 u111 111),Z5371,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7169,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4126,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1456 30),Z4933,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2541,Z5603,Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,(R (R Z7761 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z790 79),Z4466,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1960 102),Z5140,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2779 u38 38),Z6738,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1048,Z4718,Z1048,Z1048⟩,⟨Z2156,Z5290,Z2156,Z2156⟩,⟨Z2965,(R (R Z6956 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,Z4812,Z1280,Z1280⟩,⟨(R u102 Z2376 102),Z5408,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3140 63),(R (R Z7206 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u92 Z608 92),Z4174,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u30 Z1514 30),Z4963,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u113 Z2573 113),Z5689,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3300 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7809 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R Z886 u26 26),Z4522,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u40 Z1987 40),Z5176,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2806,(R (R Z6793 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z284,Z3810,Z284,Z284⟩,⟨Z1082,Z4744,Z1082,Z1082⟩,⟨Z2203,Z5309,Z2203,Z2203⟩,⟨(R u90 Z3006 90),Z7051,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4039,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1363 u28 28) u31 31),Z4876,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u102 Z2392 102),Z5451,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u30 Z3196 30),(R (R Z7286 u44 44) u108 108),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨Z669,Z4246,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5033,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z5735,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3366,(R (R Z7528 u24 24) u88 88),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z727 15),Z4310,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1800 100),Z5076,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2692 100),Z5820,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u100 Z176 100),Z3663,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z964,Z4636,Z964,Z964⟩,⟨Z2089,Z5207,Z2089,Z2089⟩,⟨(R u40 Z2871 40),(R (R Z6877 u44 44) u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1141,Z4773,Z1141,Z1141⟩,⟨(R Z2317 u47 47),Z5355,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3057 127),Z7133,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4905,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2529 113),Z5495,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z7627,(R u1 Z38 1)⟩,⟨(R u15 Z762 15),Z4424,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),Z5098,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2743 113),Z5851,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1000,Z4684,Z1000,Z1000⟩,⟨Z2134,Z5260,Z2134,Z2134⟩,⟨(R u49 Z2930 49),Z6917,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3885,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),Z4796,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2349,Z5394,Z2349,Z2349⟩,⟨(R u92 Z3106 92),(R (R Z7183 u44 44) u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z567,Z4138,Z567,Z567⟩,⟨Z1493,Z4937,Z1493,Z1493⟩,⟨(R u49 Z2545 49),Z5635,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,Z7766,(R u65 Z70 65)⟩,⟨(R u79 Z794 79),Z4482,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1970 102),Z5144,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2788,(R (R Z6759 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z268,Z3762,Z268,Z268⟩,⟨Z1057,Z4726,Z1057,Z1057⟩,⟨(R Z2162 u44 44),Z5295,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2989 u26 26),Z6968,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4005,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4837,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2380,Z5413,Z2380,Z2380⟩,⟨(R u127 Z3154 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4182,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 (R Z1525 u26 26) 30),Z4995,(R u30 (R Z1525 u26 26) 30),(R u30 (R Z1525 u26 26) 30)⟩,⟨(R u113 Z2577 113),Z5706,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3319,(R (R Z7491 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R (R Z7834 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u90 Z901 90),Z4529,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2015,Z5186,Z2015,Z2015⟩,⟨(R u63 Z2823 63),(R (R Z6802 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3816,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1086,Z4749,Z1086,Z1086⟩,⟨(R (R Z2211 u44 44) u47 47),Z5316,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u90 Z3010 90),Z7067,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4046,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u92 Z1370 92),Z4882,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2477 u44 44) u47 47),Z5458,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨Z3209,Z7291,Z3209,Z3209⟩⟩,⟨⟨(R u30 Z688 30),Z4262,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5041,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2647,Z5739,Z2647,Z2647⟩,⟨Z3378,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7562 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4326,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u100 Z1854 100),Z5082,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2701 49),Z5834,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3690,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z969,Z4648,Z969,Z969⟩,⟨Z2110,Z5221,Z2110,Z2110⟩,⟨Z2896,(R (R Z6887 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4779,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2327,Z5361,Z2327,Z2327⟩,⟨Z3068,Z7146,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),Z4106,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u92 Z1438 92),Z4914,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2533 113),Z5503,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),Z7373,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,Z7740,(R u1 Z42 1)⟩,⟨(R u15 Z766 15),Z4444,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1907 102),Z5120,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2753,Z5869,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1010 92),Z4700,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2142,Z5264,Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z6940,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z3974,Z406,Z406⟩,⟨(R u90 Z1262 90),Z4801,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2355,Z5399,Z2355,Z2355⟩,⟨(R u92 Z3115 92),Z7192,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4146,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1497 u94 94) u95 95),Z4945,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2549 49),Z5655,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z7413,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R (R Z7782 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4496,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5165,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2793 102),(R (R Z6765 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3769,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1069,Z4733,Z1069,Z1069⟩,⟨Z2179,Z5299,Z2179,Z2179⟩,⟨Z2994,(R (R Z7022 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4851,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2384,Z5417,Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R (R Z7252 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4190,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u95 95),Z5006,(R (R (R Z1656 u88 88) u94 94) u95 95),(R (R (R Z1656 u88 88) u94 94) u95 95)⟩,⟨(R u49 Z2598 49),Z5727,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R (R Z7498 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z147,Z3632,(R (R Z7843 u44 44) u108 108),Z147⟩,⟨Z913,Z4536,Z913,Z913⟩,⟨(R (R Z2025 u104 104) u111 111),Z5192,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z2840 127),Z6810,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3829,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u30 Z1096 30),Z4753,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2230,Z5323,Z2230,Z2230⟩,⟨(R u63 Z3019 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4056,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1377 92),Z4887,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R Z2504 u104 104) u111 111),Z5462,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3217,Z7305,Z3217,Z3217⟩⟩,⟨⟨Z693,Z4282,Z693,Z693⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5061,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2665,Z5743,Z2665,Z2665⟩,⟨Z3412,(R (R Z7538 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38978 ok38978)
