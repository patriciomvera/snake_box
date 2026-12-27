import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s29835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 1098989367538040880) (lf 57349)) (node (lf 86322065875085) (lf 589859) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064422427) (lf 1008898683024703528) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892581) (lf 7453223273088327909388) (lf 1892581) (lf 1892581))) (node (node (lf 22541666230281) (lf 3227987) (lf 9002956971651933814852) (lf 22541666230281)) (node (lf 30239724216359) (lf 6715317483540607893520) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 11677859886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 891794094777827348) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706443) (lf 878297594512916496) (lf 13892706443) (lf 13892706443)) (node (lf 26941055131661) (lf 702645112269930520) (lf 26941055131661) (lf 26941055131661)) (node (lf 102158438002440724053245970) (lf 15033303136) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461525) (lf 9002758795676143108132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838675991) (lf 107213658587176) (lf 5838675991) (lf 5838675991)) (node (lf 1089973376418857106) (lf 8264925057125391384604) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278171) (lf 8117315064743311228936) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609204256988) (lf 828753594659766310) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1597575) (lf 3162411) (lf 8707746006181656166450) (lf 1597575)) (node (lf 221199) (lf 917539) (lf 221199) (lf 221199)) (node (lf 33539064438813) (lf 9150404810258172526636) (lf 33539064438813) (lf 33539064438813)) (node (lf 893029) (lf 8707628891700623392780) (lf 893029) (lf 893029))) (node (node (lf 756688309946753158) (lf 3490145) (lf 9003074068540780544074) (lf 756688309946753158)) (node (lf 8486322024707295297670) (lf 6862963493724590800912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 123157516910646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788191944845590572) (lf 7453313349478921994260) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 82209907429036952849072140) (lf 878287699444989976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 59927477723149) (lf 774702706307989528) (lf 59927477723149) (lf 59927477723149)) (node (lf 46734814781461) (lf 1098976173398679602) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 1062939679261065252) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598996) (lf 837764099630121004) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7852204069) (lf 116558702215196) (lf 7852204069) (lf 7852204069)) (node (lf 68725718605909) (lf 1062924286098276360) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067577) (lf 9002893904764476096550) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 9002920936257845018680) (lf 4630683653)) (node (lf 2214797329) (lf 1135023667417153620) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 1098955282677465100) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 31339370061833) (lf 8264961079325340647440) (lf 31339370061833) (lf 31339370061833)) (node (lf 113813078204559) (lf 9298167921729048674362) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 8117450179329202356244) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 89620399128600) (lf 5570207763) (lf 5570207763)) (node (lf 96218744414351) (lf 9150404799263056248856) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832803989) (lf 666607514862911496) (lf 14832803989) (lf 14832803989)) (node (lf 8389615707) (lf 891802890870947876) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805780617) (lf 107214061240366) (lf 10805780617) (lf 10805780617)) (node (lf 101717107957927) (lf 7600833269868454576168) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218653) (lf 8117450172732132589576) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 936842186350624810) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 1062963868517138492) (lf 2617368583)) (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 125357547602052) (lf 1116987273641852972) (lf 125357547602052) (lf 125357547602052)) (node (lf 7583899689) (lf 7674584206371291693076) (lf 7583899689) (lf 7583899689))) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 123154966773776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 1117015860944044104) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 8707800032884510294036) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893637) (lf 13087506460) (lf 1677893637) (lf 1677893637)) (node (lf 62125695639569) (lf 1008889886931681304) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430150809) (lf 7231862342004387381256) (lf 14430150809) (lf 14430150809)) (node (lf 68727329366077) (lf 8117477209723059650596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 1116999922186387510) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136281) (lf 837761897184313384) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695248) (lf 6272559594774731063308) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440913) (lf 107756703416368) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 90119) (lf 3490079) (lf 1098992666072973360) (lf 90119)) (node (lf 121506840682645) (lf 119859854393416) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550600218) (lf 783720897994670124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 8707601870102859120652) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 9002920943954426413126) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 702640714223419408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416071) (lf 9150593962542034059310) (lf 5436416071) (lf 5436416071)) (node (lf 16040943787) (lf 990873288056373268) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842263877932630150) (lf 13087408144) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 59926403964965) (lf 756688305114120216) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092925651) (lf 16912449648) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513980628) (lf 7231889378995314442276) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282175639) (lf 954870334661230632) (lf 12282175639) (lf 12282175639)) (node (lf 3825623061) (lf 100066027552796) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139083) (lf 7231889363602151653384) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 945847186716229670) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335443) (lf 3506479) (lf 8117504239017405317170) (lf 1335443)) (node (lf 1319067) (lf 16644595832) (lf 1319067) (lf 1319067)) (node (lf 8389107757) (lf 8264979109117012951084) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 990868890009862156) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3195235) (lf 9003002014245277368400) (lf 2885787659)) (node (lf 2751782949) (lf 7822194185559232315408) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 1008906379606097974) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 9002839851673342902292) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114908697059465) (lf 878301993096364056) (lf 114908697059465) (lf 114908697059465)) (node (lf 130303739076749) (lf 6862972505321892069400) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327672045589) (lf 6051162634893771505672) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131065) (lf 7231925407792333471780) (lf 8121131065) (lf 8121131065))) (node (node (lf 84122774184073) (lf 13087637548) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852236821) (lf 136349911810076) (lf 7852236821) (lf 7852236821)) (node (lf 53332555767837) (lf 828737102253850632) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034785) (lf 8707800042780114944038) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 9003002001051137835064) (lf 11074084997)) (node (lf 10805813393) (lf 1135024766928781398) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 8265069181109560524844) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8707754992490189996044) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716168335525) (lf 102264245534736) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125265038) (lf 14630469704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194641) (lf 7674737328758622568468) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 1116999920173121560) (lf 10403094675) (lf 10403094675)) (node (lf 130853629149350) (lf 10201137176) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470204565) (lf 7231790284410349322248) (lf 134704470204565) (lf 134704470204565)) (node (lf 114248065300118170422165562) (lf 990882084149493796) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1269787) (lf 837769597188259894) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 774711502401011752) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 8707754990291166740488) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3350935) (lf 8707746001783609655338) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 1098999263142838332) (lf 10134560903)) (node (lf 1351717) (lf 6420151563962208682000) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 100067235512366) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196221107966115880) (lf 9002749779680795328532) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 774704907479523466) (lf 3416479) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129204361732267) (lf 927820695592353808) (lf 129204361732267) (lf 129204361732267)) (node (lf 15034097870) (lf 1135043453861691464) (lf 15034097870) (lf 15034097870)) (node (lf 2007157) (lf 9002956945263654748180) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 1008913529384468508) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795094032) (lf 1134990677303492632) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711950549) (lf 7748371176069194350600) (lf 16711950549) (lf 16711950549)) (node (lf 114852675792889672658288700) (lf 8117504231320823922724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025421) (lf 13087752250) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416639145) (lf 92366493515816) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450596896) (lf 7674512144379207122956) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326229) (lf 120952453562416) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1062970465587003440) (lf 1106053)) (node (lf 8117288054694580748428) (lf 138551552344136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102816283967642) (lf 9297942734051098345516) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892515) (lf 747674507984289804) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 3490139) (lf 9002947965552190685254) (lf 92918464454791)) (node (lf 100616656707719) (lf 756683907067609104) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 102266795671606) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 7231925398996240449556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 981891930814890000) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941055082509) (lf 6715389545532692463640) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929206034056162730178) (lf 1117015860944175200) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 828752495148138532) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 92369916395560) (lf 12282159239) (lf 12282159239)) (node (lf 7852236851) (lf 102265050841116) (lf 7852236851) (lf 7852236851)) (node (lf 8191345281055680184474) (lf 801715503818473480) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 7674647266661679644710) (lf 2105583) (lf 2105583)))) (node (node (node (lf 872488965) (lf 3309873) (lf 9003074055346641010738) (lf 872488965)) (node (lf 1269911) (lf 1008919579315667022) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 927836086473392172) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 9002812825677532119052) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3342691) (lf 9003074078436385194076) (lf 9597722763)) (node (lf 3825541159) (lf 9297933711458680799248) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 1008908577555415098) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598572) (lf 936830091722719252) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114909770817673) (lf 13087473688) (lf 114909770817673) (lf 114909770817673)) (node (lf 129753983303820) (lf 8043564126041450856472) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916741) (lf 630578718649188360) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554745) (lf 8707664933691781955620) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10268893321) (lf 1008900885470511148) (lf 10268893321) (lf 10268893321)) (node (lf 11363716799950965997588) (lf 1116978477548830748) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12839492372788973043740) (lf 891787497708158984) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105597) (lf 936842186350526506) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 990899676335603772) (lf 13221601413)) (node (lf 1319065) (lf 1117015865977405536) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 9150539918246993887276) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 9003001976861882023948) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997285959254020) (lf 3309941) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 828755251310133384) (lf 9664266256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434569) (lf 16912449608) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991998988336) (lf 9002902902068126203924) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161207443) (lf 878294296783290396) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365777) (lf 119856968712216) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104422856248573974) (lf 8117233999950018412552) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 7674728330355460833316) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 927848737836482614) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1107986675685277846) (lf 95668786282536) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778331) (lf 8117504215927661133832) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 97860561813552) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 8117459212916736180292) (lf 13355835527)) (node (lf 125905692598437) (lf 83572547584016) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 102266258800686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 7748380189865518874644) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154255887) (lf 3359103) (lf 3154255887) (lf 3154255887)) (node (lf 6862972516324592599178) (lf 9298167898639304491024) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329751184) (lf 123159530176596) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121131093) (lf 747687701318516772) (lf 8121131093) (lf 8121131093))) (node (node (lf 702645114753925252) (lf 1116999920441557020) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691405331) (lf 756690506821730332) (lf 3691405331) (lf 3691405331)) (node (lf 136354475983060) (lf 6272640657369000624136) (lf 136354475983060) (lf 136354475983060)) (node (lf 139105067180253) (lf 8707809048879858073636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 981891933633462330) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614297257) (lf 119858042454056) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101206689) (lf 9002677717688710758412) (lf 15101206689) (lf 15101206689)) (node (lf 3473689) (lf 936856480001851440) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 9002839868166017318962) (lf 1597573)) (node (lf 990879889489035404) (lf 14362894422) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126002723126591642) (lf 7600878308063751618604) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990851) (lf 765688906493804556) (lf 1990851) (lf 1990851))) (node (node (lf 6198790635083801870468) (lf 3375457) (lf 9003074066341757288518) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 9150341744470226436112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519692063694914) (lf 100063074910262) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 7748434233061047418900) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44532435656717) (lf 1116982327450206224) (lf 44532435656717) (lf 44532435656717)) (node (lf 59926672416781) (lf 7600833261072361553944) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995625029) (lf 909808494965243924) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 909817289648767012) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 1134999476013858856) (lf 1253401) (lf 1253401)) (node (lf 4094107685) (lf 10469572636) (lf 4094107685) (lf 4094107685)) (node (lf 1810525) (lf 891787497708060680) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 936839987327369254) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 7305793459875714990136) (lf 1409392645)) (node (lf 1318945) (lf 963886881576763476) (lf 1318945) (lf 1318945)) (node (lf 17181376672) (lf 1116987273641525292) (lf 17181376672) (lf 17181376672)) (node (lf 15906676901) (lf 891789696731414540) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 3288670245) (lf 9150368766067990708240) (lf 3288670245) (lf 3288670245)) (node (lf 114912858300559) (lf 136351925076026) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 1098959680723976212) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233928) (lf 963877532842246168) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 26941189316623) (lf 9297942723055982067736) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785941) (lf 8117197971152999383048) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114361) (lf 8117396144929766834212) (lf 16712114361) (lf 16712114361))) (node (node (lf 101715094446217) (lf 1116987276527599660) (lf 101715094446217) (lf 101715094446217)) (node (lf 93694038668630720082395158) (lf 6715389554328785485864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766869) (lf 1098953083654209544) (lf 139103053766869) (lf 139103053766869)) (node (lf 3187075) (lf 828755793951522858) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1062958370958917692) (lf 1105927)) (node (lf 303139) (lf 136352529055856) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 9150566939844758159404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584129065) (lf 738671706776043540) (lf 7584129065) (lf 7584129065))) (node (node (lf 95118293049483) (lf 3449251) (lf 95118293049483) (lf 95118293049483)) (node (lf 101166412497032) (lf 1116971880478736400) (lf 101166412497032) (lf 101166412497032)) (node (lf 62127843434513) (lf 1117009263874179144) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 8707773011286746021908) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 138548666662936) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430036119) (lf 738665108900970504) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 8707755005684329529380) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 1008913531129298998) (lf 14698127515) (lf 14698127515)) (node (lf 3825655849) (lf 100066832859176) (lf 3825655849) (lf 3825655849)) (node (lf 1827035) (lf 9002956938666584981512) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 1098976173398310960) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 8117504248913009967172) (lf 7305658333200028598407)) (node (lf 8412490009117514285188) (lf 9297843639466133225488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575865442498) (lf 1008901980485648430) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960491) (lf 801722100888240148) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956871) (lf 878287698908119056) (lf 9731956871) (lf 9731956871)) (node (lf 8633913991695749628042) (lf 6346382606463792283672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033483997203) (lf 14362214486) (lf 50033483997203) (lf 50033483997203)) (node (lf 136905641320661) (lf 7453232293481722200100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954848892909928580) (lf 878301994170105896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 133603213598867) (lf 8264916049926136627228) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354475983000) (lf 747672308961034248) (lf 136354475983000) (lf 136354475983000)) (node (lf 1153060609606975724) (lf 9003074047650059616292) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127537679366701088780) (lf 1116994973108994106) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16711622809) (lf 138549740404776) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 6789140486433576091660) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 936857579513495600) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 945870276460675120) (lf 90117)) (node (lf 121506572230805) (lf 1597512) (lf 121506572230805) (lf 121506572230805)) (node (lf 94902964506261946789871642) (lf 1116985074618597416) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 7674584201973245181964) (lf 1925349) (lf 1925349))) (node (node (lf 40133852274697) (lf 3277139) (lf 9003002007648207601732) (lf 40133852274697)) (node (lf 88859811120685952419553314) (lf 6862891436130552741904) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120453701) (lf 136351119769646) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 909808493555744788) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 11745222791) (lf 11745222791)) (node (lf 59926672416811) (lf 9297861658262689251352) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438020455122562727954) (lf 136354475212896) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 765702099828031524) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 11275624488) (lf 5838921751) (lf 5838921751)) (node (lf 8929061901273685835922) (lf 783712104586002460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072629275) (lf 8707610875103090622472) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056863) (lf 91263492030502) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3244331) (lf 9002893911361545863218) (lf 1204363)) (node (lf 188431) (lf 1335408) (lf 188431) (lf 188431)) (node (lf 68723570860077) (lf 9297978762848117375020) (lf 68723570860077) (lf 68723570860077)) (node (lf 958565) (lf 801717702841729036) (lf 958565) (lf 958565))) (node (node (lf 756688309946753156) (lf 3514795) (lf 8117513262709334491216) (lf 756688309946753156)) (node (lf 1384489) (lf 774698305577123856) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 12214730806) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314358828) (lf 7674674278363839266836) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 82209907429036952849072136) (lf 878294296514854936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 95119232770189) (lf 9150359763266782461976) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135158293) (lf 1099000918181838922) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 1098968476816900132) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 878304193461829676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7852204053) (lf 119857237147676) (lf 7852204053) (lf 7852204053)) (node (lf 51133398294557) (lf 1098953083654111240) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067569) (lf 7674737338654227218470) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 8117504242315940200504) (lf 4630814725)) (node (lf 6509830169) (lf 981902379597906006) (lf 6509830169) (lf 6509830169)) (node (lf 581699) (lf 11543642156) (lf 581699) (lf 581699)) (node (lf 843847) (lf 7305793435686459179020) (lf 843847) (lf 843847))) (node (node (lf 15944059559947) (lf 3342701) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825606697) (lf 819734304535265296) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125297862) (lf 9298276008120105762874) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 8707745989688981749780) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 83570400452632) (lf 5570224147) (lf 5570224147)) (node (lf 131403384971431) (lf 102264782405656) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416773) (lf 6567707497755597504520) (lf 16443416773) (lf 16443416773)) (node (lf 8389615675) (lf 909817289648865316) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416458905) (lf 11678277678) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957911) (lf 7822194198753371848744) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053717661) (lf 8707745983091911983112) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293443) (lf 1062942977796046890) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 1098992666072973372) (lf 2617434119)) (node (lf 1368227) (lf 5756068777307456864272) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1135001672419770412) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8120770601) (lf 7748371182666264117268) (lf 8120770601) (lf 8120770601))) (node (node (lf 6346382602072256233604) (lf 3244411) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532266470469812234) (lf 9664593936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396716465226540187664) (lf 1135030259721961544) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16846315699) (lf 9002947938064399990804) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704458261) (lf 927848736091652124) (lf 5704458261) (lf 5704458261)) (node (lf 11215841098488869093392) (lf 9150593950447406153752) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950551) (lf 7305649318299359805448) (lf 16711950551) (lf 16711950551)) (node (lf 68727329235005) (lf 8707773020082839044132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 14698373275) (lf 14698373275)) (node (lf 3825541145) (lf 11274879016) (lf 3825541145) (lf 3825541145)) (node (lf 12986944728738600452128) (lf 666609713886167052) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457297) (lf 108856349261872) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3522847) (lf 990907372917112880) (lf 155655)) (node (lf 121506840682637) (lf 123158389325896) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816351084699) (lf 95669054717996) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 9002749775282748817420) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 7748569368537659473990) (lf 79791760605869319544422404)) (node (lf 100617059377319) (lf 9150287701274697891856) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 9298167915131978907694) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250187) (lf 1062930883168043028) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 927848735286345744) (lf 1187857) (lf 1187857)) (node (lf 59927477723179) (lf 92369177608216) (lf 59927477723179) (lf 59927477723179)) (node (lf 118211795902611) (lf 138555109113976) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982748884) (lf 7674611236765148987428) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14429659287) (lf 963877533915988008) (lf 14429659287) (lf 14429659287)) (node (lf 7852204083) (lf 819740901605031964) (lf 7852204083) (lf 7852204083)) (node (lf 121510733373595) (lf 7305676339897124077576) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 1062940778772693030) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597587) (lf 3178801) (lf 9002947954557074407474) (lf 1597587)) (node (lf 1319063) (lf 16913031292) (lf 1319063) (lf 1319063)) (node (lf 8389107741) (lf 837764096207568940) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 1062926485121531916) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3228003) (lf 9003074071839315427408) (lf 5033271307)) (node (lf 31339370061863) (lf 8264916043329066860560) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523139655) (lf 1116992771199991862) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135037413930598572) (lf 882786895388966932) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88520417976457) (lf 878304192119652376) (lf 88520417976457) (lf 88520417976457)) (node (lf 95119165653132) (lf 783709902878392344) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327135043605) (lf 6124949611188743929864) (lf 64327135043605) (lf 64327135043605)) (node (lf 8658034745) (lf 7305712384087305895972) (lf 8658034745) (lf 8658034745))) (node (node (lf 101715094462613) (lf 927848737165393964) (lf 101715094462613) (lf 101715094462613)) (node (lf 7852040213) (lf 138548935098396) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057693) (lf 7674674271766769500168) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 9002956955159259398182) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 9003074058645175894072) (lf 13221568645)) (node (lf 1319069) (lf 119857707090010) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 9150512896649229615148) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 8117504218126684389388) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887580933094851559428) (lf 3506545) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92919941079177) (lf 8264979093723850162192) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 15033172040) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194609) (lf 7748524305053594992660) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013707411) (lf 1134996726496591896) (lf 12013707411) (lf 12013707411)) (node (lf 130853629149326) (lf 83570400493592) (lf 130853629149326) (lf 130853629149326)) (node (lf 9003002017000365523092) (lf 7305577260705321746440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 1062939679261163556) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 878304194132918326) (lf 3959660571) (lf 3959660571)) (node (lf 135801968418983) (lf 9150359772062875484200) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135028616763703452) (lf 9002902895471056437256) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178761) (lf 7674737340853250474026) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 1099008059235991612) (lf 11208302727)) (node (lf 3020234789) (lf 6715299469142098378768) (lf 3020234789) (lf 3020234789)) (node (lf 56630151028807) (lf 8264961095818015064110) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605658472488) (lf 747678905225494548) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 774704907278172292) (lf 3441021) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102815948431499) (lf 9150512881256066826256) (lf 102815948431499) (lf 102815948431499)) (node (lf 123159329751184) (lf 123159127523406) (lf 123159329751184) (lf 123159329751184)) (node (lf 8389566579) (lf 9003001981259928535060) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108525670547) (lf 89620667564060) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914660876304) (lf 6346436651858344083484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101239449) (lf 8117306057544056471560) (lf 15101239449) (lf 15101239449)) (node (lf 114852675792889672121417788) (lf 8707800041680603316260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 927848738104918074) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416639129) (lf 1134999473396187176) (lf 12416639129) (lf 12416639129)) (node (lf 15101305041) (lf 7748299120674179547148) (lf 15101305041) (lf 15101305041)) (node (lf 3375385) (lf 129749620326448) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1098999263142838320) (lf 1138821)) (node (lf 990879889489084564) (lf 13826023502) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 137451504287914) (lf 6863008545114027376684) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990891) (lf 8707610877302113878028) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3277149) (lf 8117513257211776352326) (lf 84122371432581)) (node (lf 127005875314855) (lf 92368640737296) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899512329) (lf 837769593765707830) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 7305712375291212873748) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398543) (lf 1008913528579162128) (lf 44533509398543) (lf 44533509398543)) (node (lf 59926672416805) (lf 6862963498122637312024) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929188018558074372242) (lf 1135030259722092640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 90163980402724) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 107213658914856) (lf 14429642887) (lf 14429642887)) (node (lf 3422855189) (lf 8264979100320919928860) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029675162) (lf 828737101985349640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 8707664934791293583398) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409359877) (lf 3326257) (lf 990893079265771576) (lf 1409359877)) (node (lf 1269903) (lf 113262784806990) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 981879282807144492) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 828739301277106188) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3178857) (lf 10403029131) (lf 10403029131)) (node (lf 2751782921) (lf 783705504831881232) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 1135009369000837178) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371768492) (lf 945837291111677972) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 720655664502898824) (lf 927848735823216664) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 129753983254668) (lf 8264925054926368129048) (lf 129753983254668) (lf 129753983254668)) (node (lf 16443416787) (lf 7231754255613330292744) (lf 16443416787) (lf 16443416787)) (node (lf 16712130745) (lf 9002812838871671652388) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393367) (lf 1008913530458210348) (lf 12416393367) (lf 12416393367)) (node (lf 1499191) (lf 1134992876326748188) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441811996) (lf 936823494652952584) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105593) (lf 1062942977795948586) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 1062957271447273532) (lf 11074183301)) (node (lf 1319057) (lf 1135030262339436640) (lf 1319057) (lf 1319057)) (node (lf 11953940565910847266882) (lf 8265105209906579554348) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720617126) (lf 9003074034455920082956) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9887652997286160605188) (lf 3252619) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 101166412513444) (lf 927820693310603280) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535523123217) (lf 113257214492744) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 7674755343157132083220) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 774708756574732316) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 123155503644696) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134471) (lf 9002677715489687502856) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 8707745998485074772004) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 954870335600754742) (lf 10537361555) (lf 10537361555)) (node (lf 1107986675685179542) (lf 8264925063722461151272) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778327) (lf 8707800026287440527368) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 882803388063301680) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 8707755023276515573828) (lf 11208417415)) (node (lf 125905424130181) (lf 8264825971336519286800) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 8264979110216524578862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255283307) (lf 9002758786880050085908) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301739535) (lf 3383707) (lf 5301739535) (lf 5301739535)) (node (lf 8633913991695816810658) (lf 1116971880479064080) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15034097808) (lf 14227996756) (lf 15034097808) (lf 15034097808)) (node (lf 8389566549) (lf 6789149506826970382372) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822122132367603810436) (lf 1135014318951071772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7717969971) (lf 6715389547731715719196) (lf 7717969971) (lf 7717969971)) (node (lf 123159665344664) (lf 747672308155727880) (lf 123159665344664) (lf 123159665344664)) (node (lf 141304224719085) (lf 9002956954059747770404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 1008913531397734458) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614297241) (lf 123156577386536) (lf 136901614297241) (lf 136901614297241)) (node (lf 9445746397716005126304) (lf 6125057699778824273932) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490073) (lf 945863679390810160) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 936846584397135922) (lf 1138823)) (node (lf 270359) (lf 14630469667) (lf 270359) (lf 270359)) (node (lf 4094124077) (lf 7896026213243641315372) (lf 4094124077) (lf 4094124077)) (node (lf 1990819) (lf 7231889365801174908940) (lf 1990819) (lf 1990819))) (node (node (lf 684626317392527492) (lf 3408225) (lf 9002947967751213940810) (lf 684626317392527492)) (node (lf 8486322024707362447522) (lf 9297915697060171284496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328513094792527882) (lf 1135007169977581622) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 110016824881924623630630956) (lf 8117369114535909539860) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 44533509398541) (lf 1116999919636250640) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538124849165) (lf 7895981166252251250712) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045651) (lf 1004413777510744084) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 936838887815643172) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 1135014319756378152) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094107669) (lf 1116978477548503068) (lf 4094107669) (lf 4094107669)) (node (lf 53332555817045) (lf 936823494652854280) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 1062940778772791334) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 7674728341350577111096) (lf 2483134469)) (node (lf 2214830105) (lf 1008922877850550356) (lf 2214830105) (lf 2214830105)) (node (lf 2097312) (lf 1135001672419442732) (lf 2097312) (lf 2097312)) (node (lf 16443547845) (lf 909804095509331980) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 31338833158153) (lf 9297942718657935556624) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967751) (lf 138550948364346) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 7305793440084505690132) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155217544) (lf 981891931351760920) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470319253) (lf 8707493781512778776584) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249018041) (lf 8707691955289546227748) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268876937) (lf 1116999921515298860) (lf 10268876937) (lf 10268876937)) (node (lf 93696104730989123407855654) (lf 6862963506918730334248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733455517) (lf 7305793433487435923464) (lf 121510733455517) (lf 121510733455517)) (node (lf 3195139) (lf 882798990016872490) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1098987168514752572) (lf 1006706695)) (node (lf 319523) (lf 138549404860528) (lf 319523) (lf 319523)) (node (lf 125908377182341) (lf 1008900882047959084) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121000009) (lf 7231862348601457147924) (lf 8121000009) (lf 8121000009))) (node (node (lf 86321394720901) (lf 3506553) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 113259361976336) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 1135023662652096584) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846332147) (lf 9002920916466635718676) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 837759151358033948) (lf 1220629) (lf 1220629)) (node (lf 26941055115281) (lf 927825093638864920) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798001593970114710) (lf 6567779555349635563528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 9002902910864219226148) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 100066497790006) (lf 12550627475) (lf 12550627475)) (node (lf 3825655833) (lf 9150404808059149271080) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 9003001974662858768392) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 101159096746032) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3293521) (lf 8707800059272789360708) (lf 1122313)) (node (lf 1026913085091496068) (lf 6198808649475800924176) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 963883583311200390) (lf 95665028399150) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255266891) (lf 828743699055116308) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745239183) (lf 878294295977984016) (lf 11745239183) (lf 11745239183)) (node (lf 1417261) (lf 6420169582758764707864) (lf 1417261) (lf 1417261)) (node (lf 63228026183699) (lf 123159932829786) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104664576213) (lf 7674593222366639472676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954848893111279748) (lf 837761900606865448) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 837769598262853778) (lf 774704905331245084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354475966616) (lf 7231871349203642138632) (lf 136354475966616) (lf 136354475966616)) (node (lf 1153060609606975708) (lf 765703200144965670) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 1116999922454822970) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1116994424628641944) (lf 927833889731887144) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 942183) (lf 738667308729532428) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 1062958370958917680) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 990906273405468720) (lf 286725)) (node (lf 121506572230797) (lf 116561319460936) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665770) (lf 1134999473396514856) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 7748371178268217606156) (lf 1990885) (lf 1990885))) (node (node (lf 40134926082057) (lf 3342675) (lf 9003074065242245660740) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 85771570872336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 138550143057966) (lf 4899528773) (lf 4899528773)) (node (lf 15906726059) (lf 936830091722620948) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 13892706439) (lf 13892706439)) (node (lf 33538124898341) (lf 6346436649659320827928) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020456222074355730) (lf 138553498501216) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863572) (lf 6789167521225479897124) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10268893331) (lf 13087604776) (lf 10268893331) (lf 10268893331)) (node (lf 4094107699) (lf 9150368772665060474908) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825608357357895706) (lf 9002758780282980319240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 882796790993518630) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3326251) (lf 9002902918560800620594) (lf 1335435)) (node (lf 516119) (lf 917571) (lf 516119) (lf 516119)) (node (lf 68723570860061) (lf 837764093523214380) (lf 68723570860061) (lf 68723570860061)) (node (lf 827461) (lf 76969840869388) (lf 827461) (lf 827461))) (node (node (lf 1138699) (lf 3539297) (lf 8707809073069113884752) (lf 1138699)) (node (lf 26940786663461) (lf 94567664025616) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 136351656640566) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104127639725) (lf 7748461254658811691028) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724190736521) (lf 774708756306296856) (lf 79724190736521) (lf 79724190736521)) (node (lf 130303739125925) (lf 9297933715856727310360) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327672045637) (lf 1099008066416705644) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147509) (lf 6789203550022498926628) (lf 8121147509) (lf 8121147509))) (node (node (lf 10330428900450345598984) (lf 94568939323436) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4093943829) (lf 123155772080156) (lf 4093943829) (lf 4093943829)) (node (lf 68725718605853) (lf 801715504489578504) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 9002902911963730853926) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9002947957855609290808) (lf 9463472261)) (node (lf 6509830161) (lf 1008923977362178134) (lf 6509830161) (lf 6509830161)) (node (lf 614467) (lf 136350985551916) (lf 614467) (lf 614467)) (node (lf 843815) (lf 7674728317161321299980) (lf 843815) (lf 843815))) (node (node (lf 24740152582149) (lf 3285391) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288670217) (lf 9150404794865009737744) (lf 3288670217) (lf 3288670217)) (node (lf 8191291231262545068174) (lf 13825065032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 9002893894868871446548) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 107212585173016) (lf 5570453523) (lf 5570453523)) (node (lf 131403384971407) (lf 8264979098121896673304) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295802005) (lf 6789068426640514777096) (lf 14295802005) (lf 14295802005)) (node (lf 8255266875) (lf 936838887815741476) (lf 8255266875) (lf 8255266875))) (node (node (lf 12416393353) (lf 954870335063883822) (lf 12416393353) (lf 12416393353)) (node (lf 135802102669491) (lf 7895981175048344272936) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520916) (lf 9002893888271801679880) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3318163) (lf 7305793452179133595690) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 1062964968028782652) (lf 4765048839)) (node (lf 1400995) (lf 6198790635077291409424) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 9298276000423524368428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605658701864) (lf 8117306064141126238228) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 702640716170477700) (lf 3375485) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816082665643) (lf 136349106503696) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396716473473078771728) (lf 136347495825480) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16309182643) (lf 8117513229723985657876) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704491029) (lf 954870333855924252) (lf 5704491029) (lf 5704491029)) (node (lf 11216124826914795126824) (lf 9298167903037351002136) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15101255833) (lf 7453223270889304653832) (lf 15101255833) (lf 15101255833)) (node (lf 68726792364093) (lf 9002920925262728740900) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 954855485617012776) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450695200) (lf 666609714691473420) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 114354578489392) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 1062964968028782640) (lf 155659)) (node (lf 121506572181645) (lf 13087146056) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109979) (lf 783720900679024684) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 6272640659568023879692) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209028) (lf 3473751) (lf 8117504250012521594950) (lf 79791760605869320014209028)) (node (lf 96218610196615) (lf 6346436645261274316816) (lf 96218610196615) (lf 96218610196615)) (node (lf 4899528713) (lf 1116988373153480750) (lf 4899528713) (lf 4899528713)) (node (lf 16846250155) (lf 1098959680723877908) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175854093) (lf 954870333050617872) (lf 26939175854093) (lf 26939175854093)) (node (lf 59926403964941) (lf 756688307798474776) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 1117005965339525198) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 8707628904894762926116) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 981891932425502760) (lf 12282159251) (lf 12282159251)) (node (lf 4094058533) (lf 9297978754052024352796) (lf 4094058533) (lf 4094058533)) (node (lf 120410684874907) (lf 7674611221371986198536) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 1098969576328527910) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 9002956961756329164850) (lf 7158066364012550996100)) (node (lf 1319055) (lf 954876383787122766) (lf 1319055) (lf 1319055)) (node (lf 68723570745373) (lf 9150422824656682041388) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 1098955282677366796) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033385995) (lf 3260771) (lf 9003002015344788996178) (lf 5033385995)) (node (lf 3288670247) (lf 774698308261478416) (lf 3288670247) (lf 3288670247)) (node (lf 61028197556295) (lf 1135007169977909302) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307833233580) (lf 891794094777925652) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697043081) (lf 107212584845336) (lf 114908697043081) (lf 114908697043081)) (node (lf 129753983303844) (lf 95667712540696) (lf 129753983303844) (lf 129753983303844)) (node (lf 12544308438262509879316) (lf 6272523563778688778248) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 7453286336677250744356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893333) (lf 963877534184423468) (lf 10268893333) (lf 10268893333)) (node (lf 11363464596172407341076) (lf 1008892085954936860) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 68725718556701) (lf 8117396129536604045320) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 9003074048749571244070) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 891820483057057852) (lf 10000375941)) (node (lf 15100813469) (lf 1135026965952036954) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 8707800028486463782924) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652990688889487364) (lf 3539313) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716168335497) (lf 837748703044780048) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712209) (lf 917576) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 8117459186528457113620) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 1135014318682636312) (lf 14161191059) (lf 14161191059)) (node (lf 130853629116558) (lf 1134990677303164952) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761367) (lf 7674512142180183867400) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 1098968476816998436) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 107214598111286) (lf 6107144219) (lf 6107144219)) (node (lf 828762948696850582) (lf 9297933724652820332584) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1135030266232471708) (lf 9002920909869565952008) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3211529) (lf 9002920928561263624234) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 7674737355146901635140) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 6862873421732043227152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 819750797209681966) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605524254760) (lf 747678906030800916) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 774704907479523460) (lf 3506557) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167038635) (lf 1008885488885170192) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027440272) (lf 13825343566) (lf 14027440272) (lf 14027440272)) (node (lf 68727597867093) (lf 9003074038853966594068) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321931657349) (lf 107212853608476) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 756690504137375772) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 8707601867903835865096) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792886373586534460) (lf 9002947946860493013028) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537319477261) (lf 954870335869190202) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622839) (lf 113260972589096) (lf 16711622839) (lf 16711622839)) (node (lf 15101304993) (lf 8117234002149041668108) (lf 15101304993) (lf 15101304993)) (node (lf 3408153) (lf 134148203708464) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1099008059235991600) (lf 1204357)) (node (lf 990879889489084556) (lf 14227767331) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 137451504287898) (lf 819749695013699628) (lf 137451504287898) (lf 137451504287898)) (node (lf 1925315) (lf 765688905688498188) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3293533) (lf 9002956972751445442630) (lf 92918464454789)) (node (lf 100617059360903) (lf 8264898028930557345808) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416009) (lf 12214403126) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478765) (lf 7453286327881157722132) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 26939175837705) (lf 89619862257680) (lf 26939175837705) (lf 26939175837705)) (node (lf 33538393350157) (lf 774702703623634968) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929206032956583854226) (lf 1098953083654234120) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 882795691481890852) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 1116985077504344104) (lf 14429905047) (lf 14429905047)) (node (lf 7852154917) (lf 837755300114546716) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956933029609626) (lf 74770817613832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 9002812839971183280166) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 1062950674377441336) (lf 2483101701)) (node (lf 1237135) (lf 1117005970372755534) (lf 1237135) (lf 1237135)) (node (lf 1507488) (lf 1008900880974020652) (lf 1507488) (lf 1507488)) (node (lf 16443613413) (lf 8707691942095406694412) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061861) (lf 95667175669776) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912858300615) (lf 123157785346106) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 990873288056471572) (lf 1957999) (lf 1957999))) (node (node (lf 7674566190327676371080) (lf 954870333587488792) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1433647) (lf 783709905562746904) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 7305541231908302716936) (lf 14295916693) (lf 14295916693)) (node (lf 17249018101) (lf 828752495416639524) (lf 17249018101) (lf 17249018101))) (node (node (lf 88520954912905) (lf 94568939651116) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772698647) (lf 9298275991627431346204) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218715) (lf 990866690986704904) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105569) (lf 801734196187250730) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 1098986069003108412) (lf 13221666949)) (node (lf 15100813457) (lf 1135030264486920288) (lf 15100813457) (lf 15100813457)) (node (lf 11953940559313576148996) (lf 9150548925446248644652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584145481) (lf 738671705970737172) (lf 7584145481) (lf 7584145481))) (node (node (lf 86321394720907) (lf 3375481) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919873962120) (lf 1008885487811231760) (lf 92919873962120) (lf 92919873962120)) (node (lf 62128917192783) (lf 1117005965339246664) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679251) (lf 7748542319452104507412) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 878296495806578716) (lf 14161240211) (lf 14161240211)) (node (lf 26941189333009) (lf 10201464856) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650899) (lf 6125057697579801018376) (lf 16577650899) (lf 16577650899)) (node (lf 16846315707) (lf 9002893903664964468772) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 963877534855512118) (lf 10537361547) (lf 10537361547)) (node (lf 1107986125593821334) (lf 783718701655769128) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778319) (lf 9002947931467330224136) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 936846584397054000) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 9002902928456405270596) (lf 13355901063)) (node (lf 774711505958748292) (lf 684626315713904656) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023109831) (lf 11677532206) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 765693304540315668) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301985295) (lf 3506559) (lf 5301985295) (lf 5301985295)) (node (lf 8633859947400709554314) (lf 1134986279256981520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 136353669906516) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 747687702123823140) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 954848893111279762) (lf 774711505823563816) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 102816619585683) (lf 774704902646890524) (lf 102816619585683) (lf 102816619585683)) (node (lf 1117015867253227672) (lf 6567788562548890320904) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224653533) (lf 8707854084876131860516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569869) (lf 102265521045562) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416524441) (lf 11275206696) (lf 12416524441) (lf 12416524441)) (node (lf 843877) (lf 6272631652368769122316) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 990899676335603760) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1062947375842558002) (lf 1204359)) (node (lf 270351) (lf 14631329882) (lf 270351) (lf 270351)) (node (lf 4094124061) (lf 8264961094718503436332) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 7305676342096147333132) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756683911430455428) (lf 3440993) (lf 9002956974950468698186) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 6420241635954756255760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519691862294538) (lf 113261912113206) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429734148749317144620) (lf 9002812830075578630164) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44533509398537) (lf 1134996725959720976) (lf 44533509398537) (lf 44533509398537)) (node (lf 59927477723173) (lf 8043555118842196099096) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995624981) (lf 1098959680724262932) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 945846087204601892) (lf 16577781975) (lf 16577781975))) (node (node (lf 84626873552489231146975240) (lf 819749701120606252) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7852236857) (lf 1134992876326420508) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057755) (lf 945830694041813000) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058960071049438) (lf 1098969576328626214) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 7674737348549831868472) (lf 4630618117)) (node (lf 2214830097) (lf 116561319690324) (lf 2214830097) (lf 2214830097)) (node (lf 17181376672) (lf 113261241024556) (lf 17181376672) (lf 17181376672)) (node (lf 16443547813) (lf 936825693676208140) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624369291) (lf 3178861) (lf 13624369291) (lf 13624369291)) (node (lf 3825541157) (lf 819734301850910736) (lf 3825541157) (lf 3825541157)) (node (lf 114912858267791) (lf 9150566947541339553850) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 7674728321559367811092) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169870) (lf 8264961083723387158552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832804037) (lf 6051198663690790535176) (lf 14832804037) (lf 14832804037)) (node (lf 1153058410315284664) (lf 9002839860469435924516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416393365) (lf 1135001675037114412) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855638) (lf 774711499716657192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218709) (lf 7674728314962298044424) (lf 139103322218709) (lf 139103322218709)) (node (lf 3219847) (lf 891806189405831210) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1062960569982206012) (lf 2617319431)) (node (lf 352291) (lf 138551552344176) (lf 352291) (lf 352291)) (node (lf 125358554259650) (lf 9150593961442522431532) (lf 125358554259650) (lf 125358554259650)) (node (lf 8121098313) (lf 7305649324896429572116) (lf 8121098313) (lf 8121098313))) (node (node (lf 95117487743109) (lf 3539321) (lf 95117487743109) (lf 95117487743109)) (node (lf 32438747504683) (lf 116557896908816) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750363153) (lf 119854284357704) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 7748569341049868779540) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946361877) (lf 878304192388087836) (lf 1946361877) (lf 1946361877)) (node (lf 62125695672361) (lf 8265096191712208519192) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101255893) (lf 6789140484234552836104) (lf 15101255893) (lf 15101255893)) (node (lf 70926889492573) (lf 7674755351953225105444) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698111123) (lf 107214598438966) (lf 14698111123) (lf 14698111123)) (node (lf 8120639543) (lf 837761894499958824) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 9003074032256896827400) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 936849882931986480) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 9002947964452679057476) (lf 13745036271623)) (node (lf 1026915284114751620) (lf 6346382602065745772560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 1116988373153153070) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 81367887380500) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 774708755769425936) (lf 13892722831) (lf 13892722831)) (node (lf 26941055131685) (lf 6862891440528599253016) (lf 26941055131685) (lf 26941055131685)) (node (lf 102158438020456222141603906) (lf 14630649946) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 8117315080136474017828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 878304193193394216) (lf 1237015) (lf 1237015)) (node (lf 1089973376620322978) (lf 9150359765465805717532) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 7453232278088559411208) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910172) (lf 8707628905994274553894) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 1135009371618508858) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 963862686750916648) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 7231862344203410636812) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 1098987168514752560) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548869) (lf 3440927) (lf 1062963868517138480) (lf 548869)) (node (lf 88521223348365) (lf 117660831105096) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550665754) (lf 6862972516317008347180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 8117306059743079727116) (lf 1876163) (lf 1876163))) (node (node (lf 79790579942186610048679940) (lf 3424597) (lf 7674755370644922777670) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 8264843985735028801552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1008901981559586862) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 945837291111579668) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 107212047974416) (lf 13892968591) (lf 13892968591)) (node (lf 24741897609229) (lf 6715371531134182948888) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 16643981424) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004498644) (lf 765702100633337892) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10268893319) (lf 927848736896958504) (lf 10268893319) (lf 10268893319)) (node (lf 3825623077) (lf 6863008536317934354460) (lf 3825623077) (lf 3825623077)) (node (lf 121510733439179) (lf 765686707470549000) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 936839987327270950) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3359023) (lf 9002920932959310135346) (lf 1597579)) (node (lf 86441664369572614215221262) (lf 1597552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4094009373) (lf 102266124582956) (lf 4094009373) (lf 4094009373)) (node (lf 827429) (lf 936825693676109836) (lf 827429) (lf 827429))) (node (node (lf 1006739467) (lf 3162467) (lf 9002956978249003581520) (lf 1006739467)) (node (lf 22542605918217) (lf 7600833256674315042832) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 138550679928886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127590573) (lf 8707691946493453205524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059469) (lf 878296495538143256) (lf 114908697059469) (lf 114908697059469)) (node (lf 130303739125901) (lf 6715398552731947221016) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995510293) (lf 5460866824533992112136) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658034805) (lf 801730897652367396) (lf 8658034805) (lf 8658034805))) (node (node (lf 10330428900450345582600) (lf 11544059948) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7852236837) (lf 10469900316) (lf 7852236837) (lf 7852236837)) (node (lf 68725987057749) (lf 9002812823478508863496) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034801) (lf 9002920926362240368678) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 8707854095871248138296) (lf 10000343173)) (node (lf 10805813401) (lf 1117010368419266646) (lf 10805813401) (lf 10805813401)) (node (lf 680003) (lf 138550008840236) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3457393) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541129) (lf 9297978747454954586128) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092566125297806) (lf 14227767368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1076488969238724782) (lf 7453376399873705295892) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 1116982327987077144) (lf 10134659219) (lf 10134659219)) (node (lf 96218677297294) (lf 9297996766251510611992) (lf 96218677297294) (lf 96218677297294)) (node (lf 16443416725) (lf 666607515668217864) (lf 16443416725) (lf 16443416725)) (node (lf 8255135803) (lf 945846087204700196) (lf 8255135803) (lf 8255135803))) (node (node (lf 6789122479188201341064) (lf 1008913530592428078) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 8264916056523206393896) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008927827197329564) (lf 7674737322161552801800) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326211) (lf 7674728333653995716650) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 1062970465587003452) (lf 9597689991)) (node (lf 1466531) (lf 6346364587667236257808) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 819750794525327406) (lf 1630279) (lf 1630279)) (node (lf 13282160192310947151912) (lf 8707601874500905631764) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 774698310208405636) (lf 3391869) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218878664843) (lf 138548129792016) (lf 96218878664843) (lf 96218878664843)) (node (lf 123709085573265) (lf 138546787516488) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 8707809040083765051412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980732527781374738436) (lf 963877533110681628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494582086001678942224) (lf 1116976278525575192) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711868569) (lf 7674584199774221926408) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672658419772) (lf 7748569349845961801764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 107214866546746) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 1008898681950765096) (lf 8120639513) (lf 8120639513)) (node (lf 106390194929471084095471648) (lf 7453151215494289850380) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522833) (lf 115454224334896) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 1098993765584617520) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 136352529055816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 138001260044443) (lf 9150368781461153497132) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 747674507178983436) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3539287) (lf 8707800060372300988486) (lf 84122371432583)) (node (lf 127005338443943) (lf 6420223621556246741008) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 1135002771931398190) (lf 5436416069) (lf 5436416069)) (node (lf 15772246187) (lf 801722101559345172) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898509) (lf 963877532305375248) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538393350181) (lf 9150341748868272947224) (lf 33538393350181) (lf 33538393350181)) (node (lf 133605092909203) (lf 1117010363386036310) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 801730896981262372) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 1008913530189774888) (lf 14429642899) (lf 14429642899)) (node (lf 4094058517) (lf 837755297430192156) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029675210) (lf 8707628889501600137224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 801731997163995174) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1089541) (lf 3244337) (lf 9003001997752602951730) (lf 1089541)) (node (lf 1826977) (lf 963883583041880142) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 11543314476) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 8707664920497642422284) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033517067) (lf 3309923) (lf 9003074072938827055186) (lf 5033517067)) (node (lf 31338833174537) (lf 9150359758868735950864) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 12482838586) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554371817644) (lf 909808493555843092) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 114909770817677) (lf 10939990040) (lf 114909770817677) (lf 114909770817677)) (node (lf 1062944631225090188) (lf 7822203197156533583896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832804051) (lf 630578717843881992) (lf 14832804051) (lf 14832804051)) (node (lf 16712130805) (lf 7674647265562168016932) (lf 16712130805) (lf 16712130805))) (node (node (lf 101715094462601) (lf 981891932693938220) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363716799950966112276) (lf 9298167905236374257692) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12839492374438441861204) (lf 882780298319200264) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050849) (lf 93462515286058) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 936856480001851452) (lf 11074117765)) (node (lf 10805780625) (lf 123158389456992) (lf 10805780625) (lf 10805780625)) (node (lf 1728707) (lf 954857686519414828) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 9002956940865608237068) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997286160605194) (lf 3277173) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 101716168319113) (lf 9150422809263519252496) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412361) (lf 16643981384) (lf 53331750412361) (lf 53331750412361)) (node (lf 7583965233) (lf 8707754996888236507156) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013723795) (lf 756694358065217564) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 116558433779736) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248672278) (lf 7748299118475156291592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 7305793448880598712356) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 13087719478) (lf 6107389979) (lf 6107389979)) (node (lf 1107986675685277862) (lf 783718698971414568) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 794719) (lf 7748569334452799012872) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 8707800044979138199594) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 7748524331441874059332) (lf 11208351879)) (node (lf 95119098552453) (lf 684626313029550096) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834057990151) (lf 9150404811357684154414) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 7231871355800711905300) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 129205167055019) (lf 9150593946049359642640) (lf 129205167055019) (lf 129205167055019)) (node (lf 123159329751184) (lf 119860995244116) (lf 123159329751184) (lf 123159329751184)) (node (lf 8389599349) (lf 6272640672762163413028) (lf 8389599349) (lf 8389599349))) (node (node (lf 117108525670533) (lf 1116982328255512604) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 92369446043676) (lf 3959873587) (lf 3959873587)) (node (lf 16711950489) (lf 9002749773083725561864) (lf 16711950489) (lf 16711950489)) (node (lf 139105067245805) (lf 8117513238520078680100) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537050976269) (lf 963877535123947578) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107875993) (lf 116559507521576) (lf 101717107875993) (lf 101717107875993)) (node (lf 17248821457) (lf 8707529812508821061644) (lf 17248821457) (lf 17248821457)) (node (lf 3424537) (lf 891820483057057840) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 828760191998033970) (lf 1335429)) (node (lf 990878240020267148) (lf 14228676692) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 137451504222362) (lf 100067101294636) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925283) (lf 6789167508031340363788) (lf 1925283) (lf 1925283))) (node (node (lf 92919001391241) (lf 3318163) (lf 9003002008747719229510) (lf 92919001391241)) (node (lf 127005875364007) (lf 756683909751963664) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1008906378532159542) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 7674647256766074994708) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 107212048302096) (lf 44531361882121) (lf 44531361882121)) (node (lf 59927477755949) (lf 94568200896536) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 909808493555867668) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 891802890870849572) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 1116999921246863400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7852154901) (lf 9150422815860589019164) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956382669815962) (lf 882780298319101960) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 882796790993616934) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 1098979471933276216) (lf 4630585349)) (node (lf 999887088542466190) (lf 1135020368882270286) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 2097336) (lf 94565516771372) (lf 2097336) (lf 2097336)) (node (lf 15906676933) (lf 882782497342455820) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3228009) (lf 13624254603) (lf 13624254603)) (node (lf 26940786647049) (lf 783705507516235792) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405666967755) (lf 12483166266) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 1062930883168141332) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155233932) (lf 963859940656201752) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 26941189349415) (lf 9150368770466037219352) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206611) (lf 7674476113383164837896) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283577) (lf 7674674287159932289060) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805780629) (lf 107213927350316) (lf 10805780629) (lf 10805780629)) (node (lf 65424767508519) (lf 6420241649148895789096) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709890977949) (lf 1062924286098374664) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 9002812842170206535722) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 936857579513495612) (lf 13221798021)) (node (lf 1843361) (lf 136350381572208) (lf 1843361) (lf 1843361)) (node (lf 97926681115941660810297348) (lf 8265123224305089069100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121016393) (lf 6567779561946705330196) (lf 8121016393) (lf 8121016393))) (node (node (lf 95117487743115) (lf 3424633) (lf 95117487743115) (lf 95117487743115)) (node (lf 101166412513416) (lf 79172353982480) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412305) (lf 116555749425224) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 8117477200926966628372) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 819744752848519196) (lf 14161436819) (lf 14161436819)) (node (lf 62125695688745) (lf 136349643374616) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650887) (lf 6272631650169745866760) (lf 16577650887) (lf 16577650887)) (node (lf 16846250203) (lf 7674737337554715590692) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 1008906383028650038) (lf 12550643867) (lf 12550643867)) (node (lf 1515577) (lf 9150368779262130241576) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 8117513223126915891208) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 990889780730806320) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 8707773037675025088580) (lf 13356032135)) (node (lf 1026915284316102818) (lf 9150269686876188377104) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 118211393151111) (lf 954858784151896110) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 9002776801278559600660) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 9731956875) (lf 9731956875)) (node (lf 8633913990596238000266) (lf 9298275985030361579536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618231379) (lf 138552693194836) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 7231871364596804927524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954846693886673028) (lf 878296496611885096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133603213631667) (lf 94568469331996) (lf 133603213631667) (lf 133603213631667)) (node (lf 136353804877976) (lf 6789149491433807593480) (lf 136353804877976) (lf 136353804877976)) (node (lf 9445872513900345131228) (lf 9003001990056021557284) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85835946946058649289785356) (lf 107214866874426) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16711622825) (lf 136350717116456) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 738667307924226060) (lf 876645) (lf 876645)) (node (lf 3244315) (lf 1098986069003108400) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1098976173398392882) (lf 1335431)) (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 8389107771) (lf 819749697698054188) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 7674611223571009454092) (lf 1876069) (lf 1876069))) (node (node (lf 756688309476966532) (lf 3473761) (lf 9003002010946742485066) (lf 756688309476966532)) (node (lf 8486322021408760414342) (lf 6715389541134645952528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 117659958689846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314407980) (lf 7305739396888977145876) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 82209907356971112272592904) (lf 1135014318145765392) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 1098976173398417458) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 990882084149395492) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330320810210796666888) (lf 878301994438541356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825508373) (lf 113260167282716) (lf 3825508373) (lf 3825508373)) (node (lf 53332555816989) (lf 990866690986606600) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 7748515307749944885286) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 9002902921859335503928) (lf 2483200005)) (node (lf 6509830173) (lf 1117009268907638868) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 116559775957036) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1062926485121630220) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 2751766537) (lf 100065222246416) (lf 2751766537) (lf 2751766537)) (node (lf 131405532717255) (lf 1008908578629353530) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 7748515297854340235284) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 83570400190488) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943850287122137102) (lf 819738702581776408) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443482325) (lf 6124985639985762959368) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 882795691481989156) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349897) (lf 1135014320024813612) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730989123407757334) (lf 94569274638376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890928797) (lf 7748515291257270468616) (lf 123709890928797) (lf 123709890928797)) (node (lf 3227907) (lf 909820588183748650) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 990906273405468732) (lf 4764803079)) (node (lf 417827) (lf 1135043456478969976) (lf 417827) (lf 417827)) (node (lf 116561454579844) (lf 9298167914032467279916) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121098281) (lf 7453223277486374420500) (lf 8121098281) (lf 8121098281))) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 119856431841296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843385361) (lf 123152819290184) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 8117504222524730900500) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 107212853280796) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 963853890657894424) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711868629) (lf 738665109706276872) (lf 16711868629) (lf 16711868629)) (node (lf 68727329366109) (lf 7748542328248197529636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 1116992774085738550) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136297) (lf 102265856147496) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 6051198665889813790732) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 1098979471933243440) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133315338247) (lf 3195219) (lf 8117513256112264724548) (lf 40133315338247)) (node (lf 1368103) (lf 6420169578360718196752) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 882786895388868628) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 878296495001272336) (lf 11745222795) (lf 11745222795)) (node (lf 33538393350187) (lf 85772107743256) (lf 33538393350187) (lf 33538393350187)) (node (lf 102157552558725185994768402) (lf 138553095848026) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205973) (lf 8707610890496253411364) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3691192343) (lf 92369916067880) (lf 3691192343) (lf 3691192343)) (node (lf 1089971177395601554) (lf 95667980976156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 7748380183268449107976) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139548161054703836) (lf 801731996492890150) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663781805736230924) (lf 1135014320964337722) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064487979) (lf 981877085260431400) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 7305649320498383061004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 1062960569982206000) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p29835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fbe46c87eea3bb0a6414f864b069520164028226907b236441e51db849e04e27d0c29905360044300827a9cdf39bc7d051d98a8205d28ebc2510875475608180ff0059115e2208456a3a7006430380eca19f183c010829c9f3f3a247f481ef1c5139c60ef90ce8a27113c2894e6f9cde39c42958f9e9cdf148c28f8e6ea3a3098402491b70c0203b283fc52320fd473e3d485a92386473611f88a503f620064278800a397093c0e351c98ea2104a2f4c5cf0bd1118e0258462a38f06241e651c5913a235e46c88d6a387173c11f85a90bc934e606f82169a4f470c69c81f303ea349a69ccd5103de34e28e1cd471a6207c46da51758c7e45d2841ceeb210614848564fab8f1e1e543bb45138dca144a7d0ce731f5614847d051c19fee3a34290900e8a27055c28951bf932e2524040891aa37b013c19480eca37708a411881c6904b213441251b98032008404c51b780d60a7a8dac64f0c961e728d9c247038d46c618b83211bed46be227814d0a2546b63a88414a3571ec421c51a9889e144a8d3c8b90fa3225c3e851a5808e06ec04f51a381e20cfa8d0c751082d467e0eb8214a33b1a3c05f82f6a3371e843778768a333092406f8136a16b092c21a427d84c218f413e4e21a332388470c83031c7d388685a82ff1c41466670a8e25061638aa869c31521a5465e3128668a32b0d248c9c6c30d7e18728c8c25d01520b8a8c7cad11732031c617518d87b60f745ab518b8926189422b518984c20b241e882a0a30f014c0b8518599fa34242ce8d009b07360c1568da09f0b0acc7c25183807a460a36dc6db0dbe104a8c1c62b08b1216644b8858a30318fc02b827aa2ff18f4381517d809e09d28bdc04f04f945e629f8704a2ef216c3f4c84d0fd145d602b80eca2e7375c6ed851f1b81438632890e0a2e305940fd51358f6a44d28b7c7b10ef945b63da8257087545ae35c843306b203c419e516981f604da8b3c7b1087545962e787ab09c2179a8b1c25308751e0606f80d90f0201bc01651618c521d84350515f815e0b828aec26100a609ea8adc0fd02690ef621883bc8f9b1f344295159806e11528abc3c121c1455602780eca2a702dc250515183b20754250514f8bb61acc8a6c02d03a608da8a5c4e109aa2b6a413c8f3104d45262e785e703f2451e44d874d91d21fea3a5c74d0e9618728a2c25304f303ec09c40ed84c209e2074c0e9002603b214ec2630539450e05b84a2a1c3098c87051418f660fb421e513f8896094c09c807101fa120209dc2530275131e2ee8107098d44f605b84a49143228c450513b84a604e289cc04d21e200b289bc747039e101a230c05508c144d612b843ca2671b940ab837e8e2703ec36cc2530265086636c861d0e261c1a10bc21704520862898c64700ca11ca897c2a704da44b6044912b901e1f3647087cca25304b407251278332022a891c4952245449645f88109113222447987eaa247045c36484e2a2430afc136511f8062045c066511d8c0e180423e511b8cea1a7288cc0e30402081c11b5117a1d222f288ac12d01cd444e42a88bf91a622fa888c721032a0f42432c86511be2032887c62f008214ac22c510d847e089c2f2880311e62262885c7f31146236a884c54702e9441e116822b069a1e641e9417b8e9e164a0bac17b002a05d2881d10306260c4469d51039a520c646b640a3816a038a050c0a300220282351c44d22051a7e35185f70d3d441633a86a0a2071a3c05f84a2a20340d41648f9aa1ff187436386db0f3943ee2fc8666a1e305240a38236902f43ec40b44c78d8a131a85ec5dd0d8a132a3c0c201040e036411b814721791dfe3bf878d0f0142f613180e5005a080410390bca1a3099c8684007800e000c87850f98bba131a40fc30b21f11f263e4881e90c3225c430485d91be21923dcc7b910b9001600280010c8a0a1287ec85d21f7237c459454988921522410c8df1041219e42f8866a1f30014001867705c1220e0c582368f831f0444150f7800e000445ac64308e11ef63de88b490bf1ef442f50f58892151422f50f3889218fc23050f18cea126a877c86911a62202876c6a110db219446f88bc9033238440c45498c76152423147c58f8a21b2875c44908c543a646f8816a1cf1124230482391a6208a872c26104f9438e44f87e391921f8a359c18f032600b2357c6b30c061aba0c6c191031a00b20c2c187030a00b2870c077053d437e125843a91cb210c47988e4a1bb052c1bf470b8122025401647058e16181438250dba1b2385418f8fb2a1b30c4c18882fd1c413c0e6fb8f21061a3c0a86bcf791e460c6470550d5863e0c4c71650d386320c047e150d182961b7c1bf50cb83aa076425250178c461ca437a4f25845a08cc10a426d84b209b21bbc2630c1a0ddc15043879e4a405c8658f4d070e407a867c78d05d6105a792cf25073a0e141cc8f32a19b1e340eb8414a1970e2c1d08f26a19315fc50e5017a02e3c968648391074e3c92864cf3d071a406280bcf35202e0e5481b50c78d921b3c7f550c1a182430c862cccb09c22b42861c4db09a233aa860cd0115c6137466650bf80de42f60398236a1770b2419950b98f261e340f1859288cb014423250b7a16e42e401880351bbd42e685b8d3d0076349a85bc033007200fc69450b586420c5c1858e14a1670c2c18b831d1e05) (ReplayFast.packedGroup 6 0x41c8c5527d819a49ee3ee885aa45b0f6c91652798f7a214a93bc07b24bd49d6023910d005949ce87191eca4e308cc09c526f8096117a8efc68f21f1470e11f815f23be470a936c6030c261c1a935c63d04ed499e1759266a477012431c90e48a77222c44e417b8a7605ea91bd23b05ca10ec114822d246d49a6116843aa4cf0dd4016526583a60754385526381b6453a204c1cb081149860e981d50059497e13f82d6a4bb076c11b4409884a102292dc25322cd49660ec8214a4af0f241bf52558fc2048a929c1d302d6084a925c5e923bf477c0d3516b8d7203c444c889f104e1f8c458916b24960482928c7dd1185493e38c879c8dc31b843ce524d8496467a925c30d0da1492602990e4a48f1ef440752458f220d32921c06d0135490607886b90fcd482e172920b0466468291fc5ab0f4a179a91ec7b123ad48ee172878d0f22105c119920aa473227c3f18899104e0d8407886b9112e0acc0915237a4161e5c20b44098e86102291ad1330829220e2ed8882a46705b40b4802ca463222c2a8522f8f6a485a916c245010648ae2f491df034945663d5915922c948a6028845ea44f01ec13f82d4a44b0d1c1a686bf05ed1f863f787e0a4471d3444d85e2a443205442d47dfa2d6209c3ef5213812e093c909921f846a071a90ec09501ba04ea90dc18d07a548663ac8596a42f09441fa843ca3e308fc270835f018e45948f8889f04421f8c090521581ba035c0165213812e48461278132a41f18141bf520d809a0392905c2e5069548263fe87ef034120163a6880491df20044774e1f863e387a903c0fb23314816035829ca40745642f352018c6e11728ffc1c5014147f631c8276a3f7194423f51f9a24a1a828f8c23f23e147de0af81faa3eb03ec1a551f3809209ea8f8d165228e07f28f7c7e30245477635b8469096546c63a687eca347443404e48cb9142232a8c5c6c50695462607d809ca2bf1f0442b51598ed6438e457889a904b438c0914809904a20228a4c8ab113144be3e38898a233092c21e510d80ce01a411b47c38f86201a466c2270f151f9e09086d10fce233247ac04904e923ce2d591ec91e3147c73f48e99a7a148c6b748e781fe0d1a471c8b10da1238642588a491bf055c37283808f0301343c048d9809a4462469d1890539233e2e7910c9193098c8ee48c7847e4522462c035225d17963d485e4916b00dc8c548a3863a46c244bc433234522462209158909f19f48af4443888622d219ec43306790b8e12e82e285c30974170449f888a127a2f3c5cf0bcd11ce2218472877f10c41df428784b60a1a141c25b05050a1612d82848513096c144433f88660cfa24dc44509350eee21883ba877310c41dc4405885e101216fc25d05bd1156220845488a71104229445988821162280c4470a0111c6221847089fb111c27e4505888e141227fc44709fd16162e88584896317542584803909e200a425c84f1095210642788408feb213c3fa47e7909e1f9a113c8a3044d1ffe45187fe90ef228c43b484d914622423f2c8a30fc91fce45187f2801f21340074833909a20ca40ac84d10291f7642687dc8fa721343e947c3912e1f0a44ac897112921ee44b887a8fb7225c3ed48b19192231a43ac8c910e9221e46c8886906f236441b488b91b2222a457c8e911cd21164748844906b23a441a48ab91e622aa3e3c8f30f8d21c64798870908723cc421483991e620e2456c8c5119d224e46288928e93234c3a441d191a60742434c8d310d120be469882e8fb3234c3ec487991c221e2416c8e11059202e46f880a8f6f237c3db487d91be21f23c5c8f50f1522ae478878a8e93238c3a445ff915a17fa454c8ab0bfd229e45485fe9017229c2ff4809916217fa403c8af0bfd089e40482269007202c11347f7900e089a3e3c803044d07463fb81d0801f1f1c00747c38f86003a3dfc7bf001d1eee3dd800e8f6f1edc00747fb847e173c2f3889b11d21fec0e581fb11ce1d0c3b4889911e6210c1cb8406880710bc2014407885e101a204c42f0811153e2e9854e8aa3174c2a844b38baa12ca24ec4450939126622284988a07111c28151ed8b9e17922f0c5cf0bc1178e2e785e2a3a30b2c8e844638892118a0bdc5d902f546de13191b688cb112423251578ca2455a8bdc26122f545f6130917ca2cb09148b2516984a645a28a8c44d22a1454e2269152a27b113489e510f8882443a8f5c06d223944de2179136a28711348a15131888644c2230c44908c147a602890e6a1eb015487a427b84c209ea13ac26104e909de13082768997177426542f184ca0bc217ac26505e90bce13282f28b1f17642c7445f8892117a22ec44908b9129e22684a68943113425050dd84ce4372262c5dd0989130e2ee84c2899317742644511889e144214fc263053d0a6e131829a8543098c15042f784ca0bda1bdc26706f50dfe133837e8533098c14c447f889611fa2adc5db0ab50e0e133838286fb099c1be438184ce0e0217cc26505f11206225848088fb112c23e4479889611e223dc44b08f5128e22684a2894b11342524515889e14522cbc5d90b2d164e2ec85928b2317642c845958bb21652865c44d219517ce2eb85f2a37b18e48de519d84ca46728f3c63d22b946061309180a3cb092c8b3513384ce44ca2a4c0550a91478e09c806f053947860d091df913a)) (q (ReplayFast.packedGroup 6 0x3e947d38f6d0282111c6638a15091a3d6c23e847f096a12a42a68f65015619d424d886f10d6003c3e0805d0a023c0436b8f3d1e653e9e24a8cc69e7b0dfc1e08f3d07363d327d2c141005e0054009801104b20c7c15f826d073e203442e887d07260e9482d800900ba017c7d2847d08fe12a42a6850109fe17f42be84a509363e9a7d2d03f204a4f5c7d24fa7a082409c7d393d787820dfa82dc87d21d21ee401780150026004422387b701564f5c1bf83b3198e123482d847f0a9a140427f85fb0afa0a1c2528fa7078241029ebc0130022409c25284a30afa12a427f854d08fe40949eac48d08854f4e05e80bf082d4b8e39092e2a7a3180c30084b508fa4f3e00d84a2a1db02ac33a90ed09354f3602681792797008c07553c9a2be11629e3c2a504d94f1601180e6a787051436b8502a7830d6414253bf8e721c1a9dec54111c54ebe3e4885a85570aac9d753bba1d20a129dcc6770d394ede00d80e6a69b01149a653b5802a008c07253b388b2444c34e53b1a2be14029d7c33706c54eb603681c501354eae18f826ca75315fc24e53a7890a11529d2d1250d39219e02f8866a743190c36493a0a747125488f8117001202229cec64327394e862448666a73f02248d38666a73b12249cdc6cf0ccd219e2558470800f12ac003886721ed4e664598666a72f190c333539580d64df29c9c4ab15d14e461ac869ca3531b748d4538f8c260be29c6c03708ae1f34044538b86660cac34282f8a7130b1c01b885b10a61f4c3de808b07c2465a9b9c03126e54e1e300917aa70b182c3585383907a1fda9c0c60b0d514dfe096937d808e06ec04d537b83024b7c9bcd10b03414dde3419142a6eb017c0455373822a02229b8c60d05354dbe3098702a6db004400e8176a6d7017c0cd808aa6d30df41bd860d003a0a829b3c0b505f14d9605480cca6c704b42f584f2a6c31a3c05f82f8a6bf1b2c333535d8cee202a9adc67d09354d66164915ca6af182c251512ba25609b23ddc85f0f754d56254810b09d94d4e328807705414d4600d82a0a69f1a0c89e534d81364d2e00d80e4a69302ac40987db01a14d1e25a86a2a68b045c04453438aa64d06036847ea67f02bc33e849ca67b02ac068533b8c76117299cc6830d514cde02b863f21d54cd631093338d961a72998c639065245ea997c0a901a14cb62f585cca6571f644085329891a190c993c05f08e54c962428643232d4c8e36b81450a014c860a68176a63f18ec2a18462a63b005413d531b8096439a98cc049262f18f413d52b38d724aca98ac42f0e8622aa910d22104d94c4e306847d0a1d4c4613282630691143e287855a8dc31b8c37043bb8e1e0dbc1ee83ba8ed71d0c3b550459d4641141d58f3689d717ac275530f8c7647a2986c6fb0e02464a174c34b069a0ba4147861ca6171c340c08550a53716743a087a5047e48fc215929aa557091407992ab0bd14c261288434a60f078c3ac8592a53b1e9494e53058486020c26e924aa60703dc07c802c83ab07540e98093011e00b2980c1cb0e86101a944c25725114bfe38f83d4a5fb1e942ce85e683cf08f444c889f0f8e1f8c0f3811ea5f71c440c183bea5f3094c978c3f725e14bde1a692f58f22437a979c42d084a30aa0fec5ab03f9211e41e8846a1c73d2c6db82b71fd51db6871876ca5e31ecc21e52efa5de0b1415f8f10a5df364c15c8d5c908317a4973884111494bb6299855aa5d700440755139816a099489c52e9816a03aa0aac3e102a94b9e1f0817f0e1e0efa972cc350cba316a971c1950ab54b8612181a4a1ab435c86a906b061e405296fc70d0e594b5e0bf8181183505560bf92d682a305540a88236a5bb141c2bc4f7586323dd296dc4cb09d14b66009801b013d4b5e3d4922b848648aa96ac011003603aa969c1d7046d33560eb841695d72bac9698ce509b23352969c4d309be3432575caf315d6134456c52d18ad643aa92bc37724ad477e17a86bd23bd4b3e362810709914b367898e25060e3eba948c18325214b2e05a92c98d0a0bd2963cd07258b136c66752c1a5822b92961c1d723594b0668184e11a0d44be36f8706a1730d6c0638df68ffb1e3485c419d808a038a088c5cf030244bc2f4410d839610bc11e811103ee043408a87f70fde0672088c7fd0ff21fbc3e3811103394afe31a8702a57b017414352bb8f2e164a949c6c525254ae604181a4a56f13b42f952b582ba08ec0fd52b386b21b42958c1a50fe620fa904d20903fd4a1694281faa55f340c2d58ba8a55b011c04d52ab89624aa643a889ea26f0dbc89b52a78b4e090c94e52a59fda390408a8db8a5470c4408f52a182960dea94fc36106be2f2a94ed1ed2537438c3b452038f4a480a14ac34d051a0a541fd5299a3aa0d3294bc44f089a164294ac36f1fa14a4e083834ca5231c441de522d89ba48b20f5c7e303d6047a947c01d02e148c637981651dd546c68d881f68fcf1e8c11e8697018e1f9a439d23110e54a360c1871111994a2e0ee8236a5131ed42f94cbd8e861d0465e523587d210f43c7879124694a1e47781fca50b1ffc4245283834e1f8408f51598fde1fda471c1bd02e91e1e34b835f09c21e948b29159113e1e1c471528180ba19143e1527f809a038a3fdc5ab0ff520960408824914f1ef4453523585160d3411a83d2a173078c91a90b8a317) (ReplayFast.packedGroup 6 0x4052005c0ab0a46147485882bf04b205040178011088e09b4406881310ba21f43db87d10fb6017c84c847d08fe15342ab84f90016023408a9014801712a402f90990156349424a807f215603242f584bb03ca171c2e6857d001617f424f44f982be01f406440878022004c017825f057e187c18f826d101a204c40887b910ba21f43e887db105e22fc0434367a7c64d541f940878a461474301861f0c020d9c25184a927ca13e40b18165010e002406444f9822a13e49e88ffc86cf13ec1b3909f202604541f944fb827613e41f9900121361b2c24a8ad689f3045408b900886cf1ccc1b3810b022a13ac80084a927c50d9e2f583f32002422423e847f097615342ab86cb07e640046918367066a13e40f280c901523f3419982f489f317342e3875b001617f434d43f38156033212fc25f0f91070e0e181b3046d097e301861f0c02195427c83f304be39a476d82bf063e128c13684a9101a204c3dc887b27ca3b4425a91231dc5097e301861f0c02097c72f84a5094615f439f86570952146c73286d50c021c9427d88bd0b0a230239fc2c51ca91c9625488b3117216163dc887d0fb64f9472e847f096a15347308505001a447a27dc61f09f639849e885eb1cba123402f93e520b6218c39187d3224e15ea27dc4950d921a7c376866c84bf0afc18f826d101a204c408880f0fa21f6c45f87bd04be13ec9d18ed289f7146c76b887d0f7217ac3998ec708fa11fc25d84bd0a9a15642ab885f0b0a1b2c741400b8afa1d3c282879d001a002c27d45c58b8a07642e645859dae346c27a87250f3a1e7c2c2869b0eb617142e6872783b2165a2c2cd1b1a32345c36a85f90ce219cc33287230e521612392cd1b1a32345c36a873f0f761a6c2fc86710cca1c8c39487270b0b1c942bd8ea10f1606640e1884d010e08dc00581c90b0a14123ddc7611d5d1cce246805f27ca0224254810b09d5097e15f831f04da204c3ed880d10fa1ee428d86d5094a128c2be85d909524f9412f80090016447c282854d08fe3b347648589096e17ac2b887330b9a07942e580c88e671eb43ce83a10e663a7a12fc2bf063e09b440687b909524f942be88130fa221f428d86d504be14142a6847f1d9a1eec764849526891eee15f831f04da204c3e885eb0ae6066404385cb821613ca12fc2bf063e09b440687b909524f942ec88130fb61f4428d800d223e172c7668ec90b1212dc2f5825f010e13ec0cc879d0bdb15ec38a85728b970afc18f826d10261f6c88f85d90fa211fc25a84c1097e3b7c2c585890ab2155c11b879d0bda13ec08a8e8489f7032404381e5033217343d6857a87e73bb47338ed90daa0afc1f984a509462034409857d09521ee443e87d127ca3b3c23f84b50a9a3b842828495022e002c04444f989f213ea1f9c2bf07e513e62e58e690a36399427c886f10ba1f7445e86750156195c0a286a101a239843ad81e52659195e18c8e5489f319d4055844727c6127425484f709f211f472e8643091a017c2398a010f75172e33a80ab057e0c7c136880d1026204442e87db117e4f8c24e911f019a034435084a90afa168408581e50eb613b42e58ede828b19d4364869c801f00bc00a80130022003c3e481450cab377c6f883a71bc905160a284fb9dda399c1d38eb687e709b418d8eb6828b1814301861f0c02111c7d3814507e639a473086d527c2397423e847f27a212a42a68e5f0cea4f8c6638a1510d61f1445687c1100e13f432b857d0afe1bd467a8e650eb6158c2e243f39f4e0afc18f826d101a1ee41f98ee309f63b6c25184b509524f9476844fb857e0c7c1368811117e204c3ed880d10ba096422380ab0cea3cf432a84fb09390fce15f831f04da204445f880d04b2111c36a83f310fe195633a880b0d3a1954663487f874e3aba42fc1151d050fce36a82bf063e09b44098895101a21f43dc8fa7094a128c2be84a90a0613f4005854d08fe4f5476483f30bbe17ac766875f0b5d0fce2b8857307420dfc1f98e9e84bf045474041458c06187c300825f101a051415f93aa828b3e9c7348e611cae1b540a288811cbe129425184b50afa12a472e93c30c86123402f887f10be11c2440c0ab0cea331c2468e5d08fa11fc254854d093643bc280425f8c061804223887d110239a472b86d504be05149e185010afa1534252847f1cbe3974055805f0f6d220643e86030c3e111c12c82bf063e09b440987db11023a740a293c31e7a15f42528eda910321747d383951d2e22049f08e929103180423e93d109524f8c74a47c99a7a354c1d38d46801f0054008800f0f920eac1d48d5e8f934f643e483ab0daa050444283970c02483c44088691e594f96321848d00be11c2796cfa71e5e1804663848d1e5611f49e884a91e5a4f8e05586750935483e280854d08fe4f847954885872e3cc2433c643091a219a3e4c3ab0f920ea490782b3058e3bd41e092ee8f9318041d586d5028218141d483a306fe1f2444285010a9a11fc9f08f408f930ecc3e493db1dea0f0479a51918cee0c348c853e1891a331a9efc3c1053d4f763a88778a7b7191495e53d987560ea46fd400f801e40fa82dc643091a19a281fd03f1c15410624a86c90ccd40fe1d28e40801f003c7bc83a520d5003e0078d6f1f4b0e946dc4f3d81561edc066807f198d003e30286030c3e180401780150022))) (q (q (ReplayFast.packedGroup 6 0x181430187972846508420b83c102a60dfaa18c2c52861510671b8e11285234c25d9c429084e437c5d951018546414c88094291b6d1cce3998454a85b1e5c3c8863d0ef250b2a14c645285150b6a168c62a87f017401b84932112214442d90e90fa640fc1ac8088a87b50f418b83151c1150f66fd83191e9550ee81f93f91b6e0194a1cd05923d712ec8f554238c061804a114a9b86be10ec1298a9b085a29ea13ac05304e950de30186011ada01ac90293df068650847988f0d07fe30ac32f8c2ca86b180c30087911ada01ac9ef942125e550ce1248132a86323d46db542f8686483aa16c42b2857437c5bd5429806e124c844888180ba214442d885321d21f4c3de8880a84f0d6433354258c3e3d14830863f05920b3c8278f991b661914249889124f21c92a11c343053a006c17a54218f2e104c20a834301760bd2a0fc34305e54bce21d90df25e60d841298a7d15421094558541d86ae30da979cb7b25e6318aa0dc6050c020f049ef801d070550660e981588f03098c3c042e9a3260ba2925c243249504461218110852b040c14a524186b249028b5c35f22d54e8e01d93a2a23f18a488f535d80824d72820c62120811eee3d087ba8e4b188439252ab89ae4aaa92bc07324ad07f611f81fca54f1e9495352318b5a48c23fdc41f0ff524e611f8938a75700ec9d55417807a11628eec4d123b93e861308fa08bcb173c2f254118c66505a9edc30d28213ff601a8ffca6030acc9ed473f83121cfa287c7190a1d48fe2129300a30708fc91f44418882460a45ac4411169213e12e884ea5970c9c965541780861152a0ac229046604da7d1c6430c8a3e8a7e0c30f05fa3f02a09c489091e3d3a844c6252111453e16192ee890318243038601008a01b407580e7090204ac092914ea82302a433b82e0a81f161c252540da44a0bc2a05d0f102f1502602381bb02ed500e2dd9402877b1c3c1de5407816a02c41a554058bce4aa425954038a0e50060ec8592a7ff01d423d5313803a063c98953f58c9211f2675c071046d2b6e56d8ae109a633aa56dc4dd099e2b6a836d06d09ba136c571506d95c2137c6804dbd849203e411b4dbb9b7612346dd93f5091236f26ddd06d1b754ff616780a09b774fd46dd506d892612548364f57890a123c7ab5091890a123c84853fb9f5a4fe63228284a7ef4fdc1c983ab20554fde77183951d2d3a4e749839507263b42749ce93075640929fac48f090a371a9f9c6e1070117762ee80fd046d4fc6131844b0ca21d2a49cc59f23d924de49b89390c394fbe120824315dd4fb627b85a31dc94fae1b783aea7d33b7c7b483ab21514f9e35e861ca7c303cc26c86b70965162e05e858b09494f6605a82f6a5171e443cb87768bb3176494548078f66201a909c2472426025c06d80d5030a071a97ec24509ae4bf29eac7a925bd4f0e2558ceca78316745ac53bf864e039a9d9c36102454ea636f93d6a7470c7c04353a18c7a0b2413d4657859602722c2c57f0b0a195a9cdc2cf013d4e26302827aa70b18f49df536b80664daa9afc3c121b944a602280b522514d762908458a6ab0b3403581c5013d4d1660084cf17f54cce1649180a36f0b348db532da1d21f2a93dc25d05fe0cdc427520f816a0bd2431c7d310c513e628c84f8a3f70f041be51778c4e0ae49cd515d8956334a893c7b92261448e12e862126b9229e4538664a24349e48cb511f8ebe1bd2462c05d118943ce3ee9364a1df19dc99950ed829605c286bc03b0c4e0c4415c826c9d4312ac750509ba4f6034284cc85d27c542262498890a07f191402e82b305093ff631391209f9b189c1364fa789264e22003c489000d3d9634282f69e7b45640cf4f2d8c4a124c15f86689db3011c0dc82cd1da701ac04f48cb8d0a1aaa368c8cb0da13b3e2bf93c29d9b1b7c763c14b07013a86032864708e13a7e3df886927c5126633a857f09313a562ed85dd10bd3a0630093849ab718dc8f44d438c6e34f629e845c9a4b015c8794d238c7a45ea68dc0432442116268cc0550a8a05da68bc05304f928568bb8166940311ec23c80110c02439a474c33705091e4e31c915c845f1e4c117843a9183052c8c348958c7247ca440c6672782022243fc6392491217e036847a909b19d4405c62b2765201e12883f908791f26131826105a51f1603b91fa8f77173c2d386ed0bca1ede8e2872c8e7f0fbc1e94733a4f2199a392c2c526bd1a6e03282848caf02ac9d44655908a101a2e5c5cb072a0e5c69e45cb9a860eac6ad45858bfa140a005c00b08b913ee3a7858e89f315fc67744eb8d0a1ab222dc6830945097e17a860b0539051634784a4810f18849d0800fa48e09b2005c0510096015c02a802f0026004431d863708b6003c12f852300163e94474400b8022004c017825f0016148c81f400b8022004c017825f0a3a148c0058f791eee435c301861f010e3d9425184a9028a0b147914145828a4f442f58f5b091a017c9f288630fa6172c04441459eda125408b813b15a1021e04387d50fba217446193e3028a12a47b6849f8bd613a2043c0ab07e6447c068810b1eda079427585eb0b9a12a43ad90ec80170044009802f04be148c301861f0c020afc043800b2142128c254849f04da203440987b90fa21f6c9f29099096a42ac24a8117011a022400484f88017148c005849f8622) (ReplayFast.packedGroup 6 0x199a3dbc319060637d2258c5cb1add07467b583031e15058637787b70bd104fe37792de815b372c2428dc480fb1bbc3d080f30baa090439688db11aa1fcc43b8227262a22ac0d081a5096204fc056874102ba058403e81d10f7d2ade5ea8a97069e2ada5eac35106b62f52a30ca7506a22cd2a2fc0750ab211faa2ecad706a231eaa2dc3d507f551666dd945797d20d6c56b5453a8922e2aa28cac32893090ca24544f86a232346368b35289e321a916c17f2459513e12294498e1e05fc3d49448a897513c54b8ad7069e512c55b544f86a20d6c5ea8be928971b14278847d1b7551262f4889d0fde20f446b83bd03420e5c3964ee18d9e3b82a23c36f07793b863658ee0a88313a409c543f84aa13a2a1bc7a10dde1cb2898c70f02fe23325dbcaab06c22f1a554cbc306c22aa254ecbb706ae0d8454e486182fe48aa40ec81d10c244c2a15d42b050950d6a1086c509d90f1e1e3829e976f2a341ac8bb6a85f020c0428a8ca85b1b2c3678f6aa857206c4178362a85314f4914542580ee11f27d6c0131f5950866ee8aa2a83f2ef41b08aa2a7a72f045de846917894e6608a924aa5e7299c1b08b04a53f02d41a3520982ba47168f085e8a34f17a40b191e0a2bb4a7c55751498342087c0fb5101a1e205c283bc235026541ce246849320e541568d38088a04315a42784f9784a610f2761c747229137761ac8c089b072abc1ac8c0e8e931d244544bb39c9a04546e94a9b8476482253ec2c51b0528960ca828b07a5034e1b08a7c819f14fc2bd400381a6000c06748a7806e229a510d1630d29229e04487cd11211bae8e285e88d2b2f341b08ab0890303ec1a342738f2209cc21b43ff97922f2c32e8bbc84e7180c54d83ff0d9650c418b830304e650f478380b505ea1b141a186a305aa3d0ca2184811e8a4f0c7a0436981f6092409c427395360a8c1ff94310c7e18f416482cf04e61a543cb87910ef20c5c18c861f28820da49cc94248d2b0c0c18b83190c061a5430f944127b2361ca148f7a8d2b3eec9ec8e3686d30c0c18b83190d96187c6848a21144a510434a8369286e41547cb86eb0dde191445343ff9536180c1ff8bb30c7618f47a5943d05fe3c3405a82f50d8a0d0c35182d51ec6510c2408f6b28263d64367915c97670ffc54d86070c061e5c3cd87910ef22ecc7a5943d0c820bfc0288f0d27b202d476180e701d60b54092870b0256075c969814f08292ece15183d70c3e1e4431f82c9059e09cc8108ddd2732440418a8bb31c26391c69d835f06a64cb26eec63f05461e446ee8bb30d9e0d7c1a9907b1ba64cb47d45021859e0b2431f82a307ae180c3c88ddd062a0bfc5d9835f06a640849ec8e131c8e4cb469d50219efa3f249968d8e9bbb18fca1543ff95363774810863b1ea60ffc83b82d525e63dac8f58f59090a30ba979c6cf288d426e05a80e6a0ef181430186010f2e50841e0837f003a076c1508343082d0ffe6ee863b1ea63d2c30f87970f2241dc3678f6b07fe0b54a2891eb1ec63d6424292f30efa4d8c70480ab007a309c22a841d21354bcea278f4a87ff3d2c3028603283e3c348fd8f3107fe309a88ac20d279941de88a8c2aa0432a6c6ee87970f221de4a248f789f5b006c04d4ec38f2e0144a17944a9bbb1e5c3c8863d059e1de476194491bb93b0e139863f0c7a0b241679435285a1b3c7d694530f2e0a8c3c8877925e64e6430193d30c0a50fc8428e4720ee0e441d48031022a02ac8108ec321ba052c1d983ef2602461c40e81e50fb60322a1fc2a3287d51561148233026551368b684eea733181430187970f36512c05a82f501d6039c1a281d7025e5132979c6030c3e42ac6e9907b00ba124c9798e4d027604549cc8ab0a5e74bcca2554538f2e1e443bc944ea8a3180c30084b7233a1b1c47384a2a89f311c20f8c269f5b1e5c3c8877928923eb2a26c41525a60f0c0a7837ea897105c66a81df01d5512662386ef07ee3112a1ac2cf0c7e0f5ca15c61f22014e66379938ca5e702d417a80e7066a042c9964a9b8f222a6c36592f2a22b1074a154a9ba22a4e6454d86cf17e94e667a587970f220ab41628eff28463c3417f9434953744547b58f4b0c06187c3cb8791177e50f417f8f0d284602d477f82f50c8a0cd454d87790c763d4ca218d6d092640fc99690e906be4e62996c0370926017481f932d01112a6e88a8a9b1e95510e096943b808a039a9e9c797096e4f4c25154398492083a88ac791222a1b3c979cbf518860d6c8b18ae2a22b4bcc3659115062e310a88ad2f30d9650c418c830317ea0ab416294391f3235e47088f7b009202d488a5439a84645f471054318d96310a979c7970f2218f43bc92f328622a6c1ae8bb295371e445d9879121be2a6aa18c2750c7a18fc30f906120a641ac75b9439008214ac22b885110a643a43de943128863e6c322943b06a6199aa21c2751d6e18f4835944328360e5c80e52f38f2e1e4431e87792892512c16292f311ea360a979c7970f2218f43bc944b28864bcaa25c791179a10ac86f8b6aa893418431f9053287250c45de543989261214a1c8db6a86f1b3c301861f285250dc6c38335241d0da636786031f2e35e47bd811d211202d442d82f510660cd41b45447891e30daa22c06d08f950de322848f0cce22cc45c90e910b2001422a5435a86a50dc37e8778a887)) (q (ReplayFast.packedGroup 6 0x10da081c69501a606640d386370c72180454e80a10d8a13c4860949917922fa454b944b28b2522c0418011020651fca3d831125ee028c69b419f82ba2e2a069d16d0d2a067c0f38a9d0d8a066405081a70c6e18e430084f1218236eca45949908ce51fca3d847d068a004497b80d3014608ec5598311178e2f0454687ab0bd24aa49f04ab39a6e124c72241e7a83e0d74606419f834e18dc31c86350c02477403d86951566528ca528d830d8a51148b6949d1b061b1457584f1033e0f5c972835f15de4fec562419fa93a360c362879105a610f41a1824b1f964fbc5578c5d1842312c5be85cf0f5617a4218817f01e622740f387ef033d52963c8879907ee1cf2a51c7910f320fa4169873d0516360e6c194a186a60d7c55c4ab38d2a47740d3863922da01eca50865d15661b1486094a306be30d40aa8c14a9472af40aa8ad4a9430fa4169828b28431974559d42106a60d7c559549f903a1a6aa4dd1e50d5d47768b68695034e18e416a827f05b20fdc1f483d723ba526ca4ecad906be30e2a4dc1a70c720b641fb869507ae0fa416a827f23ba18dc972835306be41ec55c8aef0d8a0a3426d93f509e23f2a972caaf18ba3084041817f2845477632e91dd06a60d7c5598ad5157a1b148a59448a3bb1e9c55192e5182a1384420487390e612ca447c2490bb922361b691ac911322240d24875890a3b423fac17f08d21c442a8888d111e21d43fa91dd043a06927e5cf5105fa3f2c2428fc69eaf424483e4f519eae3d42463c21f118d526616282b91acd525e0bf83bca92b1ea4420549382fe05748d854918e1a1542420c2431081523e3d585e89d271eac2f04e5d9d2639728d8c23b236206822cac5b50b2952362dc877a9e9f124c2468f4ea917359c2498f50a913017c82a9396a87f0e4c1dc4e498bd2227444c883d10e212cc7248c4aa2b345640d0543582a608da885d10b0349508e3d584db2455069e3c8860922c6069a9fdc17f0f5648aa824c7650ec2412296ed2dd0af54d463c88f96a14b0f5c61a921725f20fa458a8c3928923052847c0351ffa123402f912ca0f7180c30082d505b20d0c17a83e926a129ee3d4877d834a442c3964273916643a434d41a784e6069c53d94890ef93ea63c8921716420f5c1f483f7183e3184a24916d18b51df63be8c429f2706541e9436586ca09b270ecd2d091a38721b2c811105e0d923bed4890ef9394e8f287049c934b9c60c477d8d961df25d9d13509e51df65d98791242e0a8c13486050efa435c406881321d22164724865d1ca618ec025809b00b2007403582d307d20fdc1bf8aaf06b24fe49fd83951f25394e3c892171ca63b868b684f29ca71b3c30f860120f6423c036847f0136154c02390a526ba3b82724c77d21ae204c42c880d21d200ec3678791242e2ecc1518aa328420d643628e490096026c02c806b27f23ea2724c4ed0c3e115483d477d8d9e2ecc3c8921704d218147298e490c76012c04d806b05a60fa43be4e538d9e50fa5d9c6cb0d9e09a416c83f7176650d4a118e2f8cba360a3bece53072a0eac71790dd0ef92ece5d98aa30cba2abaa41c493154550fea1a8e4c9f5313b47d453bba77620328f5c01d0135392672691eb1c8e1214724508fa0f6121484754238d8a09a416a828d27ea13b49cccdd3091a423a8e7d16d2181440e3c88fad21be06725b5c04316d541ee367907a9bdf363c2498fc88d37191c34d4bc58f2210ea5e1c133287e04ea5b5d22128212c1601d888726c9288601d8003110f4cac13645cb84d2172c6a983931b4d20de432849c834f069c34ac79122c50ebe01f826c834f09cc53d82b9075d068e0d3821b03450ebe1d7948917910ebe34a863b153a0cd413483af06264364188835f1c8e508c3678e131c9a4cb488191eb1c92121454843afa5ea1a5454e86c50f222f04a418437151a034c1eb83ae8ff705948e7477d8d9637ba296c21f03f50ebe079823d0dd21e5c3c886b50f3245b421d8bc7045208ac12887ab160a05741d78a210efa1bf4380859917962f0c8b2940526f622742338bc5110e156c27a852c875f10ac3fd91831776227420a883706da0eba34ac791086e0f5c54e86c50f2e1e448b6843b21be1de411c825129122a345e49483178e2c145b586950f560574215939903fd5226187948786260c4471f41ff8b56460c8a381fea90b1bbc0ae8eb8a9072a3426c8bc0981b2ef41af8a9094f71e4486f80e881a729ec1ae80d294f729ec1af8b6a953b2a3c54e8bc9155a0d5460654818f4a1feaa3fc60128f6180c30086c728fb11f40818346a8f74c5403b86c527e949e68cb927908a551e6a38835f28d951de2bd85790a5e156aa3ac1db0e1551ce646835115e551c6a3883e707ba29aaa38cac507b629daa37ca9906be300aa36d46d07ce0f7459f546d99560f6c5b3546b80e60a7a7adc2c5055a35da40bcd6d09263d4a3dbc7b7102d3cae29e845e9cbb3d6c72e83971e5551a605b80e6a8cf012c04d4ab780d2156a547cab706be0d4c1ae8a8ea8cb3dac18c8e0298fb0b3c47a4c79a8923262633cc7918fa2caca248c66a8c71a5c6684c7ba68a2fa41a78c7aa68b0d4c1ae8bcea62b01dc14e529f855a35523e6d34517d102363e6808c878f01cc1e34bd58d2e2fe240bcf0d060238223f9cc030dde301207fc0ff253d1efe322903f102e) (ReplayFast.packedGroup 6 0x8ec8f6889d11361fbc3a6852d03412aae2d586ef0f0b1e148f64aa1a47e10940e59284953f00d48968ffc94cf1de447fc67f0d5900ce0198791153a4aa447f49a58d9e1c4247fc0332842360a388c3e12891153e36093e689eb0d6455040338066310a24bc019004e03aa1dfc25725e108760c2914c806745b4019415f82c61bc49bc405b82fe090c1ed920880670efc35f86c30d8a034c3c886b50f32485c512803300b62c7c6248c1d13621754268843102fe086c97c92f107ee2aac11c822b0496020c0798b7516f208742ad85090a1a313462b815f039a3cf210dc65d18b9016e1df805b0f220efc90b85790d86034c01983bf0f22485c35f86c50f3211bc10d865d164511be90b843d0f9208ac5ba855b089e15ec284861c8437136c51283d70436458c5579449153d086e1eb810b0cba4b92019c033077e016e3c892a8806730d44d286c5077e30645128791242e0a8c19a86b50b9e1eac0198c551646312c6108181048610c438885e9113a2264445883d1156153c2a884f508de11b402d8aaf28563e5c1eb92fa80b7173c3cb86b501e64aac3e384970b0607242cb8c5880671eac4d286c5077e30645128791242e0a8c35f86c3066a034c35a8a6702163e5c1b183d7105620c487487d100662c6458889251636086c37486ef11fe2c9444e91e5291e08fc57c403384864b5c91591c50066022402d805f00ba3922533c7ab134a1b141df8c19144a1e4490b8b730b9e1e5c35a8b191622299c58d843103061c3c12280f30bd24aac44e8899092e222c45587c70a9e160c0e484f50b2e2c725b9c9a50d8a30643c88437077e28943c883d728921eac12192d7238a17a444e88d718364b7c1d48b72944b0fa491a828b220d269636283bf18321e4490b86bf0d86034c3cc8a25176e4be497883f7047208ac1258b75186a1eac4d24b75a88a11f4008828d21ca0b424d2c5cf0ab6113c2f489a518622c5460a8aa316ea226430e843102fe03cc28687c7039a30ca5dbcc390d8a2edc60ccc3509aa30c25dbcc3518a61e641df8a250f22485c3628b15176e1e9c12185e9113221c460c8dc702ab210493b81549b8f30641eb944898332a7c9f08c1898a730d42a68335077e0a8ca4f87a70f3228943c89217162a210460a4bb7a14a3e5a492c925124e18724d9c9b9137618724d8c9b113661872512c3e914492dee16284b094cb011404f48ff8e22060c3cb8799111620f48ae43bfa93a1e448b183be90ef14242bd43bfa2da314c532942f0142034c36186c515b613c41df88db10ee157c23c82771b8e52649e948db8cba198c5e443bf98a62994a1780a10d8a2b6c27888db077e15ec47f866105862dec6d548ff81a6314c3628adb285e13c446d88ff0d7e2f243658dd30d561bdc5db8fa902fe2ee28aec54f252213d41b686e698a71e448b18c5296f7090c1eb83ed183e058c0bf85e3289616a463191e516f5314e0f38c3691ff1afc36180d318a623fc1b089b5136e464a47fc8ff11fa1872629c97512ee464a5dbc7ab04861e443cc873d07ae469a554c0d30d5929965328b2091b72edc62d4877a2ba31821dfcaa9189d08764398c5283a351640e8421b8f521c3c39688db11aa228443b88390bd2087410d84b30d360efaa4ec79123ad51fe1408e6e8bc31ea437787850bc12a9e55384cf15451e1644e889b11ae22bc3968785233551ee05c82f499b733a43788cdaa8df08c42ad54598626516207ac0f510e7060c43954618ed223bc0fd54599f9e0bf47b554518e861012939d2730ed5513e641944918d121ce234871110e5141e2bc85070af5512e3d2922a987b30bc61e8c40a07740f4242903aa84b14c42ad5091a122122483a4c3d899e30f2283c50725c5478e90291e2a83f0ae41568efaa1b336eca1282d4a10b18fc31e90848f6f43643db5379a6f21cb28d8c3e728922afa110d283084e05741108223236107fe0ae81fea5070904063815d25054bce3d485e8a5530fdc21b5223a2da31028f0c3d7086d07e610f922303f1178e8f085e2918f05741f387a9118e47127e3c4931f8d1db60ca83d483ff10ac0ff41a78f521bbc3b640d38f22475c3c8916301a64aa459081a728c21b148b68b5b14ea2c845b084d70d5e479458080e909de109c0638e3c94cb4bcc1ae835f14c94aa63c8916325514fee72e848d09614fbe32e8b2aa5534fbc1af81a70c6a4aa4a528791242e034c53b93f78cba29ba9f7c7912552485c06981a70c6a5294591865d16291db62d5918308561db2954c79122c64aa207fc0ff24494aa6069879125520d741af91d714c94aa6069879123ae4bca913c4d717f547763d494491716109c8a351cda44e05525b9d449153e451c86f8b72a28f090c2f4889b0e9a05748e2924b043e440e08a81f6a0f747342f34fcba8e63182575caeb18b53ea63c8879907da1cf25e3ca9506be2f1a722d15d06ba51ba69bd14723d92f0636785cba7ee3db473083971e5d12c62e584b081a745b40694a8d891e3b12081cc0306b62bca069c791086e2f040d380d30d2a040c31a94a5151a06641eb8e450d8a5174a39906d1a6d39160d3863909e243047d4830f05fe0c547858e451c053ea60d386391e8a0c447e08e3d1c8b440c83d4d3795d60664a2794509783040c3c88b7d87d210da575caed06a2321a546c791186e316c55684dd1f52)))) (q (q (q (ReplayFast.packedGroup 6 0x69e12292f2823f1e4490b8791086e0f5c1f49273238631bc081927307ae0fa48e18ac50d2a1e4412290df0f5203042f4889d113e235c3f181a7166a2c0459f80f115561c3c08f8b690e5a01ec3748779065245745e341a7848a1ea42f4889d11ae1e4486f87970d6a0d643658afb164e069c218870f16721cb437486f108761de43bd8b2f04520c9c2dc91a1166221cc59451c3958a49dc08e811309c2196e122879121be1ea43cb8ca3174e10c4387817f0b06470c53d865b1a1233cc374948d19f949dea24944f06b2328a939cac50d2a29c41f483d7163b2c7457151cd8d4e1872477c2d905a601ac47748418f5247344204ac58f22485c5625077a0ee00b2562c695166e1e4486f8ac5170b177c34a8791086e0fa496085df170a341a562c79121be1e4421b869515e61eac545815d0486177c1eb83e9158a05fc96091c4a4e34ed458d5235808a026a637c4e116a92e161ac8c89170a374c637520988ee01e28a4c23b02ba45227e5c36f247d31e67e58359170231ac2598c8a98cf319c1ac8c78a3bb32241ac8d10a36b0dfc2e54a7395e229cc56084b3150d1de63cb87910ef12d9e59b8af315162bbc56c8ac509b6374a59bcb67166e0d6453b512ba256022a599cb3316c20d645394b2b94de2d2c1ac8b2aa363513c63f4b1d963a2afa8d3c017004a03925c7c41f171d45c621e822b07a54576008934aa29b08542a0820ea25b12149cb510786de2a82869c54b0af542962d59272a12318d435450778f36053ca1a4fcb975a344c2598ca883bf077ca3a4fc184aa03f42738136995702ec6554fa9848629ea7abd02b071a3db279ecf4520360e548314ec3829a05ca724c17f0771371e3659060910b3de44428e669b071b7c1bf4d3781fa1312687c0f900f134361f38b7299f7145c2e64cab8d120be2636c5dd09d1315e12480df0265306e3248478981b08ac83b4bc791de0b525dbc22b18352d7e20a82f896b7165c5754b0d8b4a33ea477c7970f361e4447746878d0e128a575c5c90a952ba636f917e94eb1e6c534c0b3016208da0f3c1e728ad299e8f280e8928700440098108927f01c423e4939802a0dea081d49d020523fe05d823691df46d415048cf840203aa43bc22924e1040e34a81028f0b05340b8446b9f823d1417f8f0a84ef08ac5db4103806609dc081835106a629d2081c10304ee29a4019835f166909de13b81031f9645b423544b382ba08ec3d086ef186511ae259803308d60d4413b810324b61e12439c5cf1d8624e23c2caeb0f524794544823b153a034c3c88b7d1b8d19ee3a085a5039a23ba259c4b304ee040c3c8916315d512ce259846b04ee19ea3a4c6ef0f521e1233dc79122c600cc1a8879121be2a22259c46b0d2a12ca32dc59f039a233a259c03306a209dc3d4824315ea0f9c555446b84ee040c643846b23ca09dc0818b83020609dc23584b30f52090c069946d18da057461986e914cd12ce92d879116fa00cc55a835b17a111ae1f3827702061e4423584b28b0705fc38782430dde512408e8a7a8967437c5c1446f8b5634dc0fe446b990e2dcc647427782061e448b1803306be0d4c55a415f83021c341f3815e8443034c47f41038f22458c110810304ee45b45b042778442040c019835f22da29ca110c103044209dc8b68d1084ef1e448b1803306be0884081916d15dd088697a916d020609dc5d686c500660f9c34a8cdf21822bb404180c7044109de3c891630f22437c081846b22da00cc1af8ac107c209da235c03306ba28948b68bc684ef1e9c019835f01a62b04543823b02ba30cc37486ef14ce2bc2081c79122c6040c019827716ce0d7c53b42778d8a177c860810301a6173c35f86c300661e4435a87990f5209dc4a2894114ea2d2c4a18b5b127e464c1ad824501e61b4c58685e92556289444e8899114a2cfc41e88d710e210c43878873096622ac5af846708d619ec237887707ae05f41de872d1006196c1b786ef0b061d2213bc10300660d7c9fb410384ee2ba42ef92c70f22458c3628d0d19ca034c35f86c300661e4435a879902062bcc512808301e632ac4398d0f08de0f5c86f9283176121de43b855a95d31e448b1827715d22894019835f258e1e446c18ac495d300cc3c8916318ad2b0e04f8045026d09de34a86c500661e446068277144a177c860947928922b0c86f91dc84ef090c36285df218213c4979889f0fc630340198ae90142515c01980d304ee198c54b808301e64a8c6b34c0d8d8a177c860803306be303451291b0981b00cc1ae865d181939161818f069c43434c7104dd38f56016a6e3cac307c2057461986e90dde299c57a4d838f56016c86f8a8a95d32fec1ad8ae898bb16642a54c5991f60d7c4c94c579c8a040a62ac26707a9314e1f68436954f13745534c4d803e11f2625d0911ead0b46131826105a11b1e30686130d8d23be0fd88ef233530ce0bf870f26f13076227844b25c626b20c8c3d1079e064414e452d8f4a05742964c1b846a04e260cc18122b12ede11a8136821b107408641558f5205525bcc229087500ce0198c4296eb16b4a304b738f422dca0c5c18b0ae12dce11f8aaa963f072c20e917080671a5401947bb84861eea58ec6cf289114b62d5852c963701340b84b198cfe1aaa57cc26304ce0f3a557c689241d299e3cb879114cd2aae2158aaa8a5b) (ReplayFast.packedGroup 6 0x298251fc6f30dde28fa963c08109614b1667b86ef19e920b631b90e68faf20b43eb52b9847608f453848e58f421d0c20488e50ed14ac60e282cd01414aae31e8708a39b1a948e652a38f663e5a94fd1350af14a1612092b8a5070214a1145e98f56091427085e8983711e460d92778c9a1e72649c7b521bd25fe649897ea4e74c4401691d500d60d3292bc189038d48fe76590930a4e41ba8fccff1200a149c7424c4d8c223132785c60d127d3a267858ff5202614ac74451f780da02728f0c05508bd477634086aaa397170c3bf51c380be1b2c31082c50c8612349cf51c18cea0c4c99a51b18b8a50e42e6514783e207d473e4ec99d7a12147644ec1829e495a3dbc7b71d8114e610685388b7b1ebc2de45958e9e1652885c3e1292d421631c9084a1b71c6498950c38c5a4eaa7c9c7211f25143e3289314831f063c2874ab780da2ada81dc6d502824ec281ccbef190e331a25dc4bb27e93c0e8898452966f005400e809e86170c2c59b4ec19e0640e486d83071c5539360258f2a861b0c347608e4d060e3daa7e3c12d06650c2e7e3832106160c746fa4fc79f8e37ec1848e189f8f0c7c7e34ef1a83e3bc2267d03b2186133c67650b3802e007c04f507780da4fd281dd0c31a013f3e31b931a9f03192425f944496d32da45cc4d999b3239a278bc51f0a56398a662cf9d05523d32478ccc511e247025f6cbed0f993c2e7858e8d0a4a39fa785c5290a4e3fda63bccd706ae31da778cf1b05523e1a760c30d1f9d3a4e3d3937a8da31eac3688e92909f03ec09948099e2e0afc778464b8c960a6a33ec67d1012213a245cec1091531b609d9455181a31b270fc53121d5364e6c982b31f010c3618683091c3d0c36701830d1e1540e6781830921b53f1e18683211e0d2fb65f984d517d9178e12185e29a6b121469a4b2996523332057c0af26b53ece29285191bb13c5e6c082a91ad51f0e03287c29de30acc77e4ec3830a472a760c2c505724a7a6bbcec11aee35541588d5c9aef0af46bb4ec1858e0afc1598ef29aef0aa46bb4e8785664cb2291c5231a92353c28f8d528a47148c29585211bb1148e6e285231b7d36662908f7296fb3c8478c8f1716fa3c6a29cc04d0a723b0a245cd99091635626ccc2bf05663bc26c6c2bd1ab133168e085230a563fca5cfc0152795122e15f82a91ae5120e2418ff10916365a241cb9f0916120c6cc4b9f973e366a245c48b09223fba660d00706123ec2656ccad1b36124c7f84cad891e12546cb4cab976e21dc09c85dd127d324e6498d99090a365a649c48d09263fba2f9c6bd227a34da2dec5bd0be5321e33186611a0d31e664a8cc728fe31d2637cc6f1b12123c6c64c6f892a3f1a633cc671b5e123c6d94c67892a124c827408d912200dc0464c3384ce41da5e3c31f23f118c63188b04973f121c7fc4b85a8ca0c4c726831128c92e0678d831f1c4d2df636493c296d71b246664305860a2daa593cb271fe212147fc4305a1663ecc1828f2096d73ebc7f583091e252da65d384d1173d062e0c581c696cf15eca128578967f40ec247848920712ce61f08c32966f38fc7e183071e952cd600b802501d52cce9628ce496633b9428f8ec0965f18cc5b54b2b8ab615e2594c4d5198923c64788e86964f12242478fee960b0c1c5824b1d845608d409a4a878af6142c2bc48e1a30623842044a738e1e0f740b0c7a902c11e6e37786eb8f521bac9ea41138f22485c08946898f361a2417c8cab017208da1dec3bd043e101a479c17f021923be1b78227109248fa446c26504c20caa03ec3e70e1a060403e47f780ca0a1a089c79121be044a3c4c18122164b7a3c1c5410af5196e08e92b08cab0f0416c41138f222df408943b18b5a47da0fcc7a111e5067e1f3852c823f05740bf83e106de072c08694970f12195441d4113a2da1e448f0865b11de040c0cf8269023e1a543c88113166610dc16782c903f20c94594811b023a34ac69686cf066e321a0fcc1f9175a321c654843301e21c3c0bf815d0f2210ec114824118f222340d087790fda1fbc374883526f20ec43c181e90fed07e61ac8b8102ba31ac3d3824118f230cc37487788227196c477811316aa0d649f7411391de196c0cf81130f2210ec11487a902061e5c0fc8325082e5124a27835928a6324c20e914683f30914979889d0fde1e5ca24944f06b2514c0ae8b7303460684656811522de16640fc48ef8d2a1e44a3888ef163a2ccc543843b047608a45394b1d91de1a54a388b1c91df1a545b3419f8d2a23bc1eb8b27033e2ca43678d0096532ccc8d883591a01067e593865b11de0f5c34a8113033e2cac420c65d16a9067e3d48c67108219740cf9304964f23bc1eb8791087608e432d82290d2a2c9c5998a73958205fc543815d14e606843f58839292e0db41b791ad15952c9e47783d70cb61a5458e465b8d2a2cdc5b38b8523b9044e089811d09c2196c5aa4b1d963a29c2580c04501c919ee215867a95f710ac6604ac5a46a0b5254dc3a51dc522365628bad195205740bf8a9b03421e0c3f5810d107232fc4469496958b1e9c1ac8b8118d62a6e0bf815d0f2e1e4461981a10dd21fac3bd88390b32525c1c88a9a91ab2354a1b411f823e2b1457d916d1a012bee8b6835918fd2b1634a811f22da2b82555c23b10e70574883472d8cfe1aa22dcc70f286d)) (q (ReplayFast.packedGroup 6 0x2a6460141a78ace069c54e45f78aca4d020d3c06d0ace02740248047008a004c0508251034e303c10741a78ace069c8b68a9518010f4e0c483eb0c9a0f4a0d3c5670bee01b42b3809d014248f41288e9508ce299426e81a7297a250a0d3ca650cba069c60287f3113a222c5fe8b71253652045ff81e317c129965f48359179d17de548865d152d159e287806d0216159c8d2809f14ca00bc0258049238e177c5e082fb04a62f2425480fd026e12d42fb87cc981f075c9c547cd97ea2fdc32e8be28bef1f3477b8ef9015603343ea87dd181e217442d94170bee126a5e4cbc124b601b48d2809f14ca11f4300860b0d522f22607c5170af52f2602483329783535c8d28567178201b404f804914ca480c5e4831b290e50f25e4cbc90cba2f2a5e0c56700da469404f804925b2299428787cd1782507c1ab8c0f0cc63022a0fcc370cc63182326c64d0e424d025e0c31106020c645e08efea38f45b45f9916d238e0d5c68051c7a2da31fa779c3eb238d2ff644182371de62ff2901d20317d12f765b6948117b9480e9a28bbca34b07149ea4bd3838a2f4a779c17d29213bbe2b093409cdf302c5df83571885396e2d5823f2405159e2b3813128fd37ce098843a98ef193438a934097a70b0c7794bc1a5920ab47774ac397de2fe49188b6e8f9b0ab415c8df28acf01b42b380fd100e094c561456780da4694287885f08fa159c2a9855f0c02183404f846300921ecc2b38b370abe158c1298f9722821ce41bf87cd283e3bdc156848f1cde31da3e6c5cb17821f32134ce5b04d12a5654a835917a5536633f86810f39169e2d38bf8a9af496c3575381a97210ea92ec601270134463198d109ecb0d0492e8f64a9ab1e3c21e54d3a3261874342834aa9a31e3437354cf8cfe1a148fa54cba5261a1ca65536f8c064dba913cc01244e2a5aa66c22d0f220d2aa65c6a30691488645f869e8dfb189c31286211ea51bde37b86fd0c3934460218d109b8f08b41a54d11a442115a65fc4e1290132a66888ca91a264b1465f4bd7a18e371a54ccbd706b22a62a64c43b0f1a105aa5ec0fd29794f763d893dca98f0bd417894c58d1a10522c4c5890829530618194c0a98700f422a54c1866e19dc9fc800905c152fe1679318a97b2fd45e8835915253bfe15682b91dfd3c0e781869ea9770d340698b18a6171a149854ef785720ab477b4ef985720ab477c54b9845a0d32a5bc04108a952d631286450e653bce15c82ad1de551ae191920ea7b30c54a11530b9eca0bcc05c834c91130604444930aa52303ec1a6525781360124169400b8016117a89bc685064e4f62451c18928d50c6e18d830f28790c6e4518f21063638aa3b6c7210ed944867ec83931d193d562499121211109a61348f54908f094492b4537883e0dbc89b88472521145629b8514a4fb00c493e45898d16162425254b3896a3ca2a58c57d02894f469e884b521ce0044009935708f9161e25493e48a2b1b742c385149d1f0e541d383ab1d1d52bea578393074a407aa57ceb9071a3a729c1c17f2706442aa56c3f52611493e30186130e11423e15f908e8bb702ac0fa80d0880f1494a0b44058bb6493a0fec4090396238442484cd0ffe04dc06081fc87730dbc44e8899107a210c2038405043e0b6c1dc827f069152ae30286a8a953004c41654a78a3252963199416a94710c40bf8802a93f09ac6ac52a98f664aa25aed49f22da2d72a4fc7230bbe15ea8c1c4d7230552761cb8f22a92f45b42bd548d8f66458aa3fc7b3087551d63778feca8e30174a32c62528c3124c9c654598f66437aa2bc6010c1a1c22a29c4290f0d4b1620f83bca2331ecc88c48ff85e202e447f4c7998f22f8a498c3e307ce2fda378c6f1258924be498892f00591a0e34184a4a89f2614a1bca290cbe289a134c2691cb6408c1c98ec4a86b185c30486a8a85f185430386a8a857180423f5425a4c2083aa11c03903de0342a10c62d274a430a9fbc023002605c235dc6450ccd03d635d80f48d4319dc3505147a28e378c0f98e24a7df2e8467b85ab19e11f0e12d87c2a4fb04548e14891a4fa22429f3c0b528854eee36a85029d334eec74e851f1d314eee295852120594bee31382bf1ffa491c82d48d5a77609b21dec3dd06de1c3c3a188d51072210c1de46ff83b209342db82128df308ac21e41e18dfe1be430e41dd83c20772943c04525f51da69438768a7ab094c21a53d387ce12ca260c4c3098243e29e5c65d1a0544661f691188efb12543be53c783c61d6420a46c18d8211d426441dd83ba00b2260c2330982165a90cd31b02751d5e0f192188de31bc43798d0a8ea71d4c3ab861ca78b03f426440bd817a12928ccc0fd23314ec602880b701c94eae30586aca73707149adc04927354d2e036809ea65b00740b95315829605da989c12b0bb94bee05b802ca5e703f4972c253026d4af63d88436a17f0c94964449d8cea12727e2c633278d3e9e322805d10a23e9c87492bc8aa3015c31f90e48a77523c29d85508bcf1eac2f3467da3e61804902425d84ba19f232bc04900d6195a0a2c0bf02893ca603b8f289e9f00549e24e91a17e0a8272dce5b07560e547484d899f8a12346c44d639e9e358a96bc1c5037a4fea794c65108f9358e6b084851ac5396e72d83971e51336e370837c9483336c37986ef19b128fe51f8a410de2) (ReplayFast.packedGroup 6 0x24dc2ad8715077a2522204c431076648dc11e8ef90c32008430386150c1e112c22788011096200c0be8183135e0a7c4d889e7125624dc204855b05b61e641a449e780420ecc307829f100e279c4f792c5148d279e303801904f6008404e85610916262458f897c936300843038019133609ec04e848a935f212c4d989b1135e3f2c49549af8896113c9179217135e29124d9c44b089e253452489af242d26c64d889331256135ca4049b18896113c90b87e70f1e156ca4089ee935f1e3c2ad4825904a26a248dc44d089e279c3ab8a08904b242406381e5004e006407186070c2a1aac513835f1c561a5c515453783ca08e44848027003245b429b80e3257a209406389af136246e448d8a4f127a263c1af80811a5d26c61f589b0923724240f280270032038c41289af237226bc2cc8427123526c63d8861900560084013860f06fe0a7c5bc9269244926be30c802b0c0e009c30a8019144a0dfc8728b7905ee1ab43db4825921245b495e83d70f623be430c86070c2a183c4d589b7136213644128a2507ee485c4cf89b328922492412c60f0c2a181c30c89b1136e1ec411e859912ee0d848eb88249237031c8f88d31128a02044c948258fce186430386150c1e26ac4db892512ee03cc41291648a6f14dc11c459b8896113c0bf818113b24b8c5224537a47a48dc8b689090b323be411e802b0042009c00c844b089e289c5098a1f13d224bc3d584d50baa03cc8b2842f0396044445284fb9432528c97189ce847308e448b890709f6197448d44fb920e245c77c84fb0a6e095c978866111f514de48689171216241c268891309e214dc2d4859b135b23e45fe89108a6f11242259079090a423227dc9171df2242c48384d108961134227855f121e11a429b88f920424a2484690872116244c2bf85ab122213ec48f45379df2008422480190896092c2b492f109e202746dd42398472479429b498d931a29443d58a58931b1e9c3d48a4e8f1709ac6b14537a85e14da2c1d2c5125114de77c8bfd0f16289412592f1216a28cc224844f0c32181c381854b07ea00ac1bf843b219a1d1c3c8916d131a0f5c010860f003214dc2c189ad09de026c86c8a02935b0c8c9ac8f250699160e1969359069114de30380270c2a0064225844f21ca0bdc1a582350ab614dc182835f149e277452c8583128914de4d789a3133e14dc4d6498d84961e3c21d478b97fa3be4225844f18b2437c91b916d0f3e1e3c3d99437130e264c4cd898d12fa263c4cb85d501e61adc97e8741085e073c122889911421e2c3e3870d02fa156c4c54c599456289c5fe8c590c0e185435583611a4e1a5c4d44d27889a113c7ff900d2192404262cc6070c2a1aac226844f1326266c4c6897718b21a5c7ff900d0afe4042526c24b23551d1e52e89ff146e2934530894d13ca1adc3d3842f039e17540798747048244c2519cbfd0056112400c844f21be45b450b91e50f663a5451994ad02ee28fc8418a1f1456167450e4a33a1be1ecca274239804e00640728238930b272c49589fb096627fa3f3c4d709c228ca358c78d08750efe226844f09f508e61df86931df2181c30a8a1312c208e43588a2b246e45b44f48a1f0e86109426b8e5a8473258411c8985005600840138019247a46e449781710102349a1dfc23912c226141df82390c0e006413d8332877f474c4d4826b217108e65138a251df20efc3f39237047228ac95e87b122de42ec21d8797297108e611c942e821b0dbc4b9802b003225340b8817f02ba0f6c0868e78847348f495e87b107ee10ec11c896113d200ac0108027003210bc0e58a13139e24bc51485d501e60dbc9c14b798f622de48d647e78c3200ac3038019135228ac4b0835f0f62031c872837f242e388c6fb839302e2378a1dfcef9077e26a4509896106be03cc26c86b70fcd0efe3d18a251df248dc4f48a1312c2273c21781cb0e86175407984d90d6e08f46e0802b0042009c00c922f077e24bc8988a289b83520450f496592ca37044af4b7582ca1bcc5ba45b78b6e2ff23b5c4250ed53be6362844b089a041c2654ef7846208ac1094e958c32181c3844dc192420084224801911f2026c0418dd71cae37042908d509caf147428c8d489baf11242278d4f1bae149c6df4c038892112c227907120de147475d4bff8892112c2278a1d1426286427b8469247d2ff60ec92969287112c22680f101e6250a516c44b089e05fc0c08a2c97a7041c85e4bc9a19a437a516c9d325c628e24a1ca2d217a27123e6c3ed0e2e0f4411591408eeb43849494663848e4b4a21ec3eb08790f4e3e2929310bd069e3318e9500da069c3ba822d01f608cc8d18047002a0284949847d0c1a250c40383d306fe475c30686010f6a1ec427890c10e06172a331c66301421f348704a95a0da2f8a3e6c3eb2611198e4a18663152a1f325e0ceb71e960eac8354a9d95320e9ca574a99953239a41c88e5695330e3c1d48f32952f094c2ee494380da0124445c943013d1dd694993f506991dc63ba87710f39198e4a1888b0cc62a5c32f8661199d2a5e0508a9594ca4382331c9430142222c870866314cb094c8a046639a0e198c6664943838a4c22445c1a700da4a4c9fa834d01f62f4c0504567855a3bd20d3c1a700da159c04e80490142143c5e947f3896a116a0d3c5670142201c2b381a70c9b))) (q (q (ReplayFast.packedGroup 6 0xdfc8729135131a0dc41b9826b0cba257a135c65d04d60f744e6437393c228d44b88a511292135402d430d8d2a03ec1a682530042183c14f830d07d610d21b8ca5d136e293c52c894512da10b40cf430d81f61a541a680191da6057a135c449089609a472e8485139a283c50884b3125908e692d807c834b0b340afc4970e2504362da83be818b01f43038019018a289413d810d01be0692086c0c5144a092407d8021004e185430792f725ea47d417b8bc927be10d2062c6190056009c30a860f06fe03145e482f725ea47d2062c0fb22c6315c85a8791236e0d3203ec239021a01f44b083b31212166477c844d089e0314649815f246e42d48f290df07ae1e343c887b30e4e09ac4cd94ad0e8d09ae77c830d258a09aca56897c861b296452889fb197a459420f83b884d74b1449589f713d627cc26c944882bf03141258619076600ac1bf815f12ee479497889bf13764b145e489a282bf181c00c90e519263be4013861504d64b0c17b84ef0d5a039c0af426b992624242cc8a27143e514c51540c5992600841d9860f05460a7c303801904f61864015837f018a42d486f87b307f6122c0dc91e50e06073674794ae818b00841d9860f05460a7c30c802b06fe0314106860700320a8c13d8ef90c32112c22684ef21be47943d9942f0e062df454c8566818b00841d9860f05460a7c303801904f61864015837f1212166477c8615087e112c22684ef034a1ab44d48a13144e287c07984d90d6e09143d594051c063e8c7978f5d1df63dac32c80c501560dcc1b886750f8506968f2942f0665060e1208081276501f6086807d0471057e1868a1f2296289a03ec9090b3201f40af8183216a18643038019039a43940d28409144a0fac1f6894d12462524381842904d5102630c860713ca24a4214880707ea1c0c4f0897904d71bbc1358f4c839b092c77c923708761ecc649843d048a1f9c20481cd13b910f64ec83eb1279102612287e722ca226c45781cd13ca272c4f08743083e466a0e6c3d70c32181c30a860f0896113c97183eb126e25343cd8948834b267c1f5892683073be430c802b0c0e0064490896312b2289413d895112da13640c19237070206220c1c96d12e61664303861512aa1aac214826b0d2e1e1c7b585eb12d1057e03e87b123ca24844ac8251087901f6484819900fa060c20491b9034a07341f6815e839b181c00c827b033200ac526817112a202041f18d451aba0e946d441a5a3ca25c20c1c07d121209042cc844b089e057c9718a2523ca259c4a883e7030202040d287ef113a17948b6896882bf47944ac407d92123be430c86070032060c87281cd0e461c0c29b86ef00fa28944cf84291fda0d7c4ee407d87ce1c8c303801921ca06648dc807d133e25e41fd808104d6357203ec7a107ce09042cc844b089e4b8c03e808112a225dc4c5842902be1d244c485bf131d01f6377860700324394225844d1a2a37346e58d6f04b201f42148db880fb10fc4d58c1d095a12ac03e453787ce09040cc8ef9089611342278a37137e279407992e3144a29248dc899b03020204135835b034a22246b287f1095647ba0e6c1cd081328944ac89e103f7092c97841cd8306066448491b9039a02048df81fb12a107360e68951132e07ee88c8978839b181c00c90e5039a0d6ca4f41cd92aa267c88c89ba83071864015923707023be42cc890903061f34512844b089e4b8c12081cd12ba27fc4f7897d13f6324c37781810e1a02041f18a7b13e5073630c8607005648dc1c08ef90b3224240c187cd0e060064512827b033246e40e68a61237e107c6dc8da5072a357a0e6c6190c0e00ac91b83811df2166448481830f9a1c0c00c8a2504f606648dc844b089e4b8c0fd8973039a092c1068203229a05da0fdc3e70b32107c3a187a10dde466c47588d703f64b7c4b341fb9e9a4a9410694ae830725644f289cb0496324c86f841f086a27643d987e707ae17844f0410d847224242cc8ef90c3200ac00c844b089e079411e8537104a48dc0c18199021a0e040b881cd081227444e585d501e6107c0ae842f03961d0c0fd87f90ffe1f1c476817d0302466c4ea89e10e2a156a204c61900560e040cc823d1df2181c225844f25c628943e691b90e06102404091bf130e25f44c583e70baa03cc21781cb02ba3062204c607003209ec0f28199005605c430c8381096107360cc86190c0e00644f28a250f9a46e44cd827b0e064b1a086c183104a48dc4848ef9005618641d98383033207940e68a3713fe175408641cd839a27a2113c17f0862201495a41cd847a16644394183904a48dc4848ef9030603cc51b89eb1266201c0e692c51469060e4129237121216640c181cd125228948dc892b039625342128743047a079430c802b0c0e00641c0817104f61f344a487030f421bbc2588769022a448479141cd8c3200ac1c089cf031309441f5818929aa0f420c1cef9044e48dc226844f030607240e681cb13e224ac2cb878d23ad089e2e785d30baa28c44998565145d060e1d99237047a3be4010860f0812229446e8801100e089c0be81830b72200c4d9829f1361200e403916d084a0ef452891831469089e46e8431044e20fc42488030b7327fc4fd83dd0b71200e7e58a6107ba511a400c431047a2534495842511de186430386150c1e112c227817d0306) (ReplayFast.packedGroup 6 0x5dc23486b7125a10fc50240c58032136401080c5140607ac35b40c5818a006401584d90ad205dc2b185eb1406121c5ff8a16890f181c08682fb0c2a1ab400c90e50c3200ac013844d089e1d5c5fe83bf07020bdc075846d8e122a7418544699406133414f84d90896113426884690ade11b2234c29f09b611a2086ca03021a1754224844b0d6e16fc0e28b3e88db11b469b8a1288db008422480190896026c6dd43f1853e13642b483f108d3137c2f0891287e313642af8569148a066414f85d500420064225844d08da1adc04f809b1a6e28c423487f507e240f2236c449089601ec6dd443f82c6175426c8449089e3b747518739095d0ec6122833f89c24902086c33f021a13642b784d483d74be404f410d867e26a400c84d90ad200ac2b781770bd6158c08685b7061a34e40f5430d803200ac0bb85d509b211242278a07125a2814504816309ee3a9475f8ee50e72149477441eb803200ac0bb8173142e073e2248163039e07ac041890f09ee24420f5ce571aa1073e224844b089e375c76584871d7d05ce30c86070c2a1124307844b089e24d449b893b09ee10fc6eb410d803213642b4802b0ade05dc2f585630c32181c30a860f089e05cc2da8181039e24d449b816527da24ec0868709246225320e7c4d90ac613342ea846d02ba073c1868a39145a24342e981a1010603bc3f88d5103d645620e7c15d09b2158c0e7810d0762290c2d1890e8763113c9f68a1c839f18643038449089e1c2429192310e29060626c856f0ad216d400c802b02ee158c2ea844f140e24b4502818108da05749f681a11412246c3f6810d039e10743a683b1142105ce2f58a0309b215a450b80c5003213642b4802b0ade05dc2b186190c0e11242278bff021a4a5c38482330a4612340b9433f867e287a079c59b1416133414f85d5122613c4079808304824a1477c87f1138e1f8c1ac81228b7f135426c43f187e2276219fc5bf00f61bac14f84cd09b21794483807d0bd209144e0889924721ae41ac80f1104e260419f83f724bd16fe37585e50b7e181c00c827b00fa433c36b80210032260404e8d768daf13641f68981139a1b5c48346eb8bca13c477c85bf219e0064010809d0c0e09ec14f84d90f661eac2ea880721be122c491895111f6057498245bf89b20fdc2df45e5a91a136214fc6eb0332283414f85e50baa1364010801913ba05fc393809b122e020c35b84cd0e8e293ca258a5d07ee4af23a3c6eb0332008400c87270136283448b80830d6e136401584490ad217ac0bb8a3d1bae395c0b18d508e4f0a7c97c84d88e2b020c48f46eb853e136497882511289196600c802b02ee175426c8449089e24f451d88f102c61ce473d429f8bca264c010860f053e136401086070032201c04f86588daf0064010810b013a183c14f84d90c3200ac303873900fa2704140837f04f636146aa83951ae91ade224844b1b751a5603e89008cb309ec24545e589b20fb42df4085810a241c0408980810b021404188fa89ab008400c84d525f2026a26ac0210032027a0afc4d502be1a5c3684583900e13620b9c4d90ad20954015801918ae04e40b985eb0b06300a2f0c44b089a133426884db1a6e28c2204c7970ef5073e0e781cb1412257c20485b70ae50316225844d018917561eb85bf834a13622dcc7a523d903be07789428b47168c0418d508b6b00ac00c817312c9136626c8a28861b10cc18645838896113c2c185250a3e424a2c1c44b089e425428c909689f71c3c27d4179a3ca05e22b3c7950ef514de1208b3889f70f843dd41118b9e112c227811109f51366513865d1405135635b86b912163be448044b3a1fa416a257cee30a3e3af2256c2432389125e1eb846f8f623e5a236c23b048223e2204c5bb17f903ce07980f1081110fe246849320dd10f63a8877a885f03f4265440994623be44e343b9805600840138019125d0dce021863327923b3a1b8c717079d0c3603e89c484d7075c208425d8c66346a11cc0350c5a4e9413641fd8f4a11ba0d2c7b3086d067e319826c8313191c3fb415f8b3216ac2ce89ac818b139c69b407d80fa031411c8ef900560064225844f04a6057c91b818902e245b421d84350f660f5c0cf896312e224844b9896d12d213540d286ef04864b8c3758966833f094c21d879123ea0b6c30c86070f661c0c3cf916d246e07f40cf8a5514a2521449e41fd885610744ff419fa46e07f44ff89fb033e24aa0fec23f0c32181c381825301f63be4224844f039607f451b8a61129a297426a825d02ba317483d425d947e18643038703246e112c227825d13fe27b449587a102ca0f9c11d937b130a4b8c4f7425d8c3200ac91b838104ba09ac2c1894c84d7072c11d815d1d3a0dbc4e989e50e861e845ba425d839610bc30c802b246e0e0477c83350c0e0064225844d089e4b8c512827b1cba09741f3823b02ba3b6c68e826b146e29242578c1884d7057411d83e703961d0c3d08b7526f628e212ec44904d2112c72e82fb0c32181c30a843f0c1e1134227894d12662d7449b85ad02ca3a646cc846d11ca3ba476d86d70c6609720d2c95d12e64b144ac41898c3200ac0af9237070203ec010860f031252b414f86950699057e18681a5012e057a0d2c253061a4bc45128ef904d60c3407d8695034a0d32135c019005605c430c86070e06)) (q (ReplayFast.packedGroup 6 0x648ca442180321e0210cc0190431106e00c874a8827006487f418d803206320c2c0190309101e00c86b287e30064385402d803200b21e6c0190c390efea509472843b0064a03821d03390ef6a4e8f0e85bb08fc16e41fd847e07f21b9c51906e50abe1578fa68773010c7e2419f8086067a1d8c7b318a50dc63178406869f0fac423433f8a864cea186c2cb0cf90c2e00c8335089e475208fc41d023d0b763d290a485570f6ca4942818486231a135c5f32789079e17d81e684a310ac296423d857e2a7a0ffc23b03fd089ea098f5083f30bfc15541e3847607e2063ccc11e35007e07e90f8802f007c8f2801680fb1eac1d84017879a099c132801f2392005c03e89a1018e078c1b7899d0f62496c1df842712e9031e1338265003e472420d407d84ce099400f91c908362cd41f84017802e01f417f82fd044d01f600f807d24b623f203ec44f06b226d200bc01f002e496c03e89a6802f08f417d826704ca007c8e4844f004a005c12880e3120a031c1a88e14847b0994130823d08423c1c17d826b166a1062135c265047a10847d74251a4b6007a11ec2fb04ce099400f91c90836113c4b5835304ca3eba113c44f04c2098c1328f131e0e0cdc77a41e3889e099c13182651f6a3f4419b8f8e810743cc4374029807a4cba00fc44f04ce00a41318265002e007c1dc822703c6020c4ba89bd050208f4135841312a61e341288199085605740b88e6c847b007c1dc8083089e078c11389750502099c13189a108d20dbc7c741e38c12185c00f83b90d56078c11e8227003e0ee4041897505ba197c4dc42dd84ce098c1b84083847a182430b801f07721aac041423d844e182430b801f07721aac227826104ca26444da834f0609089e3048617003e0ee4355825304ce09941df92f908761e3420981e3044e182430b801f07721aac52d80831379089e11380831445089e4dc92c51341020e227826104ca020a0f1c44f04c209944ed899d01070d4c182401f889e099c304861704ca007c1df84570106276c0f1826b1392089c355899d0d2e108c16e8fc2844f0994130830c83c7115c041801f077e276c3d18903089e09841328957047a078c446916d065a03044eb8693067d078e4ab82610c12009430b8265002e1aac071899d085a0c2a041c0830c36099c1308609070e06943814083803e0fd41fb86090c361c0c133802904c2099400b8083153a05c4135830d08d1020e00f845707ea0fdc304861b0e06020c227822706b2099c13281e304d651d4133929513f1078e133802904c2005c0b881e30dde3a3c4b7894702ba3962113c2670052099400b846d12320ef4377890503c609ac0b84083922a113c078826704ca250452b8241258a27d4041826b0822292c4b581c90ba21694215822688af007c1df891d13c6121c1fa845714b5121e954861b04ce09843048703070d0efe133826307d20efa22bc94b2552297c1f0916d14a61384a24401f9306007c22b443983962dd204cc24b24b1007e30d8267003e098430480170132201c2578703087226644ca86ef090e0e1c0dc81e28873182430d87030872297c32f8a5a8873113c133826104c60e1c0dc8a9d198a1bbc747843913bd0dc61f68370895f099c1318ef288730a0477a4251889e186c13382610c12185c1318611137a24941288807087226e438183eb0dde26741408f951f3a0e3478040c792b6031c482448784ce099420f842b12f609ac4a7446d84ce099420f842b120a09ac47b4427803e0984131801723ae3c4c7c18099054e365220dc41b1342109c4ad441b883610744a9446988d2107c21489a088d326f420d89fc88af0984131848a889f270c131826526220d1c226c79124d1112e3c892b6889339147a543f184c209941f88419087f37ec1808f0688330bf41888e1887e3098413292cc879f3c841d58e8a879b098413283b9234e0caa1dfc3cf079a1e3c37c43b984c2099492d830da86a0cb214fc3971e4d09a620882290d62104a0f1c26704c252bc7a6408383c6020a112c3f90e09087e1fc83f7014107ae3628686839f154c3e24181882a1044346920e82ef1cbc39a879c82e7083405b920c82bf069c69282d28223191431382a90cd103be02080ee821b402474283ab1e3503ce2708aa481df285422b40c58096027204fd1471f3d021671e905f03e23ac2041c26704ca1d6420c407da34e2232015c1950e4251da013c485091a36ba010c62f08ad00662c183b908d20a7c03e80210486523c45287ab0032088c10f82250221006614f84690486523c08685d509b24714915815d00324be41fb80c5004e057c47c8a4d123d009e234810d053e020c8b589c08033090c2ea8469238a058c0ad922b010a433c085807b09b21ecc3038019021a0bec8728619005611242258a651f2e0dfc39c8e5d04d2122c9fd805f0c4a4e32010c02700fa043414f89c706a6196401386070032043417d90e509b20084224844b14160fc407992f9013e1e2c4c740c5853e0d4c1af8694804f13642b18469021a0a7c2ea802b004200642b48177018a026c0f585eb0302009c0b981cf121a28b41af8083250a03bc1209254804f181c00c810d05f6439430c802b004e1854226844f0eae163c5fe83bf07020bdc8ee80e308d9060626c856900420064062809b03d617ac2b181810b6e0c320f5c0190056) (ReplayFast.packedGroup 6 0xbec54783e9295a249c7d68e8105420b5204ec31305fa0c3c17d809d125e094c92d89232596483c830860b0572189c4848db7195600d424a861b20b124261878313013a0bf4497925b12464b2c129843b05f6483c3d98909024a0244236936f178124be8b6809d06260c3c07182fb151e0fdc1f494ad020624bc33e92cb016a418486091df098604149a98ac4925f027418982fd061e3f0c2358d5b0d9e3eec247945c813b0c44189830f01c60bec20c8e3f1c7a19f496482b90026006c05c809d22da4b941fb810321f24302496c1c51f59027671e92e5013a34c408e84951521249e1fb83e90206249a495d49b01d124a674082a0924f1ec42438b78924b1efc333835120a9248e17d86af1f852426189830f05f6069c547812b024a10ec3c884c9124619f4965890920ba418482c8eff0956431c5fd492386260bf41878fc308d63ef49bb86cf05723efc2558bfa92430f049a9491d80ba19149cf4887a3d2414a071d3d5151e0b6417d80e3123e0bec44380e3123a50f2443c2fb01c6221c48fc04521352426022806b1211221e17d888701c60c4c1888e3f123b4b2405c80bb12373eb448cc1b1038208da48bce3b1c7212ac71e491587463d32486c7291c81242690780b50c16243417840e3a7aa242416c8915110e3c1c1808dfb05f6011498490b501c52456443890905b20b4c03593d50832011417d8914910f4f544434915813607040d889139092039a488c625095643dc22a4887862a0bfc18788871bea242e17d90b501d1221e9ea890b0d0a4b2c18a830f110e0bec21b92bd0f661aac1df890f8c6a1ca4705490ba7aa242a486c017005a0a840ed83750301242e17d831b016a0c5c1878887216a49fc1cd8e6692134f545474887910e0c3c17f8317062a3c1479d92cb1bf1241e2c18236920b052c01648879e6a0bf418983111f7240d49658e32877b221c1de49038c4e18847044901873e0e8c79148ff873e3c6a071cfad01c5134e2698aa491fb2e145c0900691f7381c7ba8f1e91f307742c948f78cea4e42454c14f032d21a61cf83a31ed9134e26988691861134e55384d31891221e1d5912090d3135c61a44ff862221a2253c5fd0cde140c2be84a6893b217443e849d001a13fa434c11b0076221c3a04837829e08da3a0c03b07e517fe33a883683a30eac74240c783a2031a248c3ab1d61121e370837e836b18a433a84450afe1b5445485ff10d21f043a0419b89220adc30c408d83360b0404641a9809a06a40da8849090e03941008800900b201496a48ef9ab618dc90c4135895e04d207fc24901f603fc09948ed845a487a14fc24f01f608da0e6c1cd053e3962243c0171092013424380e480df01cc03782368d7b08cc8a890cb0d7a1322475c3231a4523767a58393203a0f0446e48e5881608da46ec15b059a071446e8bc10e720fea46ec2cd236e18048f94881858a191444045398a563adc28f852520ca14e483348d9903a080411b48cf919e236477485251d7d236628c851b1d89233e5988eea918f30bc345d4631999128625184a10d16164a455c12f08d9223611b85831119229609581250fe208da343c01f08f908be11786868be708bc2f94177845e05da450c22f19b50876117821c911b08bc8804889845e3d92439c22f29b1198e11786628ee308bc3b841c3845e070a436c22f11fd212e11793f2909308bc5344847845e306a412c22f1d212076117940a900b08bc6de46e1845e1b82401c22f25a511b6117846c82a308bc0a84457845e115a400c22f22191fe611788d8884308bc2104413845e104a3fbc22f21e11e76117879c846f08bc11b47f587ae0b1c8a78d8c81ff08bc06d80d5030a037c12380fb046e198c2c1828d01fd1fc6117820122011fb6117868708f91b3636687468fcf38441658d308f8f151499b47c3a24a446a3ddc80f0f7a4e5a3d7c32322f91e6e36a91228f1718343834781855a1e023c3c31f165d1e06249888111691da6312935c8eb31214597475380224a3a3a5c5412811161642e887d0b091d26040800287bf0f841ef93748e8f0c4c15b82388e83127400693ba88b3189402084588e5f452ca47472795ce167456f472197f216745f84715a7822d42385c709175616745d147098b3e16ac67f46ad8c26181435646f98c6e1ab237bc011276d175e2eb87af0ea217ca375c45f08ba004488e46d7a4ae0282259d329058e12ca35bc1410a421402359c78d28051ac67ea9009072a3c6a34bc6a110da4cfa34ac8a10bd11a3e7468e79072a3952343c07519d508462c182108cfb02fc34782f4853f0a7c7a6466d820a00b221cc743087119ae06a80db0309196603680c48c3b02d49df461b80be047482a939c8c330c4c59746178282140a0b8c201029205c230ac0b3119d16e63a0859d115622642dc460f8f321e4439e4607903a06222fac66d0bea19aa2f9c64924ed006600c94d28bcb006437b45e1803247322eac0192531078600c81e08b7f006494345b780321d4a0eec01903b916d600c94248b470064939459b8032498a2c1c01924c1158e00c921a8a9f0064761452d803230ca291c01924cd077e00c81de89ef006493244d98032153a26ac0192425134600c930c83ab00640ea44af80324c0a174c01905d1121e00c923288db006489c44698032464a22bc01924e9109e00c92148847))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b8a179c0a305fa0c54701800705e60c4e94991ce85e7001c05182fd062a0f4c0d38e030d9e0b3417e8315014637e4328843f000e0d0ca1e8685002e0bec95e843705e642d467387b3121e10b45cd430f8d46380217ec0a305fa001c949944d2526473c7a242fd85fa028ca1e83131e821234242830f1abd0c4e05182fd087e50f434282fb00ee19443e2854d06ba24f4189435d814650f418780a3287a10fc342801706ba0f34369937d268639647a3876922be1ada1aec0a3287a18d431b8f4d1e7e4df49a18e591e8e3c5c81d910e8623158404d42fd814637ec17e831086271be479f43119abe045456842fd814650f417e830f9f9e3cfa17ec0a3087e001c1a18dfb287a0bec01e82fd1e8a0c3c1898f410c860c445684313807a18943428017268e19440d38f290f8a3d0c16684a90156115479a885110a621743de849b0bf219a43948f4d0c6a0bca188c35f0e650c3e1ad835d15ad0bf631286cf0236530c42987bd10f2138c25482fd272e3ca47a042fd89520a8c0d386a3095504463cb8017008a04ac04881df0a5a1052051c313061e028c1888e3f000e0cd417d82b909224a4c7cd82fd01f60d3406981030e46237487488b302221fe444348dda07e1a6c6db907720b10bf6003849125260c3c051831305fa3f0c1888e3f016a0bec46e892d013a248c829492da0c2122424a90c120b236dc1e9806d0aca48d246ec0a306260c3c2488f9b000e0bf47e183111c7e0cd417d809d20a623746db891f8a720d7c74348dd86260c3c05182fb062238fc17e8fc3000e0cd42488f9b27ce0c3c189862705720bf47e183111c7e0bec83086cf0f7e247c6db47f9891e124c830812d1b6d12462488313061e0bf40518fc3000e0c4471f82fb06821fe409788dd1157013445548dd9d6e2f041cf8393206a40741e086df06fa0dfc2058836915722ac30a806e8ff345141a0806b025611b475b88dd073e40d210ed235048e0872248c313061e028c17d83111c7e0bf47e18007068203a47a78491016a1fe4103807308d9124675b8bc1073e0e4c81a93a9203911ae2498db086f3517c47240a39266028a178caa9069906be1bc83cc8303124483140a385f624ac05140e383021ec41fb81032701028e1878311000e028c94991cf289a38f2051c0a30d0a0c4418782fb01c6001c188830f035e0a2c147916d295a0bc42798e3c85e71aac9f883cd0f621012178c48f0d9e2b5c64c8b4b023a34c48db83db1c6506be188830f03ce12142498e39034e34c20c0c435257a08b4a5d40e38df238da051c00705f6028c003918b09da473c23540a3a99e2aa48fa409d80a2426a003c09d01c60bec0d7943d12860bcc17f83171e1a35b490780b505e20b143058603000e47a440b80a3025e250449b4007813a06bca1e82fb05e60bfc18b8f0d241e182c4a18d6d058a02d417880e3285a001c7b58877092a06045f4892d05a90bce4a1809d035e50f407182fb1abe3d2c31086cb058a0c0c783920f0c06028c08591e91e7e00dc844893d238622045f48f4105e63bd24a1c09d035e50f417d894505fe0c5c786867d155e483c05a82f11ec6182c4a1812d003e50b47b5944527863d624a2c09d035e50f417d8f4b0d960c0c783867d155e483c05a82f10c16250c096801f1e8a51147a084ab0912334a4a1c04505f62a3c0ce94ad0496075c400809a92830b541f4892f854220940eb92d481470bec90786130c1602d41788a8f05aa0fa41508011003a028c9eb8bc8925b0f0441282a104924baa484c2d517e9001e04e81af285a038c17d8a8f05aa0fdc1f4810326a6001c17f83171e1a35b47b58f590cfa04747b184c32725001e0d7809d05f6357c7a58f451e82047418191c31e0e001c484492585fe0c5c78641af85f6535c0d744ab9e8612ac7a047338c4a1cca21fc43f05fe0c546fa49098cfa3d0a179c3e926a506be30d81af013a038c17d892d125e13344a082ff062a37d469492c90d0a0b1400d802305e624944844941813a45b40718dfb1abe0b1408a890915aa0fdc1f494ad05aa2b6455e8a6f04fe5252497c92d013a06bc49783151c0634a4367893b823a2b5a497c09d1e8a37ec08d89298d9e2b5a0d7c09d01c60bec494892f2596356c49d81af127a0bfc2498d56927b124c6af41afa8863eb40df81af109124be04e82fb125a24bc17f83151bea34a49648493002620b46fe492f813a0bec6fd8d5f0602124c7838f3f29524b22496c09d01c60bec497809d01c60bec6fd8301125a3c1a494c09d12524b2c6ad846b091e24ee79f82ff1e1124a604e8929126a0c5470184951a5124d67a284951abd24a604e80e305f624a4497c2ff062a37d4496c92d259124a604e80e31e8a123c2448f3f1e82249e02593ac924b0fa416a8927125114e602e8645058a00dc312892488330054243409d86260bf418780e305f6027420c892f021604b409789351f86438c6db920f0c4e182c30191e920a6124c92d843b0f6624dc1f494ad05aa4dbc150906b00b214e4a304937a68a2fa249ac92f12670beca6b492f9dc20272491c493288636da30dc2fb125510661888313061e038c17d84191c7e4b243428023017202ec179861b04a6496c21d82370d561e34302841507860dfa30dc30f06220c4c71f82fb08324b24342861b05e524265488351179d186e011801b01c6) (ReplayFast.packedGroup 6 0x12432b91d11da603b407d829711460a7c30180d3069602ec17b81db0b450a2e10e8103000e0bec04681e7a2ea079c8be82128443012407680d30baa0d3400e9188843b023400382fb11ea08740f3c08d000e0bec0f3917d11ea1c4a10ec103000e0bec046917522fa06720a7c08d18f5040e003808d05f647f2071c2c50e65023617d80e30606040c7108007029e0234081830305f6001c2a8819d04271adc236419d862e0c541878e46811b0bec071830302063884003808d029f012416790e50c060bd4a5693d51f5902360818303000e053c164821308da0bec0718e210cfa15443b4819d22da52b485a92bd086a10dc9ea822d0f221ecc1df821d09e2132c9a987c5222223045748625121a0c64147808c8427038c85a92bd27aa084a0a7c10306060bec003855106bd040e00381030606038c17d863921ca004c85f8551060201241ad849306a60d74164801500224af421a843723ba1aac740822904561e3c20b86130441040e071800705f618e48728013217e012443f83030aa20bfc18a8d2d1c363784249842905920e6c0a740e3800e038c08182cb087d040e081830301c6067416b828b0e2652b417940e38206038c18182fb000e154416482cf252611b435b82ef01f62f0a081c2fb000e040c00382c925260bec31c90e500920044071855105e20bbc0138c6727ea11f427883492616175c74042efa89a473c7cc904f06a636ca071c0e3087e038c1818313033a0a2ca56843727aa0bba189c0e3000e0bec081c01702064af423540e3862a0c5c18182fb000e154416482cf01c6391c1e9830f892634ea071c00705f618e48728011059e0b2418a82ff0606038c189929327ea38741a2830e8627001c17d8639059213ac1a440e385f6001c2a8830305920b3c21480e306250c0e181890b27aa0c0e17d800722f6180c3f3920f2662154416482cf09c612ac1bc86f906a60c0a271c2ff062e37bc27147e785f6001c8bd80d3009e501c073800705f645ec069929105924f523b4d053063238da180ce3706023eea37cc303092612aa369d0731b8612146e445c19b1212142498d8a843b001c165827f21f22f5c2e08f2915ae0a3c10e46b78d6e0c642498e368d6f124c829465b950e2caa2e0d0f91e5214e629c85c11b6514e629c85c1891212546d8421d843a245c5694589835a06dc11b446b886a0c4c6e34027804e11ac8264539891a415a21fc435086e08b4922442d8ca6106a1afc3d308da0d7c21f831906a6414a1a8ca89159a2bb416e8af48427084c29c8351191e10b45c14539951210b457a44e385fe0c5c7be8d8f06a63f22181cdb70606361a255cfbb0606414a236cdb7063234c221fc3531c6d10a617f83151c1a34b41a98e1a87a70c5c18a8d3b1c26391c1a9c91f06a614e21bccf7b06063e6a1afce1106323e6a1aecf7b06023842081c6c302050d6e6c383011a610d0e3c68414862718e446542f3886e0bbe3d99478851f0c6408a8db684430e04469421d8fce047471e419d833a0c5c18a8e34829f053c17f83151c2d084e1af835314fe10b455d419d9c660c6481a414f9c660c047dc408d811a3ada051c5f11001001e0038ee1029d001e179814f000e03ec051834d025e2f12083c18d046d028e179814f000e03ec08383d3016a028c17d819d043a04b46af812f002e24f42468f3f1e820144109421d833a0bcc0a7800701f6041c1e980b50146005c17d8317025a35b40978817091a01447ac821381d61f1403b859a833b041c051819d1e961b2c666419d820e0f4c003834305e6053c097812d01f6042c05a80a305f60c5c6b682c522da496c21d87b309d20d741ad8213051e0a2c0ce801500a2036c37e8f5304420bbc10e84cb1eb244f402f87fd19f6518210ec0b501f60d74110812f0439088617b837b26de2a6210ec379071e3cc2109c42917d5067607d828d08da0a2c1a180b5002e03ac07f85830b3608dc10987c51152132c2c4919c829f0bcc08383d3016a0bec0a78045033a039a105c01d0b450676003819d029e0bcc07d812b178a0d320cec2f3029e011408383d3016a001c00b82fb06820d0c035820b043a0672105c14f05e601149aa93d4829f08840a7820b0626001a110c10701463d1418b8f6a829f082c08380a3285a053c13f800703ce2b5c14582d922da0fdca568c9907ae337c6728b4b292a05fc122865b25cd053e0a783171269053e6b684951ed5041e179800705f6041c178892a820f0bcc0a7800705f60884357940724b61abc27984ed01ce03a412685c12316041c0268ef7100644da0a7c43f05e6001c17d8221280e053ca1d44918f2a1e3439e414fa80e01142d182fb025647d489b888903b6053c8d686ae8893522c24784951ac110fe17982fb0d5e299c105d145000d08161058205046d0f4e051892508910bc607d94cf05e10d7609788aa86b7028c73383171cb10c464348e6082071e643c880d3020619fc58c85e50e790c3e110834c85e7028c179893328790bf68b684e885e73b8405182fd062a50f40038e0305e6123c24484951bfa37fc69486370096118c036831107a50bce05182fd062a380c36782f3127634a2179c0a305fa0c54a1e843f0d0a0bec37c8dfd014610fc00382fd062a0bcc6ff92cf1c060d6c31282a3273a22cc45c87b910b22444187435b8d9e45b491386cf06b6)) (q (ReplayFast.packedGroup 6 0x9de05092e501ee4bcc3fe84a312e602848b4827706661c5a4bcc00712f109de05093d512e6028497280f722d2505408582771fe21ff44c08261009223d48f989530c0625f24c0d0070c56389c01e8f1b11fa0ccc4c0867d0fba3ec442d88c327722c1433094109303389c47e833326ca19f47d8497381424b9407b92f312e525e615a8b2e8e7b1eb439e497388b61ff24b3c96709491fe63d887f886a30d4457a44a3a3e6180c251495197c62fd426d8bf2834705740d147fd92a242cc0508b3712a60124025941504a64b6422b916912e6069c38b897917c63b243fe834492a302844b981a71a6e25424bccef112f20cca4bec33122c60be43c68415291a0dd41fd497b9a0234241288ba692f345a4902925b24b925de39c936f2121135e8a58ae309ae33b2480c9011caa0e847464973814242cc96c8b37282a094c4a98457009209dc4b8ce8512df3c6c1d28fe484ef028413b941504a617744a8d16d099d0f3e1e79014899f133c4a8496d87263f524b5cf1907563a0a4b4c391074e3cba4a7c0330ee1003e313800e91ff23fc7424737a49e424238bc0071cdd1aae3d987170d551a3e003894e83c31cdc0f043bd877a1a3a4b3d415257613224b2c4b526ae51124b1c7ad0ef5258682f8e4b03de3b7a4afd4cb12ad1dd63ba92ce92ab25547cb495d88164e3c1c1495b83ae222225dc06d097503ce62180f3188125663c884e90996255e0a293c726c125563c78b6692a712bc97249519652332a4a7caa5177e0d84621494b800e3024a0e8bbc8c9b252c326435195120d442128acc929b25341ab83611575253657a8355191d0b765b88c0518020b745f0494b92960d5c1b08ab8929732341aa8af292930d541b08c80928f2f8c667865f199925165d3865f1751158e30093aa8427084c2b148738c2652aa398c65f15c90d9631382b906c90786398887303c1250e6238c4116ee520461346ab87da45c221cc41f0871006600b80188b6b005c2da420b891a1aaa07fc3410415025e04b80fe9283001c99a42e9802e0ba2211c01708450d8e003836286d7001c1b5491d80a62472145c323051510f63d8843c8773001c1dc493d87563e922e9c5d32519224601b8890927710ac5ba4365800e0d9249bc31f28411efe15987be8a47099c29149359cf63c441d58fde8067001c01941db800e3954745831f1bc506be0ed81ae86230c44822492da0c6413c2958eb0862b0c545f948798dbe21e2492cbf70dde2fe2491ccd1199e2e645a48cc907a708ec1e9491f87a22be40c6491da7123b1a181c51d0606420248bcdab056e3cda3fec249282a04eca1c92d90ff9158e57c85629223349416c459b8b362d5a2e6cb63168a17345b241af802e06bc20b4315862a2fe21f9c3f324a2446a20cc41904f5243e00b84ae921b3f6c1628da892173d6c6c948e1999e32bc66892c5192923761bd90db06f9234e0ef88889197322c6358c89258a31ca177c2ef19c506be17681af082922ae9a982d481a7077401685c901a5228e5d48d0b290232e2444c0bb05f10c06841830120fe233a443d1b11a71220e0988129046d0bde17b879c877b056c1de42dd884a0b7243fcb15187230543888c3490f31b740ac421d9ac608741d2802690d301bc14e481d81aa036c01647fd966e115a3fcc74f0f39071e0e3866b16391f9e9ff87e68feb1db428792e28fcf143c97f84788ed307742c84757831a00b411b815307a902f60ee80bc8eab2db45848beb04a22f9a399cdad057e3ce21afc88306bd167e2cf8cca8e3f1fd4977471d80964d2a38dc71d0ca51be674283971fa91b9e026881c8da70f0c0cb46ab8c4e1aaa015c02b0af11aae01a86aa8d6f0acc48e46ab857e522233dd399091212546e44305800e0c1230ac63b21cd103e11b840f0f39183e6ca84931fc1175e6ca82b31f051756096831b800e0c6c7898e25063e3faa2e6d2c51679166e5ac8b43258a2cea293c4af286513ae0208e5489c704ac2714311862221a41d08ee2877f0efc66544e3824a1fdc1f844b384a631b2255c0b7099511b61a981e7809a18520eac125025601140ea80d503cd11ae06a859a887f2d840ae8bac8853101c11b44058c6a4dbc35540eb909203aa1e9c15d0cf50bbe65882ef192d0efe64a8b490e22333a1aec35d090d0de62ac835286bf08bc23f429980de0a621aec3cb078a0b5a1adc531266d082e116820a86a704bc0938236841751ec30588248037006c1054345961605745b743138626124c69a43198b9a17242978756862f2e7c58d431596de23845ef43139c861234699430f8fee115a181c527119d0c06467852b21050bfe34087550799082e008820a85eb338c17a8ce885ef101438e83cc85eb2d343888c9a85e7071416942f18c260bda177d2c519c10a7e2f2860e851f1ca4259428b809e426a110c5332709087610e8493090a352a10ecd49091a3aea109c71f0e360f320f3c185046d06765438158829f1cc439b879c82071a141e640ed82a21b9a069c1510a9502363679494800f001c17d808d11ea034c0a78103000e0bec046917501da1be40f3821281db03b4069814f0206001c17d808d22ea138c0ce81e7a8d6180c8aa40ed811a034c0a780070a1e0c34081800705f602348ba8027062e1b4a069c2fb002e001c04680d30442087408181e681a7001c17d808d0516) (ReplayFast.packedGroup 6 0x413c831892d0041065686e8793041100ae04f925d09e606542bc857b052e0ca431c86a926721cb434084c507f609ec008802b0aa611f42a590f90982083c2e4402b8056141c10b8922832b1a0c0ca879307d20efa0cac57b0a6a15e404f887324ba005c20d923705ee0fec204819525c6075c125816b02de08ba20dc8730d0613cc4df44098ea62f8c14e848a85ef0fa416a90dd05422f243a9409f802e1a9c35287b1087608ac04f87390af215ec4c385f325d9027e3d8843b0452102414b83252342027c1d883f70d061ec421d822d08120a5c19286a704f60044464802f002a0ca4279842d0a2e0dec4a28117209e418c010c0211d610a5e34184f30301027e3d8843b045608a435286a70d06005c3498579130e027c91b8751234210f417b83250b3251dc35a8397052d027e2bd87b10d4a005c3538579130e102421d822d23ca1a0c349847506520c94262827b07f6005404f876d068e237c425854b0d6a166414b4409a3ca10248ec843c852f332c66689670da1027e35384d90056106c14b8967013d1366211850e898b0fa425fc683077d11d623a83fb1102073223ac43b045613cc1f481cd05aa0df446f86e111ba27542ad84bf098d10b620487b1087608b411591e50d4a1a9c27980170af615542b985ed07ee11d4192827b0022004c00a88c906f60d1c2b3842d0ab6171ca0784c509b243044a245678aa631e223ac4f3039a0df437088dd13ae1dd432544098f6210ec11591e509e6238c8ec85350812267c23a83f70f261a0c10444758ace1ec4279857908ea156c8608f290eda0efa440c3c113ad19b64658c6919061c44596462f8cda27021cbc3e9115500861cb80210c5e3e3c4408da48b1b16349a749e795de27965788ac1258a2b2a17fca6b14ee29b49628a78835f0c9431c801705fe09a40d7837e93c7401472581151ba10d565c1835516e1278610a919f1111277e7f98ff70a363fd24eed293252213b2473c6a311cd276e8c5814517a527663a982a08a4f515429394388df706f40e6420384061bea181c26506820a34173830293af0b542458be293ab0f049b449d3871e09dc7874149809a2c6c87681490821034e09780d306a50786439925d03c21cda4e8cb1b24e2051c0a4835287df0b541f79352939f154c2894423a3163ca42118f0b068d27260de9314928b251474b83a9205525161c783911dc5045e08b89c8813f027c4a249cd9e362cbc7f845c38b86085a4e5d3af2601272617d8e251b2a3ebc7f080a90c4a2242107c233045a083a293c16b02de149a262c4c52182271e80d8eb1072e418a423d4991e360afc6cd47e79a223c6a23ccf1f057e367a206c4af242101c623c87e7108e4ffc23d860d00e210324e2c6db257d07860f092be9387270c5c78b9c938710ac20e8cb293832eac20f8b908d830e9c261466d8856107465d4101820219b2341d06d218a3332261d07d0926375223ac40908361fe4360847502021a0c26149bf83023b1c10444098f22102203ec41d03ea32dc65a8c7100fa2b224a2c94516dd194e3c886528acf1e3c2b340ad815a0e9c6b1496983020e9c1d28a8c841325a479e42038412080c11b455587da0fac2bd450d84823a4a26cc6a70a1a15542f084d90ca5162e2c582368837005c353841b0ef51b8e95090dd0dc63352216c0170d4e10b2206c237081a0e024dec18d07a910b63bd8797085926eea37859093732e645d489b78cba2e9a00ec01d27bd26d66da849320a126ce5b785ad17f126c67d98dbf0a3637124d7d0a32152147c83c476f83b2164237dc011265917ce37d876f0be617824d6cbaf083e2e4a4b4c9691ead261e3ca879905ed244e7a48e5903e237ea0c0c181130e3db41d48e6091cb081c489469d91ca1a724d5cba119ee33bc94d8cf092fb25f41ed83e7184126a662283e7162d02b60568493091a41d22d3cbf30b4e2fba4d1c1151fb108be11782370fda040401649a18236047469841179c4a3f9408b8d94933f052c425499d88f211ec30593ce81c7124c0714193a092412c3b19046820b064c08244ab816212aa4becb1107ba2c8a4afc0bf12bd04160829208901700f440549318cee202a472d11308a90f96498897d07ca2d5a454c8a911c9266e0b58201045e00b2251c245047e298a1ecc3d909451c0637d87010799266642480e4932f2f7c5b78bf929022fca15ac2b50582359a4cac01108fd264e3308c60932320dc1bf478789261e1a335c0170cd50aee78d8d9b05763f721c1c8370705128e2518b0f07ba2c1a251c3e70945263e07d947a82a7054c20b4381906e0e024c6cbd517e9262e9839133278d0f661f183e507b1262620e842b1985261e1d38a9a830306047a2498582ca058c57f41cd953a0732012c0a1004a04aca3f87fc889f001c22749839fca40241c88fd4930315348934975a16a0392467c78f086d113e227897506ae26d2294cb7f06ae2e9a181c83700590c0618088cf0a520c0a4bec931161525ce417836292cf33345f1835718e9251e5de8c390cbe30da012c7fd01424a8c3fe80a10e7637cc01249359b0620de0a988369203240449a47fd928e321c5fa865d17ed0f661ec8b4089470f8c1ed8bda84ef0e941c98fd0804b09dc02580a10946008c0128952894709dc050941500961c743fe926f21662cdc98d8f2b0a6212bc30189670941))) (q (q (ReplayFast.packedGroup 6 0xbf2113c01523d507ae94981ea843f10ec1a1938a841f189493c41e186920d34193820e83a30404264410d815a074433f909103a204340568019038a0094a1a83f7097641dc8cc81c50c924d0c7c087970f22078410f812b0875087e7e0941516b615ea0f0c1c5004a4bcc0c7c0d709c504360e8867f015a424400c806d038a026c02381d120ee1b143249343031e12ec9cd82fb038a009415181e111e20d44086855d15ba33cc26f8cc683c3087c08941d1815a0744113801883a300640e2802507ee45b400c80ad038a074418c85590aa615ec00c8025012a01b492e943508fa03f420782f7003e180c05e81e125e5103e04a81311106223427b81dd15d50d467f8825d1e35074600c821f003201b405681c5004a21cc0e8809b008e00549cd92bf22da1a0c1f491b4821b1a0c08641d1803201b40e292351f5a0094166939b015a497427984ed13ba517c23f85ef0be212f42ab81d083d7239c0f54319a4ba4d0217bd25d26721a1a113c06d24ba21cc39b847f0abe4afa0f0c0d7080e4c4a0e8c32b081e4e2a056d25b003207148b680ac831f19249a040ad83c2006401282cd05ee4ff4279906d043e1e647d680170d4e15ec2bc80ad164e089c089846909a214240c78c4b156e00b402383ab1d9102b600b806d063202b404d8f1b2012011c0e841e1a2da006410f8025059a3eb400b86a50af615e40f0871b0bc21c64284818f156e00b402387710e02152a17bd25b05ee087c00c42f7a4b612cc17b916d0032071400b80250f321a9c17d84f30d0615ec2bc8351022611a4284855b0456459a259d16d05ee00640e28579004a0b3438d925b003207142bc857b0d4a005c2f087010e3214243b88ab7255a152a1a8c1c5004a0b3416782a31fe23e1c7fc8f1b06a2067c28b880d130215d2226c017276a16fa17bd25b0032087c8b682f68847071401242f7a4b60bdc00c82fb09e61a0c3fe82a3059e27321a8c2a3059e1f9a17bd16d24b600640d382cd05ee0c660d390772526044a17bc01903c3005c03681c50af615e404d85570aa6011c3b8854b015b1dcc2f9407d8ab215e200cc0ad003201f46dd81e124ba094c65541e1a4b601f2056c07d291a01f4129925b0032005c8b1878f0f220bdc194832701ae0374093887303c202b41f589910df502b600b81e122da13a48fa812704a602b41fd818d06a60c6421e85790b1a4b8a18cc0170a1e0bfc3ab40ad872e02b401342ff820a15e217bc07d05bb45b4259426f85fe107c57e8711170d05862bc92dd1375027e1a6822d22cd01f68b6807d28b20064279807d002e479486f878d013e0ca41938cd520da078443989be813f01f486f879123ca00642798c6702c20cac31c809f0f26083c10b917926720b7487c8ada813f0584195807d21be1e3466a801909e631bc12591e5013e319c6dd8cad002e0fd41f482c904de15ec2bc914d03a6160c1bd847715b6078426183910cda0cdc7c8416180fa092c8f2809f003213cc63383250d0a2784224917912d206f43c1409f803213cc21183250d0a0b9404f906d0899027e8f2807d803213cc633807d0e720fdc17b407d803213cc65684c1084601f40b0906d0c9a319c349809f138a0b7217bd06d05b9058600c84f318ce1304211807d1b761a4c1eb839707ea0fa4194826f063213141a88ab305ee065408b89e3048a07d432e816105fd0c6600c842307ea36ec1cb863907d24ce49de906d019e21cc18c837d128901f600c84f318ce1304353906d00fa1cec39c84c307ee0fb421d83a7045211248d0879304f624e40d7407d803241b42798c671b76005c03e923d0f6215ec2f982dd89860e9c1d484490f263af42498d4c80fb006483684f318ce36ec65684c10846005c349811307ea0fa43d891670af615e411485f30aae46842618771114226e41c8807d2051027e16e894d083e10ac04f8a82898b2714134913321da434a211d18b09e236ec2118f290c0251f216ec65d05b90d4608b84dd09b60d42260c325003241b42798c670892130439c86c089830c9400c906d09e611246338dbb002e0e9c26181e1247a1ec42f9857a889b21cc84889be86ab081c4cd4347868e11341a442f785ee0d54577447583e607d46f4443d824e4b6a216cfe520120e9c78d4019a2da006220dcbeb17ba2f9a20cc3e9104a0b52204cb7b07790d565458af729022b3a17fcb030e222e3217bc2ff13ca1c445408d0d158d05865b981610e1e2e2a14dc52b1fe108be8fd818f06f508261858346835f25144e3419593122ed420f8b96822f26b420e8afa81730a34016409f86c20d52015c2ad058a3612010c2c5057235aa00cc01924b6458c92e879100420faca56802b06520c9c8fa829b13ad00ae2598018804300648b1879124b621cc92e801707ae12cc194832701be47d401081e100560b542458754805700ac1e081cc8057094c412823313220732010d1630f220c9c8fa80df01ba0ca43c78253291a2c6c4e8802121da051c8f1945a8043458c3c883e905aa4374010832701be47d44ec40218e26458c3c6832b0db2515434280b916bd006600b8019247a201c1f5925d10e6078401081af11c1008634184f3052e43741044019802e027c0f0809f10e6497434184f300560ec43d983f721be10ec1168195052e0ca431c8325035e09ec39684190032270c017829b022e) (ReplayFast.packedGroup 6 0xd3c0c381fd024e008c06a80db049e054c2a791bb0c220d7a0c3c1fd024e008c23c824f069e06cc01181fd01be348c0a9847903fa48a401180df01aa036c0c3871f089e153a0a9c1530365070e39c8e5283670c4c0fe812703860bc401180d5024e06cc33180df03a6036c368940d07ea45f424583eb23ca1abc18283f90acd0c4e0fe8023030e049c06f80d501b611e4127917d06260d3e3358480862719fc2a742f1836607f401181270386074c00b881d1a1e198c0de802303fa037c1688127049e0fac17b81cc85a30b248be429d8cd6099a14cc8ed23b5099e4878480838f008c12781c6830f008c16882d909aa014c0b482670532061c40e4267804605a40b6826708da0a66344868684cf008c06f8017081908be14c8be4844b51eca62886c835f18b45e390c2831722241974023a7aa0fe4011412982523502011c02302a711e4038d25b0449008e8b6818b045e008c1918071295a06cc0de824f07d6458c2ee83530bda1e34267860502a606ba011c22f036601c40de824f0bba0d4c8b68022845f07140fec24f039345b46364071a2da071443b84cd031608cc03894550646037423c933704c252b40de824f0ae213a48c583eb24b63e842e28105084e07740a883010ae901c6119824f039220dc0c5807104ce0714127884f084e09e423c916d0ae213a4082847723160f04172822e80e308cc12781c9106e099c0e294ad031611e4a2a887701ae0374213807109ce15c408283c126e24f5a038c2330366071412784e90aca17bc243807107820f1436341c988f20bc40e2887709ce15c414e80c106260724a5681bd24b6171481c83010aa6102454e92d703f90c4e11981c508f2093c914813285e308cc8b681c5049e510214ec2330ca5062e8d2880703161ff214cccd90cbe335a0c5c29908f2093c1fa818b02724f34476418b87ea0a640938479049e1b9c917818a8533093c14c856f18d90a6634091350d02159409d85eb0bde1b640de824f026603ec23c82990aa249ac38b85b48533093c09980fd01f211ec07d80f728aa11e4370829925920bc435786ad0ac6116c2ca829d0a22122c18083ff0d6a2f9214cc479049e04cc07c80fb01fa1b8423d829909160c4ca3d86030c261a34383877715850c4e08587b706250a66127813301f651541a7829886271bf418946e1a40211743008603053a51ec24587b707fd1b6691786808b6b3a242da41fd97ce2fac0fe8b6c8da3098c03b802c8d8f343c36345b5998e33cc32e8cf486270c4c5de437586ea1cca2bac6f11355102e300878a8437086c62d42f188f215d205dc0bb08160bc41c04487906e121a0eac01703a9024e04985b48d8f31543ab447988f24c222e0cd951f0601747f094651b2915b620582f688f315b41fa87fc8043008423c448793221b1c24343139ac60c4c58285c08d830ffc4a388db13251ad66b185c1060e0c4a352c24b20091a26130840c8d0f0b54131840c889f113c4bf4681849e31b231fc63f263519fe22789008cdb189c31186211ef1194e0e29210898708dc41b84c28c9b2644a3d81528c973fdc1c88fd28c933dfc1c88f8c8c733fa480983911fad17ce10692708bdb013c13d45e18bb200b21a5d2b906962e922e9cd951b460e446c845d1858a0ab46c045c7988a310458b8711182d0e361c68e788aeb18d42ba41319a8204c46d142779cfa09dc78945b981d20134472458d894216422c1c8f1129e0c0228cc5250a32403a2bac6ad0e0d15ce58b8c41188e305c62284fb187d159e5dd8bcd17724b145e5455b85663e2215dcd2f0566383a15ac2bb056a245a2aac78f0ca511a631284688497092c3858ba48a371c9c5704509858a3692210c16b08411366805851f2025132e6a382bf1cb10dd616382bd1ad502161ba80848993201437b4469806e11a2262c2ad298111368ae844c84971c2412544c38176257207fc23301fd1306133890482070994081435d8f1e0d7225dc0df110d12ce2e885b8836b146c0da4111824a0442251c04d1149120602688d888eb08a43f844698c8a1e02218c4310ba5038e01b80e286f70dec5924457886e533421a440f800e3044558835918c50df629a89ce842b160c10a437b98ca308c3888c5e86a305bc0b5802c82a70dfc0a9837c8037006c4b0434b8486128a185c30b08d20d2a18cc31906a2245472c4351873a0e6c734434d93664fba1a1c4ef21820c4218cc39f07320e8475c42e7936245ca05cc2e701710bde41b837a84972c34682421f8c6e11842e1418f9d6a3d241d5906882630eac6ac4129856639aa086c06b018902b6804876320090216738802c803711d404240198032108c05689770032092c09482cf021a006c8b691630f224f14011c4cf0301006e00c824b0252006c1678253012a005c0c7813112a6008c0a5821e849745b41fa812900360064167831904960bdc7d68227002e011c17e845700ce1fc46074319a2da0b3c18c82f78d060602098c01706561a14469412987d20064770801b059e04340948131025a45b4195843b12b20cac00b883707e20bac1bd41e18d12132a00dc019059a006c0228327041212040e282268037006416682cf06560b9417b8343240e4bd400d82fd03c10d0e8b482cd25260c6416783f507d245b411390c106f6172a18cc1b90ea60bf602381b901350bde00c82cd2526)) (q (ReplayFast.packedGroup 6 0xee486b9023062f356c71841d3862e08bc1678fd903a63cca18bcfcf2056408c00c848f1fb207f600386cf186d074e0118025059a042c15c8627000e04b41278e31006600ec0fe929110261f6c3a09365204e19f47db416582ca3e54166842282cb3f6415c86270c8a05948159177273a123c8128927204505967ec864504fe0ae4313800702ca199c12784ed15464a4c6ee41659f9e408c0cf881310b2189c242902500da074c0e292351d3a3eb471887f3204e0a740b294a486271d4c033801108ea081c40040a98152208c3ec88bf2322034421286a086071b2c00c90aa85ff0b3c0cb42fda7ca12a42764219800e2efa020c041007a37c20bbc79d02ee49b410c42f78c56123c3648f02843f005c29340e1843e0bf417b863b0a86038217bc2ff0b860bda17fc54905fb472c99b8333239648a20b4c1692831087e9008d5b043d038607090ea85ef4cdc19942a780ba0a9c0f342f188ba117c300899485d3277c28c84d885430b4c012416b831a05aa14ec03b269207f214cc739225d00763028601003a4f5a13cc6c9091e1a72099c4470f35041e00b807304a6008c012843b0f66041c09980f701f203ec25784c1029a0a62099c253026603541008428820f094c21d87b3020e09e214cc7f507f50a360118025027109e6011857684cf14d4990416b8046049c23a8352820f005c011802504a6041ca3f83fa80e705ac133804d00a60ccc13c807304ce0134023871300a6004c008825f09160c6c5df427984ce01cc02680530f6e1b02039c073008e008c97c910900e1099e02a801929ad05ae023804d00e651541298c0d0bba04ec01181750ad213a2039c16f28b201ca083c16b02de094c01184af026611d406a810684ab44242a38e52849f3f3c00c422f80460092112c3e325c108769a8842e83fb00ec13641e7806a44aa03ac55900e9075626e8aac8213019c08441d380da0bf20e3d18f1bee0afc69741b3931a2efa0d5c2c5055a35e20cec54502e9065e97c8070830f1e3ca6841498f52065a069c2550b7901c612980710391024e627865d18a101ce011949680e301cca6b807300e204d2039c07100e6024c0118317041a1dfc06a824903ce005c0268bb706d204e426485dd095e13041a8814d044a48a4250858d01a6439430087ed1b76231c5208187210a42c427c90a081a70b541828f291b7630ba049c0730046037c0ba8517009a43b40388bb710ee024c1648d25064605248b6825324b6177426789830c5e034a049c023009a037c8768877065a094c21d914501261e34305841526cd01c600b8073009a008c093812f13a211d411b80d5080e45b403840ed81da30ba0cbc7ab18c105b6474833712e6206a0accba709b62e920abd42b21cd054e05a91de812721dc1299145083101ce039809302ae054c12983e90876451489d82d510ee1e349b480ff082d054e039809325f248740a94157812607320a9cbb7002e008c129916d0876451489d878f072e196c257413591de0062081c637003103b662084db188501d603a819681b7001c09a407380e6535c039809324b6006431b925d10e6040c8f4832a81771bac2ae8a0081730f0c05d823680e7024c01182d504a60fa4039839700ee03ec427843b0f2247d40e682f70ada0de4454407387d2094c04982d5021601cc05c9455216e1c4c09980ff0f6e036ca6489d481b7036c1de40b980e60fa4129809305aa02e409381cd05ee2644306892e8173094c21d878d22da0fa4978809305aa0a3405c84cd004608741df40b984c6014491485310a7a23e44ed84e880e7024c19983e904a64bc404982d5024e0374196916d08761e3c3c680730c8202e407682f71d82130a076c25308761e448b681528173098c18180b901da0ba2039c15900462d9c039815682b3037412983030399055e13180dd01ae008c2bc8407084e0a84327865a82a70cb44ab843c826b008c60a8c39186a2c540468c3681b712c472e908f23862212069d04f1f3211a46d9409385ba013c16482610546024c12992f107d245b492d843b0f1a1e4494880d30aa2439430086030c0a51ac326826901b621dc5db8139095e0564285913f1b76238206dc5170216133409a8153000e036a0a9c02306f6107c5898c2918261c446164135824e133428b80230216170400389430af213a4082846a81a7094c978804f04c209c419180d310ee2edc09c85dd095e094c21d878d10ee105c5db916d0046067446e857881a7496c8b680d281b7192c32494710ba5034e8f4812701ae037c01184e90af2101c08280d2812f008c17f84e88127008c12992f1292d023e61d8c15258a3092038c0230af1015e02b882c8047008c03881d500e206ec038808f049e024c011407182a6008c23c824f00e2025c09a816d02d20a7406d4135804646cc0e3861128bd025e0388153004611e4127809702da05a40d5826701b7456c6268134812f01c40a98479049e025c39c840b1955025e0fe8153012e008c06f917d01b611e4914880702ae319c4b48448812f005c01181fd00e2054c04b802301be093c655938707dd01c60a9802308f2093c0fe80db00e20a640b4829c80e306f423c8071100e008c0fe80df07ea45f40a98479245236ec06d8157802e11e4127813904f208bc257894b11e2055c0e641879482231c857415383fa049c0118479049e) (ReplayFast.packedGroup 6 0x409c06180591e6600a4818862d00ee3e541528007104243a443e869b204a4f449a384b520463edc021867727b60b847188009001a454c46a857d133a17ec2a685050aa640b2062c0c300b23ccc01490310c5a01dc7ca82a5000e031413680012382445c9fc40c5805240c402c81d31e65030e02c8f33005240c431680771f2a0a9400380c31c62430c40988110fb622fc062902711ee1d02062c0771f2a0cdc4af8fb6818701dc7ca83371f6e0f1401490310d9601dc7ca83371f6e016479980872046074c05a826500b23ccc01490310c5a01dc7ca82a5000e3ff41d78da71d3a04b4937912903520c4c1a840878c5a001c3e183b88053016479980771f2a021c81183b9101a43a401482a50186369c0968045037218741698fb7034e0cdc34d9024818719141dc880f0f7a20348748633054a001c249903f284e2312043cd5b005301647998e3100ee3e5415280070052021c811863307722c144098fb70fb6257c0b6408780b243d40e6402980b23ccc03b8f95022a369c7e790230772204c42c82a5000e097428b810b005240b474c94a703764df4817806700d2080a014c0591e6601dc7ca81151b4e3f3c81183b910261f6c31982a5000e021c014829d078a3eda043c0591e6601dc7ca81151b4e3f3c81183b910261f6c0f280c3010e3a749ec901e810f011c0dd878480ef3f6403b86cb20621b3c81581a5010e38c408a8da700b23ccc0b2810b1765021e7ec80770d9e40ac3659031034a042c4958d5b09e6006489a407780b23ccc3138fd9057201dc8118007033e203c3de912d204a19444098859034a042c043939506d1021e02c8f331fb20ae403b9023000e067c40988592112369a03bc077206206947ec8fcf1b4e045418b407780b23ccc7ec82b9000e01dc81280c91b4e03148158087007e3a7476c8386818b07a402c8f331fb2001c03b90250192369c025806b034a042c15c82630136031471889370cee19d47db90270362070435180bf028a12e42f040c580b23ccc7ec800700ee40940648da703d20694085806b018a0b3480c804b0456026a03bc1e900ee409c08d81e71b4d046e7ec81ed034d01de03b81a502163f6413193d12056046c08e8e311b4e014405b85bf089a026c0ab840724de142c0b441e980b23ccc7ec82b90c4e001c811819f1022203c45f87bd223644b481390250c32123ca59902a834b01647998fd90572189c00381a51b4e07a481886cb0506408c0cf880f0f7a44b481281f9034d0a0e0d28da700d6012c0fc888a845706a41cf8e9c83f306946d381ed859a01641c341e9834a369c0f48fcf204507a60d28da71fb20164799806b0572189c003819f165e204c24784850fb6216481590250ca252cc1b4937f02d9079e02c8f331fb2001c7fe81d3902222fc8e041a580f6069402c8f331fb2001c84790251ffa204441782b905b20d8c19a8396834b01647998fd9000e423c8128ffd102220bc15c850f066a0d8a0c4c811105e0daa0b6ce3100b23ccc3a0902682bf06a401240c98c4e0afc7fe848d0f75018631382bf091a017c0f3405980b2074c80c8fd9000e10d40d28437261208ac3c783d112f901660e9901900b238c47ec933120621b2c21a81a5086e4c24115878f07a251b202cc0590782369c085806103a60b2c7ca82710546032498d9023090a409403694ad0dad0326064931b204503263228fd903a6406401e862508aa52d4428885306b243a43de828307ba465a030c049112a46048f990312046187c01e8061069e115442987bd1fb2069c3659397204901860e98061203101660e9901900b201861618fd880b30f046d382fb203e074c80c8d211a3e016406482cb00c23f647ca882b106220cc32290e90fb622ec4618285050e05b419c833b076a0edc7db83252062188436589410006199433981e903d903261e08da7009246048f990230c3e00f444580c900da214c9d3902481931ef440c9181204601240e99019111601ac0368f95204a06241ee932480c3074c80c82cb1fb23e540fc836b1f6e1b2c192903080b301641e08da703a601846929023090a40947ec81a727aa0124031d4ad013501867ec800100120bec030832520621b2c06687d706d5018600080090782369c06082fb203e074c80c8d211a3e3edc198889505963e5403281f9066e19140318061204a20ac418883302be208487487db1176408c17082df050603248cb87450cf210041db81ed83da1cac46643c180620bec1e1832520623f641e080e320450f067ec83c1203d0f164af90268783074c80c82c1022a1b2c1b588310fb6000c0f783c0878703041e1902300ae0cc21e1c2fb1f6e00c44d193650fba216c84443c1a66e151474e437b800e3f620e9cd2503a63f640dc8da7266238c408a80072046124c1bc82ff00322a8a1bcc01923f9074e1bd81d31b4e124c1bc437b83a6369c818862106f6408c8c093330aa20a8c7ec8f950d96191402e87bf0e4a0cdc45c8fb70fa20c8c9b98e3086f740c40e98da7006e038c7ec43799a4a408a071c4930d96188400380e30bf21a721b4ce9d08b252dc74c8485268640921a7c48523ee40920e9c2cf084506e60e2834e82cb189c1a781b91d3a074c00382b902c90d7e1a781b91d3a074c1518fd9000e189c0b2c165248e0eba1a7c1d327fa028479982cd02ca3f647ca88bb102a)))) (q (q (q (ReplayFast.packedGroup 6 0x86c3c787b10e7e03a4949840f01e238bc6308aad183e091453940f1800e1b3c0ea40e989a613c477140d985960b3c7548e8d000e03640748b210d560f6c60f40e9859e03640208e8d0d963bb47e78ec5090a3b4463b873d0d5d036616582cf1d1a03647548e8d000e2c8463083e1183e3e4c94f40c59da2121406240419d1a01040038c3700823a3406cc6cb24763bb2020c041018b18fc76240419d1a001c31280c51dda1b2c06c804106463ae473b93b9117a2084874881f098a0cd41868e7281b33a340628eed0d961894003804904c2115434e885310aa17e433786770cea1ef445f86671cee3b6c34f82a305860ab405f80251d5239cc75c8185037e1d941868eeb0682162a062c6251d1a001c19283291cee3ae46f8804108aa214442d88210fba4d9408586571ce60cdc93d8c751db607ac1a44013802601866928e68802739cc159805d0c8a00d431380d9099a03147e688d5101a43a442e828700c2004c6f880e91d8a01449e8845f1ab63b6c28b8eed01e23cac2988eeb1dd212642bf80f5093903c61598645006a3f3440787bd0e4a3a32009ce73018a018401a82b31f9a204c3ed880d10ba03640098eed01e21e1c76240f1a7a20d9c76d40618566191402e80351f9a2034874828710261f443dc807b1da2018424692fb019211cc84783df0a19004e01a8e73056603147e688130fb603640748ec50c6e20b469e80131dd63a3408a908f1da23ae43f985db1db503a6159864500ba00d47e6880d21d20a1c40787bd10261f4431384931e5a022435d82a70f4e14da06cc0351dc6125473982b30c8a003c74640c5800e3a32056d1e5231d023e192845680eb151c0de81c302e9009e14580c522fa03a40268027035a16e2026c2cf2169009e0268267018a45f407481211a2e4cc410682072492181430f82a30aa2056c16b81fb01b245b421d83d721ba1e7c2bd8517004e174c05686490c9601743228493116a4e3401b885110b6214c87487d30f7a0a1c04586690e1e05fc12081a126f21fac41c83912215009e074804d018a45f406c816d0266345c998820d0efe001c2078027083e301c27a8c2a804f001c074820d040e03148be81fb22da15ec929804d01b205b468b93310efe08042a880f1046e01d4013808f187104ce1a38121859242d2056c2e9015903c606282350b7103a607480c5809a01bca5680f104ce0312078c06f295a17ca062c04d00de036495494ad04aa031206cd4ad07d242d49fb88c101e10316191806f295a031406c40f187d2233c48f40d9864609a4194819100de4aa4a56916d04e2005c02680c102b649c4100820701b242d4099925306aa437c21083d707d215543cf878d0f22061c0b983cd0d22128408081d1046e13340be877f03ce146c0f685cd119607a412080f102421f840d041ed895a1c520f4c8cb06b232a20f3c77f0c72079c4658ca906b2279a0f3c5e30b35064603792a9295a525a0b9c0170b6e165c0b985928267081c106804d0842494c104406f83d201bc0f390b528b20fea056c60f1fd63fb47d78fe11fce3e0c2298645026501be0f4801700de49c4191804d01b2437c0c6878f0f1a0f5466a891c80df0c8c0f485ed0c0206441d8916d2302479c00b804d03ce083410082070842437c8f2806f10d24c843c688f92316430427781ed015a1bc483141ed804a40e417482e7058a2fe2056d16d09de02b481c86f3135e0c0c8c24191a16a10dc22b88c10f1e0642071c03701c504ce099885083d306f498441e7a41a02c4059858927ed05de3c787950f3205da0ebc36f1b49064e0c9903720661d7c81a41d3800e23ec714831f202106e62a2926e836f26f41ea80dd181906a607d828c80c3354c0308ed0834b0144a3441898e422fca0b6c1d70dc610420b4d0a920860e8c76f4165832e0b620afc03b060e4d920a7c2c31219051e26f8b988237008c0db81ad1331042616793d4818b1b8c46040c387ae4f5203bc2cd004901662479176805318d48ee8b19029e1012002c397066a0d92000c0591e6601dc7ca802920560aa432280011b4e00d424a80c48003030c02c8077005240ac000848f0912408c812804b0cb20bcc9214001818601dc02c8f33023600fc01d8e9d1c62000481881b905a6057a000c0591e66046c01d8e31007e3a740219023000200bc061801700ee3e5432282a90c4e00a481586c90cce22cc3dc90e9000a0cd40a39243204a3a842389027095202dc9d881090d7a081c187414782360164799803b1c6200fc74e80c30351046e03b8f950c8a016479982a90052031481540c380ee3e5432280591e660aa4014902b0236409424480c5018600a4815811b204a122401180591e6600fc01d8e9d1c6204ac0928fd9004a1fdc0fe8091002e109a061c029018640aa08dc1470236408a061cda7092a030a0a3c0771f2a191402c8f33055200a48158043091e031208dc02300b23ccc03b8f950552189c014902b023612546d3871d1fb20b4c003835f206205941d790c31d3a38c468c814709450596014902b00b23ccc03b8fd90d9e042c7ca82a90311046e03b8f950c8a016479982a9005240ac87a8e9d007e03167ec800f800e003c8bb40c380b23ccc08580771f2a369c02e837b047900a67ec80771f2a01647998007054a00a4818862d018620341dc83af204643d474e40c3818a) (ReplayFast.packedGroup 6 0x490a074c79906b903861cb82d881b3092423540d18f4a12ca066c0170615031600b8214815b0ccc050c03b065502660bf811d1f5100ee92d803b0d5d024e00c93d480774f5492d868502061aa201cc377079a0a4c1bf401b8072006c35787b1007610dc1fa83e907ee45b425f403b807200ec05088070ff900ee00d91fd00362f8c35787b1185e00e430d800721be071a00dc03915a21a4c666803b226a332c34184f3048a1eac049801b01820c9c920845718e9006e2cc91351996006c0568b99149a0264668859d199102b62cc9135199616a42d5859f198e334466487b123561d3c114817b0ef5024e89a8ccb0f5609142f3889b113e22bc45892b318ea48dc85a92bd195e2e643b58cd0808314f4944401b842e006c5cc403b8032480408184611ab6349401c916d06561a0c27986850d5203845cc853d003500e612994d722c61ed49ea80190206093c8f48c6c801b0fa41fb88e0800b00e4a1181ef001a059a000c03b1dda0014762804100023b8c00280f11d89018609d8ad680af12d424f40418082354a000c0011aa600ec77680051d8a01060718e8c8003001476280411cd2015c6f8812d008a02b40008edb016e51a44b282fb0eb23b42000c0571be204b40208e6900763bb40028ec500024ac47398e8d0d96021a000c0571be204b4022801726c63bac01d8005008219047348ec501263b440369235038206c4424802d00c203a425e8151106e3ba41b9800080c33aa40208e69000a018476240939d52010473480051d8a1214030c9791d19015e0208e69000a3b1401d8eed0c56015c7758061015a00c40498eda815b010473482a3057a47fc754409380ae00ec77680411cd20c7c0028ec5165e097424283011da2154c25a885e80c300ec77680411cd20c7c0028ec5008618ac085822f05463a34136825d14421b2c0b6405780763bb42f584f3045e0a8c086403b800a00ec00c8ea900ae0c6201dc0611d52001476280c501e23b8c04986af015a37c424b803a815b04b4495409380c2015c05682d3000a3b147468033000e121476887c5039e155c357873d0ee2160c2a58092815b03140568e8d000e001476281a710ea2ef2062c061015a015c7468007000a3b146a982d9018901860568e8d00c20862062c493177902b602b80c51cd101867468033000a3b1402b8e690c66010c00382a304da204c3ed80610216065c16680f125223b8c09680ad1be102fe25a9444815b015c7348e8d000e057c3a0813280c30a8c0308ee3125637c47468033000e2a94621811506b2354c60582cd13b9018602b8e691d1a001c0028ec5091e2cba02bd331000a015c00c80411aa63a340038ec51be2045416e948280af01046a98e8d1d520b0400380051d8a4cc46f88115092618940b9403b815a1aba002c0051aa601040258e690c4e00ec6f88d5b1dda015c09691e92452005c27984ed0c0650a4298856b0be23bac77482271f5a48d49a688010202510c034806b1006432c17d92931d720be476d87651cee15fc34b40579dc600ec6f88d5b1dda015c76d86c9000a354c025926f199a005c2448ed100da50a429887691dd63ba42bf8cfc80af00ec6f88d5b1dda1b240028d53009647a493786010c0618248a18ccd09123b44036815728be16fc05e85612626089a01dc0051aa60104734804b00ae008c01d82a305523b4c739403b800a354c0308ee300763b6c0208e690c4e02fa02bc0051aa60184771803b1db60104734862700ae02fe27f8e8c807700146a9804b1f9e3bb409080051aa6010473480c500c23b8c36480051aa60104734831f0076012c86193a3126e203440988111da217f433b86730ce243a443e87db10f622fc0368e770d3e099405f875d005a04f406684630c024d049a1854d1dd214142d08500819b17f42fc85170a623ba425385010a0612a42a685a50b3a160427287c501a2043c08c8e73001210c41434061800a354c0208e6901823f3c776831f00c2033476d926f01b2043427984ed096e00146a9931b0c063bb4020804b1d1a1b2c621832f028a02fc298856b260e089c2d182f8821b010473490c3102220bc0858e8d0d960daa06cc0051c9a354a066c0051aa601047348fcf1dda018486188130fb6203442e831f00760d9a030c0051aa60a8c1178056806302ac86180310bfd015e0028d53008239a415182a9021a39ca018c675063e0a742d281ae8027125406c40059d1a00c46f88d5b1dda1b2c162800700f63494734803501923b440098be9000a2442009cd5b1dda1b2c24a80131dc652cc76d8d250cea1d1c7344031800e00c408a817d1dda018476d80ab019a1f6c4098ffd00ae39a2030c1150182001c0c393d11da2423c030418780f63b8c09d8495125105f693e8ed10d96188408a80310182001c03d83f31db64f4409d8ae282e7229c004889082db20442d69220826739dc33e8eda82433cac77540f58086189c00382b91f9a491c89640f181e2123c0fe8e8c81e30bec24780411cd2031459740d98c4e1b2487d8936818b0ae47464041818a009416780410596036413880f11da201b49ea86d681e3121407a40c5818a0364138804101e2123c07ad31b1d8903c606282cf00462ecc77140e9804613c42b2885f1da212149688ec4818b010474681a70189036647a80411d1a001c16782cb01b2008c4039135242e)) (q (ReplayFast.packedGroup 6 0xaec220885710aa22b445f806505f6188c36a85d70ec21bd432f869e810709d40a885d280f7365c28f80659b3a018e0de826680c3368c1598f8c80b30b2400e827a806b148c14881728027018c72c80591d56003c02b8eb700ca351c26580131d6a018475880351bca430c018880d1d5e1ee49e882fd1d5900d60308eb100263ad40318e5900ca351c01a84cb00ae3adc31680591d5601ec7e6880d10221ee445f91e9261e180c000875f220a3abc9e891430b0e3ab203dc0631cb20164755800f00ae021c75b406180c639640328d4700f601847fe407b80c6019426580571d6e351c72c86c9101e1ef482085f900c208e2009c06300ca132c6a38e5900ae3adc03d8eb1012637940099247218501ee02b8eb70106018c03284cb1cb2015c75b807b1d5e19d404989371bc9024e02c94291d55021e17d8309013a39d203dc0651a8e018c72c80591d56003c02b8eb727a23ab406482fb063e06946f2406580b23aac98d863b0002012c0318e5900ae3adc7958eb50efe1d7c0328de5063e0ccc623406580c6396412c80571d6e01647558065263618ec000807b1d5a190c0258f2b1d6a49bc2988eb3036a3abc30180a281071b2c73e407b80b23aac98d926f001e03c43008eee80cb0164755804b001e015c75b8eb10d924c7c79590e700023ad43bf86010ebe3334573848909ba3ab468285f701e1018e087805980ae3adc0318eb100b2396473e848f0572186202cc07b1a8e0164007865680c701ec6a38059001e195c72c8e7d00b201ec6a380571d6e001c36582b901ea067c75688110ca202fc45f81031d5d016673680571d6e39f4365864500ca3ab40318e590772021c406880f1d5e208487487bd098a016473a93471d61018e73e807b1a8e39b40328ead034e0124036800f00c5019602b8eb70d960ab4003848500ca05f40808337116622dc73a87b9117e110c08184a90d463aba03dc05700f63ada030c0071cf9003e73e80831cb2003c75580610046015c75b80931a8e3f1c0128eb10546123c30c4093801e3aac03082fb0106396415b819f102222fc02b8eb703363ac4196810b211e1b2c7568103268e3aba041c00f1d56015c75b8e7d0106038c6a340838106008c01282ff27a9020e0078eab00ae3adc041807b1a8d020ea5f93d480f7038c73e400f80c2005c0078d4700f6035c092822f02564c3c69283f1106e073203dc061015a003c6a3815f0212003c6a380571d6e020c75886c900461c740c38be8801f020c758807b027639f424a80571d6e1b2416280931cb21b3401a85f9001d024e03082c500ae3adc31082fb02160c8c73a93b9118620cc1b540839a4a018417d810b00ae3adc72c8fc71a8e423c7fe8ead10224f4445f8eaf238239f2030ce7d000e310c73e80570d963ada02bc05729ae01840578eb080c3015ca6b8ee080af006c0308eb101263f3c75580a1090a3ab42f5805701063aba049cd47003602842498d431d5501860308093015f45b434140a1815e01868b68fcf0322356c6f28e7d000e351c08a8061092a3ac49e88d251d5e39643a0932b21ad018673e8d5b1bca351c08a800700c23ac42798d25014230ba030c4cd0d9e01820c8cd5b1bca39f40038ead1f9e351c08a908f1a4a39620c3c4891d5902be73e8007015e3ac40c38683012603b20c3d289015f3aac0c38eaf032245b4041ce7d000e13a427984a9021600ec0968e751bca02bc01e80828323061c7578eab1a8e45b427484f3095200ec73a80af10ba214484441879d5645b427484b51d5a121400d417d84e6040209fc3e7027d05ce17682eb042503de1168173009e03dc13084af046a08cc43c817c82f70fdc0bd417d8e7205ee8b3917e82e7013c1308125032e09ec30084af01fa08d4011893f291a458c8b6878f0cb503de116843500ea098402784af0296049409380f7045a065c13a827b0c02043407cc023291a458c1fd878f036d022607d82fb00be098402784af01120b4407c917d02e603dc116817b29aa247a0bdc3cb25f208d401191350cb505ce07e8f2882db190c7fc40f9845a08cc9c3882481130bec02f804f04fa04948be82ff05ad017e17d8305131e182c07d800701f2049409380f7045a08cc0b9805f1e363c8436494c70112043432a80fe81130494484405f85f60c144c7860b024a03f4093805f127e19ec18e853880bf001c313812500be368418e8d9480bf0bec182898f0c16001c09280fb024e08b40bd808900be01747fd8f8b01c20432044c127000e0c140bd9007006a03dc07d812501f20bec0b9810b011205b43e5417b800e0494093831d1fca0c7401a82fb131e182c00380fb01ee08b4119810b0d921adc10594c71fc63e0c086892105b105ce151825f091505b63dc803505f60c144c7860b01f619f400380fd02160afc04487cf0fa622fc45d816d1ffe219c49f8ffa82db0afc01a82fb131e184c301866f01f603e409280f702161b2435b85f50d321c8c00382fb0eb61bbc381816504be3e320b3c44501563a7a0afc2a3045d055e372935e82a301bc01180df1181051629f8298827b1ce412a4133806647d438b4121864219d4055916124a2508a08ecae30e622a4a08cc06d1115043e6928eaa8147450c025812d09724ec486589190136028c279410d8352478a018c62d0061040e315911a8203189489640f18096) (ReplayFast.packedGroup 6 0x46143598cf2803300cc007802f00460fac3479237247a019400c92c500df32dc1b08ac880330064573406599460d8455f4033801e00bc0038bbf006648f41f5923717f22f649628bde80670f5c8b68007177e00bc91b802500662a4c07d925b18ae451426689968067003c3918bf3000e2efc017923717be2fd43d385e9113622bc01991e517f224943a1841f0d961d9a019cbf317ea17a444d874d113a1fbc585824316de0d140e5841d2206068a00cc3611a11003e0198bf7001e2b941b08d06801f00cc0038c45003200bc01180fb16ae009462b8ba9228a1c4c91b862f13a20574007403380325234347803317f22a4c0178bf5100e516491b87a316162dbc5ef8241197e10e45f9856917dd00ce347802f100e516491b803306c234245aa8ba7196e090403285ad0b5633cc2b48d0080cb201c5aa815d220e2a840328ca28067201c5718ae714e22a1456487a325721d0c0e5815d12762b74019910715422afc032c36d0f9900ce2d5856915c1006600c802f00661eb492d91e5100e0094347920b22da4af41d883d7114201945498b0b16de2f7c5f9834517b2173c479406580ca0d845d38cb716aa328c040841d03ad01965648a85157e10741b7850880330064019cd0717ee0d8492d8ae4803300bc35f86c300661e5c00b829f0bca0194353801908ba14f44b14065805e1b0c35f80170bca1de2030c55d0079013e96293d3172100be017804f15c625245fa80611a1245b46808065174e516485a8d07295a0f5c1f486ef16aa328c38780990e21019603292a91a0d019668694ad16a90186027802f15c625245fa916d247a4af48f292a91a020d2c5aa83d707d22e9c683815d19461ea4982811f1672006c65b86e927b9013e017804f156a0d845e88061190a45b491e92bd255231fc59683e9190626946344061809e00bc55a836117a201845bf9459192642d46418c7f07d209142708a7318d101868b694ad255231fc5968d0d1905013e017835908661ae41ab8a93009e2a149548ae5295a29c48b68ae11a1a26945738abf07d24af2027c02f23ca516464990b515ce2b94a568ae107d229c41218abf09f61c3c9628add01a22b2456f85bb131500be003802f009e2ddc38b81fb0046001c9ea916d07d203b42e3404f80c2013c032804d81be087c02680ac80cb013c0178b9922da056497c8ba900462bfc9ea916d07d22e943888b88809f00bc0308023004a01bc10f8064805f008c017804f24b6021c041809d01262fcc686948d17ed024e1f183570125027663f8d0d291a320a049d25b03ca25ea041c0831909021e01780610ad21ff2041cd0906ae2fe2017c02f22da496c0118b5925f22d5c5a980c316e500be92d92f904a600bc685916d1a0609441eb8434805f08ec92d8061010634243d0815d0dde34341f3937b005e3402041d16d24b6094c0438d0501064f4c6504087a4b6094c68689a5194e020e1f4843480c30184041807b0e2e019492d8c93216a041c25d407ba5f201ec8f28705010e42d417f80ac810f479400390b525f2008c1f4916d0ae5020e011800700c201bc97c807b23ca037c06a8b17134e311c3578c3f13521bc43828163000244542718071032501ee97c802315fe2e845d4925b17561bb40ba870502c60002037c71701be01962948b6e80c3008c92d948d0079013e5aa8b2d06ae2c2a01ec1e502ea013c378803c809f07940ae8985169d00f63828000805f157467c402b80960462002d36103c1000e1518003004a0014984401597164b145d8400580060a8c211400380060ab40378625000a013c017803d000e122c15181ab00c229f4365844110162134428885710aa24c42fe8d7d10fa22b445f8d7100ca1a7c015876523ce4c5c2e88d3f002a14546bf94b10c2d018624580030586242c037845105460de2027c003058a01bc001848b05460b0c156890b009e34fc02991e70056147c0318d7e809f14ac290802b001235fa017c06f0006122c151802f000a0ab40308d2b0a56013c98b802a80df000c162800309160a8c15691811af500be002802f00c3000c245826105460b0c156890b1a5634fc13a806f02a2035c07c402f800a000c003848b0546189415684591a5621548de88bf0f5e29f48778d70800b0b14001c0030546122c8c08f85000a0acc31288b510ae215445688bf005e04a413a879323ce0bec7c580610bae01963b091610d3e17f432f86f4805f00bc03d8060805f000c151848b23023e1400288b510b61f742498625056618f493585ed05f60aec0178f890282175c0f7874901dd00be2458003058e242c004c6dd0441001628b8003058e242c2458009025214ac2908061000a156a004c48b00060b1c48582a300a6479c030851f00c6156a001c48b054635cc158890b2302365c0328da323ce04a400185170a423674002c6dd2709000e24582a31ae60ac448580651b4649ac8c0800300323682001c48b054635cc158890b00ca368c98b804f0576479c09485d7054646046cb844110b61f743f4885121d2215493582fb262e00bc00a86250c8a07bc05480052846000c1208009014e0e3c6c886df1b060ecc14480830ce20cf441487e502460bdc39c875b22fd020e312880b04f21f7c0c140658dd20194094807b8752175a032c2a3091635cc158890b2302365c030827500a61e4c03d8da10106))) (q (q (ReplayFast.packedGroup 6 0x3494046802f1ece373c15f8030805f0cfc28b85310a8a349429e808d015619d485b80b11ee600bc3af80b30952126c437886b0fba224c06585b30216177c27940b3817613a2058c00d00620afc6ce408d9a4a0232057cde927a2379a020c04127d20eac9e88ed680833da49e88f60804301040108682815303c42b080a08043010401084cd04a601ba053c1db21aa074c0f883ab1bed028e124821081434c6c30093408083028426680408043028426680410142029c8f4860128be182430180510a7a1514692833f099e1a0c07e802102ca01b49a080a30256157c362811314ea14b41de40219a4a00ac0108950814f00348f486090c06180402880a10a7a15143498d25067e1b240538ccd1a12125494581310147517c26680a2814f1b2400691e90c02517c304805101420cfc3ad875f199a12546d1806d268251142ae8683230a077498940a380da4d04a22855d0d064c4c05e801e81432dac692800b24de117c008845d0c0211fc2a980a123c20cfc24a893d1a9d028624a8d68813f0eac79d40818492494c00b881d042e05bc0624019973226dc0408a850032008c57f4019974e028400c8ba907da2e240bf83d707ee2dbc9418b98810300640508ba70f562ea4270809e80332ea400c8b8901522bfc0508ba70f564a8c542922d173100665d48ba7014e2ea405180a1174e177c0548aff0032523c44f87e3113a1fbc0578b6f0102060c1118224815f02845d38ba9001a4be45128a8516fe17a435c8899104e225c13f86aa8153201c5d440a197522e940508ba6814f051c051d2a31509028612b92f116de19845cc409f87ae0fe41f683f715fe2e245b7808110c10276029817925550266164850e8127397c1d48f42811f16143ea933c811b37ac70283ab1c9d016e03a9008808b011402d4089817224d2021cfdd1d0a05b46cd8ff9264e218c9b5403f807e13ac78a403f808600fc73f407b837a01ea043c27713a60e3472a40838982247a03dc1bb05b101be09b80fd099d019629991a880c337b470383ab1ca1016e02780e6805b04b4027812d002e016c02281851602324c01684e880b701b491a404f816202cc48d404d863e3ff201ec023004a092401e400597a60012016c017097a01b4016403d82761abc04481388067382c0f88f76805f3dbc0f88e6280372c8c32e8b208033090c11d8ba4801f05741b7801b22150036003800f001a00bc0198c171886006458b83f7188a26949114033805e0fa4007402f805e003c97c8032805f001c0068c4518861974617401b86de10740e5883f10761ffc41a884503ee4fac1d6863108050036007802f144a48dc00c801b24b64be42cd804d007a34246858ca7134a341489a865d001900f697c925b00c200f42cd805b1922013c65c405ba5f2016c6528aab22da4aba02dc15d04760f9c3d08d0d258a1bbc02d8ca080c32e245d48b91258a2eaa026c01b001e079402680df00f5016e9bd855d193d006e017800f246e2894a5692a922da016c5a98b3b16862d5c2cd91e515fe10740e587fb169e0184420801a80c34af41b78017010609fc16483bb065a20ec16d88450805016e0179237001e4aa402d8061144a2b8c65b8ca31a0e047c5d34061801e00bc51291e5196e328c68392c51a11016e8b6800f255200bc91b8a2500b6340c6508cb500de4b148f28d0480b7003c01983d722da4aa40179237144a0a8c12187ab0d9e01841a3929305b613bc397889d11361fbc3a6808723ca0194388805b1751019655f8c911712068c08a8064810f090c39788991086021c121872f113221c444e88d70f561c4455f8c91193a329c9f0841f027e3e6432e8606810f329465c8d0b06de107ca284083813e13443bc4061801e00bc51292a900660f5c91b827f00c2020c6528cb906de392434a883e8107003c0178a25255245b4a56865d097d019620e914880c32afc0468ae4806742d489a800f005e289400c8033246e4af421b87b30b3601bc032800f005e289489a8033246e10dc3d98019257a166c037918d00c2135c960929304fe02344bd406f99422b845d28d03023e32d2032cabf194632446538cbf171101860078155114500ce89a800f005e289400c800718862c5c0798c171882374c5bb402d848e241a00cd4ad001f00649848019005e001c012800f177e1a3c09987130f5e1c7a007c02d005e003c032803305ca0182032c019216900ce03282db001e13340198025005a006495e814f06290196007802d005e01868c584e8801f00940168019001e1c8c01790b5246e4af48a28061231643041f28997058a36aa030c025005e451400c92bd246e42d4019802d05b6053c54a8314806700b400c93d50d0600bc00c845705b6019491b90b5257a00cc012802d062a0ad4047832300c1019600c93d50d1d018600c802f06620b9495e90b50c5d00ce016801927aa13ca016d135003300cc00c8025005e0184389825301f6003c39183fb002e001c6218b5524b6315c06e80d700ca34245d3818d005a0f4c2ec8cfc806700cc32f800e80cb094c5e2829480c3003c391811d006600bc347923700de003c00c802507ae0d845aa808104820184684916d23ca34045d387a902ba10746a3924b24e22682030cb55001e1c8c3ad87a10dde107c3a1878919f201946498061174d01963ad8b551a0225ec94e92a721be) (ReplayFast.packedGroup 6 0x3fc40178e85029601241308fdd0376461c133874b2006401436a8011202e234442c83711c4e009c189881c8097272c45a4045808a056c10b8018808b18f40a280419faa0e3c7f2403d8a424cdc7f840339c4e07bc7f24031a0120ea47f2402f87463f72016c3891fa900ae16780219fba0e6c7f240118ec63f92005d3d50003008c8b6800b000203b401283e90b8d000663e94d70baa31f48b694d7000203f409284cf11f900060058253000e00448b692e50046009404880950af60004593807d01d608140404011a2da0044076802300ee133c94980fd099a31f4a6b92f302a60c12008c00b22da008c012801107d221fa008c02318fa535c01280950baa001c803801123ca1a2a00ec0231691004647e92e9018d002e01183f7004900161f88125106d000600591e90c1249bc29880510002001401586050c7e00740058e4d23d21824937853100a200043018005002200ac11780910ed204b469b80230c7e06e430a85cb077a39742678b690d9e122401780d319ba339c5a583d319c90076011822f025604940488991106e4b8c1f88427109200841e482a08023113489e822f025a00b404881dc800b00040058005025a3934937853123d2182411784f7005a09ac095812501aa0fc441b80510c7e06e430a916d099e172a002c00b23d2180c31f8e4d1f9e06e402886150002013c0228975038a519c113806700d20cb414b824d0dfe2004401913d12b6001422585a28017004489a9429001600440288615000243d49148531003a00c43ca8491006616448dd81608067014405b89748063163ca0093b0803b000402886150022002c69290f51ab6244438f801d03121a0c2798168803b01448f2928b01ca12ac1a1400b8002004400e89111a4a1c7c01880510c2a356c87a800b0066035c8f486092546008c0288579080e2552019c46f036500c600e80111222349438f895121ea008c028861500020c4427480312546141c1ec4031a3d2180c89e821c803b44d4008d16d285200440288615003a356c7d5928b0ff1007600880510c2a00ac0cb91810002007401884cd21ea47a491481270c0218143048531260e00f411881dd00f2506c2048032807b4c1c093812f00a213340cb918106a616441e380b7000606341c18033a7f6106a018c01d0022014430a802b032e46040118001176e21dc01685310f0a387c30080310006094c0864031869a2a5c5f693e8805b164c2c88797016e4f14250401d8022014430a802b032e460406f80d503b2003400e8bb7007a223c61e858d108e401429885a6803b00ac028861501be356c0cb800d002207648c090f523d20d4c30083c7000600b2008d16d1ab6014430a802b032e4604000801121ea47a4a148603227a10f494580410312000c00e8408802300ac92d8001005609ac0288615032e00cc5f6801101be00340d9900680230004015826b00a218540cb91e90c0200c40198bed2302172400893e88067014430a802b032e4604267884680630624125800304920432015cd2524521514028916d005500be2b49228805b06cc1e7402b8c2a0a5a010d2d50da603aa008c05102360672005cea7013e412a000c0011ab600b2000c33f1a4a004401080010a7a002c90090f5005d000669290f5067e012c0008031067e349487a802d0096000410b8057075600ac7204001842e00040268913003100060008033003101361d48ddf03ea0062025cd25008301047a48e6507523dda020c18f00630e941d38000805b43d4016402fa15e3dc41d58ee6805b3494008833f001a0f3a015c1f1003100862a9853105e10046006801126361824015926f015202842ac802f1106077c726806d009606e419f86930042180c300847d0aba157c01680a30ac2349400c80a712020b341f492930316171a017c01103720cfc0108030805b03f4015806d009600b498980d9017a0774263801f2516044c352401180420cfc017845d08be1804008847f0aa634948f092290016010437584a900c23dcc8538e4f1bb201349e8880d21324272020ce051ee6398c7b38f4727a204847af402f9a4a0cfc03f802f001a3c8a017cd250a7a01fc01785451cca0ea47a4402f80fe15140108d25005e4f44047402f8a6200bc03f808d23d2187c2a2851700423494233808f016612a40208092811f39841d48f44811b34940068f1c80ff0cfc2a2807f000200341d28fec80ff0e9c1d5801280c30eac1d38eb2806334940c0402f8a8a0084692833f030200bc6928545216e14f4298851700420cfc9e880b3095200c4030808d000205040f880190ede02bc055857f011e161450d8cc9063e1f540b38d6f00fe032a057c00d20010236006851708ce18a4020896a80c31a4c69284671206018470080411c1501860068d251c5a1a4c481846700820eac05740418ebe1b5433a857f093221ac42e88ad0f82224c45e911f0a0613f42d785b10d321c340a1823f0a7500c685b8061088e1a4c018866d1cca35ac7bb8f6102821b5433a80ab27c621ac3e085010a9a1f1477e825b250100c60188ddb213e4f8c432804c806300c486183ab072a0a8c404837522ae3a6a018c80d10ba4f8c020402f8a7a15142988d25067e00bc77290ad07563dba017c33f1a4a14c42a28021005e00c49e88f5f213a0eac76a40319dba3d9c1d590a6805f0cfc01085310a8a)) (q (ReplayFast.packedGroup 6 0xc8c3c891f501ba03dc06b8005001d0036003800100160c8c129843b0f2247d48b6800501ee44ec06e948d01ae0034007c0710bda180c302802307f613a43c882610af2003c97187f50132025c0428380801f008c2bc92dd0aa61294217400d800e0004005916d000a349407b913b09d21334129843b0f1a037c06e948d0646030492d826100464c5c0bd93a107d21b7436d80cf0af2041447c824b136a065408b826f050210742158b468017000412980050391001e000800722fa348c17f400784a6000463e81c8800b008c012809126b50006a468007000200148b693ca800f45b40028cca8003000492d800522da344a000c001000e0014006948d00150036215916d1759002e002800104a6008c005916d087602b421f878d01ba004c0b890ed0829002e00587fd05460fa40068015172900361eb8d07196e08ec085800f1945002e002802322da2d4a002d48d000a002c92d83d7001a094468581e50bbe19744bd400da4b6008c1eb8b5900462dcc5ab400b8002002c06f8018801702b400040058002001405680df1731001e06f80ac800b000492d8023000e001405680c1169207fc66840098bbe008c1df40058bbe00041298023099a01bc06b84cf026a03f489d828d00ee4a4c657801702220cb40028957003d001ea4685df24b6094c011841d0396001c1f48009099a01bc0608c9505560072004c5df29020bd2003d48d24b6094c01180250396107411f85df18da030400e815d03ee1d3444d8cd103c62ccca40400184a651fc000800722da0f5c00483ff07d2003403882d5001609fc06d86e90046086c00d824300220084367948f0cba227461087ef107a05fca1f81a08043090c0a48c61183e05fc387877d0e21004613f80db004615ec2a19431102d002e003916d004600241ff8071001635642bd85431e2a124c617400b800e45b400483ff00e20fa400380230af215ec03a85330a86153428b803f1f9a203443e825d04a6042c6cb8ff3211e4c8c7f78fd301c203ec49a400985461b02003c0110046001ca46800907f5001e12982fb000e004400583e905aa03fc0cb80750112021a008c933060900360cb925b0051002e17d800080130fac1f4802500760c6c01d800705f6005c129805f016a02e409c808700e605aa001c00d001200cc001400980060044013852f006200bc01a8011004e14bc001802f201200ac7f8800b1b3600c47ee8021054605b43948f54800700444b8835b0022009c2978e850042002c0018fdd005a144c2a9854d0546120c02140039d0a25c4008800b001240240158ff10a56000a013c011006e0d6c01b8027001647e4001403792e2009e01390048063014c031402f829a00ba013c0110a6a053401993371fe2009c292803080670084008800b00f60b6416a813d02ae1ac2018d009005f1b7404e4021805e008401880331e363a1428b80110aa6144c4b64033805e145c00880310aa6144c0108e85006600240168fdc80630084008800b1b3625c4019800900620b1c7ee40339d0a00bc804802b053500c601089710016366c7fc848d0022002431e80430a9a4c7403240218066008401880338022014c03191e71fba00cc01ac04d002100ce8f390090016188c0298011005e145c6cd8ff9051e15349c491ae805f00440178e85004e0d6c0178e85004e015478d80331fba0e8430a9008806700bc742802700aa018c00840278016000c013803180ea10b2017c02f12dd00ae1ad80118016004428b802b2012150c0018011005640242a38970805700ac0088517005f3494005800280573c6c1d38fe48023004421680112012002c01590031fe2147c001402b80561f1c742402b806200468018011005e00cc015803d1d0900ae01592a923cd00ce010802f8022400c03a8e850a4214747f890050c7611940a28fe513a600cc022401180223a142a48075004d00ae95e8704804f002c00180208023056c0058011000625c2008c63b266e056c78d88ff07263f7414c8fd4801700440e28025059e002c4b8401180163a140108011201200ac98c4011801600bc742400b837600940138035201200dc2a2800b1fba0044010400b806e15147f885170376009401382a3059e3c6c12e82fb001500de01b80270072011c0dd8025006a27243584039804200de0dd8025004e00d48049337004a0b3c7ee801180220e2c7ea403580ea151c3e480211a2e18f40ba817723ca481c8cc8e53249e515c39a8412804f06ec023809b03764db40358f8700da3fe432381bb004a0a8c28b85470a8a40247f8842d059e2c9c7ee8729041d00867ee8f1b07323f92001cd9b04c23fc445a885110420084742805300823f540a580031fba0abc7c380492012345c8f3863d0dbe434476682fb006a03a4066829101060ff401c8fb1014a19bc171400380a63fc445a885b0fa6124c01b80591f0e000c025805d0766022ca3292a10332042c98a90ed004e1504926404180423a140208fdd00b60e447f24041870a3f92010c15b00423f5402083891fb900866cd80211fe222d442a88bf0c4a00c431e8145009d01067428ff11b3622d442a88bf0df23fc43129009008214fc027cfe5200a07cc02293311a4623ac80382fb1f621d943504041a01218f414c8040809b0df47ea900907163f72024c39d1fc900460178e850296004428b94088023) (ReplayFast.packedGroup 1 0x122da1a0c279800280034f541298001000e496c002800b01ba0c8c07b916d0876523489d84cd001a003c98b817b07d21b6c00482ee801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29835 : (runProg 6 (evenMask 217) (s29835,get4 s29835 0) p29835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h52 h88 h90 h94 h96 h100 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R Z7545 u88 88),(R u1 Z3 1)⟩,⟨Z702,(R (R (R Z4553 u38 38) u100 100) u102 102),Z702,Z702⟩,⟨Z1455,(R Z5307 u120 120),Z1455,Z1455⟩,⟨(R u113 Z2525 113),Z6909,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z158,Z3701,Z7758,Z158⟩,⟨Z922,Z4755,Z922,Z922⟩,⟨Z1817,(R (R (R Z5478 u38 38) u102 102) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R Z7086 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3992,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1079,(R Z4918 u120 120),Z1079,Z1079⟩,⟨Z2107,(R (R (R Z5811 u38 38) u102 102) u120 120),Z2107,Z2107⟩,⟨Z3008,Z7187,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z519 15),(R Z4216 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1286 u90 90),Z5098,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2302,Z6775,Z2302,Z2302⟩,⟨(R Z3229 u94 94),(R Z7308 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,Z7595,(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R (R (R Z4609 u38 38) u102 102) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1508,Z5350,Z1508,Z1508⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6944,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩⟩,⟨⟨(R Z192 u100 100),Z3762,Z7817,(R Z192 u100 100)⟩,⟨Z969,Z4787,Z969,Z969⟩,⟨(R Z1919 u102 102),(R (R Z5621 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2778 u38 38),Z7110,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z377,Z4052,Z377,Z377⟩,⟨Z1096,(R Z4949 u120 120),Z1096,Z1096⟩,⟨Z2145,Z6447,Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z7213 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4266,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1303 26),(R (R Z5158 u38 38) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2354,(R Z6804 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3265 63),Z7361,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z7666,(R u1 Z44 1)⟩,⟨(R u15 Z763 15),Z4672,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5386 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u116 116),(R Z6991 u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨Z987,Z4834,Z987,Z987⟩,⟨Z2016,Z5704,Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z7133,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4110 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1167,Z4989,Z1167,Z1167⟩,⟨(R u108 Z2175 108),(R Z6734 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3127 63),(R Z7239 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4332 u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1369,Z5200,Z1369,Z1369⟩,⟨Z2390,Z6844,Z2390,Z2390⟩,⟨Z3324,(R Z7437 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R Z7716 u94 94),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4732,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5415 u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u52 Z2666 52),Z7046,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨Z1046,(R (R Z4872 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2050,(R Z5784 u100 100),Z2050,Z2050⟩,⟨(R u113 Z2953 113),Z7156,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4156 u38 38) u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1201,(R Z5051 u120 120),Z1201,Z1201⟩,⟨(R u108 Z2272 108),Z6754,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3195,Z7268,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4464,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1404,(R Z5255 u120 120),Z1404,Z1404⟩,⟨(R Z2475 u44 44),Z6886,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3394,(R (R Z7512 u88 88) u94 94),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z7551 u88 88),(R u1 Z8 1)⟩,⟨Z710,(R Z4572 u100 100),Z710,Z710⟩,⟨Z1471,(R Z5317 u100 100),Z1471,Z1471⟩,⟨(R u113 Z2529 113),Z6915,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z164,Z3716,Z7775,Z164⟩,⟨Z943,(R Z4765 u120 120),Z943,Z943⟩,⟨(R u52 Z1824 52),Z5504,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2739 113),(R Z7091 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z349,(R (R Z4016 u38 38) u102 102),Z349,Z349⟩,⟨Z1083,(R Z4927 u100 100),Z1083,Z1083⟩,⟨Z2112,(R (R (R Z5815 u38 38) u102 102) u120 120),Z2112,Z2112⟩,⟨(R Z3016 u90 90),Z7192,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z544 79),Z4228,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u26 Z1291 26),(R (R Z5118 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2329,Z6783,Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z7314 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,Z7614,(R u65 Z31 65)⟩,⟨(R u79 Z742 79),(R (R Z4616 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u26 Z1518 26),Z5359,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2546 49),(R Z6955 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,Z7829,(R u1 Z200 1)⟩,⟨(R u52 Z974 52),Z4792,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1977,(R Z5647 u120 120),Z1977,Z1977⟩,⟨(R (R Z2800 u102 102) u120 120),Z7117,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,⟨Z1121,Z4954,Z1121,Z1121⟩,⟨Z2155,Z6714,Z2155,Z2155⟩,⟨(R u52 Z3086 52),Z7217,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z593,(R (R Z4280 u38 38) u102 102),Z593,Z593⟩,⟨(R u26 Z1307 26),(R (R Z5163 u38 38) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2361,(R Z6818 u94 94),Z2361,Z2361⟩,⟨(R u63 Z3270 63),Z7381,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,Z7684,(R u65 Z64 65)⟩,⟨(R u79 Z786 79),Z4692,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5393,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z7007,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z268,Z3830,Z268,Z268⟩,⟨Z998,(R (R Z4840 u38 38) u102 102),Z998,Z998⟩,⟨Z2028,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2028,Z2028⟩,⟨(R u52 Z2871 52),Z7138,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z5012 u38 38) u100 100) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2182,Z6738,Z2182,Z2182⟩,⟨Z3149,(R Z7244 u94 94),Z3149,Z3149⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨Z1381,(R Z5205 u120 120),Z1381,Z1381⟩,⟨(R Z2398 u102 102),Z6854,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3328,Z7451,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R Z7729 u94 94),(R u65 Z116 65)⟩,⟨Z864,Z4736,Z864,Z864⟩,⟨Z1770,(R (R Z5434 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u52 Z2671 52),Z7052,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z297 u102 102),Z3875,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1053,(R Z4880 u120 120),Z1053,Z1053⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5788 u100 100),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z2965,Z7162,Z2965,Z2965⟩⟩,⟨⟨Z486,Z4176,Z486,Z486⟩,⟨(R Z1207 u32 32),(R Z5055 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2280 108),Z6758,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3200,Z7274,Z3200,Z3200⟩⟩,⟨⟨Z679,(R (R Z4480 u38 38) u102 102),Z679,Z679⟩,⟨(R u96 Z1425 96),(R (R Z5274 u100 100) u120 120),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2479 u44 44),Z6894,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3420,(R (R Z7518 u88 88) u94 94),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R Z7562 u88 88),(R u65 Z19 65)⟩,⟨Z719,(R Z4588 u100 100),Z719,Z719⟩,⟨(R (R Z1494 u94 94) u95 95),Z5326,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),(R Z6921 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z173,Z3739,Z7781,Z173⟩,⟨Z951,(R Z4774 u100 100),Z951,Z951⟩,⟨Z1831,(R (R Z5589 u38 38) u102 102),Z1831,Z1831⟩,⟨Z2750,Z7097,Z2750,Z2750⟩⟩,⟨⟨Z359,Z4032,Z359,Z359⟩,⟨Z1088,Z4939,Z1088,Z1088⟩,⟨Z2130,(R Z5869 u120 120),Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R Z7203 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4242 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1295 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2343,(R Z6793 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3250 127),Z7325,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,Z7632,(R u1 Z36 1)⟩,⟨(R u79 Z747 79),Z4636,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5374 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6970,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,Z7851,(R u65 Z221 65)⟩,⟨(R u52 Z979 52),Z4798,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z2001,(R Z5668 u100 100),Z2001,Z2001⟩,⟨(R Z2804 u102 102),(R Z7121 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z397,(R (R Z4088 u38 38) u102 102),Z397,Z397⟩,⟨(R (R Z1126 u88 88) u94 94),Z4961,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 Z2164 108),(R Z6720 u94 94),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3101,Z7225,Z3101,Z3101⟩⟩,⟨⟨(R u108 Z600 108),Z4298,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u26 Z1314 26),(R Z5190 u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2373 u38 38),(R Z6830 u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7404 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7693 u94 94),(R u65 Z68 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4716,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1712,Z5401,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z7033,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3848,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1017 u88 88),(R (R (R Z4859 u38 38) u100 100) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2036,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2036,Z2036⟩,⟨Z2883,Z7144,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1185,(R (R Z5024 u38 38) u102 102),Z1185,Z1185⟩,⟨(R Z2214 u44 44),Z6744,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),Z7250,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z643,Z4440,Z643,Z643⟩,⟨(R Z1390 u95 95),(R (R Z5213 u38 38) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6865,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R (R Z7490 u88 88) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7737,(R u65 Z127 65)⟩,⟨Z903,(R (R Z4742 u38 38) u102 102),Z903,Z903⟩,⟨Z1788,(R (R Z5445 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u49 Z2701 49),Z7062,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1070,Z4900,Z1070,Z1070⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5798 u38 38) u102 102),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u26 Z2981 26),(R Z7174 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z506 u90 90),Z4184,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1238 26),(R Z5070 u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6764,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3211,Z7281,Z3211,Z3211⟩⟩,⟨⟨Z689,Z4496,Z689,Z689⟩,⟨Z1429,(R (R Z5280 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u108 Z2498 108),Z6900,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3436,(R Z7524 u88 88),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7577,(R u65 Z23 65)⟩,⟨(R Z723 u94 94),(R (R Z4600 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1499 u95 95),Z5344,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2537 113),(R Z6935 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z188,Z3758,Z7796,Z188⟩,⟨Z964,Z4782,Z964,Z964⟩,⟨(R Z1892 u38 38),(R (R Z5614 u100 100) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),Z7101,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z368,Z4042,Z368,Z368⟩,⟨Z1092,Z4944,Z1092,Z1092⟩,⟨Z2141,Z6139,Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R Z7207 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z4250,Z565,Z565⟩,⟨(R u26 Z1299 26),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2348,(R Z6797 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7346 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z7643,(R u1 Z40 1)⟩,⟨Z758,Z4652,Z758,Z758⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5380 u100 100),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2574 113),(R Z6983 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u52 Z983 52),Z4811,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2007,(R (R Z5678 u38 38) u102 102),Z2007,Z2007⟩,⟨(R u63 Z2815 63),(R Z7127 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4100,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1135,Z4965,Z1135,Z1135⟩,⟨Z2169,Z6727,Z2169,Z2169⟩,⟨(R u108 Z3113 108),Z7234,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z605,Z4306,Z605,Z605⟩,⟨Z1362,Z5195,Z1362,Z1362⟩,⟨Z2380,(R Z6838 u94 94),Z2380,Z2380⟩,⟨Z3318,(R Z7423 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7703 u94 94),Z88⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4724 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1737 u38 38),Z5410,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2660 52),(R Z7042 u94 94),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4866 u100 100),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2040,(R Z5772 u100 100),Z2040,Z2040⟩,⟨(R u113 Z2940 113),Z7150,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,⟨Z1192,(R (R Z5028 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u108 Z2224 108),(R Z6750 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3166 127),Z7263,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4456,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1396 26),(R (R Z5238 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6873,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R Z7500 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3690,Z7750,Z139⟩,⟨Z913,Z4750,Z913,Z913⟩,⟨(R Z1812 u100 100),(R Z5469 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2713 49),(R Z7082 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3980,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1075,Z4905,Z1075,Z1075⟩,⟨Z2090,(R (R (R Z5804 u38 38) u102 102) u120 120),Z2090,Z2090⟩,⟨Z2994,Z7180,Z2994,Z2994⟩⟩,⟨⟨(R Z510 u90 90),Z4204,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1280,Z5084,Z1280,Z1280⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6768 u94 94),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3225 u94 94),Z7292,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z693,Z4506,Z693,Z693⟩,⟨(R u96 Z1439 96),(R (R Z5284 u38 38) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2514 49),Z6905,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R Z7532 u88 88),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z7546 u88 88),(R u1 Z4 1)⟩,⟨Z704,(R (R (R Z4556 u38 38) u100 100) u102 102),Z704,Z704⟩,⟨Z1468,(R Z5310 u120 120),Z1468,Z1468⟩,⟨(R u113 Z2526 113),Z6910,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z159,Z3703,Z7765,Z159⟩,⟨Z939,Z4756,Z939,Z939⟩,⟨Z1819,(R (R Z5479 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u113 Z2732 113),(R Z7087 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3998,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1080,Z4920,Z1080,Z1080⟩,⟨Z2108,(R (R Z5812 u38 38) u102 102),Z2108,Z2108⟩,⟨(R Z3013 u90 90),(R Z7188 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4218 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1287,(R Z5099 u120 120),Z1287,Z1287⟩,⟨Z2315,Z6777,Z2315,Z2315⟩,⟨(R u63 Z3235 63),(R (R Z7309 u88 88) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,Z7596,(R u65 Z28 65)⟩,⟨(R u15 Z735 15),(R (R (R Z4610 u38 38) u102 102) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1509,Z5351,Z1509,Z1509⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6946 u88 88),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩⟩,⟨⟨(R Z193 u100 100),Z3763,Z7819,(R Z193 u100 100)⟩,⟨Z970,(R Z4789 u100 100),Z970,Z970⟩,⟨(R Z1920 u102 102),(R (R (R Z5622 u38 38) u102 102) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2779 u38 38),Z7111,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z378,Z4056,Z378,Z378⟩,⟨Z1108,Z4950,Z1108,Z1108⟩,⟨Z2146,Z6628,Z2146,Z2146⟩,⟨Z3071,(R Z7214 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z589 u44 44),Z4268,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1304 26),(R (R Z5160 u38 38) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2355,(R Z6805 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3266 63),Z7363,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7669,(R u1 Z45 1)⟩,⟨(R u15 Z765 15),Z4676,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5387 u38 38) u102 102) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6992,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩⟩,⟨⟨Z249,Z3817,Z249,Z249⟩,⟨(R u52 Z988 52),(R Z4835 u120 120),(R u52 Z988 52),(R u52 Z988 52)⟩,⟨Z2024,Z5707,Z2024,Z2024⟩,⟨(R u127 Z2850 127),Z7135,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4111 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1168,(R (R Z4993 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u108 Z2176 108),Z6735,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3128 63),(R Z7240 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4334 u38 38) u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1370,Z5201,Z1370,Z1370⟩,⟨Z2393,Z6846,Z2393,Z2393⟩,⟨Z3325,(R Z7442 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R Z7717 u94 94),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4733,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1762 u100 100),(R Z5416 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2667 52),Z7047,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z294,Z3869,Z294,Z294⟩,⟨Z1048,(R (R (R Z4873 u38 38) u102 102) u120 120),Z1048,Z1048⟩,⟨(R Z2053 u38 38),(R Z5785 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2956 113),Z7157,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4160,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1203 u32 32),Z5052,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2274 108),Z6755,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3196,Z7270,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),Z4466,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1408 26),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2476 u44 44),(R Z6887 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3395,(R (R Z7513 u88 88) u94 94),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R Z7553 u88 88),(R u1 Z9 1)⟩,⟨Z712,(R Z4576 u100 100),Z712,Z712⟩,⟨Z1490,(R (R Z5318 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6916,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z165,Z3719,Z7776,Z165⟩,⟨Z948,Z4766,Z948,Z948⟩,⟨Z1825,Z5505,Z1825,Z1825⟩,⟨(R u113 Z2743 113),(R Z7093 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,⟨Z1085,(R (R Z4928 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2113,(R (R Z5816 u38 38) u102 102),Z2113,Z2113⟩,⟨(R Z3017 u90 90),Z7195,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4232,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u26 Z1292 26),(R Z5124 u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2330,Z6784,Z2330,Z2330⟩,⟨(R u63 Z3247 63),(R Z7318 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7617,(R u65 Z32 65)⟩,⟨(R u79 Z743 79),(R (R Z4620 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u26 Z1519 26),(R Z5360 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2547 49),(R Z6957 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3769,Z7832,(R u1 Z201 1)⟩,⟨Z975,Z4795,Z975,Z975⟩,⟨Z1978,(R Z5650 u120 120),Z1978,Z1978⟩,⟨(R Z2801 u120 120),(R Z7118 u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z390,Z4076,Z390,Z390⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4956 u100 100),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2156,Z6715,Z2156,Z2156⟩,⟨(R u52 Z3089 52),Z7218,(R u52 Z3089 52),(R u52 Z3089 52)⟩⟩,⟨⟨Z594,Z4284,Z594,Z594⟩,⟨(R u26 Z1308 26),(R (R Z5164 u38 38) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2364,Z6822,Z2364,Z2364⟩,⟨(R u63 Z3272 63),Z7387,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,Z7687,(R u65 Z65 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4698 u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5395,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z7018,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3831,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z999,Z4845,Z999,Z999⟩,⟨Z2029,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2029,Z2029⟩,⟨(R u52 Z2872 52),Z7139,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5018 u100 100) u120 120),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2187,Z6739,Z2187,Z2187⟩,⟨(R u127 Z3151 127),(R Z7246 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4424,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1382,Z5206,Z1382,Z1382⟩,⟨(R Z2399 u102 102),Z6855,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3351,Z7454,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R Z7732 u94 94),(R u65 Z117 65)⟩,⟨(R u26 Z875 26),Z4738,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1771,Z5439,Z1771,Z1771⟩,⟨(R u52 Z2672 52),(R Z7054 u88 88),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3876,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1057,Z4881,Z1057,Z1057⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5792 u38 38) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u26 Z2972 26),Z7169,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z492,(R Z4178 u120 120),Z492,Z492⟩,⟨(R Z1208 u32 32),Z5057,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2281 108),Z6760,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3201,Z7276,Z3201,Z3201⟩⟩,⟨⟨Z680,Z4484,Z680,Z680⟩,⟨(R u96 Z1426 96),(R Z5276 u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 Z2491 108),Z6895,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3432,(R (R Z7520 u88 88) u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7563 u88 88),(R u65 Z20 65)⟩,⟨(R Z720 u94 94),(R (R Z4592 u38 38) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5340,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),Z6930,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z178,Z3746,Z7783,Z178⟩,⟨Z952,(R (R Z4775 u38 38) u102 102),Z952,Z952⟩,⟨(R u52 Z1834 52),(R Z5595 u120 120),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2753,Z7098,Z2753,Z2753⟩⟩,⟨⟨Z363,Z4036,Z363,Z363⟩,⟨Z1089,Z4940,Z1089,Z1089⟩,⟨Z2133,(R Z5870 u120 120),Z2133,Z2133⟩,⟨(R u127 Z3049 127),(R (R Z7204 u88 88) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4244 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1296 26),Z5134,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2344,(R Z6794 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z7330,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,(R Z7639 u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R Z4640 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5377 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6971 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3793,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u52 Z980 52),(R Z4803 u100 100),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2002,(R Z5671 u100 100),Z2002,Z2002⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7122 u94 94),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z400 u88 88),Z4092,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4962,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u108 Z2165 108),Z6721,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3107 108),Z7226,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4300,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1341,(R Z5191 u120 120),Z1341,Z1341⟩,⟨(R Z2374 u38 38),(R Z6832 u94 94),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7409 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R Z7695 u94 94),(R u65 Z69 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4718,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1733 u38 38),Z5404,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2645 u116 116),Z7036,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z273 u38 38),Z3854,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4860 u100 100),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2037,(R (R Z5765 u100 100) u120 120),Z2037,Z2037⟩,⟨Z2912,Z7145,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z4126,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1186,(R (R Z5025 u38 38) u102 102),Z1186,Z1186⟩,⟨(R u108 Z2217 108),Z6747,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),Z7255,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4444,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1392 u95 95),Z5218,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6867,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z7491 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,Z7739,(R u65 Z128 65)⟩,⟨Z906,Z4747,Z906,Z906⟩,⟨Z1789,Z5450,Z1789,Z1789⟩,⟨(R u49 Z2705 49),Z7067,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1071,(R Z4901 u120 120),Z1071,Z1071⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z5799 u38 38) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u26 Z2984 26),Z7176,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z507,Z4188,Z507,Z507⟩,⟨(R u26 Z1239 26),Z5075,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z6765 u88 88),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3214,Z7282,Z3214,Z3214⟩⟩,⟨⟨Z690,Z4500,Z690,Z690⟩,⟨Z1430,(R (R Z5281 u38 38) u102 102),Z1430,Z1430⟩,⟨Z2504,Z6901,Z2504,Z2504⟩,⟨Z3437,(R Z7525 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7581 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z727 15),(R (R Z4601 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 Z1505 26),Z5346,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2538 113),Z6936,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3759,Z7802,(R Z189 u100 100)⟩,⟨Z965,Z4783,Z965,Z965⟩,⟨(R Z1894 u38 38),(R Z5616 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2775,Z7103,Z2775,Z2775⟩⟩,⟨⟨Z369,Z4044,Z369,Z369⟩,⟨Z1093,Z4946,Z1093,Z1093⟩,⟨Z2142,Z6140,Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R Z7208 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4252,Z579,Z579⟩,⟨(R u26 Z1300 26),(R Z5155 u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2349,(R Z6799 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3260 127),(R Z7351 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,Z7645,(R u1 Z41 1)⟩,⟨(R u15 Z759 15),Z4660,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z5381 u100 100),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2575 113),(R Z6984 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z984,Z4812,Z984,Z984⟩,⟨Z2009,(R (R Z5679 u38 38) u102 102),Z2009,Z2009⟩,⟨(R u63 Z2826 63),Z7128,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4104,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1136,(R (R Z4982 u38 38) u102 102),Z1136,Z1136⟩,⟨Z2172,Z6729,Z2172,Z2172⟩,⟨(R u108 Z3116 108),Z7236,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4308,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1363,Z5196,Z1363,Z1363⟩,⟨Z2381,Z6839,Z2381,Z2381⟩,⟨Z3319,(R Z7434 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z7704 u94 94),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4726 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1758,(R Z5412 u120 120),Z1758,Z1758⟩,⟨(R u52 Z2661 52),Z7043,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z284,Z3863,Z284,Z284⟩,⟨Z1023,(R (R Z4868 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2047,(R Z5773 u100 100),Z2047,Z2047⟩,⟨(R u113 Z2943 113),Z7151,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨Z1194,(R Z5033 u120 120),Z1194,Z1194⟩,⟨Z2241,Z6751,Z2241,Z2241⟩,⟨Z3177,Z7264,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R Z4458 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1397 26),Z5245,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6880,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,(R (R Z7501 u88 88) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3694,Z7752,Z141⟩,⟨(R Z914 u90 90),Z4751,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1813 u100 100),(R (R Z5470 u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2717 49),(R Z7083 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3984,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1076,Z4906,Z1076,Z1076⟩,⟨Z2102,(R (R Z5807 u38 38) u102 102),Z2102,Z2102⟩,⟨Z2997,Z7181,Z2997,Z2997⟩⟩,⟨⟨(R Z511 u90 90),Z4206,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1282 u90 90),(R Z5085 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6769,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R Z3226 u94 94),(R Z7296 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,Z4508,Z694,Z694⟩,⟨(R Z1444 u90 90),(R Z5289 u120 120),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2515 49),(R Z6906 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R Z7537 u88 88),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R Z7548 u88 88),(R u1 Z6 1)⟩,⟨Z706,(R Z4564 u100 100),Z706,Z706⟩,⟨Z1469,(R Z5311 u120 120),Z1469,Z1469⟩,⟨(R u113 Z2527 113),Z6911,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z161,Z3706,Z7768,Z161⟩,⟨Z940,(R (R Z4759 u38 38) u102 102),Z940,Z940⟩,⟨(R u52 Z1821 52),(R (R Z5480 u38 38) u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2733 113),(R Z7088 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4002,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1081,Z4921,Z1081,Z1081⟩,⟨Z2109,(R (R Z5813 u38 38) u102 102),Z2109,Z2109⟩,⟨(R Z3014 u90 90),Z7190,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4220 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1289 26),Z5100,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2319,Z6778,Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z7310 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,Z7604,(R u65 Z29 65)⟩,⟨(R u15 Z736 15),(R (R (R Z4611 u38 38) u102 102) u120 120),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1510,(R Z5353 u100 100),Z1510,Z1510⟩,⟨(R u52 (R u49 Z2544 49) 52),(R (R Z6948 u88 88) u94 94),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩⟩,⟨⟨Z194,Z3764,Z7821,Z194⟩,⟨Z971,(R (R Z4790 u38 38) u102 102),Z971,Z971⟩,⟨(R Z1922 u102 102),(R (R Z5623 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2788,Z7112,Z2788,Z2788⟩⟩,⟨⟨Z380,Z4058,Z380,Z380⟩,⟨Z1109,Z4951,Z1109,Z1109⟩,⟨Z2153,Z6712,Z2153,Z2153⟩,⟨(R u52 Z3073 52),Z7215,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4274 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1305 26),(R (R Z5161 u38 38) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2358,(R Z6807 u94 94),Z2358,Z2358⟩,⟨(R u63 Z3267 63),Z7369,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7672,(R u65 Z62 65)⟩,⟨(R u15 Z767 15),Z4680,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5388 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6994,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩⟩,⟨⟨Z259,Z3823,Z259,Z259⟩,⟨(R u52 Z989 52),Z4836,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2025,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2025,Z2025⟩,⟨(R u127 Z2852 127),Z7136,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4112 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1171,Z4998,Z1171,Z1171⟩,⟨(R u108 Z2177 108),Z6736,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3139 63),(R Z7241 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4344,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1371,Z5202,Z1371,Z1371⟩,⟨(R Z2395 u102 102),Z6847,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3326,Z7444,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R Z7721 u94 94),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4734,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1763 u102 102),Z5417,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2669 52),Z7049,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3873,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1051,(R (R Z4874 u38 38) u102 102),Z1051,Z1051⟩,⟨(R Z2054 u38 38),(R (R Z5786 u100 100) u120 120),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2958 113),Z7159,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4164,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1204 u32 32),Z5053,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2275 108),Z6756,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3197,Z7271,Z3197,Z3197⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨(R u26 Z1409 26),(R Z5270 u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2477 u44 44),(R Z6890 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3397,(R (R Z7515 u88 88) u94 94),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R Z7555 u88 88),(R u1 Z12 1)⟩,⟨Z715,(R (R Z4580 u100 100) u120 120),Z715,Z715⟩,⟨Z1492,(R Z5324 u120 120),Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6917,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z167,Z3721,Z7778,Z167⟩,⟨Z949,Z4768,Z949,Z949⟩,⟨(R u52 Z1828 52),(R Z5506 u120 120),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2744 113),(R Z7094 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z356,Z4024,Z356,Z356⟩,⟨Z1086,(R Z4934 u120 120),Z1086,Z1086⟩,⟨Z2121,(R Z5835 u120 120),Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z7200,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4236,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1293 26),Z5126,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2339,Z6786,Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z7319 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,Z7622,(R u65 Z34 65)⟩,⟨(R u79 Z744 79),Z4624,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1520,Z5361,Z1520,Z1520⟩,⟨(R u49 Z2548 49),(R Z6958 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3771,Z7839,(R u1 Z212 1)⟩,⟨(R u52 Z977 52),(R Z4796 u120 120),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1989,(R Z5651 u120 120),Z1989,Z1989⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7119 u94 94),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z392,(R Z4084 u100 100),Z392,Z392⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z4957 u38 38) u102 102),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2159 u44 44),Z6716,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3094 u44 44),Z7219,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),Z4292,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u26 Z1309 26),(R Z5187 u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2367,Z6825,Z2367,Z2367⟩,⟨(R u127 Z3291 127),Z7397,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z7688 u94 94),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),Z4708,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5399,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z7020,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3832,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1004,(R Z4846 u120 120),Z1004,Z1004⟩,⟨Z2030,(R (R (R (R Z5758 u38 38) u100 100) u102 102) u120 120),Z2030,Z2030⟩,⟨Z2875,Z7141,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z441 65),Z4120,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5020 u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2189,Z6741,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z7247 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4432 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1388 u95 95),Z5207,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2400 u102 102),Z6862,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3352,Z7467,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,Z7734,(R u65 Z118 65)⟩,⟨Z887,Z4739,Z887,Z887⟩,⟨Z1782,(R Z5440 u120 120),Z1782,Z1782⟩,⟨(R u52 Z2673 52),(R Z7057 u94 94),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R Z299 u102 102),Z3878,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1058,(R Z4898 u120 120),Z1058,Z1058⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z5793 u38 38) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2977,Z7172,Z2977,Z2977⟩⟩,⟨⟨Z496,(R Z4180 u120 120),Z496,Z496⟩,⟨Z1235,(R Z5063 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2284 108),Z6762,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3203,Z7277,Z3203,Z3203⟩⟩,⟨⟨Z685,Z4488,Z685,Z685⟩,⟨(R u96 Z1427 96),(R (R Z5277 u38 38) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 Z2493 108),Z6897,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3433,(R (R Z7521 u88 88) u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z7566 u88 88),(R u65 Z21 65)⟩,⟨(R Z721 u94 94),(R (R Z4593 u38 38) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5342 u100 100),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),(R Z6932 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z179,Z3747,Z7786,Z179⟩,⟨Z960,Z4780,Z960,Z960⟩,⟨(R u52 Z1837 52),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2762,Z7099,Z2762,Z2762⟩⟩,⟨⟨Z365,(R Z4038 u120 120),Z365,Z365⟩,⟨Z1090,(R Z4942 u100 100),Z1090,Z1090⟩,⟨Z2134,Z6025,Z2134,Z2134⟩,⟨(R u127 Z3050 127),(R Z7205 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4246,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1297 26),(R Z5135 u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2345,(R (R Z6795 u88 88) u94 94),Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z7331,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z7641 u94 94),(R u1 Z38 1)⟩,⟨(R u79 Z751 79),Z4644,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z5378 u100 100),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2572 113),Z6980,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z981,(R (R Z4804 u38 38) u102 102),Z981,Z981⟩,⟨Z2004,(R (R Z5676 u38 38) u102 102),Z2004,Z2004⟩,⟨Z2806,(R Z7124 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z401,Z4096,Z401,Z401⟩,⟨Z1129,(R Z4963 u120 120),Z1129,Z1129⟩,⟨(R u108 Z2166 108),Z6722,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3109 108),(R Z7227 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z602,(R Z4302 u120 120),Z602,Z602⟩,⟨Z1349,Z5192,Z1349,Z1349⟩,⟨Z2377,(R Z6835 u94 94),Z2377,Z2377⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7412 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R Z7696 u94 94),(R u65 Z70 65)⟩,⟨(R u79 Z793 79),Z4720,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1735 u38 38),Z5406,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2653 52),(R Z7039 u88 88),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z275,Z3858,Z275,Z275⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4864 u100 100),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2038,(R Z5766 u100 100),Z2038,Z2038⟩,⟨(R u49 Z2920 49),Z7146,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1188,(R (R (R Z5026 u38 38) u102 102) u120 120),Z1188,Z1188⟩,⟨(R u108 Z2218 108),Z6748,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3163 127),Z7256,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4448,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1393 u95 95),(R Z5219 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6868,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,(R Z7494 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,Z7740,(R u65 Z129 65)⟩,⟨(R Z911 u90 90),(R Z4748 u120 120),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1808,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R Z7071 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1072,(R Z4902 u120 120),Z1072,Z1072⟩,⟨Z2083,(R (R Z5800 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2986,(R Z7177 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R Z508 u90 90),Z4190,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1273,(R Z5078 u100 100),Z1273,Z1273⟩,⟨(R u108 Z2291 108),Z6766,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3217,Z7288,Z3217,Z3217⟩⟩,⟨⟨Z691,(R Z4502 u120 120),Z691,Z691⟩,⟨(R u96 Z1437 96),(R (R (R Z5282 u38 38) u102 102) u120 120),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u49 Z2509 49),Z6902,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3439,(R Z7527 u88 88),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7586 u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z728 15),(R (R Z4604 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1506 26),Z5348,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2540 113),Z6937,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3760,Z7807,(R Z190 u100 100)⟩,⟨Z966,Z4784,Z966,Z966⟩,⟨(R Z1896 u38 38),(R (R Z5617 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2776 u38 38),Z7106,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z372,Z4046,Z372,Z372⟩,⟨Z1094,Z4947,Z1094,Z1094⟩,⟨Z2143,Z6167,Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R Z7209 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z586,Z4262,Z586,Z586⟩,⟨(R u26 Z1301 26),(R Z5156 u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2351,(R Z6800 u88 88),Z2351,Z2351⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7352 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7653,(R u1 Z42 1)⟩,⟨(R u15 Z760 15),(R Z4664 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5382 u38 38) u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2576 113),(R Z6985 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3810,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u52 Z985 52),(R Z4828 u100 100),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2010,Z5700,Z2010,Z2010⟩,⟨(R u127 Z2846 127),Z7130,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,⟨Z1153,Z4987,Z1153,Z1153⟩,⟨(R u108 Z2173 108),Z6731,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3119 u116 116),Z7237,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u108 Z607 108),Z4310,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1364,(R Z5198 u100 100),Z1364,Z1364⟩,⟨Z2386,Z6841,Z2386,Z2386⟩,⟨Z3320,(R Z7435 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7710 u94 94),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4728 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5413,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u52 Z2664 52),Z7044,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z285,Z3864,Z285,Z285⟩,⟨Z1025,(R (R Z4869 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2048,(R (R Z5780 u100 100) u120 120),Z2048,Z2048⟩,⟨(R u113 Z2946 113),Z7152,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z471 26),Z4144,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1195,Z5038,Z1195,Z1195⟩,⟨(R u108 Z2269 108),Z6752,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3191,Z7265,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z657 79),(R Z4460 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1398 26),(R Z5248 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6883,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3380,(R Z7505 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3697,Z7753,Z146⟩,⟨(R Z915 u90 90),Z4752,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1814 u100 100),(R Z5471 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z7084 u88 88) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3986,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1077,Z4909,Z1077,Z1077⟩,⟨Z2104,(R (R (R Z5808 u38 38) u102 102) u120 120),Z2104,Z2104⟩,⟨Z3002,Z7184,Z3002,Z3002⟩⟩,⟨⟨Z512,Z4208,Z512,Z512⟩,⟨(R Z1283 u90 90),Z5086,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,Z6771,Z2295,Z2295⟩,⟨(R Z3227 u94 94),Z7305,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,Z4510,Z695,Z695⟩,⟨Z1447,(R Z5300 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6907,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,(R Z7538 u88 88),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3463,(R Z7550 u88 88),(R u1 Z7 1)⟩,⟨Z708,(R Z4568 u100 100),Z708,Z708⟩,⟨Z1470,Z5315,Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6913,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z162,Z3710,Z7769,Z162⟩,⟨Z941,Z4764,Z941,Z941⟩,⟨Z1822,(R Z5503 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R Z7089 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4012 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1082,Z4924,Z1082,Z1082⟩,⟨Z2110,(R (R (R Z5814 u38 38) u102 102) u120 120),Z2110,Z2110⟩,⟨(R Z3015 u90 90),(R Z7191 u94 94),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4224,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u26 Z1290 26),Z5115,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2326,(R Z6782 u94 94),Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z7313 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7611,(R u65 Z30 65)⟩,⟨(R u15 Z741 15),(R (R (R Z4612 u38 38) u102 102) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u26 Z1517 26),(R (R Z5354 u38 38) u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6952 u88 88),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,Z7822,(R u1 Z195 1)⟩,⟨Z973,Z4791,Z973,Z973⟩,⟨Z1923,(R (R Z5624 u38 38) u102 102),Z1923,Z1923⟩,⟨Z2797,Z7116,Z2797,Z2797⟩⟩,⟨⟨Z383,Z4060,Z383,Z383⟩,⟨Z1112,Z4953,Z1112,Z1112⟩,⟨Z2154,Z6713,Z2154,Z2154⟩,⟨(R u52 Z3082 52),(R Z7216 u94 94),(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4278 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1306 26),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2360,Z6817,Z2360,Z2360⟩,⟨(R u63 Z3269 63),Z7376,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,Z7683,(R u65 Z63 65)⟩,⟨(R u79 Z785 79),Z4688,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5389 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6999,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z261,Z3829,Z261,Z261⟩,⟨(R u52 Z990 52),Z4837,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨Z2027,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2027,Z2027⟩,⟨(R Z2855 u120 120),Z7137,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5001,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2178 108),(R Z6737 u94 94),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3140 63),(R Z7242 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z612,Z4356,Z612,Z612⟩,⟨Z1375,Z5204,Z1375,Z1375⟩,⟨(R Z2396 u102 102),Z6849,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3327,Z7446,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R Z7728 u94 94),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4735,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R Z5433 u100 100),Z1765,Z1765⟩,⟨(R u52 Z2670 52),Z7051,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R Z296 u102 102),Z3874,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1052,(R (R Z4875 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2065,(R (R Z5787 u100 100) u120 120),Z2065,Z2065⟩,⟨Z2961,Z7161,Z2961,Z2961⟩⟩,⟨⟨Z481,Z4168,Z481,Z481⟩,⟨Z1205,(R Z5054 u120 120),Z1205,Z1205⟩,⟨(R u108 Z2278 108),Z6757,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3199,Z7272,Z3199,Z3199⟩⟩,⟨⟨Z676,(R Z4476 u100 100),Z676,Z676⟩,⟨(R u26 Z1410 26),(R Z5273 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2478,Z6893,Z2478,Z2478⟩,⟨Z3399,(R (R Z7516 u88 88) u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7556 u88 88),(R u1 Z18 1)⟩,⟨(R Z718 u94 94),(R Z4584 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1493,Z5325,Z1493,Z1493⟩,⟨(R u113 Z2532 113),(R Z6918 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z172,Z3724,Z7780,Z172⟩,⟨Z950,Z4769,Z950,Z950⟩,⟨(R u52 Z1830 52),(R Z5507 u120 120),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2745 113),(R Z7096 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z357,Z4028,Z357,Z357⟩,⟨Z1087,Z4935,Z1087,Z1087⟩,⟨Z2125,(R Z5860 u120 120),Z2125,Z2125⟩,⟨(R u63 Z3025 63),(R Z7202 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4240,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1294 26),(R Z5128 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2342,Z6791,Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z7321 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7629,Z35⟩,⟨(R u79 Z746 79),Z4628,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5373 u38 38) u100 100) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6969,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3773,Z7842,(R u1 Z213 1)⟩,⟨Z978,Z4797,Z978,Z978⟩,⟨Z1990,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1990,Z1990⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7120 u94 94),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z394,(R (R Z4086 u38 38) u102 102),Z394,Z394⟩,⟨(R Z1125 u88 88),Z4959,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2163 108),(R Z6717 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3100 108),Z7220,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z599,Z4296,Z599,Z599⟩,⟨(R u26 Z1311 26),Z5189,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2369 u38 38),(R Z6829 u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3293 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R Z7690 u94 94),(R u65 Z67 65)⟩,⟨(R u79 Z789 79),(R Z4712 u120 120),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5400 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z7026,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3847,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1010,Z4847,Z1010,Z1010⟩,⟨Z2035,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2035,Z2035⟩,⟨(R u52 Z2878 52),Z7143,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1183,(R (R Z5022 u38 38) u102 102),Z1183,Z1183⟩,⟨(R Z2212 u44 44),Z6742,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z7248,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4436 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1389 u95 95),(R Z5212 u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6863,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3353,Z7472,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7735,(R u65 Z126 65)⟩,⟨Z902,(R Z4741 u100 100),Z902,Z902⟩,⟨Z1783,Z5441,Z1783,Z1783⟩,⟨Z2700,Z7058,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1064,Z4899,Z1064,Z1064⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5797 u38 38) u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u26 Z2978 26),Z7173,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z503,Z4182,Z503,Z503⟩,⟨(R u26 Z1236 26),(R (R Z5064 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2287 108),Z6763,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3208,Z7279,Z3208,Z3208⟩⟩,⟨⟨Z688,Z4492,Z688,Z688⟩,⟨Z1428,(R (R Z5278 u38 38) u102 102),Z1428,Z1428⟩,⟨(R u108 Z2497 108),Z6899,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3434,(R Z7522 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7567 u94 94),(R u65 Z22 65)⟩,⟨(R Z722 u94 94),(R (R Z4596 u38 38) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5343 u38 38) u102 102),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2536 113),Z6934,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z184,Z3756,Z7793,Z184⟩,⟨Z961,(R Z4781 u120 120),Z961,Z961⟩,⟨Z1871,(R Z5613 u100 100),Z1871,Z1871⟩,⟨Z2768,Z7100,Z2768,Z2768⟩⟩,⟨⟨Z366,(R Z4040 u120 120),Z366,Z366⟩,⟨Z1091,(R (R Z4943 u38 38) u102 102),Z1091,Z1091⟩,⟨Z2136,Z6137,Z2136,Z2136⟩,⟨(R u127 Z3051 127),(R Z7206 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,Z4248,Z562,Z562⟩,⟨(R u26 Z1298 26),Z5136,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2347,(R Z6796 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z7343 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z7642 u94 94),(R u1 Z39 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4648,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R (R Z5379 u100 100) u120 120),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2573 113),(R Z6982 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z982,(R Z4810 u120 120),Z982,Z982⟩,⟨Z2006,(R (R (R Z5677 u38 38) u102 102) u120 120),Z2006,Z2006⟩,⟨(R u63 Z2814 63),(R Z7126 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4098,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1130,Z4964,Z1130,Z1130⟩,⟨Z2168,Z6724,Z2168,Z2168⟩,⟨Z3110,Z7231,Z3110,Z3110⟩⟩,⟨⟨(R u108 Z604 108),(R Z4304 u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1350,Z5193,Z1350,Z1350⟩,⟨Z2378,(R Z6837 u94 94),Z2378,Z2378⟩,⟨Z3317,Z7422,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R Z7698 u94 94),(R u65 Z71 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4722 u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1736,Z5408,Z1736,Z1736⟩,⟨(R u52 Z2655 52),Z7040,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z276,Z3860,Z276,Z276⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4865 u100 100) u120 120),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2039,(R (R Z5771 u100 100) u120 120),Z2039,Z2039⟩,⟨(R u49 Z2932 49),Z7148,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4138,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1189,(R (R Z5027 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u108 Z2223 108),Z6749,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3164 127),Z7258,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4454,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6870,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3373,(R Z7497 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7746,(R u65 Z130 65)⟩,⟨(R Z912 u90 90),Z4749,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1809,(R Z5466 u100 100),Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z7081,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3978,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1074,Z4903,Z1074,Z1074⟩,⟨Z2084,(R (R Z5801 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2992,Z7178,Z2992,Z2992⟩⟩,⟨⟨(R Z509 u90 90),Z4192,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1274,(R (R Z5079 u38 38) u102 102),Z1274,Z1274⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6767,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3224,Z7289,Z3224,Z3224⟩⟩,⟨⟨Z692,(R Z4504 u120 120),Z692,Z692⟩,⟨(R u96 Z1438 96),(R (R Z5283 u38 38) u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2510 49),(R Z6903 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3445,(R Z7530 u88 88),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R Z7587 u94 94),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),(R (R Z4608 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1507 26),(R Z5349 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2541,Z6939,Z2541,Z2541⟩⟩,⟨⟨(R Z191 u100 100),Z3761,Z7814,(R Z191 u100 100)⟩,⟨Z967,Z4786,Z967,Z967⟩,⟨Z1897,(R (R Z5619 u38 38) u102 102),Z1897,Z1897⟩,⟨(R Z2777 u38 38),Z7109,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z375,Z4048,Z375,Z375⟩,⟨Z1095,Z4948,Z1095,Z1095⟩,⟨Z2144,Z6445,Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z7211 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4264,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1302 26),(R (R Z5157 u38 38) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2352,(R Z6802 u88 88),Z2352,Z2352⟩,⟨Z3264,Z7356,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z7659,(R u1 Z43 1)⟩,⟨(R u15 Z762 15),Z4668,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1659,(R (R Z5383 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2577 113),(R Z6990 u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u52 Z986 52),(R (R Z4829 u38 38) u102 102),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2015,(R Z5702 u120 120),Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z7131,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4109 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1154,(R Z4988 u120 120),Z1154,Z1154⟩,⟨(R u108 Z2174 108),Z6732,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3124,(R Z7238 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z608,Z4312,Z608,Z608⟩,⟨Z1366,(R (R Z5199 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2387,Z6842,Z2387,Z2387⟩,⟨Z3321,(R Z7436 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7714 u94 94),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4730,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5414,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u52 Z2665 52),Z7045,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,⟨Z1044,(R (R Z4871 u38 38) u102 102),Z1044,Z1044⟩,⟨Z2049,(R (R Z5783 u100 100) u120 120),Z2049,Z2049⟩,⟨(R u113 Z2947 113),Z7154,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,(R Z4152 u100 100),Z472,Z472⟩,⟨Z1198,(R Z5044 u120 120),Z1198,Z1198⟩,⟨(R u108 Z2271 108),(R Z6753 u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3194,Z7266,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4462,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1403,(R (R Z5249 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2454,Z6884,Z2454,Z2454⟩,⟨Z3392,(R Z7511 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z148,Z3699,Z7755,Z148⟩,⟨Z917,Z4753,Z917,Z917⟩,⟨(R Z1815 u100 100),(R (R Z5477 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2727 113),(R Z7085 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3988,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1078,(R (R Z4912 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2105,(R (R Z5810 u38 38) u102 102),Z2105,Z2105⟩,⟨Z3005,Z7186,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z518 15),(R Z4214 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1285 u90 90),(R (R Z5093 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,Z6773,Z2300,Z2300⟩,⟨(R Z3228 u94 94),(R Z7307 u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z697,Z4512,Z697,Z697⟩,⟨Z1452,(R Z5304 u120 120),Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6908,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7544 u88 88),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29835 ok29835)
