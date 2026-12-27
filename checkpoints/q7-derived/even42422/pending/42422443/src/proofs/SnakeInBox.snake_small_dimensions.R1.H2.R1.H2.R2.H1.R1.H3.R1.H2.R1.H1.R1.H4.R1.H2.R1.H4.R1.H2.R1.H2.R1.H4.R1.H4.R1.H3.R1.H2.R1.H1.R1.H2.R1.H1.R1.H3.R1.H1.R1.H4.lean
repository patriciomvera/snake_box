import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34430 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2105593) (lf 1062950674377408560) (lf 90117)) (node (lf 121506572181645) (lf 1135012670153392192) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064487979) (lf 136351925076026) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766869) (lf 1004413780731969604) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 40133315338247) (lf 3326247) (lf 12617318460) (lf 40133315338247)) (node (lf 10773348921001831055364) (lf 963883575726948368) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728707) (lf 7379562422871689527354) (lf 1728707) (lf 1728707)) (node (lf 1876133) (lf 9127198728) (lf 1876133) (lf 1876133))) (node (node (lf 26939175854093) (lf 3490127) (lf 26939175854093) (lf 26939175854093)) (node (lf 10994736874783047434250) (lf 6862945485923151052828) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058124478159274122) (lf 8265123246295321624660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 108861046964236) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429659287) (lf 89620666875920) (lf 14429659287) (lf 14429659287)) (node (lf 12684927125) (lf 119858042454056) (lf 12684927125) (lf 12684927125)) (node (lf 14832804037) (lf 860290893927120932) (lf 14832804037) (lf 14832804037)) (node (lf 16980599003) (lf 8707745998485074772004) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335435) (lf 3326211) (lf 13556596784) (lf 1335435)) (node (lf 188431) (lf 1135030262339436640) (lf 188431) (lf 188431)) (node (lf 9224227823600260169882) (lf 123158724870216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 108858631249990) (lf 1843423) (lf 1843423))) (node (node (lf 900803497552822404) (lf 3277107) (lf 120959567364166) (lf 900803497552822404)) (node (lf 96218610196615) (lf 756688305382555672) (lf 96218610196615) (lf 96218610196615)) (node (lf 43435608825863) (lf 1116998268757835840) (lf 43435608825863) (lf 43435608825863)) (node (lf 13282196222757368004648) (lf 108860778528776) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3422773267) (lf 3391835) (lf 3422773267) (lf 3422773267)) (node (lf 61026049810447) (lf 119857237147676) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920488879339945998) (lf 74773166424072) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980582629) (lf 93468420816916) (lf 16980582629) (lf 16980582629))) (node (node (lf 84122774184073) (lf 864780748853870616) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 7822284270745919422504) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 860288695306485802) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599005) (lf 91266444820518) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 8117450195821876772914) (lf 9463472261)) (node (lf 1826959) (lf 864783491727163408) (lf 1826959) (lf 1826959)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 1564776) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3473729) (lf 13624270987) (lf 13624270987)) (node (lf 57727112241189) (lf 8264925054926368129048) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 7896134315027861192776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 90169349013516) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 3342691) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842846736) (lf 7822284264148849655836) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 47834460741651) (lf 74773770788872) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986798647) (lf 111060607123476) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107389979) (lf 12215148598) (lf 6107389979) (lf 6107389979)) (node (lf 31339772715033) (lf 8265123222106065813544) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 1564720) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 945849385739485226) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 108863999754296) (lf 2617434119)) (node (lf 12953329817) (lf 16643981328) (lf 12953329817) (lf 12953329817)) (node (lf 96718788228421268288176160) (lf 1008901980485681198) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315))) (node (node (lf 10470137994) (lf 3375433) (lf 10470137994) (lf 10470137994)) (node (lf 57728185999369) (lf 8043681219631762702360) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 981901273039798348) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 76972793659404) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295441557) (lf 3506553) (lf 14295441557) (lf 14295441557)) (node (lf 133603213598867) (lf 8043735265026314502172) (lf 133603213598867) (lf 133603213598867)) (node (lf 8043744303020015894674) (lf 860280997248581652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756623416) (lf 882795691481890852) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 51131384569869) (lf 14362632278) (lf 51131384569869) (lf 51131384569869)) (node (lf 136902151184567) (lf 102266795671606) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398229021) (lf 1004410481391730744) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023615) (lf 1062942977796407338) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155659) (lf 2105537) (lf 12616958000) (lf 155659)) (node (lf 8117288054694580748428) (lf 123156241842252) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 32439015923739) (lf 113262583201856) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890928797) (lf 13154115652) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 40134926016521) (lf 3244331) (lf 111063828348996) (lf 40134926016521)) (node (lf 1026913085091496068) (lf 6715317487938654404632) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 8043681238323460374586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 97865662087176) (lf 7047274535) (lf 7047274535))) (node (node (lf 82208726765350394861289480) (lf 3277139) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 129205167022219) (lf 7822176177757792567324) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625469003) (lf 9150593986731289870426) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990835) (lf 115458116829196) (lf 1990835) (lf 1990835))) (node (node (lf 14429642887) (lf 548880) (lf 14429642887) (lf 14429642887)) (node (lf 846777896962130068) (lf 7084333443002902364200) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 990909030104334484) (lf 909832139095752740) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250203) (lf 115459727441956) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 14093533232) (lf 7158066364012550996100)) (node (lf 1319063) (lf 864774695634010128) (lf 1319063) (lf 1319063)) (node (lf 68723570860061) (lf 14227767372) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 14966931530) (lf 1843297) (lf 1843297))) (node (node (lf 900812294652502148) (lf 3424567) (lf 115462277578826) (lf 900812294652502148)) (node (lf 100617059360903) (lf 100065759117336) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834057990151) (lf 9298086860234290741312) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757233557544) (lf 8117513223126915891208) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10403094675) (lf 3178845) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943849737030778894) (lf 6862972507520915324956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893197967) (lf 860290892048072712) (lf 13893197967) (lf 13893197967)) (node (lf 2040037) (lf 882786895388868628) (lf 2040037) (lf 2040037))) (node (node (lf 101715631349897) (lf 10469531676) (lf 101715631349897) (lf 101715631349897)) (node (lf 135801968418983) (lf 900812289551695912) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 909832139498405930) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050845) (lf 7453331373773036159014) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 120958225186866) (lf 10000375941)) (node (lf 2214830097) (lf 1134999473395925008) (lf 2214830097) (lf 2214830097)) (node (lf 516143) (lf 138552827412566) (lf 516143) (lf 516143)) (node (lf 942115) (lf 15838576735) (lf 942115) (lf 942115))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31338833174537) (lf 8264961083723387158552) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 8043744296414825070664) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 8117315066942334484492) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981046450943836164) (lf 3342697) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 63225878437907) (lf 7896107269240841109532) (lf 63225878437907) (lf 63225878437907)) (node (lf 102158438020456222141603906) (lf 860280996711710732) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 129752305074196) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 12886237248) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023593) (lf 100067235512366) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 882810542271004722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 6936777505910978658346) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 8707773031077955321912) (lf 9597689991)) (node (lf 303139) (lf 900819985864507408) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 837769591349788726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140973579) (lf 3490121) (lf 1140973579) (lf 1140973579)) (node (lf 101716168335497) (lf 1008889885857775640) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829979607051) (lf 1008923970718318668) (lf 58829979607051) (lf 58829979607051)) (node (lf 1958095) (lf 7305739392490930634764) (lf 1958095) (lf 1958095))) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416606357) (lf 8265105201110486532124) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 882810540257738772) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 11006246948) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663780156267462668) (lf 15033983072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526441) (lf 113261912113206) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 12819300408) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445859000902036996286) (lf 945853783786012720) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 13153894448) (lf 1204357)) (node (lf 8117414157133615890572) (lf 138551552344140) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 94905178124558541550665754) (lf 123158187999296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 1062957277017636932) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 92919001325703) (lf 3506479) (lf 120959433146436) (lf 92919001325703)) (node (lf 30239724199943) (lf 7600761203478323494936) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026937276696404162) (lf 900825483691229248) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 101164197019656) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035244966473436872712) (lf 3424597) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1053944578863022218) (lf 100066027552796) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458639373) (lf 860264503768612872) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 990868890815528972) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759301653) (lf 113260637044752) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424767508503) (lf 9150404808059149271080) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248573974) (lf 11006631972) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 1062939679261524004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 852016) (lf 2483101701)) (node (lf 1269911) (lf 1116976278524854288) (lf 1269911) (lf 1269911)) (node (lf 12685107357) (lf 16643981388) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450695200) (lf 14093639762) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 2885902347) (lf 3359035) (lf 1062960569982451786) (lf 2885902347)) (node (lf 8486322024707362447522) (lf 10201169944) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 9298140903429819285568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 1062924286098735112) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 3440993) (lf 12013756563) (lf 12013756563)) (node (lf 1071961176664260750) (lf 7379517370382741323804) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101190345) (lf 891787499385962504) (lf 15101190345) (lf 15101190345)) (node (lf 2072789) (lf 1062930883168043028) (lf 2072789) (lf 2072789))) (node (node (lf 828746454143238280) (lf 1134996726765027356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 954855485617045544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 105014769811498) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980484285) (lf 909818391173873702) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 8117414170323392626744) (lf 13221666949)) (node (lf 4362346521) (lf 12885426192) (lf 4362346521) (lf 4362346521)) (node (lf 1564847) (lf 138553498501216) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 6051162634893771505672) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 3293509) (lf 42333143965709) (lf 42333143965709)) (node (lf 26940786647049) (lf 9297996766251510611992) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477220814650114056) (lf 9150593976835685220424) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1639370194860933196) (lf 765688909446594572) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (node (lf 11289920815357025861650) (lf 9298059818845317169180) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102158438020456222074355730) (lf 891817738975625228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 7453232293481722200100) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 13423370312) (lf 12550627467) (lf 12550627467)) (node (lf 11511308769138242404392) (lf 11677564974) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 53332555817045) (lf 1004418177570586674) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 107763548586026) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 129754720993336) (lf 11208351879)) (node (lf 1351843) (lf 1116998268757737488) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 91268592222216) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154239499) (lf 3260747) (lf 3154239499) (lf 3154239499)) (node (lf 92919873962120) (lf 9298086838244058185752) (lf 92919873962120) (lf 92919873962120)) (node (lf 99740291233316286277107722) (lf 1135030259721961548) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 828739304229896204) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 3539325) (lf 3691192343) (lf 3691192343)) (node (lf 1548467) (lf 100066832859176) (lf 1548467) (lf 1548467)) (node (lf 51132995510293) (lf 12819005460) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615731) (lf 97867541135396) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572230797) (lf 16913031292) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622825) (lf 136351656640566) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556749) (lf 1062954527768805432) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067521) (lf 846777889042399280) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 909835981346619440) (lf 1204359)) (node (lf 778273) (lf 1008922877850550356) (lf 778273) (lf 778273)) (node (lf 7010609527555859234970) (lf 113263120072776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 13288333382) (lf 794719) (lf 794719))) (node (node (lf 110511187370117) (lf 3244337) (lf 8707854102468317904964) (lf 110511187370117)) (node (lf 88859811120685952419553314) (lf 9297861658262689251352) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026937276495052932) (lf 9298059838636526469184) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755017) (lf 7453367386077380771848) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 3473751) (lf 1812111379) (lf 1812111379)) (node (lf 61026184060971) (lf 10469605404) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249124504285601153036) (lf 738665112055087112) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2040051) (lf 90169885884436) (lf 2040051) (lf 2040051))) (node (node (lf 10330320810210796666888) (lf 138551552344080) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 93696104730989123407855654) (lf 9297996775047603634216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 12819152934) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 846767993437683750) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 129749620686896) (lf 4630618117)) (node (lf 1237135) (lf 85767007469584) (lf 1237135) (lf 1237135)) (node (lf 16980123837) (lf 136353267253326) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564941984) (lf 14765514844) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10403029131) (lf 3350935) (lf 14764802140) (lf 10403029131)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 927851479636213832) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 81373255860236) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3539297) (lf 1220629) (lf 1220629)) (node (lf 26941189333009) (lf 7379535384781250838556) (lf 26941189333009) (lf 26941189333009)) (node (lf 15034073288) (lf 9127583752) (lf 15034073288) (lf 15034073288)) (node (lf 8121147507) (lf 8117396136133673811988) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946378251) (lf 13087604776) (lf 1946378251) (lf 1946378251)) (node (lf 1515577) (lf 1134999473396219944) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 107764957872176) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 828755793683021866) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617319431) (lf 3195163) (lf 107764488110136) (lf 2617319431)) (node (lf 6510092321) (lf 14227767312) (lf 6510092321) (lf 6510092321)) (node (lf 70922862534705) (lf 9298023799943902789678) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 76974940848136) (lf 1990887) (lf 1990887))) (node (node (lf 9887797112474035109892) (lf 3227975) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 57727112224777) (lf 9150449835259330035736) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 963883575726948428) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 891789696731316236) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537345173) (lf 3375481) (lf 10537345173) (lf 10537345173)) (node (lf 12550824083) (lf 981870486714155036) (lf 12550824083) (lf 12550824083)) (node (lf 133605361361107) (lf 9396019212) (lf 133605361361107) (lf 133605361361107)) (node (lf 2039929) (lf 93469494558756) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 1597516) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416639129) (lf 119858445107246) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 105015306682418) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056415) (lf 115460130095146) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 108864268189756) (lf 13356032135)) (node (lf 1351717) (lf 1117002666804314128) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1116992771199696950) (lf 680003) (lf 680003)) (node (lf 1941733) (lf 8117333079141820743688) (lf 1941733) (lf 1941733))) (node (node (lf 11745222791) (lf 3359055) (lf 11745222791) (lf 11745222791)) (node (lf 1400875) (lf 9150593950447406153752) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 8265105228598277226574) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2105581) (lf 107761535320076) (lf 2105581) (lf 2105581))) (node (node (lf 5838921751) (lf 3441023) (lf 5838921751) (lf 5838921751)) (node (lf 12685090965) (lf 11274911784) (lf 12685090965) (lf 12685090965)) (node (lf 14832804051) (lf 105013293416468) (lf 14832804051) (lf 14832804051)) (node (lf 8255332443) (lf 103365099356196) (lf 8255332443) (lf 8255332443))) (node (node (lf 103914654638221) (lf 1135007172595253302) (lf 103914654638221) (lf 103914654638221)) (node (lf 136902151184537) (lf 12482871354) (lf 136902151184537) (lf 136902151184537)) (node (lf 105180088500219139439820828) (lf 12617244732) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249050873) (lf 945857082320945200) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 155653) (lf 17249018081) (lf 882808885621522480) (lf 155653)) (node (lf 121508719730837) (lf 1008916278633300040) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064487963) (lf 138550948364346) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510733455517) (lf 1004418178778546244) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 40133315338245) (lf 3424553) (lf 129754989428796) (lf 40133315338245)) (node (lf 1315106069256880132) (lf 1008923970718318608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613893) (lf 7600923351756606799930) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 990866690986606600) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 3539279) (lf 26939175854089) (lf 26939175854089)) (node (lf 10994736881380117200906) (lf 7084306414808068325404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132458688581) (lf 9298140914424935563348) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023667) (lf 111060070252556) (lf 2023667) (lf 2023667))) (node (node (lf 12282159251) (lf 92369915805712) (lf 12282159251) (lf 12282159251)) (node (lf 1548453) (lf 123156577386536) (lf 1548453) (lf 1548453)) (node (lf 121510330671253) (lf 882810541331480612) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598971) (lf 108862657576996) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 3350935) (lf 990902974870536240) (lf 1597579)) (node (lf 778255) (lf 702645106632753168) (lf 778255) (lf 778255)) (node (lf 1548349) (lf 136352864600136) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1004418179181199434) (lf 1827035) (lf 1827035))) (node (node (lf 900812293645844612) (lf 3309875) (lf 13288407110) (lf 900812293645844612)) (node (lf 127005338443943) (lf 9150341748868272947224) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687899719) (lf 1135012667535753280) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 111059801817096) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5570256915) (lf 3473755) (lf 5570256915) (lf 5570256915)) (node (lf 91276186993368266130636814) (lf 123155772080156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879339913230) (lf 122604673695752) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980582613) (lf 801722100888240148) (lf 16980582613) (lf 16980582613))) (node (node (lf 101715094462601) (lf 1116982327987077144) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 8265006128515753967656) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 882810541734133802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067180253) (lf 6936777503711955402790) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 108863597101106) (lf 10000343173)) (node (lf 8191210140627507527822) (lf 900812289282998288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 532543) (lf 138552693194836) (lf 532543) (lf 532543)) (node (lf 942183) (lf 852063) (lf 942183) (lf 942183))) (node (node (lf 11476885643) (lf 3506497) (lf 11476885643) (lf 11476885643)) (node (lf 31339370061863) (lf 6863008534118911098904) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486466154191170060422) (lf 8043708267617806041160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 8117306059743079727116) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182728842672787832836) (lf 3178857) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 63228026200147) (lf 860268902083624972) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986667575) (lf 115458653700116) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957988797898440714) (lf 12483584058) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524279136297) (lf 9298140890235679752232) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407790235) (lf 778288) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 11408900138) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 891813888269008952) (lf 4764917767)) (node (lf 15100813465) (lf 16912449552) (lf 15100813465) (lf 15100813465)) (node (lf 96718788228421268019740704) (lf 8265105211006091182126) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925283) (lf 6125057697579801018376) (lf 1925283) (lf 1925283))) (node (node (lf 85771370446980) (lf 3408201) (lf 85771370446980) (lf 85771370446980)) (node (lf 89464347826477860678582280) (lf 8265042148516679974936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033081294923) (lf 1008922871206674508) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 1062926485121531916) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312389) (lf 3539321) (lf 10537312389) (lf 10537312389)) (node (lf 8929061901273685835922) (lf 8265096193911231774748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929188018558074372242) (lf 105013292957716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693419988264484920) (lf 891802890870849572) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 85837127537679366701088780) (lf 14631067738) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 101717107875993) (lf 105565330604086) (lf 101717107875993) (lf 101717107875993)) (node (lf 68725718605853) (lf 891817741928415288) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 828760191729549360) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 990895278289027120) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 123158389325900) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 67623924949035) (lf 116561118134336) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 14966882372) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 40134926082057) (lf 3260715) (lf 8117477227315245695044) (lf 40134926082057)) (node (lf 1368103) (lf 6862891440528599253016) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9298059835337991585850) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 8117369107938839773192) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035172900632860393480) (lf 3293523) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 837765199679471754) (lf 9150341751067296202780) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688525) (lf 9298167939321234718810) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 120955675049996) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 1597456) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 8264925063722461151272) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1004413778584485924) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 120957285662756) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3260681) (lf 990907372917112880) (lf 1089541)) (node (lf 1319055) (lf 900803493189845008) (lf 1319055) (lf 1319055)) (node (lf 68723839311901) (lf 14362001484) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088922204) (lf 990902975072010314) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 1138699) (lf 3506487) (lf 120959835799626) (lf 1138699)) (node (lf 127005875364007) (lf 102264782405656) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848834) (lf 9150539929242110165056) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 120955406614536) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 96218744414351) (lf 783712102170083356) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040714439) (lf 882810539452432392) (lf 16040714439) (lf 16040714439)) (node (lf 2040021) (lf 909808493555744788) (lf 2040021) (lf 2040021))) (node (node (lf 6789122479188201341064) (lf 13087506460) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135801968418967) (lf 7600959370658021179432) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072629275) (lf 12819185706) (lf 67626072629275) (lf 67626072629275)) (node (lf 141304224653533) (lf 8117414160427787976742) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074117765) (lf 3326229) (lf 11946229810) (lf 11074117765)) (node (lf 4362346525) (lf 11677319184) (lf 4362346525) (lf 4362346525)) (node (lf 1581247) (lf 123159932829786) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 15839518828) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3195205) (lf 1155085) (lf 1155085)) (node (lf 57728185999399) (lf 9150404799263056248856) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 8265105225299742343240) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 747674510937079820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981046451145187332) (lf 3178861) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11289668611578869858322) (lf 8043681221830785957916) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102157552558725185994768402) (lf 860285394758287372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 747687701318516772) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 12885450816) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023577) (lf 102266258800686) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029609626) (lf 891817741525762098) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 101166478721066) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 115461069619256) (lf 10134560903)) (node (lf 319523) (lf 1116992771199516688) (lf 319523) (lf 319523)) (node (lf 9445602264933595545760) (lf 7379562420672666271798) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 90169080578056) (lf 1876069) (lf 1876069))) (node (node (lf 1140973575) (lf 3539273) (lf 1140973575) (lf 1140973575)) (node (lf 101716168319113) (lf 1116976278525280280) (lf 101716168319113) (lf 101716168319113)) (node (lf 99740291233317385855918146) (lf 1008926169741606988) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1958063) (lf 7453313345080875483148) (lf 1958063) (lf 1958063))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 1515699) (lf 8265123215508996046876) (lf 1515699) (lf 1515699)) (node (lf 51132995625029) (lf 891817739512496148) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018041) (lf 990882084149395492) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736230924) (lf 16644333688) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12953526425) (lf 116560447045686) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057741) (lf 12348809272) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105473) (lf 11945787440) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 990899676335603760) (lf 1335429)) (node (lf 270363) (lf 1135020366734786638) (lf 270363) (lf 270363)) (node (lf 138001394393259) (lf 136352327729216) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 909835989198389318) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 110511187370119) (lf 3522863) (lf 13154189380) (lf 110511187370119)) (node (lf 56628540203047) (lf 8043483061248158040088) (lf 56628540203047) (lf 56628540203047)) (node (lf 954873085387358340) (lf 7600959383852160712768) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 828737105206640648) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035244966473436856328) (lf 3359063) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 8633913991695749628042) (lf 102265050841116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551661581) (lf 860268901815189512) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 8707854071681992327180) (lf 16309182643) (lf 16309182643))) (node (node (lf 31338296188949) (lf 117660831105040) (lf 31338296188949) (lf 31338296188949)) (node (lf 30239992635415) (lf 7084387486198430908456) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 14966620196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68726792364093) (lf 765703199339659302) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 15838576688) (lf 4630585349)) (node (lf 1269903) (lf 10469212176) (lf 1269903) (lf 1269903)) (node (lf 16980091067) (lf 16912449612) (lf 16980091067) (lf 16980091067)) (node (lf 1585337444088922144) (lf 14966997074) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 5033385995) (lf 3506491) (lf 120960372670546) (lf 5033385995)) (node (lf 8486285992611741450374) (lf 113259898847256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9150593972437638709312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 666609713886167052) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161240211) (lf 3473761) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176664227982) (lf 819740899189112860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695945) (lf 909832137216704520) (lf 1695945) (lf 1695945)) (node (lf 1876181) (lf 97866467393556) (lf 1876181) (lf 1876181))) (node (node (lf 828750302635278472) (lf 11274616867) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651925142) (lf 981877083783921704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 105015708942384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980353213) (lf 120957419880486) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221798021) (lf 3473689) (lf 846777891995222072) (lf 13221798021)) (node (lf 6509830169) (lf 13422362640) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 138555109113976) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 630578717843881992) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 3342661) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727649128485) (lf 7379562404179991855128) (lf 57727649128485) (lf 57727649128485)) (node (lf 1477237857281687560) (lf 9298167929425630068808) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1639378441399517260) (lf 828739301008605196) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 10537312403) (lf 3285391) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 927827290380402716) (lf 12550856883) (lf 12550856883)) (node (lf 120410953392339) (lf 909832137485139980) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 91270471270436) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 622627) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289750265880) (lf 113261375242286) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555817037) (lf 12819251250) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105535) (lf 8117450191423830261802) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 1062950674377801784) (lf 13355835527)) (node (lf 1368227) (lf 109956263641104) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 9150449851752004452406) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 747672311913824264) (lf 7315693637) (lf 7315693637))) (node (node (lf 5301985295) (lf 3293515) (lf 5301985295) (lf 5301985295)) (node (lf 828755251310133384) (lf 9150539907251877609496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99740291233317385788735498) (lf 1135043453861691468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 8707691942095406694412) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 3359103) (lf 5838675991) (lf 5838675991)) (node (lf 1466533) (lf 102265856147496) (lf 1466533) (lf 1466533)) (node (lf 1531274456545771588) (lf 9932890132) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 8389615723) (lf 6936804524210208047140) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730843) (lf 1135014320159031342) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622809) (lf 138550679928886) (lf 16711622809) (lf 16711622809)) (node (lf 51132995575837) (lf 882810542942093372) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034785) (lf 882806686598234160) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 945864778902454320) (lf 1335431)) (node (lf 221207) (lf 1135023667417153620) (lf 221207) (lf 221207)) (node (lf 9224227824150620029098) (lf 116561655005256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 14966898758) (lf 778331) (lf 778331))) (node (node (lf 110512261111941) (lf 3162419) (lf 1062957271447568452) (lf 110512261111941)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 927847081589702720) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 107761266884616) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3422724115) (lf 3490135) (lf 3422724115) (lf 3422724115)) (node (lf 26941189316623) (lf 113260167282716) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601103884) (lf 1004392885984198664) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16980533461) (lf 747678905225494548) (lf 16980533461) (lf 16980533461))) (node (node (lf 10330428900450345598996) (lf 10939990040) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407855638) (lf 7379562412976084877352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 11140849702) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020088513050138345532) (lf 891803990382477350) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 101167015591986) (lf 2483200005)) (node (lf 1564823) (lf 1008892084880637968) (lf 1564823) (lf 1564823)) (node (lf 139101174472861) (lf 138552290541646) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 14764728412) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3375425) (lf 129757136912476) (lf 11476770955)) (node (lf 26940786663461) (lf 123155503644696) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023109831) (lf 1008916274136842312) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 6125057699778824273932) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944596496403) (lf 3162467) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737416622097) (lf 7822257242551085383708) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 14966390792) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 103364025614356) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959660571) (lf 1134999476013858856) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558569) (lf 8265069178910537269288) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 107758515421232) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 846770192460939306) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 8117450199120411656248) (lf 4764803079)) (node (lf 10805813401) (lf 14362001424) (lf 10805813401) (lf 10805813401)) (node (lf 96716463925156082222497824) (lf 900815588086579246) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 630578721601978376) (lf 1892547) (lf 1892547))) (node (node (lf 85771370446980) (lf 3260743) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339370061833) (lf 9298023787849274884120) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512009) (lf 981897974504865868) (lf 13490512009) (lf 13490512009)) (node (lf 16980484325) (lf 909804095509233676) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308986035) (lf 1008892084881031196) (lf 16308986035) (lf 16308986035)) (node (lf 120410819158163) (lf 14966423564) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440295481) (lf 801730896981262372) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 33537050976269) (lf 13825761358) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622839) (lf 123156980039726) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 860290895269298232) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 120957688315946) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 111063291478076) (lf 7305658333200028598407)) (node (lf 1315073083908046852) (lf 1135017065582231568) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1614019) (lf 7822347328837284118582) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 828737101985349640) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892706439) (lf 3408207) (lf 13892706439) (lf 13892706439)) (node (lf 32438747488267) (lf 9298167903037351002136) (lf 32438747488267) (lf 32438747488267)) (node (lf 981897982089117834) (lf 9298122896727891165262) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17181819116) (lf 8117450174931155845132) (lf 17181819116) (lf 17181819116))) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (node (lf 1548473) (lf 113260972589096) (lf 1548473) (lf 1548473)) (node (lf 121510330785941) (lf 1062954525352886292) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 107763145932836) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 864793393975787578) (lf 121506840682637) (lf 121506840682637)) (node (lf 136901614182553) (lf 113262180548666) (lf 136901614182553) (lf 136901614182553)) (node (lf 123709890978005) (lf 105015977771068) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105597) (lf 12348489776) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 90119) (lf 17249018049) (lf 909830483788398640) (lf 90119)) (node (lf 121508719730829) (lf 117660831105100) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064422427) (lf 109964048269376) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 13153894463) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 22541666230281) (lf 3162411) (lf 108864805060676) (lf 22541666230281)) (node (lf 11342749829) (lf 1135030259721961488) (lf 11342749829) (lf 11342749829)) (node (lf 46734412161093) (lf 7822284280641524072506) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 74773770403848) (lf 1892455) (lf 1892455))) (node (node (lf 18143082815497) (lf 3162451) (lf 18143082815497) (lf 18143082815497)) (node (lf 102816082649227) (lf 7379454319987958022172) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710789) (lf 9298167936022699835476) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056435) (lf 8117477196528920117260) (lf 2056435) (lf 2056435))) (node (node (lf 14429642899) (lf 286736) (lf 14429642899) (lf 14429642899)) (node (lf 1548437) (lf 136350717116456) (lf 1548437) (lf 1548437)) (node (lf 14832803989) (lf 882795693293994020) (lf 14832803989) (lf 14832803989)) (node (lf 16846315739) (lf 111061680865316) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335443) (lf 3457287) (lf 111057654333488) (lf 1335443)) (node (lf 86441664369572614215221262) (lf 10200743952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 35738222026781) (lf 138551887888456) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 13557555274) (lf 1827031) (lf 1827031))) (node (node (lf 7379454317793297612932) (lf 3326259) (lf 129755660517446) (lf 7379454317793297612932)) (node (lf 100616656707719) (lf 9297915701458217795608) (lf 100616656707719) (lf 100616656707719)) (node (lf 47833655336967) (lf 7822347334334842257472) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807751456828358694338600) (lf 8117477194329896861704) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5570453523) (lf 3490139) (lf 5570453523) (lf 5570453523)) (node (lf 91277957943850287122169870) (lf 136349911810076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893198023) (lf 860285394489851912) (lf 13893198023) (lf 13893198023)) (node (lf 2072825) (lf 828743699055116308) (lf 2072825) (lf 2072825))) (node (node (lf 88520954912905) (lf 10469269532) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669479) (lf 9150449844055423057960) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1004410480452206634) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 101166210285606) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 111062620389426) (lf 11074084997)) (node (lf 1318945) (lf 92364077334544) (lf 1318945) (lf 1318945)) (node (lf 516155) (lf 123159664394326) (lf 516155) (lf 516155)) (node (lf 942187) (lf 1826920) (lf 942187) (lf 942187))) (node (node (lf 13624369291) (lf 3522881) (lf 13624369291) (lf 13624369291)) (node (lf 26940786663433) (lf 7084369463003828371480) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 8265069196502723313736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 738667311682322444) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981046451145187346) (lf 3211625) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 32439284424723) (lf 9150449837458353291292) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033483997203) (lf 860277698176778252) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130803) (lf 120956211920916) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 13087752250) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136281) (lf 9150593959243499175976) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 1826864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 990885382684278826) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 111063023042616) (lf 4765048839)) (node (lf 15101075617) (lf 900815587817930768) (lf 15101075617) (lf 15101075617)) (node (lf 141300197728441) (lf 8265123225404600696878) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 738665108900970504) (lf 1990851) (lf 1990851))) (node (node (lf 10470137988) (lf 3424585) (lf 10470137988) (lf 10470137988)) (node (lf 101716168335525) (lf 9150485864056349065240) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829174317131) (lf 1135023662652096588) (lf 58829174317131) (lf 58829174317131)) (node (lf 1958123) (lf 6936804511016068513804) (lf 1958123) (lf 1958123))) (node (node (lf 14295474325) (lf 3187075) (lf 14295474325) (lf 14295474325)) (node (lf 12685090995) (lf 9298113862040845713436) (lf 12685090995) (lf 12685090995)) (node (lf 8929206032956583854226) (lf 860285395295158292) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 909817289648767012) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663781805736280084) (lf 15033172003) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614297257) (lf 109963377180726) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555767885) (lf 909832140437930040) (lf 53332555767885) (lf 53332555767885)) (node (lf 1958079) (lf 846774590507466800) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1062952873400696880) (lf 1106053)) (node (lf 8117414157133615939724) (lf 136352529055820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 67623924949019) (lf 117660629778496) (lf 67623924949019) (lf 67623924949019)) (node (lf 1135030266232520916) (lf 107764958167108) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 79791760605864921497911300) (lf 3359023) (lf 115461874925636) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 7084252369413516525592) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 7896134307331279798330) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 7231952413996934955016) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035244958226898321416) (lf 3342675) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1053944579064422562) (lf 9297915703657241051164) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551710733) (lf 9298276025712291807322) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 9396092940) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 105564055535632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 7084369471799921393704) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672326) (lf 1004418176631062564) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 11006705700) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 872488965) (lf 3293449) (lf 1062964968028782640) (lf 872488965)) (node (lf 1564833) (lf 83567984181264) (lf 1564833) (lf 1564833)) (node (lf 1423205656064114716) (lf 14630469708) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1585320401457348640) (lf 1004423676739420234) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 2885787659) (lf 3522871) (lf 13556842570) (lf 2885787659)) (node (lf 127005338427527) (lf 105563317338136) (lf 127005338427527) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 9298113881832055013440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255283307) (lf 9127657480) (lf 8255283307) (lf 8255283307))) (node (node (lf 12013723795) (lf 3375457) (lf 12013723795) (lf 12013723795)) (node (lf 855780147877691534) (lf 9297942725255005323292) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13893165199) (lf 1004410478170505224) (lf 13893165199) (lf 13893165199)) (node (lf 16980418773) (lf 9932505108) (lf 16980418773) (lf 16980418773))) (node (node (lf 720660063086346376) (lf 954870333855924252) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135801968320663) (lf 8265042157312772997160) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961290) (lf 11409285162) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224653501) (lf 107763280150566) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 7305757431078695960632) (lf 13221601413)) (node (lf 6509830173) (lf 12214255632) (lf 6509830173) (lf 6509830173)) (node (lf 1564859) (lf 138553095848026) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1062970465587028060) (lf 1892581) (lf 1892581))) (node (node (lf 42332338626571) (lf 3227973) (lf 42332338626571) (lf 42332338626571)) (node (lf 57727112241161) (lf 7084387477402337886232) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8265123239698251857992) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 765688905688498188) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 3244397) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289920815357227327522) (lf 8265042150715703230492) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438002440724053245970) (lf 860288693293219852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 6789149506826970382372) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 66524279021593) (lf 105564793733166) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956382669815962) (lf 909832140035276850) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 7453331375972059414570) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 120958627840056) (lf 11208302727)) (node (lf 352291) (lf 900825483422728208) (lf 352291) (lf 352291)) (node (lf 1153027620231151776) (lf 864791189114060854) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315726437) (lf 738665112659066888) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154255887) (lf 3162443) (lf 3154255887) (lf 3154255887)) (node (lf 828755251310133384) (lf 7822347312344609701912) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99739700883462732043010058) (lf 1135026961187029068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 101164465455116) (lf 16040943823) (lf 16040943823))) (node (node (lf 1677910035) (lf 3416479) (lf 1677910035) (lf 1677910035)) (node (lf 12685041829) (lf 9298167905236374257692) (lf 12685041829) (lf 12685041829)) (node (lf 51132995624981) (lf 909832138022010900) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477880) (lf 90166933192740) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 86322065875085) (lf 16644595832) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 117659958689846) (lf 16711688377) (lf 16711688377)) (node (lf 53332555702301) (lf 14966784056) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067577) (lf 990889780730806320) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 107759119401008) (lf 1597573)) (node (lf 270359) (lf 1135020368882270286) (lf 270359) (lf 270359)) (node (lf 138001260109995) (lf 138551351017536) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763703452) (lf 945864786217418822) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 110512261111943) (lf 3178801) (lf 129755526299716) (lf 110512261111943)) (node (lf 56628003266567) (lf 8264843990133075312664) (lf 56628003266567) (lf 56628003266567)) (node (lf 1026930679425286276) (lf 8265042170506912530496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 103363220307976) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 666607518017028104) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980582643) (lf 1062926485121990668) (lf 16980582643) (lf 16980582643))) (node (node (lf 31337759285257) (lf 119857706909712) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424633258023) (lf 7379535391378320605224) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1004423674189283364) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227553884) (lf 801731996492890150) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 120953259130928) (lf 1409392645)) (node (lf 1564827) (lf 864776894657298448) (lf 1564827) (lf 1564827)) (node (lf 139100906021021) (lf 119860592590926) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821469) (lf 1004423677276291154) (lf 17248821469) (lf 17248821469))) (node (node (lf 5033517067) (lf 3178813) (lf 14093713490) (lf 5033517067)) (node (lf 8486322021408760414342) (lf 116558433779736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211393167559) (lf 9298167925027583557696) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 6789068428839538032652) (lf 8255266891) (lf 8255266891))) (node (node (lf 14161436819) (lf 3490145) (lf 14161436819) (lf 14161436819)) (node (lf 8781505959233624260750) (lf 9150404801462079504412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843407) (lf 945830694914506760) (lf 1843407) (lf 1843407)) (node (lf 1135043461781422292) (lf 6936804515414115024916) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 828750302635262088) (lf 11275624488) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651826838) (lf 1008898681950797864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 122607894986800) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104127525053) (lf 11140923430) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7231862348606289805445) (lf 3490073) (lf 7305793459875714990136) (lf 7231862348606289805445)) (node (lf 4362346513) (lf 622608) (lf 4362346513) (lf 4362346513)) (node (lf 35738222010417) (lf 819750794793762862) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876131) (lf 6789032397843495747592) (lf 1876131) (lf 1876131))) (node (node (lf 9887580933094851559428) (lf 3162439) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31338833158153) (lf 864774696439644184) (lf 31338833158153) (lf 31338833158153)) (node (lf 1477237857281671176) (lf 9298276015816687157320) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13429788191944845590604) (lf 846753699786522636) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14295408787) (lf 3482023) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 954848888547278876) (lf 12282388627) (lf 12282388627)) (node (lf 133605092925651) (lf 945860934504169484) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577650871) (lf 747687705076613156) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 1335372) (lf 14698373275) (lf 14698373275)) (node (lf 12953526455) (lf 116559910174766) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 11946156082) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 882798992432857130) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 107764756545596) (lf 11208417415)) (node (lf 1400995) (lf 927851479636181008) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 900819986133090358) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 6567806576947399835656) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222795) (lf 3342667) (lf 11745222795) (lf 11745222795)) (node (lf 101166412513416) (lf 8265123213309972791320) (lf 101166412513416) (lf 101166412513416)) (node (lf 129207314800843) (lf 7896161339924160348238) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 103363488743436) (lf 16040714415) (lf 16040714415))) (node (node (lf 3691175955) (lf 3383707) (lf 3691175955) (lf 3691175955)) (node (lf 1466517) (lf 105564391079976) (lf 1466517) (lf 1466517)) (node (lf 1531274456545771540) (lf 14966489108) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8389615707) (lf 101166076067876) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 864791194952532022) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288604825) (lf 105565599039546) (lf 106115288604825) (lf 106115288604825)) (node (lf 68725718556701) (lf 891817742196850748) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 891813885987192880) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 13288128560) (lf 1597575)) (node (lf 221199) (lf 1135024766928781398) (lf 221199) (lf 221199)) (node (lf 9224227824150620029082) (lf 117661166649416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 990900782491205702) (lf 778327) (lf 778327))) (node (node (lf 110512261243017) (lf 3195187) (lf 111063962566726) (lf 110512261243017)) (node (lf 88859811120682653817520134) (lf 6715371531134182948888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 981890277923455040) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 882780300735184904) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5570207763) (lf 3539287) (lf 5570207763) (lf 5570207763)) (node (lf 25841409253391) (lf 116558702215196) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 860280996443275272) (lf 1695823) (lf 1695823)) (node (lf 2072819) (lf 8117315071340380995604) (lf 2072819) (lf 2072819))) (node (node (lf 10330428900450345598984) (lf 13087473688) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123407757334) (lf 864783492532666408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 14966636582) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025498287898684) (lf 11140464678) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 7748515314347014651954) (lf 4630683653)) (node (lf 1826967) (lf 1134992876326060048) (lf 1826967) (lf 1826967)) (node (lf 16980091037) (lf 117661971955796) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 14967079004) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3408193) (lf 15838576744) (lf 13624254603)) (node (lf 31338833174565) (lf 136349643374616) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466157489772093634) (lf 1117002666804346952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 738667307924226060) (lf 15906726091) (lf 15906726091))) (node (node (lf 46730922074131) (lf 3195235) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416572945) (lf 7379562406379015110684) (lf 35737416572945) (lf 35737416572945)) (node (lf 50033618231379) (lf 990896930509520904) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 107762072190996) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 11678277678) (lf 6107144219) (lf 6107144219)) (node (lf 35737953558553) (lf 8265096200508301541416) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 122608700391472) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 882798990016774186) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617368583) (lf 3391773) (lf 882806689014251576) (lf 2617368583)) (node (lf 12953329821) (lf 14630469648) (lf 12953329821) (lf 12953329821)) (node (lf 96718788228421268288241712) (lf 7600959373956556062766) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 8707493781512778776584) (lf 1892515) (lf 1892515))) (node (node (lf 85771370446980) (lf 3293511) (lf 85771370446980) (lf 85771370446980)) (node (lf 57728186064937) (lf 900803493458673688) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490495625) (lf 1008919572671742028) (lf 13490495625) (lf 13490495625)) (node (lf 138554371817700) (lf 9395634188) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10268876933) (lf 3449251) (lf 10268876933) (lf 10268876933)) (node (lf 16308920467) (lf 1134992876326453276) (lf 16308920467) (lf 16308920467)) (node (lf 133605361377491) (lf 105012756545548) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621024313) (lf 828752495148138532) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 51129237020685) (lf 13826023502) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115288719529) (lf 136351119769646) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398294557) (lf 846777891391242296) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 11409358890) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1122313) (lf 3211559) (lf 115461338054716) (lf 1122313)) (node (lf 1315106069458231330) (lf 123151745384464) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1630403) (lf 9150539923744552026166) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 846751500763267080) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892968591) (lf 3440975) (lf 13892968591) (lf 13892968591)) (node (lf 10994520702000933650442) (lf 92369446043676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1053955576127045770) (lf 8043744303011894837332) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896947) (lf 882782499758440460) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268893319) (lf 3506559) (lf 10268893319) (lf 10268893319)) (node (lf 1515685) (lf 116559507521576) (lf 1515685) (lf 1515685)) (node (lf 14295916741) (lf 122606552743972) (lf 14295916741) (lf 14295916741)) (node (lf 16980599027) (lf 8117450188125295378468) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719763613) (lf 963875884313002048) (lf 121508719763613) (lf 121508719763613)) (node (lf 9150449853405433495704) (lf 116560715481146) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 139103322218715) (lf 891820491177246788) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050849) (lf 990893079265738800) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 155655) (lf 2105569) (lf 945859281344233520) (lf 155655)) (node (lf 6936696433977169445004) (lf 119859854393420) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 67624059232299) (lf 12885524544) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218709) (lf 13154902084) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 40133852274697) (lf 3195179) (lf 891820485338775620) (lf 40133852274697)) (node (lf 15369314469) (lf 85772107743256) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115943860034904130) (lf 7822320309438543102010) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 1062924286098276360) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175837705) (lf 3195219) (lf 26939175837705) (lf 26939175837705)) (node (lf 129205167055019) (lf 756690504405811228) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 8265123247394833252438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990867) (lf 8707773006888699510796) (lf 1990867) (lf 1990867))) (node (node (lf 12282159239) (lf 1335312) (lf 12282159239) (lf 12282159239)) (node (lf 1351829) (lf 138549740404776) (lf 1351829) (lf 1351829)) (node (lf 14295802005) (lf 1004410480049553444) (lf 14295802005) (lf 14295802005)) (node (lf 16846315707) (lf 909817291662245924) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1062960569982206000) (lf 1597587)) (node (lf 1319067) (lf 819738698689216528) (lf 1319067) (lf 1319067)) (node (lf 68723839311931) (lf 13825065036) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 13556768842) (lf 1827023) (lf 1827023))) (node (node (lf 900812294652502150) (lf 3359031) (lf 1062958370959196230) (lf 900812294652502150)) (node (lf 127005875314855) (lf 95667712540696) (lf 127005875314855) (lf 127005875314855)) (node (lf 56629748359175) (lf 7896134310629814681664) (lf 56629748359175) (lf 56629748359175)) (node (lf 13282196222757367775272) (lf 8707773004689676255240) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10134659219) (lf 3539291) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 138548935098396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714443) (lf 860288693024784392) (lf 16040714443) (lf 16040714443)) (node (lf 16711983317) (lf 846758097833033748) (lf 16711983317) (lf 16711983317))) (node (node (lf 101715094446217) (lf 10940022812) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 9298023796645367906344) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 891817740988891178) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050861) (lf 828753597881057318) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 115460666966066) (lf 13221568645)) (node (lf 2214830105) (lf 1008898681950502928) (lf 2214830105) (lf 2214830105)) (node (lf 516151) (lf 136353804124246) (lf 516151) (lf 516151)) (node (lf 876579) (lf 15839256684) (lf 876579) (lf 876579))) (node (node (lf 13624500363) (lf 3547567) (lf 13624500363) (lf 13624500363)) (node (lf 57727649128487) (lf 819738700165857304) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 9150512912042392404040) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 747674507178983436) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981044251920580612) (lf 3309929) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 63225610002451) (lf 7600959364060951412764) (lf 63225610002451) (lf 63225610002451)) (node (lf 50033618214931) (lf 1004392886252634124) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 9932963860) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 12885426211) (lf 10537361547) (lf 10537361547)) (node (lf 35737953443865) (lf 9298167911833444024360) (lf 35737953443865) (lf 35737953443865)) (node (lf 8191345281055680184474) (lf 860288695843356722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 1062942977795948586) (lf 974959) (lf 974959)))) (node (node (node (lf 79187223900077411688054791) (lf 3359007) (lf 8117477220718175928376) (lf 79187223900077411688054791)) (node (lf 1008911880453062808) (lf 864791188308672528) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 869299194305118368) (lf 9298140893534214635566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 6789140484234552836104) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 92919941079177) (lf 9298059816646293913624) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979623499) (lf 981902372551442508) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958119) (lf 7231952416195958210572) (lf 1958119) (lf 1958119))) (node (node (lf 14295408773) (lf 3219847) (lf 14295408773) (lf 14295408773)) (node (lf 12416606373) (lf 8043744272225569259548) (lf 12416606373) (lf 12416606373)) (node (lf 8929206034056095482002) (lf 860290892853379092) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756508728) (lf 945846087204601892) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 85837127663781805736280076) (lf 15033720928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136901614297241) (lf 12214435894) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057749) (lf 1004418177973239864) (lf 68725987057749) (lf 68725987057749)) (node (lf 1827007) (lf 882803388063301680) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 909834881834975280) (lf 1138821)) (node (lf 8117414155484147122316) (lf 138549404860492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558541550665770) (lf 119859653066816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927827197329564) (lf 107759119622212) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 79791760605869319544422404) (lf 3457327) (lf 8117513256112264724548) (lf 79791760605869319544422404)) (node (lf 25841275035655) (lf 7379400274593406222360) (lf 25841275035655) (lf 25841275035655)) (node (lf 117111478853765) (lf 9298113878533520130106) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 7305739390291907379208) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035244966473436872716) (lf 3391829) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1053937981793255562) (lf 95667980976156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625468997) (lf 1564767) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 129751768203276) (lf 16846315731) (lf 16846315731))) (node (node (lf 1253401) (lf 10939367440) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 819747496258879528) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 12819136548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 129753378816036) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 14764703792) (lf 1409359877)) (node (lf 1826977) (lf 1008889885857349648) (lf 1826977) (lf 1826977)) (node (lf 12953559227) (lf 15033172044) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450695200) (lf 14094426194) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 5033271307) (lf 3277113) (lf 129755928952906) (lf 5033271307)) (node (lf 6715398561535624495238) (lf 109961363914776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 8265105220901695832128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 129751499767816) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161207443) (lf 3408225) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176664260774) (lf 7084369465202851627036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092016033906830) (lf 891817738707189768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072805) (lf 990873288056373268) (lf 2072805) (lf 2072805))) (node (node (lf 828750302635278484) (lf 1008913529384468508) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7010591510958326464662) (lf 9298059825442386935848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104575551798932480008470554) (lf 14966669354) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980484317) (lf 882796793409601574) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 103366441533496) (lf 11074183301)) (node (lf 2214797329) (lf 12482723856) (lf 2214797329) (lf 2214797329)) (node (lf 1564855) (lf 136354475212896) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 129755190755432) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932939) (lf 3260741) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339370061861) (lf 7379535382582227583000) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259970569) (lf 9150566955237920948296) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441399517284) (lf 8117333081340843999244) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10268876947) (lf 3309933) (lf 10268876947) (lf 10268876947)) (node (lf 11289920813158002606098) (lf 9150485866255372320796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438020455122562727954) (lf 882810539720867852) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 7231871364596804927524) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 13423108168) (lf 14698111123) (lf 14698111123)) (node (lf 11511056563710617518104) (lf 109962840309806) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810525) (lf 945860937054306354) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 103365502009386) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 12348883000) (lf 13355786375)) (node (lf 417827) (lf 1008911876090232848) (lf 417827) (lf 417827)) (node (lf 1153027620231119008) (lf 7822284278442500816950) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 747672308155727880) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301739535) (lf 3244363) (lf 5301739535) (lf 5301739535)) (node (lf 101166412513444) (lf 7896134288639582126104) (lf 101166412513444) (lf 101166412513444)) (node (lf 99740291179273090748661770) (lf 1117015860944044108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 8117396131735627300876) (lf 16040943791) (lf 16040943791))) (node (node (lf 1677910023) (lf 3506557) (lf 1677910023) (lf 1677910023)) (node (lf 12685041813) (lf 95668786282536) (lf 12685041813) (lf 12685041813)) (node (lf 46734814781461) (lf 945860935041040404) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 1062939679261065252) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 16912769148) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416524441) (lf 123157516910646) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 105015709335608) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 1062947375842476080) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1062957271447273520) (lf 1138823)) (node (lf 270351) (lf 981901280086278228) (lf 270351) (lf 270351)) (node (lf 138001260044443) (lf 13422395464) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232471708) (lf 13289119814) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 92919001325701) (lf 3211569) (lf 990899677141106756) (lf 92919001325701)) (node (lf 56628540137479) (lf 9150287705672744402968) (lf 56628540137479) (lf 56628540137479)) (node (lf 8412670170696942895236) (lf 9150485886046581620800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 8117414143935113560072) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (node (lf 26941189349415) (lf 109961632350236) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052438445024641036) (lf 860277697908342792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16712098005) (lf 738671705970737172) (lf 16712098005) (lf 16712098005))) (node (node (lf 84626873552489231146975240) (lf 138549404860432) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93694038668630720082395158) (lf 7822257249148155150376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 105014367158308) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227422780) (lf 828753594659766310) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 1062970465587003440) (lf 2483134469)) (node (lf 1826971) (lf 900805692213133328) (lf 1826971) (lf 1826971)) (node (lf 12953559197) (lf 123159127523406) (lf 12953559197) (lf 12953559197)) (node (lf 15101304993) (lf 115461539561554) (lf 15101304993) (lf 15101304993))) (node (node (lf 9597722763) (lf 3277117) (lf 129756465823826) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 9298276011418640646208) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 7231790286609372577804) (lf 7181262891) (lf 7181262891))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 9297978754052024352796) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843401) (lf 12818907144) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 101165002326036) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 11274838056) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1116985074618302504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 103360468844592) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513899808129212) (lf 1062940778773151782) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3522841) (lf 7453367412465659838520) (lf 1105927)) (node (lf 6509830161) (lf 13825064976) (lf 6509830161) (lf 6509830161)) (node (lf 35737953509409) (lf 7379562416274619760686) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 7231754255613330292744) (lf 1925351) (lf 1925351))) (node (node (lf 9887797105876965343236) (lf 3211591) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 57728185999397) (lf 8265006119719660945432) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512069) (lf 954876376337989708) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399468108) (lf 882782497342357516) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 963856087936237596) (lf 16308953267) (lf 16308953267)) (node (lf 118211795902611) (lf 12818939916) (lf 118211795902611) (lf 118211795902611)) (node (lf 9150697582724241866934) (lf 765702099828031524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 622659) (lf 1286173) (lf 1286173)) (node (lf 12416639145) (lf 117659421818926) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 14966734898) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 111062083518506) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 8117450201319434911804) (lf 13355901063)) (node (lf 1466531) (lf 1008916274136809488) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1008906378532192310) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 93467615510536) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892706443) (lf 3391821) (lf 13892706443) (lf 13892706443)) (node (lf 101166412497032) (lf 9298140881439586730008) (lf 101166412497032) (lf 101166412497032)) (node (lf 120410416439435) (lf 8043744299713359953998) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958125) (lf 7453367388276404027404) (lf 1958125) (lf 1958125))) (node (node (lf 5838659603) (lf 3408255) (lf 5838659603) (lf 5838659603)) (node (lf 12685090981) (lf 109962437656616) (lf 12685090981) (lf 12685090981)) (node (lf 121510330785989) (lf 990896931314827284) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 828752498369429540) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 1008906383028650038) (lf 121506840682645) (lf 121506840682645)) (node (lf 136902151184553) (lf 109963645616186) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718491165) (lf 12819333180) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657838145) (lf 909828284765110320) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 990900775847247920) (lf 1204363)) (node (lf 778267) (lf 1135026963804553306) (lf 778267) (lf 778267)) (node (lf 9224227824150619963546) (lf 119860189937736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 108864469794886) (lf 778319) (lf 778319))) (node (node (lf 756688309476966532) (lf 3227955) (lf 115462009143366) (lf 756688309476966532)) (node (lf 100617059377319) (lf 7084306412609045069848) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630151028807) (lf 1008911876090331200) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196222757368004680) (lf 8707745983091911983112) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5570224147) (lf 3359067) (lf 5570224147) (lf 5570224147)) (node (lf 61026049810471) (lf 117658213859356) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322848423038629232654) (lf 105012487651336) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1990869) (lf 765693303735009300) (lf 1990869) (lf 1990869))) (node (node (lf 10330428900450345582600) (lf 819744752580083736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104730988573316399126) (lf 7600923341861002149928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 860285396771553322) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599021) (lf 990883183661023270) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 107764085456946) (lf 4630814725)) (node (lf 1564815) (lf 11274616848) (lf 1564815) (lf 1564815)) (node (lf 1135012671898730652) (lf 123159530176596) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 852031) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3440961) (lf 1062970465587101788) (lf 11476787339)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (node (lf 7896134315035445444742) (lf 1135017065582264392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 7231862344203410636812) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 3309923) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369129474381430824) (lf 7600923335263932383260) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 63227757764691) (lf 105012488110088) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147447) (lf 108861583835156) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644179) (lf 13087653934) (lf 3959644179) (lf 3959644179)) (node (lf 66524816023607) (lf 9298113868637915480104) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 108864469516336) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 891806189405732906) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764852231) (lf 3440925) (lf 8707746009480191049784) (lf 4764852231)) (node (lf 15100813469) (lf 15033171984) (lf 15100813469) (lf 15100813469)) (node (lf 96718788228421268288241696) (lf 8265042160611307880494) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 6789068426640514777096) (lf 1990891) (lf 1990891))) (node (node (lf 9463480452) (lf 3342663) (lf 9463480452) (lf 9463480452)) (node (lf 57727649128457) (lf 7600959361861928157208) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514207752328) (lf 1135020364117164108) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 990868890009862156) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 3473785) (lf 117108257235077) (lf 117108257235077)) (node (lf 133603213631667) (lf 7896134290838605381660) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056162730178) (lf 860277698713649172) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693423836756623464) (lf 846766893926055972) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 51131384569877) (lf 14228414548) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115288719513) (lf 138550143057966) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718605901) (lf 882810542673657912) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023647) (lf 129753781469226) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13745036271623) (lf 3309863) (lf 120958896275516) (lf 13745036271623)) (node (lf 10773348921001831055364) (lf 138546787221520) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663171) (lf 9150593966940080570422) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 909801896485978120) (lf 1876165) (lf 1876165))) (node (node (lf 9346855575561) (lf 3457359) (lf 9346855575561) (lf 9346855575561)) (node (lf 10994736881380318601250) (lf 6715371533333206204444) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1053962173196812426) (lf 8265105231896812109908) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 8707745985290935238668) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282175639) (lf 3539327) (lf 12282175639) (lf 12282175639)) (node (lf 1515669) (lf 117659019165736) (lf 1515669) (lf 1515669)) (node (lf 14295916693) (lf 1004400584444756004) (lf 14295916693) (lf 14295916693)) (node (lf 16980599019) (lf 882795693897973796) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386137229) (lf 1116998271643877440) (lf 103914386137229) (lf 103914386137229)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 891820484734795844) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050817) (lf 101162049536048) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p34430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf046394acb80a61262551cacb15460eec56c51aba33e096c118820aa35304ac2b251a7a342469603682b4a347188c312855ea3431a4c34787e8869f09bc1a7519f84b606aa8cec4810256158a8cdc783083944fe3fd913ea3331ffc23551978902158a8cac67d01c9464e4a3882d925620b28c8c44b04c210e4235518f81da0c9a20fc44d083d46362268783083d462e36480c706210cce2288332a313112c12e8466a30f19bc3524f13865e1bce37986ef0cd13c167829093099a4212782c4cf0996428a77fceed032a3ae2237c80b08dd3bde77b8eff1df614147894eff9dee3c142818efe9e0f133c337848a9e0b142477bcf071e0a143c77b51858faa1f2c3b651838302167a84cc50b0a0e42628c0c227046206b28bfc26d016a0c0a8bec6730919234649588d0a2f7089c11881b2909324ac424484b91a622e4425517980a603923c7c6570cb21e3a86ac69521a945de225880b04ca11aa8bac61d11f223fc4ba89551076246408782150b2145ce405826508d945c621d87ff08d945be3f8845ea2db19d4358826d015a447418090ed10dd45ae14487f90fd1226e05a8300836b259444d41b1836208a40da5169826a159a1cdc4470735459e41488caa28b110c8a25165806612228b1c47d00e603f42625161809603928afc0bd09f545760e581c709f5456e31290df00520714121488d92ea2232318c6190c62078c8acc92f10bb25b442e5157830206ca144c77f0efa19a2072c27105110386070800f01c90ace13982b2a2ab02f427e50d584e643528a9c44b100a0f842375151889611ba8a7c21d021d45360de85b2a29702f427f45598f0a15642e45149918624d649b8934a28f111c1dd914584b2118a8a1c77b038210428a0c44d0f1644fe37287e8a27b188430486388423014424a420f841e089c10842818ce20a0289dc68b00ca12c289cc27f226f023489ac8711053259c41445978b2e41ba899c04904020392898c7830fd144be10280e2a25b203c439512b922625d442648cd8402037240bc817119944a646a88c8a24f0b4c13f427d84d209f288ec26922394486776894d8a0e4192141c2690505252e12d81ae928b003406f481f81be3bb2409c8cd101f255c4a645978cd619e434090711eea203c40f894b10e2165c4098641128a449c351494b8d023dd433f9059007e19ac8944885a242221240fc80f0d023dd433f9059007e09a433c90710cd6194c32684c70992133c8308e9100de130429290650d5e165c8938280901f1a047ba867f20b200fc239867920e219ac407881f0912131c4a5481f8d023dd433f9059007e19ac468881f10ee44a613f912785a63fea407c5050a26419405e8eec8b2f21dc40f88d10d023dd433f9059007e11cc33585971e6e203c244850f0a2641b4776820111db012406e480f8cfe416483786550ca619346f48ded098e132426790611d2201bc26080430a5a00a409381a50141165e43b881f11a221bc40788ed0d023dd433f9059007e11cc837866b0ca619443268de91bda449c8328505091a12242b4856f098e1324267906b20c23a4403784c10986165c28e852d09de13ac05785a51dda159402081330142037412d8242a24f19fc82c86530c9e44a489384fea2531a047ba867f20b200fc239906f0cd6194c326848b098e132426790611d22149403784c0a24f15bc2b8906d0b6a41aa892c75503160eca4a5c94b224a41924a5c4730cd619340558023002e19e4838906f0d5e132483084c10a3a252a892d12520c2132483751258c9a008c00b85250981448e476912192ca232288fce91020e3fea88ec0370505252e368894b09dd446e35786d0a23323b44b2886ea22f06940d08242a22b1d540c5859ea2270934112862f10ce25d449651118292443e43a884792a6211a886c873102f205c4a686d0a217013424a510982e61cf40ce91078eca441642a893712c1440e115822906661f741da51018dd60cca87ac44702e21cfc1ce8765114e25d44ac40a98f021722053c0a9001a029a36bc47f21e91b4e36b863d0da543fe35785090da943d636480c709f904a63c5841a824f04a40938242a1e300c408190f521e23da287ec5990ead43c601790f100561a0c23d849901ca059479650f1806600bc1c38f2890f743c443d50fb88a20cc287cc6270dea14ba440c17f07b206aa411c8231101237649588dca1ef259447648d5901e235287ac02d1db943ce46a90f192ca250a873c47b21cd43be2848f84a1db259444249098302090a40dc81b121143ae34384aea1cb204c4a248a19036228246bc81311ad227623d868321c921f643e89671139252e4768965129543a64b3887ca1cf19fc2c38498865b114419650e589ae1252479c81f11e5438e43e8967110d227e4b2887a9113227c4ab8888a1c324cc41fc955107d437e0c28189005143760c381830051436e0be817b005111b6225846ca1b31e040e585c8a1af03b419d8110a1ab01e415a446188861182869d0590ad641aa82dc2290462083282bd05720b6141c83350578a16144482b50d182fe06ca82fd05f20d2144c82b505f8a1a141c82f50cf845608cc10650cd8992133c750427f84d209fa503ca070a7a2812865c7d30f96072420e50c98fa61f44863c07100ea090a862c04d0931430e8618f0f0a2242ea861c5130a1e3c2a860c25908bd) (ReplayFast.packedGroup 6 0x3bc08850d78fde43062f791f2a1331bac1974f1384e646b2783c61922250cc61398330954709cc8d8497f88a23c4a4bec273234d18c612686308c5f1fcc317497b878a43d2303c6210c0d25e630d91c092ef143484c497580663c1a3bfc77f227d25ce224918e92db2a74551496b888645ba4b3c47322f92596239916491371adc44d495d8c3645324abc22d2205255623a90ea850309a414049378fee451a495c671224d0d2e137834a84f709a413d44638886118a192c44906490bfe13682fe860709b4181430184da0c02279c47709e5249612a90d6895711d425544b188ea12c21cec44707390a76135829c853309ac14c429b84d60a6a193c449064d0c8e224832289df11dc277439f888e0e7a1ccc44707310e5e2238396881f1114207432988920ca217ec26d05f90d461378350869b09bc1a648c78886430222fc44308bd1176221845c88b7110c22d448988e61222243c473090d1236239848c8a9b11e42a644ad88ea12b2257c475095d12ce23a84b28a9311e42a4455188f215422a5c4790a9516be30d85ae8b67186c2d945218c3e14822d6c61b0b5921664638858918b231c46248ad918e22b2449c8c71125215e46388569087231c4214225926e0892431c93710c5240649b890091d324dc4924841926e210245cc93711d1215649b8854801722e40054879917221e241cc8b9107120be45c882e914b22e4452481d9256207241bc92b106d242e495890a80cf255403348ff92aa23fa473c95511cd223e4aa888e92232574488491792ba245a472c95d11c9254e4b6896a924325b4490490f92da243a47bc96d11ed21b64ba886c904325d4410491f92ea247a489c975122523e64ba88f8916325d445848a792ea229a45bc953116d22be4a988ae91df255c477489992ae2262419c9571065225e4b3889690d72594435480d92ca2032482c96512091f264bd87c8928325fc3e4493f92ee1f2249ec97d0f9124ee4bc87c890db25cc3e4464b927a192a435c93b0c9521a64a0864a90cf24fc325422590d6089242cc86d0449209643482249043219c11241c390b2070a033c82500cd002e410800a903b207400548199032002a40ac81500152046408800a901b203400551f580a2160c24c4411888a10422d8c61b0b61163630e858c8b1f18742c745938c3a164a2c8c61d0b21147e30f851e8a47187c29144ed88ee13b2278c47709e113ae23b84ea8a9f11e42a751f38c3218ba315c6190c5518b630c862ca3bb11ec8ee40a98c4602a28e7c259239d46fe22691be974b0b9c5d2519988964662237c26508dd2e463108b90a34b09cc8d250c588f64312565c47b1595460e31291829e3b09d478e519b889a466a8d4c481235146461f59190a28b1fdc8a2517f8d6e45fa8aec47f22b9457e23f915ea2d31c4c8b4514b88fe452a88ec675223944f612f913ca28711148a1515588fe455289dc4752275084623d8210a21711ec88545598c461562880c451220104a62268128a1b3181486c432f88a20cba19ac451066914be313852e861709d4185430f84ea0c3a186c2750619125e23d8496892b11ec24a45c58c461712249c47b0925126623d8498892311ec248450188fe140227dc47f09f513e623f84f88763113c1d843b5889e0ed21dbc44f076d157e240855e88431134210441b889a106a20cc44d08310ad613982b4856309cc15842b784e60ada188c2750621159e24085668ac312042b042af84e60aba261c47d0985168e31285a28b4318942d0459f8c4a167a1d7c44f075d0ece22783b286c709dc1b1431384ea0c4a262c47d0989130623e84c0897b11f425e44bf88fa12fa27ec47f09f913fe23f84fe8acb12042b2459b8c4a166a2cec6250b3911a6225846888d7112c23544678896119a31cc6210c71173631185cc8b93188c2e445c78c46171a2e5c6230b95475e23e91d6a3a30f9c8e851f18cfa45828d1c4812345462e13a918aa2e309748b851158c4a4452892c44f2249439e02890e6a3df066c8f6c93110a325744284331855e0ad43478330a3d7435426f51e9807a122a8f3c84b0915220e4ae8882a36306048d881ac923724dc48d48a992ba22a28f2c0710485478e37586faa3c3097423651df84c211b28eec67b0931476e36c86db0cd102a60e980a8a3b301b403c84dea3af01e434a84c4a3ab03e407a8028891711cc24551d3802a194c07251d1889e1d2c0bf83b2a39f18643fb862e8c0f181c31c51cd9e5e402c0ed8ede8ac712042b151b3830246ca8e5c64d01c947261258425037607928e3c7f30bd22a7c12691c59272470e0f28865918e21927d5c2591f5547060e0877b0a7a16c28dfc783083518ce30c8632a37b424c7a38571217146ee37386e50cd146e6227817f075d46de30c87f30c5e2e363af8ac59262256e4ae895a953f186412685e90c5d2a765628b8d153e0efc54e4b8d87960f145c64ac5879a0f0c1e48ac4a36b01b4021809ea2f31a0c8bc4ad988e600f40a3884b0915158e389856295472b6455151b38c4a1d4425b85a0a363189486a91a50ea216828d7c263035d158e09a856295cb2b940428a78a35b1fec89f91a10cd13eae30c87f70c5e45242304f1d88fe1b243344ec99e3a3b240ed8faa883b113420e4c73844e08c40d54ba5808a01b404f4b9184c618e256ccad9078e0ef45c84ad9974a)) (q (ReplayFast.packedGroup 6 0x9bc08d805b016a0a049d4c81d10ed4e9e3ed82350afa16042e453a5889e11449d1c69500f20ada9d0c44f08a24e7e27c84fb273b195c9cdc017056d452e35e914aa1ff19d4141912d21fd4e66050801701b94e5e0578877106e03629cac5250dad12ae34384aaa72716d48a5539180de130a9c5c67f27154e3e21e8b14a71b1c1c39a538b8b0243129c4c44d089e4e1e09a871306c54e160238494a7070004001830311120d429c0c40117e94dfe5ee833b14c14dd6226845126e94df660983bd17e14dee226845124dd4a7694e80d8a6f302b406c537787f61db29bac0bb06154dce266868700b612c29b8c03b028e443c13f536f8fa61f843b6536d89921a1c8c351a98e0e46a29b5c44f08a201b41575369888a1ddc4365367914e22ea9b2c27504e60cba1fac80907e91c4640086fa8e1b1c4438653638eee1e621aec35d0e0e04da9b0c03b04f54d7e33f910aa6bb098c0c0863926b71f342d053598e7a1d7a949c0f325254d5e2898f3ca6ab06040d653538f9a1f7437d5351a57e1e52976c25701de4bb4319534f84c2119a89ac08f226a09fa9a6c1d50f1a172291fc7ef247d4d2e90e8462882306ec3bb8410a6931d4c1db53478fee4d0a9a2c25725654d0e12b8632a6831d0c0bc839ca6730fdc99c533f82e61cf42c7533d90f221a2758d0391d620b447c8533b85aa3db299cc80522a1399e73393391eee0b447ff533985be0b647ae4e679cf63a4c1698e66a66f18cc9959335915a24e2999d0dd00520d541d95331a1be1682997c04b05ed4cb64049150a6370f1498d532b878a05c4861c73f07393bde2bc85cc92ef3bdc4bb90c321114ca649888a9072d4c9e0ef81e11d714c969928c4d0bae2c9a992c5d50bde2c82991c18b0b454c862ea8a98a31f1dd48c7531f84a6067298ec73d0ec14c6e0b8930c82670714103412f826604bc121531982e64c3298bd0af1e1e141c84a53158aa6166a989d0c321214c4626e884e86df48f40bf836f035d4c3e2f585ed0bca2d92986c7f324bb094c92e530b839210c4103446f889e0f742375309889a072412153078392107a982c08725494c0e0ad81aca6030a7c19a52db82f24b6a97fc0bb231b1afc1874435886a463290cc259243148de3bd9236a29f09244208863229d4bf6068824921ae438408742a981f20aa419952fb82a2057c014525384ae494c08852f98aa6167a97bc61902e6453431952f580b20a72970c6f525c14bce043819c9017202c31c52f18d8e0c42455c85511554bbe02180a0a5db1484975c8ff12654ba62f38253247d4b9e0c585a0a47f48fc8f9518f8fde463a972d1d506654b8e240847f0b8d4b8607e8332a5bf072410552dd8442044296dc74307354b66968819ca4cf499c47e52d787ba454496ac7cd0f9e4b2a969c28b12e54b464288824a59f21943cb52cd888a22c4410841102d60d0c1d9464ba1ca192a965c29f06664b2611c83b4a58f154c88a51f981fa47e2962c0d71072234a961c07d25514b0602691dca523113494852bfa2fa47ca427c0470925067e1238141033e213c0f151ed849a05048f68a9ea57b072c2ff820ca577075420e52b9924224ba95bd21d22894ad623081e710c6230a959c0ef021d4ac692b848aa55f1b9418752ad922624b4319521b8ffa486a40cc8a110314aae0e281c700514aa614582f4a54f06042d052a582e20672951c92111f546360e4918ca54318cc8f6d1ed033d4a7e3e687d50f6d4a7641c8950a5373b7c76b85031db54a662839016a52f1d343f4529589c64a4e3718520a5231e1c20e870d8e1a1fa2947c25d251b2024236528b8d4a4a268728870a50f230c49a8632a50b00e406c5283a5061444285900ea507404c2839022a5031e2c20f527f84b606ca93ec7810bfa1eda93dc80d10de0a0a93cc42b0fe2118293bc8e509a549d612490d724e710a492052718fae107a937c6bf061924263128908a4db254c45e526b91ce24ca934c157029a00a2933c9170b21499640583f4a4c7021c08852618aa6460a92fc257010e497631991ed0339496e0268492a4b30cb419986ef0621495e43c88d2a4ab021c0899253a1c218ca928c88d1075493e2fe8638a49b1dec27185b2a413117c904819ca49743741da524981e6148a1fac26107ea4542923c5cd0b96154c30b5245893a490e3a181790b2149063bb85ef0fde48fe49789530f2d48f60bf83b2a4770cec0768461243a043a1b0c787039a0d84210486590ca25c291cc2bf021148de0e085b2a46b08ac11c81aca46705fc1da523180da0aca8c7d18f23e5453e8a781e6a45f19ec248522d82e60672915c1cb0b9548a60448110a44f1a542615225a23a488e89686d4a443096c0ad8208832f08840cb521f8282079290ec8411185486e3059206a4331fdc230521782fe06ba90ac83f0221484e0209211817a038a907c1e722b247ca906c80d1191213e42e884ea4170f1c19e845aa4132154461520784be18e2902c6dd23c5480e89f80a2a40306f43ba853d0b6147fe4218926a3fb23e441d51fb8dd643ea8fcc6f521f547de3718326a383206c46751b18eea16c28d6c953127d469e11c81b2a31f1e648bec953125d45be225846ea2cb03b4088514d904224b28a3c25d22a144fe034806b0485449e40e8866a22709848a85103844a24f287ac017013d25763ba895ca1d7) (q (ReplayFast.packedGroup 6 0x495c2444d17807e00cc68b4d1d801a31a600b80de89631134227870906c50d1e2588d99068e31a24aac2e10066234c465882f21ca023c1e29186910b221424443479c8225546d393a51586347c15c82e5068e37f46958d1d128e20b42668db91bbe359401783871ad134769d28dfd1b4e34ac26686870572255435143479a3e0b9415c8ac31b4e4e94226844f08a234bc6bc8d1d0066349c6948de31b423494343805b01be03840558017003e02f415b8de50c9a195c32c86b706c6371c1a38df10dba10f46ed86a30802250c87683029a534e946d38d2f1af2347c1728d1d00660ae45618d291ad63596226844b279206541b983871aca35841c18db11acd35361e283cb17c534a60198dbf279206541c38d629a4f0a1468f4d259bc636cc6a6805b278d347e2278451055e00346c14d1d9586369c68e844d0896349c68f83731a4a0e0c6948db188aa4e026c1c44f08a2472c1584d2f8992133c6974d79905e25249d28db11af20ae41728dc91af20ae4417894927ae35e41728da7274a36fc6b5cd2f047608b42258383070e37d46c18d6a9b63113c2288db09b93378c34393ae9b63193414382b09b2f195c36e4d79889e1144157800d01c92b0e226844f08a20c349ce830a92ab255470686731c9e0df4561937b1b612b0e4aa8e0d274a387c6d38d3f099600cc31f8def1a7e08ec226822d089e112c1b98383070e37646fd8d79035610040ca811b159a2b0c1a883bb114620b49e449559b4e08ec226822d046a113c228866d0cde38446958d97055e0ac41c3895523e2005c32b837d070635a40d58dc91a9e081c1898ddf1be606540ed8da308022a2a6cbcda71a5608ec116844b05ca377c6dc8383070e365a6d3c2e726d5365e6f98d691b0706ac22a8195155931a62588c691b2e19c43378d829b2f383433b8d9698d331a47204d3d91522092689cb6f06762dd2634cd990962363c1a48d130eb2369c33c87251c2a34f470a93a5089e114401f827f10e24394634807d1b961a1417b82b098d331a43504e1585720b5c16c936b1a4d369e6cc8759274a113c22893c307e20ac43428da71b960b6469b4dcb807e372a6d3c4511b32113c1f882b10c9a4f0c25893a51bfa34ac39282d9099a369a6e5c27f26da21c469790e5099e461a69ed3a51bfa1a1c9df8d3c9a2736642588d131c0e4e949d84d139b32363c1a4844f08a2344c2b48dcb007e122c469887904fe0ae4158864d0cae1cc436e4dcb8962366433c87311b4e0ae416c936b1a55369e6cc93a5096237f43438d451a7b113c228827f006234ac36e806d2759344e6cc84b11b1e0d246898da7129221e413e4d13889e114422582b905ae0b64158936b12aa349c32686591a5634941bf83fd0e6a344c0c787af023634f42b88ad89b4f369c2588e069b4f36646c78349274a00fc13f887710ea234445b848b09124f5c9bd8da71c2a35ac1ba8385279e372c6fa8e1d080217cc2f8842c9c2b19e42b785711c2a387438393caa7af1a1c35153d582e64c749e9d10503354f4635e9154a79f19e4227845106fe1ebc39a865905620adc03682f6a79b19e49e5c7af0e694db601f936d04fd4f2602d808ea78f041c04653c58e0e04ac2bf9196a7870ba49b553c185b235260188d48a77f4a24350536d90e243949b653bda56209fa4aac44d089e114415782b1003225529ddc4c90d0e35229dccd4504f94ede02d8195011d34ce69988caa76b1a1c6a253b381760c4a9d8c4c91c2d4ebe6f184c90d4531a69d2844f08a21a1434382b700da34ba1a4c7e50fa61bea1a3c6b108e609bc226844f0a0a02d424488c910d620341a4834718d14eb632b82b6a7571a1c2668d44a74f113422893a18d92031c18944b18cfe12c26afc0471abd373e5758d4b9a9631e26d4c3f10ed935be32b84fc9a970ef41e28ca092ab19641b144b19b321f4c22787e10896352c6b78da90962350c3b6896d1bd112c66cc8d6f1b9e34dc6a584b1092a35bc873805b098e15a42be8581274e35c47208e391c5e04749d588df121a255428e93a11c4a169c2a787011ba60dcc1b582f6a75700bc15c882f10f2023c0ca8de905ca0a046c7528b9036236a709c67125160a026e7cd99274a385a6e6c031050136a611d822d02c206b26b7cd4b0962357e26e84949a87113c2258d429abb187c07982249aa3235c4084a27944e0efc5144d438e560ff2258d3a5089a113c228800d001e00440158051008e014c02682af056e0ae432b86590d0a0d8c6a18e17096235e46898d5f0ce213346a4c27f1a8b21c4699d0e50d4512c669b844d089e0d8c2288313274e13fc69980af1b1e12c42668e40896309a402d8475089a113c1b18d4911aa2034258811d0236162c2b38dce9a87113422883131aba35446888d451a86133402d84fd0502147443788d512a9352e9d2844d089e1144565849909220034007801100560144023804d055e0adc15c86570cb21a141898d570fc208ec2d09197089a113c1b18e1708ea352c6bc8d131abe35846b28d6f0ce2016c13480ad024a36269d4827e9a9736ac23a80ad1a9634da6a9c90b10ed352e2638d8f00b61134227836304d2352446a880d0962047408d858b232e373a6a4c86f26c134ce6b68e131b5234cc6c48dcd08ea09b4056805b02364ea49b04d439aba350c6a88d4b1aa634446a28d4908ea) (ReplayFast.packedGroup 6 0x35d26dcc1250e0236e29f3c1e101b14f962bc91a2a7c71a243438d9c9ac335849c093e0925700dc49553e18fc61f4437d4acb8d062b2a6b0cd751ac21f8c3e893b10df50d360da834ca7bf133c4b253dd8d120164166829a92ab133c4aa53c38d7e0c429c1c2590fee118c8a491cea36b1884311858127864e0a2a3c84d033912a62a384a9101938b607792529c03069c17491b49bfb188431385389b3b18943138d9d23ae386a6b0cd611aea439c71e8e010fb238b46fe93dba34638ca6fec56b1bf938b628591a30c46380c2d38c2c9c03468c7118e2d1c0215ac2888c289ac335846ba53d98f260bf26b0c57f0b0e15a47228d61070e361c6ca8d8d1b1619bc01c8afb1aff169c46489051aba0dd46bf4d619c8a15a42c38e0b006e19c46b08afb1c7935863388d60a79f188c313915ea7971d7c9e4c95b12754f1e4228148a7074e2c310822f046e188c8739382a7871ecc30653bf958a1d929d9c57d2345365e3268d96a7631ebc31086230b0a18328fac67b23e9495e283848c9ac3495c6b053af8c46189c06386c90a012276029889ca75b256c3b251698c4a188c8b44dc9807e372257dc51109192bde1d983b506ae2a4e153866890672a4c4198af50bde2bda419c5d70bc62bea40ac833102949b69368796a73b133c2668e0b1c3612fc25e800d0c9a12529ccc65f0db904ae31286230255468e38391a2a707081c307412b825615828b4c48122d14e06311862726471af427c532180de12fa95ac7ef0f394a6e3c681d5083d2b3621584291599205e3578673102d4a0e941929a8dff1bfc3bb8350a44f17ac3b08ac523e5472e13083f922a1464e139827105dd44c603c9226a1ff18642f3862f158a1d8254ac43323352a4e5499321152943a6400876c9c9f1fec8984e4187c60ed271bc2df0d45387e032829a9c3b03ac1124d69815e142c6b44e158c8a153a6fec53b0b9e37f2708c7b51be538363c085c49bfb17142d3850b19c137d62d38ce09be71afc36e4df183b644441414def8d7a13f26f2c6c909fd373630686171b43072c2e64d9f85b237326c4c6af0a1a1b426b6c0af0d5e35b2257c687099a016c2574d7b8d124bd26bbd0e9102135b628684ee9ad71d549914c598c9e193429284c1002e13f243ec0370062395a17dc12506a20bec141429390fa18fc13e886f21da06d4149487d869a4e0c450887504f5212601d840102360c0c44590ed114221bc1a886438c7e0a0a1a4c2bb04fd0a4e1a6834b0c8a002418140a59b1e015c0528e07069237dc01f8677050621dc424886f10f2374c6b884730ad2046c0a481df1c721cc40da8451089615e4717870106a20d3c2008429084a36ac1498c588693381c0528d8f00ae0dec6ab8677007e15a41a4887711a2123443e8d891aee190c2818d6b1ad921f69ba887d1ba50d2633b834890fb00fc1a38de9071a0af408d834705320d1c6ec8daa8c8735dc2878d7a814b029470342fb836a21ba14cc2fb10de09fc31f863b069e21f414c42fb913e06d432140a5814a363c02b8d5705f6367c2b88d709b3f38e46c4c205089a112c3d9843e868b092c95a42fb85f64dd46cf834506f636821a2c347089e0e345f542fb9ba637941a3844d08a22ff45ea834505f619dc01f847304d60a341488d889bcb113c5f54dc99b9209fa6e5c48d11a621e41414d6b8f62378a6aec1251ab9358e33b8d61807e0a0a6aec7010a9d02960528df68dab357449e40a5814a355a17ec5050d5e1b52149c34704d611342288293052221a440686ab01560c4a052cd8f00ae381c6e9803f0cee0a0c439880f10de06d48768dcb05fa35849d38d6b014a35b46bd86ab0a0a1b4217ec4011ac60bfc17e864500120d426b1cd63068d378e33c8ddf8d7a1b726e5c03f0cee0a0c43781b521da0d1c08d8dcb08020d443228ddb85fe376618b8dc09b974dd46d54d63862e358a6e4c87711a212326e3c7f51b7f1d842318963918a258a6dcc351114a21a26d9c7f508c536c62158c029b4f193c32f87349b47169c2a746438532190c1a74d99901a211254eca9d1b81360e44f829a953b0d1c228844b1539015e02b8d3f86e6363a02bc0570cee381a02bc05706ea381c6b893891c6e15bc08e803f068e1134227870906d60d8c6f7801100320af413f8877109223440a3848b031e065426380a11a7d0d2601f834904fd35e600f801101bd35560208c690141353e020939886930d241a34817902e1232695c5cd0c2512c608a84b09a231ed436e4a9d862e11545e6434985760af46d940a5889a11449d9405786ea35c402b803f068e0b04140887711a22124239827927120a2c226844f0692355408e856f0e1225d4245814706c63444263818f002200641b582ef014922661b582ee869300fc1a382c105024e241a48e2e8d430bbc051434990ee2124226844f023a15bc0a481d70e120d8c008801f01b9015e1a382c104fa353c437887310e2227c44c90e5153a34ac1a48041068e1a241608d6b1b461a8c35084c71b720d1c34482c1062e0a6c19f829900ae0efc05180a107de377a6b5c44d08a21afc9d94a9d868e0b04344807d10e243943508279068e0a2c11d822d089e112c1ba836b05e606ac54e8dde9ad3169c2784d67811a464c3514d6597c605e41cf4d2f88024e0a694c707232d349e3c990fe9a4b0ef45264d1f84fe)))) (q (q (ReplayFast.packedGroup 6 0x523e0ce91050ec1250e4a1889f1c3d22ae455932aa91b062c1da548ba5ce296aa44c3e922dd521e01f827e9b07360c437548580320282a41c4a1093e0a6a68fc03f1a3d520612b863328ff43840854e1f8d16387aa3ec9010a4551ee453839ca8f342c478a8507213551de125842b12d551d685e8f0d0a26424aa39c921117951c609785648427358459241eba23213c20f4c1e9042607aaa37d24121ad51b610d81e4a3c310dc8f0546b81a22de2a34c8a9277945662f790d722b207aaa33c4c101f20cb2a32cadd19220f2c65e546385ba0b0c7aa54618fea4822a2fc28705ed517603a82b4a8b717ec1325459817a037aa2bc047014151560ea84209cdb01e41594e639cc60b1c736544380ea510a883c73f220e4c1243dc68927ba21ec35153678fea09449b354538e7e43faa28cead219a3a6aa27c45f275b4eb445f544d8f9e1f743b64f539f1a0b1c7a9544b80da01ac1db54498fe6511e1298632a88b14144b2513ba1c60a6a46ec87f11ba44eaa21c3a305695106043808b147d50fe29580790981504e0079412a4ef49dc47e543d98460f2c6025367a6564d9c22f543b877e2aa2a1cc49d181950de5bd943716ed49ae9358632a41309449045437893a2dfaa1ac07d033950ce128942aa86347bc319542f893a1642a16c2592855231e8e79149118d50ae3fb9287118d50a610280e0a84f4efc3195425853e0ed2a11c73f0ec950861b48206a2cf00cc046916712c9507e0e4841ca83b298c2138a4ea8372dd45c3842716e5506605d80dea82f30cc5fc8427180d5056995873f114e500a6cccd990291504e00b80a0a823107c98381d101c5503e02080dea2ab149c8aa540d82e64972a05c06f0981502644f93dc9a6734cc2445407970e2bf42158b74a80b21b4a01c9590ec136e623c8db885f71c0417d52a184a64a8297bc25325ed49561279254a7b319cc9ec53e7815a4f9a6dac03d1b6937c601b8df0a1ff1fb487f48178a0a205a8c7c5d5231d4db6337936ca5d31fbc974436f87b20dba982c24f260948ee12a923a92fb4dac4be5401a7ea261a6d1c6771b454ffe01b827ea7fb00ec13f52578072495a254c66f0951393e2268e4e95f700e457d42fd8ce60bf29c7c439271d4a560799294a49b070492652018bba4802905c24f241518be30c862ea7ef19dc9fb51cb830e472a6bdc2cd1af539060bf8e4090fb00fc43e44118852104293cc24b24f14af612f92bca1af093486b53fb84c6455a4bac47312e9226e136889a918f1fdc46353f982724fa28d4c57f235146463ff9190a1b3188c86c53f7807e122290ec0ef04aa25ac90e810aa7eb0ce44da53f393920cdc4da53df8cde4f7a9f7c6770ae2368a9f6ce67059e0b7473653db815a1ac418053cf8b6a13fa6cac66f007e3652973c75525cd4ef639f839aa76f02ec05b90faa76747cc9758522a75f007c00881fb01b94e060e585c8a607096c981533b80ee12fa956c231045208228f4c68d098147960398242a3970a941da516985b60b8499d515f85d6029a8a5d1a1056a05f48f24e3784e611f434a82889447092c12a82511445379e1788dd78dce0ada405c6ed0cd10996132880a9ba31c2439a4dcb818a16f427f4da3807e372a6c6c0bb0621358640291ca96d31e0c1a98433083a08c41d74b6787e606ba57cc3bf077a2be2355c7f326391a7e3f98253255a4cfa254c4c923d1121e6ce8475045e08dc3118627090e4ecc34f8d5b1c66358401a8139236a082471e81dd0d56242c71493af09f64e046d780ab1c9609b428a80d916b22d4c25488309217169c2858b588d571884312862316ae2d9c2e98b688d3f121c026867f0932121c9c58e3d279e38a49d98e330b4e19fc6ce85690b0e35d408e935f098e357c69d802f0d3e18fc33686710a9e392c6c9890d23e20df441782b9276e37b234fc4870cfe357c69d935f098e1a7c4a393e31c6e371234fc487276638cc2c38d75023a15a49c58e3d279e38a433f8d9d12161a7c324804d08ea357c69d805b005e207405580de8d3f04746d144879b3a11d49f186230c4e4fb4705866f0d3e35849f48d75090e4fcc6c68d5b1b26392c7198dd704d200fc38086ab10d62324244850522be38a2355c6ab0d5e4fbc7144d8d8d3e0dd46ba469f9c1619bc6ce93ed229600f424588d310f21a7c6e8916906e64ef408e8d8d05020b5c1b58de6a77b452c3378ad89ba3367434f8e0b22964fb43378ad9022a4ef408e811b1ba14f261ef81aea77b189431193b18e0e159a34fce0b229636749f6866f007a122c46590e527c61a7c35183cd1bda0df46c982d31b89444601d911104fd468e9e4931c9c2b0b9c0514d698b4e38546b4514ba29615a49ed514ba29615bc705514ba36a15a48d18e3d0ada38ca6dac56f24ad365616b827e9b170ba48d24d7f8cbe194436e4d47807e4ef2243cd7527d23584722862327e636d46c68d472296439c9d88d8b1b0e365433785030ad635fc2434e3585a60b646914e238c4a189c9904df58ad6140c6fa4db59b6a35d48738e0a9b6b36d472286711aea4fcc6b08623007e356c13f914b10ee2344244848b2762388c2b58e3c9c4738d42818e22a7e715fc0954db59aea391416982d706fe36d29f8c67b22154fbe3118627017a14029f5d3eb0402188431185850c1d4fb62648e0aa7d735846ad53e9870e) (ReplayFast.packedGroup 6 0x822a2fc3ef28bd417e3f995010c961ba4375864d0dbe534482f82592a0e0cec52b83ef050e0bdc177809d0122294ca0582b70c6624b447c9249093a522aa83c6e90dd6193436f8a4b17a60fbc14380ef05ee0bbc04e809128162f3c15b9347125a23e4291849d25ce2f5aa82c4270eee1e5a82fc7f30dd21bac32686df179a302452883ef050e0bdc177809d01223014a0582b7268624b447c9249093a417aa81c24d1469540632594ff8f9e5302a7ec5eb0c55532ea658b82a9f70ce452a54f98bca179c61954c5a98a2bf2a7bca5906722df2a7ac53b0b9953ce28a8ef8a95f1684a57859aa9df02fc18754dba49a4a8e9519294a9af03cc933c17924cd52463ba81bd29071e5c432c86503c9103e3bb840ea57f4afc9b15433879650caa1fd4b92635499e24e874324cd50ae0b883d517e150565c28c13066e2f729d9c2d3057639ca92ec7ef24b94826a1f940b05e13d562158b2293970f5455449118d3a1352168c2d11f1919ae2f5825325690b1616f82c505a23d52325c66b29ae19ac3748a5729b6289452882510c964ecc32687cf0fba1fc4143872914c20f2c29b8a531396244403e940b2256296c89e8a330b4210ac0b5920892230f2c3f88910939719ac9d9864b0dd6536c5128a510e522984143853714a629541e587f11496193c52c8485122201f498889ca92230bdc17883d705165054526466ba766192ca6d86eb29c253aca15833b29de24441e586e90dd62f4c3e78537179e021ca1c8b0f227a19aaa1cc0d108564872335cbcf050e2f4c15c866b0c9a2f54242867f1d36165c7bd940b05d209f48428fad10de227ca41542ba766536c32586eb29c20a1ca7794eb0a6e3014043873329b630143758bcd0dd230249d9864f0c9a302c242867f13960ee41e282ef17c650fc97394392109272e82c8e9b05d2504c7d6830f2921192e3258a5f0c9628944e582530dd21bac3eb8a57149629543948a6129c60f2c496942b11f24a4c94a84e114ba1cbc2118a63283a10ac0ea8a330b961074301835314b2514c52649cba9b6192c52849c784a643fc3e092e88c97536c9d986eb29c2192c488c72f29c91cee0a081e88c9753bc37594dd04ae1ba4a718933107e24b447c8931122222a4a7587d70dbe17aca78833b01da30242909295050e1384607864b07720bdc03e810b01a2141c58a81cb0b961734301853b0ae6302a325c6e91812095ca71892d11f21b7c29084e50a46272c4e3893112b61fcc15c866b0a72131c3998c0b21fe1d9c39c873b0c964f5aa78cbcd079650cc211842708562f2c58781c9083a0d0c1a98811179153be37594ef06761ca460954ef8e522f72a76c605245553ae603833b17a153a6604833b17a553965ef833b18295386553833b15595376608833b17b54f4e9e98760a9b74ecca6e94db29c21ba4375864d0f9e1f745128a570c3e03cc5308287299a0fa417782f7146611a48b7806d048e108c217843914be0adca718a4f14c624b40dd8777259953869d986eb0caa194c327864d0f9e1f74a6d8287299a1ca41f4846922de454417b82ef085e10e41228227045208ac036830d056e0ecc1a1807d01da5394a7380e10dd21f74a7084c70a71539ea718c5321ae2c92a72cb23185e31445ff80d10822042c42088b2a9c71fcc31954e180fa03b4496893311f220fc08594e101364ccc06484e12526309c0688b1aa9c3305ca6fc0d1162d47166208c010bd206ec8e2862ca9bb1f3c3ee83f70ed9536e9d986eb0f9e53341f48b0f08d245bc211842f08722f6c5e5946f17bd4ece37593b329b3344ca6894d594a20cdc52554d1947e344e689833d06722f32a61c353224951060c583b6a767530c05386e90dd61b7ca668729298e0384a6894c9298a535452b8a5328824ecca6bc72f14c54ece34e8a4b01e60f343f693b3299645bc1ea8a4d051a25eaa6ac6eb067202145e88bcf01a2534e34e8e5aa9a303840538a9b16ee28fc5bc8afd2882034472c53b3848e44ac52d87ed0bde4ecc98d849b25ce2932a61c5370dd21baca66872f29a25324a6594c52986094c86b8931126620fca6994d50e52531aa6ac6eb2996530c3f78253079a52f452683d50b2d534e19c808517a62f4407780d10215534639780e1147e2e1c57e8b7901a22e0c2f687910e66185c78554cf8936522c52654cd886e4a3aa65ca5f06722f6a95ad2bf256953265128339154d531e5c28a6106722f72a62ca3306722c3aa61ca6306722f7aa60c3eb222552fe0bc858ea97b05c4428895b033a0b7ca1154bb810a4c6aa5cc07d05e1387e14f82ee91bb237470f54b78fde179c8f954b5844e1722933d2670a4544ae0b994a722560672a59c5ef0856231aa58c3bf284552be0c28564a95b121477c4f3f9e7a3cfc2648f46a957126c97354a9853e0f5c17754a782e6527aa52c353152920a611883b6902305c49de408d811a20a440854a38b9617140e79196a9431fcc99b549f893a1cf42c8533784a64cdaa28c5fd0b953c167829450a937005ca4d4bed8e7e2fb2a4ecc430bd630a2a4dc3d7056d52660dd92d1a5a2066aa4ac7f724b94416882819ca0bf4b9c6064ea7a0be3bcc77385051dd53976a4a8ea70a0e3972a4bc353076552562828ea2a9272f341e58aa6a9230c5c7e850e3862e387c871889a92cf14144b351378062367c266805b226d)) (q (ReplayFast.packedGroup 6 0x16ac19d89bf29e22f7c355c71d237516ae3ee954704a6538c498895b139a46eca88818b0d5630322aad4e1144910369bf8c1283870ee4375819929a2536432581c31316261c8dd83d7149a1cfc206871f14b107663f982530c32538ca169431125a0764410440d84a643fc38e8a6283871bac0cc94d10fe6094c1dc861929b20ae432586df0dd253a407792ed29c624c449688511152256c47c85230aaa2714224833b17c626ac0b8873f263654bc9de94230daa066c410886d26e6046c059840d0b56235c0e149c584a6538c49888510fe62f2499b952f260a23724d5c9c9139a310a36acc0b29ee2f8a2aac6eb07ae53621afc6e50fae0724983841d04ea0c3c1af855488232c540f1c33b161d0666375864b0f9e0664a638a61189e095c1f4915108d209742118b25157210e46008c532482539a0ccc6eb0c961f3c36f87dd0332297c5ed89e713d22aeca6586e9049e11248dd8c370c3e0fa48a88469045209745918ab908722ffc62881bb0fda1ddca888bef02e21cfc36a41998dd6192c3e787f303c64544234824504ba108c0cc8a87157210e45558abf248218ca0ccc1e30f9e11a4211915104ba09143f986190dd6192c3ee8199149628cc3748449157210e452b8a4f14c603cc0dd87770bde47cc783892d02e24b3452641998332078c3e7915104ba08a432587dd238a10444d589a723762adca888b1088231f3c2349151048a08a430c86eb0c9610444e2842f0872300c5ef8bf3088a06ec0768171229a538a4e2c7dd2a8e0ecc21c835713e246ea208c7f30f9e11a48a88245084608a4375864b0bde47cc49688b108222ae44e28ab78fe64b0a4e2d24117c110463ee954707660d0c208842f138a0d5c8dd41e38f9e47840cc86eb03c60fa4a62825307721fcc30c86eb0c961ba41ea8ab9238a292c5268a4f14ae2adc2248171037603cc41251c58c961bac4ce89b918871c7c8dd4ab98f9e10bc2d1822708d92ade51f94bd149926e64df8339137126769fa89bc8b471b943eb841d083e09dc1ad830f0aab008c8dd41e38fe61864375864b144a2a9c4cd899d150e5544374825701da46ec1ee8ab3156e15540f1892d23e617b455841e388921b7c3ee88f924922ae424d882102d6168a0ccc7cf23c21f3c0f1915108d209142118199157a31046278b25028210bc8e241998f9e078c234842322a209140cc8abb187e2c8c0a0842f08722ffc62881bb0eee1fb40f4c5f5290506663e781e308d2108c3f98199156a2a1c54f842f08722aac9208abe83331f3c234842308a6066458e938f085e2c9c9748b1283331fcc3e784690846454411482450fba310c2f48141153e471caa28931125e086c0dd83c510a221740cc81e9020e2934a4b8a4e9887108c217843917fa51bc62141e387d2078aa7bc17123dd078e1dc86eb298e5314a6587f3049a5544a7b85e9153e05048f691ef125e086c0b8885d03c6041c1ea8a4ca9ef53dc5ea5551a9922a6aaa7c3ef2a5536e60ac81b084df09bc6dc554d84a643faaa5c5fb0c714ba63bb92e8aa93072421883530839551e139827707611d8e5628762aa8b091c8f98931125e214442e946da8da066a2bad33f0aea243c48a52bb8c3a1f5c36f85f52402303caa18bf506a64aeaaa1d3690eee10a44b48796a40318749008775124224fa405c85d03c91bc6378880aaa8309643fb83bf2a7f18cca978930a8fb51f4461553d86b61072a9dc7ed0ec154e6953940b27f554de0bc942eaa6b072454a5533a0e241642898eecaa630fbc9fd552987ae54a2a97c95b26392ae63eb86df043a06dc0de8521157213842ae85ccaa530a7ca94552d853e0f9417a552b82c206c2a94c3570761549e2e68c0eaa4b4d0414583f105e9548e2aa95218b3e166c0c484c0aa3f30141de8be4aa3b120423e859aa6fb35349be52d784ee12043898668956f18643eb86df15662aa45128ab7088e05e439f825701de18cc9768931125a138448b886d1042163c2d581b70a76173455c495787ba4b5c14f8956a5874cdc961931aaa370fa421c8468aa33266c4ce8668aa2f27ac4f68668aa2b279c4f48668aa270f6491e551186ae0ecaa87c3572479543612994e3297a24c28f7c253028247bc54f550ba0de0b4c7ba55018ef607042d854dd81de499a7a9cf5305a60aec7da53578c6624c4454895b26820b1ca1151ff8aaa460a3ddd1ff02151d9e7a493571d711d8e3b387bb0ec54fb64c589870cd148262aa859aa0bf4fb416d8e669a271baca6c464baa021baca6c82870dd6344c3ee864b2a02536482f94d10a6e1ba4327864d0f9e482495382630c725354a6e913d0bf6038427c950b14ae295452d8a5d093a138c84e550b867653ac5e98bd7161e12740688f00a9bb5354a6c94dd2a1a295c52a8a5b2a162962a86c33b29d62f4c5ea8bd72a17121424e9084a9bb4c4424982f705e200341f182b6a9ab2f3c19d8a52a9a3537452f5415801a0ada9bbc3fb21d1344ea80864b20be30443758a511a26098c375864d0fba1a041f7945f05de024415b817f247a0dd40d7505fa0be5404375937705721ca4a0a5377a9aa417ca80864b0dd61f3c3ee94d12a160cec9bb8a60aa171f3c3ee937717b9535682f95010c961bac60994d51a262942a7ec7ef29f953563e787dd26ed417ea8086eb20be0ae468994d4aa1317ac60355078396) (q (ReplayFast.packedGroup 6 0x27c6374853893db096c0ac83ef2356082c04b8091038a071c014827104ee0e224dfc2310765267600f81688c170f143054971828217d43f79544904b0f2c4dc477b82d60eda36ac3e908d11b0e1f48ab68c971b0c186460b8fda091c0a089e888df0f548b744118bda18c21adc43106b6507a194d4e30e7a4efa0ccc19906521f3c3ee8da88653267438c819883874a5448088c283331bac0cc81c30819066619481990dd6192c3e786df038611bc1318607227a1ba429b89bf0b461dec8a684110fda209436a860b049610ac1df952f117e25aa412c19903862092237c1c306520664325846f137e1baca6885a3104a1bac3bd86e90dbe25c436a49bf8dce1ba43ee91ff030254742d091bb1357006c260446f88de0ca40cc898b813a553a4b8d5410c151dee6068a5b06762f5a237c1c31a250ca6375832908de1032194c46f1a260ca40cc85370dce1ba437586df0fba168c1f79539104a1b5430583bf0ef5246ea758a54904b1bac32587dd131625a44df89cd23751dee36a87f50c161cfc3b0896112361deca74833b2a6e2f5a3bdca572a6e296a36acbcd18123034a6b8be28b475354602455d8f5e1b72237c19906520fac8b7432983860ca4375840c8653070c37594d10332070c23786eb0c960ca42ae83bf0dd61f744df89690c15157632586eb0332070c237832904b215744df860b0e7e43fc38e914c8abb1f744b489be86531fcc30c86e70dd21b943eb86df0fba2f344e489cd18121124334896917c61cfc4128329162a168c5fa8a5125da4d0c270892d10da4da43bd8c1529da303a194c7dd13921b9c37289cd0cd225a45f1873f179a1ba460480f308921fcc30c86df0bd22a7c496886d0652305436a8bf503761dec7838c0f02f226ac60643298e7e1fcc36f8619179a112454f892d10da223449889170bd21f5caa1877517ea303c1ad81d508420be418780c7065217341c7853b0aba163c60648258fba272437386e5139a19a44b486190dbe20942d189710e3a3052412c7dd13921b9c37289cd0cd225a45f1873f179a11243f986190dbe2c541268a9f104a24c44968c152a5e21b436a8c0d17ea1dec60789ab8aba460a4b4c3d92a1d182e5e4833b149911be3758bd4838753fc0ccc1990dd6310c2aa419b849610ac4b589632a7506660cc86eb0336070c20686eb17ba1ba461c80f30c9627b44f591bb0dce1b7c3ee85371846548c62394c724ce11bc5f841c38dd6066c20694cd0332066c8b783b918821bac5ee86e9187203cc30f84490c962c94123814107aa2ae45f889f11801066e0cc87cf033644f40e141d981da2f4a0e1c19b03321bac32587d70dbe1f740e183b9078a0f2c8b78be3179a27244e68c0b0dd255248dd8c09180e2fd4a8883570c3e03cc0b5818b07623034145873d243630540ec824f14a1076622487ed0be21ddc9b4894112d2224c42c8797080a0ca20e1c9ab0332066c37486eb0c961f5c3e785a30386182c21e86f70f6d070e3758bd529b21b7c8a687ed03b253a4a75861f0be2070c4b8844306762f245e5873f0eee46b4a8249718fda2f345fa8be308921ddc39f940483870f5c0e141d98fda294452a8a4f283a17c4a828971118a094422f41c38fda1bac32586df29d2187c39a8709224a0764221833b17ae070c5e541d98fda2f3460681d917e926aea66819a8aeb53ec5e8419b9886066c32589ab0e3e26fa0cdcc430c961f742ba819b07720f2c6a6954723451b5621986d48337310c2ba86e90dd62f542088141238a066c38e89bf8dce1b94375864b27da26fc19d89bc8337091c5e68c0917c61124079861f02e2066c42688a710424ef40db81bb06862a545fa51c58dd61f744c5864b23461c744dfc6e70dca1bac32593ed23760cec4df51a3939a1aaa4e2cc09180e138c607457598861ba4375864b0fae1b7c3ee89c507720f2c6a68bcd1392273458a8c0b182a11248dd81410bea1fb4a8883570462062c606873d240215d495d8c0f0a7610fc2e686d7084127163758c43082247143758c43138a45345ea8141234527163ee86eb1316091c325914d17aa1fb40a089b927aa273460689c5237547163758c43238a10462088a32a38b1bac62191c4a3471fb412391a2a38b091ca6c83d7229a1fb45ea8141234726e44f48be297ab302c5ea833b14b14536a728a628dab1b943eb835b0da926e60a08251085617d44b58863917e230c428886328d9267632586e50dce4fb437589b91339310e0cc8c03a2e60dec8b749f182e252624f4c1710e7e4f4a4cec6e70dca1bac32593ed133a46ea4e2c18b2a21262e4de954707ae4fca2d1c1c90862168a412c82521fe1cfc5f194b31621209660594b316391b562d1841b0d3f074418745aba8d220920ecc44903871ddc39e91a283331bac325819929b253442068555038616ac52881d906bf2adc52641d994961ba452b80f30796261c4c591bb08921f74a16842303b228cc1af871d283907661e581d902d654422d5c6eb033210342aa81c329a2094ca6c82b90dbe1ba4a7480ef29c624b447c85230b564df44e28ab706762f8a2d5c6eb0aaa534412986e929d2538c49687f30dbe4bb427080ef0c32192c3eb87dd2a8e16ac1e58bcd139a11248dd951102d608c40c58821181a1a7c29d85a92a4d16ae3ee95470dd61554a68825329c624c4454864b0fae) (ReplayFast.packedGroup 6 0xad2addc01701ea0ad488055b98dae56cc27e5023a06e408c2868ede8e1f1c3c38587e8a1e743cc9eb55b78cf61252adacdef0dae56ce07a90faab6303d41884add95ba29cc0428ba8ab5f1c1438187e8ab5b48bc8f155ab84aa371aad4c7750bb61e52914c33d04aa48a28fbc15302c647526f6c0f323ed37a66f68de90485569e3a387450cd156962318221117e21449795147900a0fb48a355a38e2a476a9a5c255269556861f39232a6974d2c088559f8f8e148a6e3c73d1b8d56764ad8760a5e7093c97944f789ee14baacdc4db2afd56661e59144ab2f1d242d0559588624c1aac9c6570cbe159400c84c0ab233a0481884cf202155be60283c918453e86ab78fa105ae0b2c7a55159897a4564ac7c6910fd156368c08208892f1a0c24b558ba2620ccc37a9158829b055c0a6845123aa090c0e39268ab134d9401491d500da0cca7d3c2bb059e3e9a9d8d3b10b11561e12a8460a6e31b8c9499371064d56169a5810eab0705fc0d5510fa21e050a1aec6650cce0d7401449d18e0e157a4d5c65d1355273e4e789d10051560632c8072aadf3ffcab78f5caaff01bc05153ada75a118aabed013205615bc797557b80a2124aabcc6c509f155de3eb87cb0df555d63fa928784b24a1a9b8c9011121052e2438e44828b19dc2b7811d26e1000e0a5800302894ea69d4827a9acf016c33682df0d0e13346b3503d823a046c81e4b01884e2c02793c1dd03c23c9a5cacb95160a10945cd4c83967e320c2148ca897272c0c5d3842917253e4633b8f90996b1fcc65a4c898f06322251ac24f146951463c09450aa371ffca8d55298e9e54a2408c3c5102148263a692088c0f098c30352498dc64922ab9c67527fd25a63a7896886b71e1c1ad54ed8f0253b28ffc74d23fd52363aa948c9cdb1a5473651558d824552913c7ed244d32867ff8ff309923fd25c7cb8f2aea55cc650557587760f2463c5573878631b27d0cfa1057a3db2ab8c68f0dd648c2295c52b23d155be1608f96aa6f40047f985131da52baea9b956f15d63282ab7c3c9079a2b52ab6d0911e16141c8554aeb878e2baa441c04523290b8e1718883117d55ae1608d1eaad31b0427c5567980e31fc58c556580de47a2ab1c1a3048555867b4903105823e72aafc67b2709557611885c8aab717842f68d00a9ef1a3c15842c5858a53daaaccc0527063082aabcb9b27062eb2aaacb75170a0efc5b84b8f976e2e741df8b8eaaa72dd454d83cb170955465b88b8315364c6c5c2554596ea4e0c5c15543973a4e0c5da55419caa133c77353b39ffe3fcc2678e7a9cc7022c0ce40a9815237ba162c2c52766398a958cd630cee00fc958553795422edc1e58b9caa5f0f241e18be2aa4f0b547374ad9823a15bc56c4f918ce619bc7c855238ce219d433b909aaa231a3c159550f8d120b0470955059d0a0b5c73254ff919243dc27854fb9cde399415e8e7aa9ef3a047ce82bf1ed153d60ea8a94a9e3407474084cd206153ae7409031059a3e72a74ce811ed20b6481846ab8e5e1aaa1a2c4250689539e7d2906f059a3a42389c6750cda3e3209ac713026953963d98388a9c7407480884c9206152f6a5e8c04a6fb4df455654d5979a4a4c60454cba5d64a4aa63c5d719c152f658b842517ed0d160dd8344a93309c41428028a8774df4a1d8abc991310cc20f4a97837a06ec64449e9878a27a2544ca89152d31fe2128bf88ac304bc2b04a8987962a2257cc7dd0d1a54848ac4ac995f231fc1e58ac8a87b50f4557536da03a40c4808936d1ed1347e33b8d1e958f0efc1e58ac687331cfc1cc4df5a05e40448108df520514a1e9439144a92f0964a41c7f70c66452490c4dbf8fea1d6439f8af91b7d2bde1eb954715ed2a4e1eb954703165234a888a928d3f46fc34f919aa90311f423d84de90cb1ddc0dd88650f312a5e59a83bd152d51fe97c861298ff2be463f455b839e156aa37c8f9252551b604e82f4a8d306dca7a544f8bd647caa1ac7f32a7d4efe9df82f4a84308c411c80c921b5483e12b920ea83f179c91f520f81a217b4907541d80ca0a72882c173220a4c72a02c165041d487e2fa921ea1831fb486053f58bfe48aa560cad7158228ba65ac7f519690e8e17b83a305e121560b8897b28460a2c4b0885505e128d6128824714694fb62fb8a7ca7ab095ca7153d384b218ca9dfc09d0a714ef62e6860ea2734bac8f94a6ba8fe47ca194c7f3065104d609a856480eb05fc03a49bf86a626fc20e4a6788561cfc1df913890ab2154a1a48dd862e2372518c0410141289e5188a2707960f145334a3194e228c41de8a6aa6ff095c3f99426a66f1fcc043925f04425202998c42b22712b0619d8ac0a5d31e4c21652cd89924f5a544ca8d077e2a22961cf19006e3ae265ac7ed19694afe830906f0992416295dc5ef257d49ae0e49421083941ce8398ef10a2641721dbc3b305d20eda269d26b09a5499e01f803b1e7949063fa845ea4033bd483d850720e90e5e0b883969673109c59c51e18d1a13128e2c89f1af5156e2ad85cca2731fd4a27455b8b96156c30b4dd7806244e203ac0751bad46b68e59332a347420483a84cf1d29456634684bc80f7006c00b800d054a437403d514daa3a4cc26d4c24d22b135362fb85e319d5344e36084fc988702e405b824280e701cc2604bd78bda2ec255cc56f12e9))))) (q (q (q (ReplayFast.packedGroup 6 0x15c6e983851ae2046c9bd8dab068e08ec11f822d046a370415d831705320e341bd8de880c3363c02b8dd3007e19dc02e8e47068e0a2c22684511bee0464030828310ee20dc46881ff1b564e8435f83131c4a003c05580171b82141c244960b01ae131c6b881071a6e0dfc35041ff850621bc0da90ed015a100418182fb22fe19147178e2506a21c1c2bc85b5022a159208ccd8f00ae374c6fb805d1c8e00fc2418347047608fc116823508a2355c05292ff1b56100408c837f1bd1018671c8d8f007e19dc3ed82350a220a0c4aa93ef10ee38bc6b8883723524f9c2e593a71b55015e9c48e2f0906015c33b83751ae212c42b783711be237da02ec48300ba374c1b9938900ae0dd46c78e2f0a2635c42b78da280bb01746d58061111622840ff82791b1d0a3e18b93dc84f30e0c6fb8401068e08ec11f822d046a0e1c1be8d711bd2046c1c6834a83ff0184876886f1ac5018602e8dab00c2363c0ff83831bed07fe35883470802376a030c061019601746d58673090609e401f80a5050621d445b828f03ae07fc1008df71c721004974428f80ba36ac339803f050621cc40780610196120c13c80a500920a3c17e92111c490a3e1c28df708021e4c17d917f1c7238bc71281938b6a46a2030c05d1b56355c0308d8f0a261ac4339910d223901866ab80390a2601746d58061070637dc0ed83871ae101861a39379106243b46ec93da80bb19cc226822d046a11449d08e250a0a01746fb828f00c24dd46ab8193040d0a3e01c93751aad018602e8df708a211349d08e250a0a19cc03093751aae064e0c983871b1d064e05786af223a4894437887721ee20dc27880d90b4a10a48d482fb1c5d018602e8df708a211349d08e251ae2046c9ba85050d5e355c05781db01b220c441a883921ee211c4a884f102920bf49ec85a50ad21e4430a8e3880bb114422693a11c4a14143398473068e09ac22793751aae00e405783851ae2046c02e963d0f6638e40ee857116562ccc92b829124190176228844d274238941a393751aae0e146b882950a0a343c11d823f088208b411a81d706f637a41c68c55071a046c05780390a0a1abc339847304d603644188835107206d487b886b101a211c4578951069613c46b687790dfa018402e828f02860bf40e086e303260f44881429588a211349d083851ae2046c9ba8d571c4a14141a3868b1c2e234c14b829518a9234e228844d2742389405780390a0a1abc3398473068e09ac00588d311ea12346da848909e235b42b48e2f098e169428e959306193156227845118a958f6226844b087d4a5e31292968dab10bc36a563b8e1a0d8ab1cc67d05ed58de2c08afb8cfe1262089c56b0225085e7dc8fe308023fc2089c67715f504360868217022558d6223817110b158ce116823b035958c6118841cac5f202436a52b9a3e64ae42d9476585920b343b2562d901211a2a9ec7872a79119e1ea8466a8e303f43879470ac570cf41e49144ac530f54a465627857a0afc73d5527aa4e3e5ab12c1351ad50d3e092834eac471af427f4dc784a2371ab01c3372c05588633186550db94df6a1d937cac3f4164835856f1e6d587632684c2ac37445486a5619a5ce39b4a46561788a2201c37587e8ac2b20041f2876cac270d541d75611a556081ab07c09d036135de8dd86fa853735dc14d43d18fe21fb41e8560d85222032b05c03503b60362b04c675221a55cab03cbe7180e0efc618543b88a650eab02c25104aa28baa6bc3d9246551ee37194d6a84f1fcc34e83c3051a508ca138959042a51eab01c3bb051a3e5a793cf271d66077c76a55cb96aa33942f78ce2a58b014cae54d67820e359a95ad2c512c944ee3f792b4860344ec1804d839b0609fab00c8090df557fe73680fd2b8157f62f7824d247d24860e5825f0bfe082a48ac7490b351c9e49089148e2f1c9c38b8668abf70e141bd81aeabf30dc489241d38e0e15f439a41cf83a6073aae6c0412b9957de0c095f584b606b2af9c7b10db957c61b9841cabdf20043fd8734abdb1e1433484f50b95066e1df819aabd71c143839380abd319e436e55e78c2e4d32af2c1d50f1a1072af1c3f904c211aa90fc42b243d4b3e32a86670e69487e2fa92cf243d578633f8490abab11fc33c95d4abbf56bc38387030476167a0e7c1cf005157761f981b0a20f0f1488355db846617323c2c7850f1219a2aecc0c509fd575e009802502d12676007899cabab1af433455d38c3e186c05a86b709e5574643c8d9eab9f12ac70c55cd817a00a2945d28b0a95572e341849489d7187c30d86af09d512ae30f861d0955572616b93fca38347042a545f983ba17e22a5c61b0c3a04742a5492989da43dc494537184521672256c749230506fe02d84ac816343b40588303037e20321a7c701069d4bd63ff846892ab15ac6d143498cee0d222d5c68900b223244aa889f25e90d364018b90852703cc9b84119857a0e3413d829310de19141a641178232045c08d85aa9c2b01140368e14ab8f113c3a587e89bcb031c6f255c180f25702863d0c7056d571633086530db9570e77c8f0109923c32485c1dd1215570634a84c0aac33d4cab055bb90121bac8f1917322de0f541f48439085e365cadd93c32b794bc63a885a08827104c97855bf8dd64404ad8d5b1065d2a3e5828085151d56f619790fb01f2) (ReplayFast.packedGroup 6 0x9849965205874a0ad28ccc25d2671454e113846a88cf097421b8466a24f22a49954e0d88724bd221dc25d0876466250cc47f090238324d7c80923c526b64d685f50bde28624d6c9ad0bce26ba0f3c0d103cd05de40681770a82163a87cc6f508fa11fc07e852ea1e708c4114820a9f4f11ec23e90a12122132485c4f8788fa1204765c1810b39391e0e592e29c470dd454a4b6781fa43e2458c25b02b2082a1f0c3e10e960ecc11491528883193432c8d76882f097421b820a881f01bc26d8e231f0e114476290f30882103c40087e9082e410c11580a70146010c5b34465aaa637da220c6911d96502c86a92e0881f3e9c26d8f871d8a11042288e2300de103c9709043098208cc11580f50146193432b86910082010cadf8e4f224e119445883b91c8e5552458cb75170e22c45c1446590124a342329150a24f201c90248b1a85a52cc211820715f9103e89384db1d8a3e1c2288e2321aa3b2c20b87e90ff62024b0b8fa708820be487983b9224a0d0c5c18b75170e115451f94c3268e2dcc49688b1081d449e26d90d5224e0f64053512789b63b147c384511c46435476584170fd244dc7d386f9069648447538b789f4f136c7c38fa71d8a114471190d51d96105c3f48801093601f4b0b87eb1012449a906c25b2611449e9068a6114a629448938a5ea423011cabf520d867a30146098c1104ae134a20bd0d51d963b1422086c7082d3e9e7d384db1f0e4b848f188070a71412e529833d1809105e762844121e61144711841688834264aff90fa882f57fc86a818b20960c4420a841708813e9e26d8f871d8a388c7d386570d221a54adf8e4f1b2d479e58a833d146544de020957e9f4f3e1c26d940b25c2435476590f301fa3b149b2818b08fa3e9c2cf512784b2134a88ec25b2a0d4436213941ea1e744c49709320a097003cabf4b6783022d9a821d2e123d20cca3d5c7ab0f461fa27d8d47f0c2d3e9e3838e389f2314946f74f8789b6029ca6c8f81901253027bbc70f0ac93d4640392069e9f14d4a054ecb8d221d549c84ebb8f4a365a6b8c73f284d35b693b92489acf109c9b144d38d3a134a5b0c5d30bda17945b04c558d221d249c84b2d965a518c62a42bb9ae235b42838ebb0576359a75dcecb05a63aea7a6c5eb0bca2efa799c48509a13b1637495648d731ae435d87e89d13179c5dc4d5787d64d3a236cd5708d9391e970948d23c21314199869125910dbe1ec836f04c21f348a84e398cf238be37986690d7e43ea712c71b0db9385e3fc876c9bef2e0c5ba8afd29662e1a232c41308ca1fa26f8c7070ac91c86a918f911f0219b47bf47158e2a1c843344ddb829e06ba6ecc7cd0b3d374e12d814d035d374611581ae9b834b8436b4d8f9b1e55826d5c045057212ba6c7cd8f1f6a0b741be8fa49b1f0b0c163837d20dd156e2ad8612953b1afc54e4d719ae23d3c1638f7e9ae30b4c15d8fae9adb35b416982bb1f6135b67c382c71ea1359e1638ec49aaf08ac1994d4786aa449269fc159129534f66e883889a6f10dc8c44d279f4a0c5c7e54d0fa76e037a62cc66f0d1234ca62acb2d1e9a0b1c7bb4b379a3e3dd2599cb79180e0cf452a4b2d85a63e9a595c67927321cd2594c6791be52a769e1830d017e0cca4aac04505ce03924a8c6771a8d0dbe1ea826106de4d3a469c8030e921db244bc0a1008a0bba445c6bf1b19221e3fd91e29073479c001483583321bea408c811106a28fc0458a24906b02240438a9a90232ddc5298085155d1f4e3aa94408dfb1e2c21046a186fa0dcc892451dac36475a258d4df14a50a462bc82908683221c44b8340895f1a04072444184860ecc0d480a687a300b46b3434b8a4a5702189cde523f213ea185c0c10a5213ea17ec5bb2af10176289903f00ba439c79942998b0655ea14bcc590a4a1254006800f1ade130214ac0ad224d017628a90490b02017400884990c9e124c00f829515960a5a02ec2990a1a145417e8295159600d47b8904704d211e408e95e12096135c6cf904300b6017443780cd10190bf6822827920910a6614a8acb0cbe194424c8491001e0a5e286904b0cda131c26b90431ee2411416c84fd21e614742574295a6223a22148c70704f316d42b2423f853e0cca116c74b2b4107fe0b88d3d1021079e0dd842903cd046640295e280c30ef4952405d85b244da02bc0611ba6015c1ba8d7080af01846e98d3f00c2374c9c48e2f00ae38e42b6805d1bee077c08e8347047608fc116823500760524423887506d637a415e936080af01846e980571c0e1134227870906c60044b1b406180c2363c1c3805d1bee0d1c13587db089a1f4c1168235089e11446b8811b03fe38e410581df04f236ac9d0937b26ea389472387b71aae11dc0578793006a046459b8b2d2c1a20c213cc347089a114413c41ff80ae381c9c581fe84f337042008317165107fe6b8805d1bee355c0ed822d046a081c0308d8f068e08ec11f844f06fa37a41c68b10823302bc0f0850b01b1018602e8df700ae381c226845100c236ac9bd93a126ea0c2c7238e251aae003c01b8d272c6e38e2030c05d1bee0d1c2268451080237645e5405d870a0dec11d823f0fa608b411a844f0fc2112c6f481af0eda4df202bc05d1c8e015c9bd8dab00c237dc11d823f045a08d41be8a9d1bd101861c180579b1e01747238061007e)) (q (ReplayFast.packedGroup 6 0x4fc8e14101890a191401180150a8613c4057810080c7002c438847d08fe427426490ac800f001c1dc853f0016044c438847108fa00241348677007e0b3c13f886f10ee43dc435883711a2018c08f8123a0f21324840411f804611ec00a847d225e570a080d12f090249dc78440638016044c2e7887108fa120428380af01b2035c27884ef049204040de849f0dc2148c84f88fb1b6a202a004d4410015001e1dc853f0226194c35786b7000e3de47c78e111eb1001e08983b90a7e1abc35b80070ca6120483e90b71c223f62003c18f059e002c01f863d04fe21d4457802710de241435986b50c8207944388391000e0494091811f0012121427385490c3a018c22b829d1276250448b88a910b2164426493cb07a60e7c18d8d82853b1d0c39e83d2801300240c7800b059e00fc31e827f10ea22bc013886f21ee07941dc853f0226368c2a284ed0c3e018c253829c8723002c438803f0c7a0b3c13f886f120a0f3c6d18569022621d4457805f00c6115c0c7802703ca0ee429f86650ca60a7439b951d08b20e441e987590e690e46482805f0d5e191c23887430722154450e85a909d256a4406896f1c3a264a253c7372a3a28149b0874307a511669b0872514190a7635986b50d5e173c49f893d12a624d43cc91cf053a282c9528f87140d0f3e24284e70a9d0a764cc833b13e643e450a84e51421018e1dc806283cb0ee43f5845922262732031d2111399017e30e861b0aa1009e2238443079d002e08985cf10e2009c238847b002a11f423f84811c1238148429089211a3dec2a68569053a04e400585a90a8615142598ef9006e02bc2798dc914360a0c253905900c6017c43b84e7106e036406b81d7049205a4410885b2022079429fc42326f113ce23d865a894f00dc1348a1b0506129c99e44b3853a358c089400b853a044c23d8f7b0a9a15a4240908d08fe422423e9085004e005432184f31ac63be401b800b0c7a1904322828310de21dc46a8905106e154400384b309ca03640eb8a051f0e05a2005c47b1ef6044c14e8d631df200dc3218481211a11fc844847d210a21c4238800b024a26b2279c113053a190c23d8f7b0a9a09a4240908d08fe422423e908510e211c4251849d094a150429f88a509e623cc32d88668c8711ec23f9089004600540578642914b11ec23f9089004611c400a863d1436190e4668ef8853b044c23d829d212a1ebcae2400b84d22294250849d00162034486886f0c85229613484f3114a23d447884a510f2206c321c6430aa1229600588f509e50a762a6847b1ef6499c2b4847f2112199432986750d5e0a0c439880f053a1cd43c886ce853b11ec23f9089090242347bd854d24ce11c450b829d0e0240fc1b583712c3e229483a4a1788f611f484286872125153623d8f7b0cb6120423d908d142e04943808f7b04d211fc844847d210a21c42388e4724ce0a0c43789051aba153425184a5143221aa723c47b0902423450b87011ef609a423f908908fa421408988710cca11c42c28dc920b20e1483a90930d0e0b5c13e886f202221ac9f786af279a42526e4c4c7139e007400a81a70141286e1348a1a942f11ec50b903e943700dc057927a943313a44064a1788f60dac1b889dda0b211eca229010914b4fbc808429d84d219d4357933d0505044e43884c7139e007423d801508fe12047d380a30572044c844908d1ef6169c452847b053a196e3389092853b120423d908d098e007400a89cf0142028c2b68f3d06ea40fc09281a721a60ae4240847b211a11fc84485a708fa421400e865b0e0209f4437889f036a241414e834f0aa23eb41c5849d056e43e44ee429d80ca1a2c14e838d135b0dd481f411390e23e9c23e8481022615ac84f84c92169044e00a8871098e00744e780a305723e9c23f8481022642a47c48503142d044e00a8871098e00744e780a305723e9c011847f135a3e1433b803f04fe21dc4688113281e3c0a4d6c871135a3e9a50bc6771b9126b6263801d002a273c05085a7135a120423d9462914b26b42c48375070a40fc83a8d5d0e02049448688a510f20d4413d827d07fe100401b86751fa23be44459094935b11fc2408a1714324b8c72385c51436089c3e586391359518e0b085889f4f3e9c438541d88f611fc9005317a62e5074844850d1df1509eab694272112142c77c537988aa4d3c4e64d63804600544664871a8c611f44388d631f0521c6a3188711ed2358e4e786530046198423d847f2562358c43b88d127ee4de4a07956d283a157498b541d8a0a5072438d463288219dc438544188fe3e144e7802313b2503ca2048718046273c23f8d6310ee21c446890e527ee503ca4082d327ad5206856947f8a0e3c32a31c47b08fa42147bd901121260b4c3438671277151161dc847b27ce41d2a20c5071d81509e28185111e0549de2b783851d71273e93b9481139d50762898f02a7df108c22a89cd100a11a29f3d62d08aa27329ecc35307620ebc3ea9630a74f1d2cb0a53998a0e3b724e7c023004e007400a89cea71319cca224eaf9d363a8c2828eaea6f311fc24085030ad642a29b0c7370e7a54745025309a022141481049658ce61b444098964a5eb1a2ca0e52e9816a1adca7f4fa187060e1c1074b2d965a3e82964c5d329b54a962fe8a18a4ef11ec23e8f04a44b20fc49991f2a423) (q (ReplayFast.packedGroup 6 0x5cc1ec899a887705ac333802502e205e44cd89e107a614dc2b2853513561672205c9c903fe008400980db114a0cec19b89e30bfa0c8443889d4880f0cdc13b8275237e270a1c9c8a5067603b4224827704e6208445d958708b61fd41dc800913d50c863fe927c863f0c7c190842513910c8613b8275066e46fc18f88f113f50c7e8b981ff937609dc13a8337237e229413989cf1386269c4f381bb049a07fc22e8f9908160c7c18e832113821dec4e487ff134626344da4321914a0c7418f861908920a341c989b50fee27320ffc619134e093413b8275066e46fc4e181bb114a11244788401080e27248c8896f133627ac3f9843b07720f544e0873f032e07fc190893a88770cdc13b827108760e223bdc619114a112413b82730fee486446188bb044a1dec43649cf930e0cdc452833b28022736a8d89c893770cdc4528021002626ec4c380db139a546ca0049cd934e09d476689bd81a227524ddc27704ea0cdc8df89c911e23f3a4d8c8c308b523ce3f8958724f2260219bc10104ee09d44cf89ef066e23cc21584190392269a19bc9b113de267c19b86670caa198c32e89bb07de54624ddc3d7077209444b588bf07e227ac3f88197138126c68c98336935b201c89e499f820227222d9c3ef07111176452827704e609d47e48fe5062e3e8a19bc101066e2722204c27704e609d47c984011f290cde45289b5066e16cc080866704ee09c432a866304e6197413a89ef138623cc3f88f991b6e3d7c7dd828d063e0af44e0845d0fa6230c45d89e108124da4128873d2a3208b4a8b492789c6276a479c8f31391223e0e5860324411026452844904ee09cc13a8f991f763f94146831f063a10244e09369044a1dee39b877a9093096c0ad820a90530f1c1dd8159133d194e4618901252516ce08088a504ee09d4322841b083220a43b781b70392194c50089bb13f2287c4d8833707760a34424888f0b661784507488f914a248c493888f118a37b48a28a130a6a2882424c653137620a44fc88a5051a0404500833704ee09c413982752c063e647a58f931f2a1adc05a884906fe3c6a329c27704ea10640e489a70202194c21589c885f71c0469782fa8ca7194c41489c08ca709dc13a84190392106c3b78645020222949f989c9136a278c4d383bb0bc6194a414c27704e609d420d84190faa20a2080d62f0201268e13b827307ba0ec41d787cd133308a423541018036004c4da8101031e027c1ca41018cce1954331865d020254624c9c7ef0c6521ae00d801310d504663e989f682030464080498d803609c4139801323be3d7c7cc809f057e39f24b7d14712dd040613b827123220404967496f84ee09c41f6811907121cacaeb495da37200244d149418302565a1cac27104e60b121c9c40b07260e54881493f884622c249ec0ef269524360ac838891f717bc7d548f3884e270a478c9a7084a270a46ac0ef0f7123362139586914b26f4444c27304ea4262393c72712f121c60108663002614dc29a95b709fa4a0a435c5370145219e2e78f5080c7178c031485b8bda3eaa21dc73108764644aeb464583aa1912377c27704ea10cc8df43358dde0cd23dcc7f526951e763fb833d26951e6e3ce87b90f35207e3ea87cd085e454c20e480b893a23e448985230f8e50ba277c4ef268d1e5e3f99422832f1cfcace4109849e065c084477987d234da370c58123b91ad637b86f92b5d1ace33b866f1ed919963a386968cc355ec0d6465b808e028a329c7f124da1172324cf272399191e126824b049229ba322c27704ea1e342104643849609244c6463f849a17b40688a6a8c7b17342e387810c2d181e76d900f0a26409a2d4c1951d01154626690548a9f0fdc177454d8bca4e0a2a4c7f7250d151674784c91d25132e26584cf20c5150e3a583e721d111f63a1847c87c32014234836d07c114feb13952689e749248fe892489e32494928897289df438449244ed867637b2274c74b10061db224fc73f093d139e39f83bf0ec112ce82b8eee894f359c8be91ce89430ee48b7449f878a5532240c77704b2443223fc7f307964c7223ec53d297d11ee34e83c326fd11c6129943088b34dc431c44578dd21bea1e9c7fd0c0d0f3e1a9838887230a2c6f6431b88624b7a167c5d7049a1fbca48401d8e02007214ec25b040e079611881ae827f0fecb07411f8fe24d2a089c49d249104060b083eb0711035e271895c80c71dd43f88796804708dc3f440158ada15c4846400b8cee521a004c74b0761001e003838308f6002400389cf002a0bac4ee4009801211fc005907b0706001a005c009000e11fc1be906500164082004c0090a0e276200ec12508020d44444917e802b474c0034009800e474c32980230cc211ec00a847f0012276406f9427262e3444a0e40098012001c4e782eb0046005400580df1db9002e21193e68013001c4e782eb0046005440f400790e2131c4e7801d002a028443884c7139e007400a80a307de21c4003847b08fa4afa003c871098e273c00e8015014221c423d847d29c60ee429f8063000e002431f8063001600fc167827f10de21dc41b88d1001621c423e81230c7e002c089887101ae495c08f40d7a1ee1924322800b0226173c438802308e2005423e8481090a040484f912f1e1202bc27784f101b2035c25081bd0ef216c4124880d124e) (ReplayFast.packedGroup 6 0x9421e89a681b7009421c8643130e1e4417688410042075c00980db02020ae442a88a504e209cc07689bd0a010afe45280ed10820afc08845019d7a48e476342ed82020ae442a88c3130e009421185012416116c1dd899e8203261c0128983087a269c17689830a021bbc4e181bb0202009421186670caa198c32e85352a2a1fdc90789d493070bb44f74501804a26844e442ed936a22941768987067614044e4411982320092176c9b5020214cc080853505da009421186670caa198c32e89d52a2a25744e442ed803609c4139801307ea0fa405082ec9303145480b495d8bd63eaa493c99b010a26d2435c257021d153e2f18d6283cf09242fb81e68a030fa48c943958aa61672080c987020214041ca854f13ce269c3228025084622942eb89c906763eaa2a7c1010a9d19164e1864513c5153e012842f13850406280839510d621544c388a5089209dc138827301da0cec4d389db13ce272412481bb0c3e153c1fa89eb13361fcca2492f7020121ae2808395130e21ac4f39275134d21ae1ca89e710d626840124501804a10dc28083951392279c0128423292d21ae0128423292e2722280c8a51c72249c4c3439592ba14041ca86550042198c00980db0a6e13f424a886b262e2752435c537100e009400d827104e6004c3da82f117220282280c27104e614044c0886b058a260a4c7c3ef014126064ae94890a02009421f8645130114064c788a50a02249e19d89c88a0325744c780250caa0084331801301b610fc32285010a6e1254b1089d50c0e249c4f1498fa9120e56435839513692606452898f130226444cb89952546035a4aece39130e27544ed89c912ba486c4f7495d914a0cec01284230fe248ecac388c3117a24044a992952526278c286850b0c8a25744e14e39886e0092717c9cd0359387603b91e49c0b03448a74dd3942208226e4c0c70d920c3a6dfc25b18e6081a6dbc28b029646826dac3a50ead368e07d80289b070f6490b4d77887a072c30288b09acf096c0ac81ac9093180c0e588489ac706f48d8947328ed35760de824d257134be05e8d11809a037a1a0c34127b5205e7bd8e6b00663e3c40b8f8495ef1f443e7828b068e090c864817f139a4edc15b4a938af64672544c26927511aa62fd863904524be2353c7070afa465a31dc6a90c761a9a346c68d2b1d29ae3f982530116134a393c72708f9001e0038dd29443001c7174a1f800e38e238ac0070e2911060038440943b001c9724717800e1c5a50dc0072b99286600395ec8f0b001c3c24a17800e35da0e7c007039d285600396109427001cac44a11800e4aaa507c0072b45283600395a69417001c8fb414d800e0532503c00724951aae00386aa940b001ca104a01800e2bda4ffc007152527f6003949880f7001c03d49fb800e46b24f6c00713d91bc600386f093f3001c99949f7800e49a24fac00725f51bce00386f293e7001c8ed49e1800e46ea4efc0071e2525fe003897e93bb001c8b549d9800e456a144c0070511273e00390dc939b001c86d49bb800e437a014c007005119a6003866893571b5c18995692b65268e0b99494934310e44f7499f8cce1954331865d1382546413b827307b246e24c6c0391d8525be3a490e8846b08e40ac81ae804708d401144a78fe2129a2d9c24d0b6511763f9845c872709541c948cd8fe22332031c42b00c5035e2ef80d692bb1fc46b3447b8e7e11ea2d5c2c90b5524fe31295de869300fc1a4493b81de48a2486c7f727a508fe375823e91e319c4ae448b384b25812438c6212c2d21960c1961290ab5004452429789ae0a5a24bc053092d20a60038315114a47523cec3c510a91dee21488648cd7095c53545b38fde4aea2a6c7ef0cd511761e2950c8817094c913440988a62a22203c43124d510161e59460880717ccaad438d848e430219bc3c526090c7e1de936683ff1fd4a5841c186f6009208cc4371391009601281ff114a046429a89e7130e095c94789c90676520a08cc33703fe198c01084fd29da0094452827304ea27544ed89e309c63f347d48317200904064f089390fa658d44e04025880e261c080899f004a186c0e08255114a03b4224827704e626d418f838d133627ac3fa83cb0726230c112817102e627043e989e0804b267c4c38255114a0cec19b81ff0cce09dc01280210cc609cc4f194ed21b218140e584fd127e27544cd838d0e6227ac4ef91970796153429a8dbf023104064c38101080e229419c840b080610244fa44038b6609dc13987d307b2102c08089fd0c3a117415c88a5130e03b420384490036004c4d0809f049e02140b992d904ee09d420284031ce916ce080840b08ba261c4528339080e09dc13a821688bb07fc13b82710772117448689a088bb0ee413b827307820f344fa800913fd102e13b827308160ee41e383c912ba0ee40ff827704e220a41c4440b930e2294076827104e6102c3ce807d0589102614684088877095441d883f111a23044b987bd0725102e0ff83372436279a1c9c33b08c50e363928336832f51241e2819712610c7e0ff827704e205642d941ff934e261c0ff917304ee09d419b91bf1386102c4e4831f03fe06f430d88a5067609240768337089210ec4108225072622ec44888b31382561c22d91430f7a0e344b9443b8b4a09dc139816b087627043e983af13c2)))) (q (q (ReplayFast.packedGroup 6 0x10ee1dd828d0875244e3fa9245077e244c4ac931c93d7113c0bf823693cf20048f149e3a8924524acc49dfa53604d2269c7f304ae022426941ab88a2060412d814d121206ac04b8a1093bb053c0ae88288f1313d43c495db0a5d276e1ec927e8a030d4c217850093ab0c140e8927121f5272600d87d1009227dc06e47fd8ffa493a4e1c5950b6e16e44e04661909e19824e0c23d004e14aa3cdc5f50f3526f613189a1830206ba4cfc52523ad266e26782d912a1023e02d82e1099a0654017808e932b0114257497d8e3e287a482c0c3046d1dde3bb84292bf9232e1fd81b091930f5c4fd48af89b6168213ec67504f9009e0138e1c8d1b009c34642ed804e0bb235ac0270d691ae601386b89057009c7bb4827804e48323d5c0270f55001e01380068fd3009cb1d4561804e15820a6c02702991f460138c428e1f009c387477f804e56ba3aec02722b11c3601390c68d4b009c9014627804e571a312c027222d188e013914a8c43009c72745ab804e1c32097c027025d169e0139290892f009c89f4487804e1dfa235c02713bd0e3e013897c8487009c4ee4241804e4502093c027024d08f601387e8846f009c121422f877245a482f95048297096c95681ae82570f249c140f1804e38742604027804e131c6fe402781e2009c120823d045e08dc6fe84db1c3639149f1866f08d638cc0958ad90ade12a446488cb113e43940a5838f1b260df46f482cb230e0f1497a412b825638f49f58d7488d704ac9f28e3c871f03c4160895086a30a3414940f19c1604ac8da8e3c804f37f40788d3b004e364c1a88e450cee4f8c9e043518b4e391416c81b99b3e19c49da41438ce23512078cd3b0c4a189c263939d1c8901663808350804f39141be93e90b5626541be93e90b5604ac71e8027236a3782013c22f047a0df49fc81ab27d216ac0788905025638f49f280271596380a013c487059a4fa40ca8059005e023c4158847025638f43108623023a050c01381d70cda18443d78e4a81e3131c24b8e0a804f047423c8195090e0b3402c802f04d64f8c0958e3d0fa218841178623011e209c415882f113e203442388af129235ec9ee80f10286009c352838f077e075c0dc875d0c223c1c3d9846b15ad24161be93e90b5604ac4828e3c8b57121c0958e3d27ca34ec120823d045e08dc6f48e330b562ae24ccd53d0cd1265e2898d1e932b04ac71e85811c1524168da8d2c90f743dc4828d6885f7100417d4839807a20e2377c6ef16a11f662f385d118990a3e499883f10d504ae1478621185e04ac43d466382ca105a095c28f0b9e08bc11b86230fb21f8c09586628fb30a3c31187310fb121ee43d828f163126460208c690145261e64e85d51945249e5dc85d5176521fe00b80a290f70a3c2eb862318591f9e3f18ceb19e2176c671412b825638cc14790e71c1615ac61447e38fc6179c2e88cec8fc733942ea8ce08fbf175c2f78cec8fb330b42ea8c3288ef11dc2f494c688ef2d642e88b5480b3016402d8d9c851f11dc3138623051e13e471444779bfa4f84281850b051e173c3f387e30fb21f443ef847710f6136c493487b9c8a356c43f887b1c6a35f416f8d1a90f739149f184c710f6348c6be86711a91260eae8894890f7391426387e304821f7c4c18d9d05161a5c19984d725fe34b46c38da50ce20c5c43d49838fce1f8c3ec87d10fbe126c493cdb70d2d11de2858d5b1c8a4f8c2638503051e173c43f847709ba36f46c3867105a64ee223bc50308ee169a43fc22f046e4fe433e86dd01c2198e21e820a8b4f386c26b8e0a88ef006c147849b09be19ec9608e250cd10a3e49386bd1c52142c6ad89270d7e36bc6e289270b4e4fc43278d5f2582135c0268e1b0cbe34ec31186251af2159c719805b01be02ac0708477051e05946ba428f84da3914017811d103a052c43f828e8b4f140c49386bf1b4a36f412091fb0cae197c33189f30c4218943118d790ace380c2d3814b062e31942f58c66924f1f4432786630cbe285a479c2f7070e06c2249c4930922003432684c0912f17ac9c1432581de1b8c19d832490ab1bd4313845128e1101618f8171051652e420247198fde497a377cb391679199e5668a8b084e2a3232ac37b2bf11916a54829f2a520a1414388650de62872321c743297d14fe926891f125a53f2280c3d5103e26fc1d987cb13310bb600780170186027c0d49562857f0e0caf842bd8bd6231a0e0c7290e3219a208cce6d25cd040644b80a681b70d8c1b8929a80c7141497493f68037006c08088a5130e0ce406d8025084627bc4e18645086210bc4d389c911e622f44a980628037040445289870672036c15c802504e209cc1ff811903ae10fc00d807d010a249c4cf83eb051a14fc7a5401b914a04044c383390232004c0eb802501b60ffc21f82b9003609cc0e0828d1cde027c1f58d611f2e0f0c4f541c1914a04044c383390232004c0eb802501b60ffc21f82b9003609c4139899f1382063c1ea809f29f504660e08119134d07060808987057a229419c807d010a0704146899e838309c41398f4b0382549a15ec101114a261c19c82b9003609cc00982bd1cde027c0c7899f0382580a15ec101114a261c19c82b9003609c4009828d057a3994176809e857b0404452898704aa0ce40128423057a116c15f88c285db063c4cf40db81b6) (ReplayFast.packedGroup 6 0x4bc4154b5dab96179c2f48b5ca49f1fbc9a8524d984630141df8be493e71b6c3fd89f305124a5a925ca9b170a2e0ca508b70a4732aec62783cb182137de5ba8b87170a2e0c1e594331bee109caa48b729b9f1fec145834704e6373a71cce39047948a6a508bf297ff2ffc18f52178ff6485a913c80108814886a6d8bf4a433314c2138c00a37746ec55645b3885216ca8edcaad157646ec8ed521780ae48127aacf551821483661085491809482e37594f6a40b28343cf823ca2a7031427d4e6ba29e30fa463c2df05a639aa3e9c8c722a6453c3e95203aa123052463d153118e1f4a8d6d1ad155947de2f78c52a3cb52cc619428d97de0a345ed51dd878e0eec55451dba37e231a8eac42917e9474e592842b18a536c62128db0a39f1e0411e51cd8a92313a8e1c7d70f6d46fe55f85eb156146ee55f842715553d567aa8c5097ff109c5ff4c49963e10ac62451b982a6058c01451b58fea1fc462951ad957e10ac543519382e6464a8d0cc2508562c5a8c9c19d101621328c3c15d029e00a28bfd52f18260eec5f8517d9d8e1a5a8b5d16b18260f1c55e516b87920f345565169877e55d28adcb7515360ef45b84e17980a525c6104a0f941e1d1c70b41c18dca1b9c0e04db7868e36da8accc05285a30823e9cc511576313c61f88251645046608c87d2a2a730446098aad182a271c605514fa9f252722edc5db1895452e5d78bad0bde2c122e3c1cf0b8d21ee2b6887aa29308c406489cea28f0d4c20c512f8ed244ba8a1c6790e6945060e795d8a27f007c6f74e67911a399a897c6b90381399e1468dec99c710fc5b0c3532a25177623b8ceb19c617745ad447796c211da583cbd7160e17945844bd78bd22f5a1a2c7f5068908be1178e669b8f0f2c6e351178efe1cd2872cba921ca316a889c7510d2d155e0c28556a21b032450881d1087d2c2e1bd944c95ff2c2c57f83bf160501de03b81810989440e21f8353084143e632686590e690d9621f83650f1943961468c74824f27340148127035d437e363823c92c745144b18796a1bb200486dc4410df61b940e050d98cfe1252869cbc7292e2e9a5cecbb5292e2e727cccf99061d43261b6878ca18f570425e933b269143063e995c125cd42a62f69382976f2a845da8bb713c62e7284fc4cf1d0d41e61b6837707653e5e8f192ae9533199c54c4dcf854e352e36c86db05123e5a56ac7a50d761b72563c03d1e2d27ee6e789fb158e2b524fdc9fb1a95418e76383b29ba308e46e84b8d8fe62e349a146cb8d9619a22abc5570b391e2e02b823c8f0f10843c3878a9e0f02f42974145832a0512226c503215d0906226823d04823c1a82fc7e10476168282ac155005103c602b80f09f9b1fec7e6823ca04f0bbc03682ef1a7743a43f08d3a8f1b1e34a2a501b8ff61bea802c0571f2d0bb68c686bf29de0bb27f2c36d084207440e689fc81c71f440714fd98dca1c5a723c0171c8d3f3e01384c49f9b1a34261874d13e53f268ec82b69f771c3c8cb4fa981e23c127d3c02709853e8e9628f049f33193c24a419b8e7e066a561cac3045653bc32b870c910308ac4ee88809f2f3b1c11e4f9588a20cbc87d80711e95284e00b8a129f270b4c7094f878e960f6c70b4f838ff2189a452c315114a114411e83331d8e1a4c15a4f7781de18fa7a5cdb705693c9e11e8db71d8e0ad278dc13700513c4e33c8f098d763c1e3c386689e0718e429c4a13801a284a71cd2970ea219a2659c21d0c7d31c66388e3919653bfe26f853323ad090e3758315114a114436d82429de7094c514453f8bd614fa3c5c78b0cd13bc6228868d22c5396677f8e589db73bcc77585091ddd31b6025941893f727ec1e28c6c9d9b1a342604ec78ea61d3c3344ec38f0a3a4e0e785ca9d1f1b1411e4e7d8ed21dac11e4e759f1a3dec2648f829cdf39ac7c684cf1ef5393e54e832e9c971afc3344e47803e06323d6c7a50f5a08f2722c1992c01343e3758d0e9c7b00640514d0f8096343a699c2df1a6538e61e28ad69c6b096c103477d8dba1df43344e33aa823bc2714d44d0e211eae35c87ab0db9266620f878b133138968df812913dd38763ab86b89c370094119822b1416081a705c6932409380e3fd8834827f0e1c09f4dfd804a1fec35586fa9bd31cac56545ab85160d1c2d583a91bc31ae43344307860e266601282871331284e00c8a129b8b08cc115820a9b7b140c7c54daf809a1bac6874da583f607c411b455d8cf215726cec6790dba346e36d87fb0d6a1e7c68d4d93a51218ea6c3c67b0db935f63438d32848728341214d7b8f4e1dfa33bc03f0cee0b4c9dd4d75809a5062699c66f1a6535a60d481a30fa1358e0d481a3046d356e43c800a9a930f5c9d14d458082506269dc801230a4e9c696cdb7056d348e3e880de9a3736dc3344ceda1d219e45064ce5942208da670c233047204da651c44d06b21f44014494b939a252a534ca6914f20efc5364c9d86762f2263cc6e325d9319e5288a4d077e2982632c0c5046d310e0648028985b1e142e2482390464bd25a8c9bb0b392ce6357960895b311d423c901a83d71abc0f54acd818a030431242e385c6118a55cc7850b9521ee08e81dd006a21ec9e349c983a207340144497809206840d287d1139203740f68496951715f4af049fb877a0f2c63c49ef850e1b724acd4cb21ad)) (q (ReplayFast.packedGroup 6 0x45e41b682cb10223a4474082dd1d593bc65c18afd170e1ddc5b94335a3ae3bc419a45a99ff616a47964e719f56301a170d48d097a4cec34883b48593539c16482e11ce12516261801712890b2e8238efe85930b2c1648eac85c30b841648fb4a15714148554945928a130a925c00d2495497e217962ca497137c29984c4a39f08f43468756a11b3b1c1d850678d02458282ac12d06c5411e26f912521a93d0e1c3822e9307059c82a463ba0de3a447ba89830c7532b633f85810921323e88a90d50b361674349945c831358641578e6d056206249784c85823604748234b639e7a3d0c2b58f4496772d8c59d8cad085232125b1cb3b08561094647440388062d8a82bc1cf22a540fe6059383187d2efe81f908d211200747e8495d977e2e844ae8bbc9dd71e9c3cf90048b5f06f42d74d5d846235720fec1fd03e608da098c1cf0b9904b6096813098d31b9c34b409f98d2027a773d10129b112ce82b84b31dce140c7754ee385a6254227cc6c109f109e69e7865f04f126067718ed71302404a771d0670a1e14447715067a06e144c76f4607a0ce181a747c7ff239d1b063608e8e9d67011cb1b4b2d965a00f401c8eb2a40b189c7a551dd9ed2347c808516d889e1d2c35c478d8ed61e32773d0571dcd456e30494049d6f00fc75b512fa34230126b7c5251ade502a890c22b0a5d310e5088c42a1fb0d4ca7a5067a0ce4a6477150678a0a419a86dcf0b03b63d12833c50d1dad3e7e8088edd0a2640ca7cbd1f923162d9a7a9cf5322b53e4e80890671e593d4e8ee8be307822ab275bc03700763ada640c6871f252e5e6f295e5274116866188ab1180e278c61741858b42166c0c2829096cb2e5c5d08427177d2d062158c808ff31fe49024b3b96762d942138b4085833e7c81a82c11ed53c4e3b5912e8b672bf45c18b870b662dca6fbc6f306652cb676b80351e5121ee7fc8ed31fee3ff443d8f248663192457e409f814e14cc19886d709ba027c5b4931716592da600d90dc965b027c1988b2d16d22024234960123c610bc3254b6995d62ccc7fd4b2d813e0cc487a8b2d10123e5cb004b2d8772029c29b926a92db42b4a3f90928d8b1fc449e446da58600d476043679f1a4ac4849409f86621afc37b80a709b643d400d937b2786027c67683db06ce19947898e7c813f43d419893c31106029c29b807d013e4dec35f801b0cf2367436e8b2d16d2554204fc33126f643d48c686bf0dee1be400d8d9d06f6027c23683fc8663265419888010036436c1988801014e14cc26e853721ea006c6f786c519da1db48c286d90e960e3c4b6915104ba1cac30b942724bd25b6362833110021db43a59185071e2cb437b8f9529b2456c7fd46c58662029c26d84dd07b60d9c1f686c48f1b1da435c87168d8b42643ac94d92ac24db21b3c80100364dac0368f4b0d763672198c99506ce0cc4053853700fa5584aa843678662029c29984dd0a6e136c26390f500fa4b9c04f8367008a220c9a98a0686cf1b14596925f22d62e145c18a3f16f620248a887f301de097431f8afc813f029c26d92e70a66137429b84c721ea01f41dc86c5008a220c04f935306ce512a362c78d0d8a55847b490111dba37bc4cb90328f1b3d4c5c28a9b17064c645bf46c5a4da11ae810939920210cc65d2806d2ae24dac053853309ba14dc87a833109fa13ec6f786570c9e197c362960126a60ad4159846b22d60c5493594752a660e843c691db1bee25b41698ec11ef6144c7c7496d9ed23f0c76e916d20650cc65d2806d2ae24dac14580a70a6e43f48d2833104564484996929112da542c925512187fa580494684391b2d43f6036957121fa2024b0083d508d2454411590fb0566193456a829aa1fb029c26e853721fa45ac935912120b14a468b58ffaa1fb029c26e8537077243f498b926aa1fb0e949b5801b0df21ae46ce4d5d8452081a2ebc5d71ab919161eb86449e9f14dc7a74a219112288250fc889143d25962898964942b009450a414d84b605327ecc69121f9090e36c824295871b9c7ec4a1d86562b0a21dc33b08751f7e2f687de89cf1fd427340db8e12036a1f0c3d507c127fe9b28a1c92ff1d544ff4789911225fa376c6ed0f11275607a89d493b705fc4ed4a9f8fe62a7a944c4dd2abd4a1e2da85770c9e13fc00f86510ac949f604d8095003600a26dbc6db0db2006c334429b851636da135c26b0535487e3f8921ea4f700cc95a49658d622592058c26d0161045e223811689e30cec278527784b656324fcd54713f149c601286aaa4db40c47b490112ad63e72935cb79185e29546039269867a1522933cc0b16fa0cf452c525f965a2de21abc357071143d600790f4a3a7474c6094c4998923032634c04118d2027a8b5d16b2aa51b2e00d86caa4af4404928c9dd1ba1419e2b7902890ff003c43f4cb7996a1fbc65b49cf8766551c4e742d185a23ab2831d06304e60eba638c5cd0b9615dc30b4ab9802e0aca549c5cd15262ae2503d547140d2ebe8178edd0a1640825ccc5cd0aee2ae25c9d2c505ed2b265648c70826304c411b4b05960a2ebc2158b9a87872d141e18b2e961b14348334b038b2e357a580cb01172610ac2128b9896032c345808b0286830c5c1a05083a0f6420c28290749917109464546cb93c21b2a220c7fb08821bec372871496bb18a49878b5c9057) (q (ReplayFast.packedGroup 6 0x136c2955163927a2d1a8a4c05713852e7e5cf8ed69fa71e249d148ab91560cda3c4d1f91fa50d86ac580f901fa12fa196c78906c20cb27e9cfd32b821934a33513f8af24e3246ecfad1fa223748424cf199e2178468549dd93ba0cca896c0570d71447e8f582c4865b20a41964ecf849a18ca315c2b305890a3e147862a9cf339e40838ece9bcf0f746f349dd93ba48d286fd1630665423e1b495e49e033de49589074977f3c044a88bbf20e93c067808f78a1173c644a88f3ca0bb47e46f28b66a08f55f4814856b2021410607d82b69ee340444a88f689a9335247364477a26244549d1440388ee3dc42014fd3a3f257043c495810659372e14f82f0840f08cc1158206968320a487d46ef818237ba2eec2631b950ffe37785dd16820ffc21486ee9b6b323c6da4b01858a2c027dace6d055e53dc754c0710a5d368e29780f71b452ede1628bb69d4b04b43f44dcb940a06b2054c0a92645157e2af9197227e528a692cdcb1a4907de3f0859e83df07dc0f78236937703244dd4e978e3a1bca745cea91d163a5c73c801d1d49322e8208fd3211e007484545dd99163262201c477080617727c4c1810b3e3d4e3e68f529ee317742ec85f316d53d4e3ea87dd1c713c768ec82ae8a3723dc28d4f0781a20432780cf891eb23e1400e8f709d830fcc04f47e18faa1f743f08e389d433b047bd85071f093a361ec809e93bf277c9c34e898af2501220dc35316c21f5420d4bfb987630242138bfa9a1b17ac2e98cb107963432368c0e102c607d4691448989121b4273dc7850b992d168008b451fe537ee6038549185d36fe179810295ff2ed47448bb087870f0c57f445788ae14e259ac0171a250f0e1e183c907762cd2598cb31077e2d3a6dcca5f01a22c8a6d4c263059536368008ff31eba265c7694d819822313c1df8bee83ff07fc5884d7b979a0efc5e44cab9d8e48ca482c1591b7d1b4e4e6919e8aa302fc482427d8da644b413e44b18962305a2a2d11f1dd9132e2a884cb0a8931f663e83bd195531be1e283cb18dd34ce2678d329a4b14a411b4bd7868e37eca878d80978b2a1c1de8b1097772eec51241d9a1d607640884bbb9a4a29425d1d51f155d1d163a38744973f3b842678e52971702dc7834b899d36041c77c4b459cf63b4c4b28fb886bf2894530835f14bd2cbe9ba90df1b192b464f896008683041c1a04a4785ea040a204c409165e2a341e28b44948317ac927481394a2152452f4551a0ba1544746465395a2204c5238bc517162eec5d18cb50ca60e4a409c8970fde29045c48c79173d1226409848897430ec41d78ec704721af48a44b3784724522584ca5114c20f2c5124adb9af61e7c3468db695a32f1c2a48ba6953f3f9421f4a9998122f3494a8c0e945f2c540688a5090b7438431647b796ea15245c1477b849228ba396c04b28b11c6e38d872d0cd1199e5848ba1177a2f5c9c1464ba58a416231dd3092065169e37589fe85c32cdc82c42c98cce2a6456d842515a10ab633d821082070ab41648103100e006c17084e926de51348c2876d19da19e43bf87470e921af435f86d922de3e54a6c85a722f606c41a685851526056430a45a790223d4c73d42e18206201c15682c922de0b849fd917b03620db413181b313d614d431c933b23ea169c1178b75170a2dc45bb83bf257d169e027919485930b24a26810310061bea164c2c922f208bc156810322de2dd45c282e122f606c41b6826313d62dc41df859704210b86156810322de0b821a2d17f2aa90b260818807106a14dc8b793532b2243a45bb82c9020614dc170c81122d63a42167cf1d0b4e462a165c8070c710ab629b810282bb57041704103820606c409c82cb068a1b3431d815d070a2e0c5ba87f704b21c945c3815915fa10ac2f782cf0ef62e041ba95e516e505761658b8517060d143668103036204e46dc8afd02ba108c3258b7d153e471c49781bb12a62dcc3cd8433170d05761658b850c762dd45c189b5068a040c1b681b1027245ec57e816116fa17a454f892f12722174462815d029e47245b9953d0f6e536477389d500520ab46db8da88f6f451493c83bf170e52945b8464baa56040a1a2cdb9068a1ba41658103036204e490886fb0ff636a21a2c10306da0b2c8bd93532aee48448748db90c9647eca6c83450846216a1a2c41f17062e1451f8afd16ea2de45b980d10bda0d12325cdb90c961eda6dccdb902051ede9a990e91f6a040c1b682cb0f6e4a9c51f9437203a3c040838ea08f6f4844ae08ee72466411a325c10324220b2c0d886d70f6e492c3fd86fb23c610cc32547b7aaee3ed41658103036245ec8d3926b0ff61edc9e28585277949ae0819211059606c4925c1391b532e0c51f8afd16ea2de45c380d1085636a28d3d35303024a9c26b8dfd1f6225dc5bc51699e0a2dda42dcb8316ea2bf442d8b78a08f2e0c5c28b7522d22dc27dac1031e8706c40ac80e08e8b1f543a286ca8c774844081436d8456469a165c10305933d0c0d841b98a5e14e2081c1030eb22004a2691850e5243a431387470e9206e41648f5283733a4440884c7037245e492580e4837308bc31d4103859245ac74885971ff641bc40882df098e2e0c51f8b8516ea040c08387f3121a3bb42998931125a45845bd895b11f23dd40dc959f0ec10b2669b962d1c1a10bc778822f0592) (ReplayFast.packedGroup 6 0x2fe43bb8c2e8a7f3e7c2d042eb85d6246a1c6d2b1207a44421b3c2c515362bf45c18b85170e2dcc939838c85d709041758bdf17b614fc5e542eb86764882120cc0f06762f6211dce9f1d32143472b40a58d663d843389014802b0054052877f05d2006c26d86f90dee444c11d824105d619e449f8db70e690bae052877f05d60ae426385691ee108eeacb87490cf224fc11d8de0848302943bf82e90dee005426d91130df2006c1f8824100ae27cc7a54241814a09043bf82e90dee005426d91130b160bac04d82b9098e006c2ab92090b4e246c33c836b06f657546a5856906ce23745df8ee30af236f47c243b78ac6465c0c183b696c703840fd8d22802b02941f880148abf1b6c36c917d194500565f5877f014a0bac04e807d07720fa4680837f0e3a4f343cf84c70a6e14cc2af8c3f16c600547a24c3f956a30f461f89a3181534063988beb814a0fc46cb80a507ae1bdc37c801b0cf22faa658c29f25c12fae02b840297af30345f18c0f0e4e2fd25dbd1bf1575261e2e98c4c92fb261c2f58cb0914b095c779477f814a0fc4052801b0efe1b6436d86f7114a0df417848a589be1fec71b84df1dfe4e9471c46538ca62ac23f1ca4f1496295c52e8a5f259229523bfc0a50dee1be426f877f06fa0bc49d28f4a8eff029437b853306fa41f4178877f1b2e0f5c33382b909be1be49d286f7047a16542b48d7f1b2e131c33c836b06f6352c5df477f814a137c1be82f1274a1aec68d462b949a29843158a248ed7453c2f88c508ed31f8c68285df1a01199eada86bd273613f2332cbeb1569194e6188be7294230ba315d4a114bd09061f480a5814a1c94120460b8dee19946db4241814a3b0405283ed00360df41ed911f06f61da43b586790eb2131c37b8d971e2609047038d1728362f5a2d9cb75170e0af45c14439961e0ce457e44378fbe40ba079c0ed01e6295a201c77f0eae37821bbca4f14be29442408a628583112c1ea8e1c832f29645198a4d14c629843058a24814b065c1dc801b0a6e14cc37c86f706ee1b6436d84370f621ebc3cf8eeb06fa0dfc1b5871d0e6236dc8d9829b0abe02a42e284390352024c04c80a5114a374ca6c84032afa0b04333443989be58cc56d443786ee1b6c36c86f7032e006c77583fc86ef1bdc37c85330a6e065c00d8d971afe19e4aea86dd0e6a352c1be837b06fe0dac35d837707b23e54a6c84370b1210e40498099014a310c3249283163110e635d84df2c661ae42ca91ce886f006c2bc8437012602640528f1a886f3f3c8c0825b1a550dde6bf836b1b2e19e46a5837b0dba04a41be87350dee1be42998537032e0ee4263809f07fa350c26f86b906ee0e943aa85791c9e1314a6c8d1d0c5649b2052c1a9019602949484377813e445428e90df098a536400b8d1d1bde2eda0cbc3eb0a6e065c21b80e1085e10e41ea809f06ee1bdc6cb86530b65065e8b9844b0df21bdc9468d570456027c26f867915b61ad439a8d9712fa0f541be8f1d032d3d2e33c9116914b11447a592a5114915d62ba8b788ca70de421783d500aa393c15a801700324f0c5a0462ba50613846f78653002e18aa2d9cd970d9a0ac416285b2832f0b140cb5041a08214ba546ca231519338633c897d19c249e27e4d1c71f9133e630c861d0c3e33e295cc0570efd38be3ee90fa996732cc9074a7f80ae1c3a51ec0931c5d17be2f785ed14fd28e651d8a390bd628f2913c6eb2a21471ea0a8498856f0a6c15b4f1ba2fe184c6ae8d031e35443634a84de9e37284478d507d9dfe0bc27a2d02f217242cc8488f451f1615bc7714cb1930e174c6584b6da27e04da5b5c057222d2d6e87c938d1cf51f7e3ef932516b62db42ef8b6a97630a2c1a386f90dee2ec43f44b8997124042747ccf1205d3a3639f825921fd33c675581071e152ec615385aa8fc733c43f14b658c0650124aecbb116ca25724ddc9bb0b39242e107907f1dea41f483d890b1e75050e0a182809a1719c48884d03840e471a621c20f219e054c6214cf18ba617ac68145d98bca17642f88d0a9947113c65149998db226623efc7df19e135be26d8d6e9bef22246fb464591121912725c44b1d1d28761198a1c8cbb19749134d9d87ae3a326a5c2751c952bde00b910c952709cc57b47858f0a2a4a68dc2731b392e663c28b9899471fec6a542eda6f60bb24ccc2731a3509de13b8ca2860f0c1c4cc45ab84ee16aa4bec88912f9487e128921e9a6700cc6994197832e2e1295acf09260d065e5b88b8315361fcc0cb49bb846208e44dd4eb59dca07840ef8eb4a5570ccc952ce4f0466466a4efc9df0d7e4b5a828cbcd0a922f6a79ad42504724c02772cf3520a2077477252a384be28527e7d6331f9d01ee3ab823300f52ede2358bb68d3f1afc34f926ea5334174af28f96a52f2ab42a48abaa52b2f8c2a48bee8b33166411b44359af2038421a83629f9f460426f93551f9d2fae61f8beb294231026e0cdc11b914a460d180991a4549e641486f38de643ea935c0992497024c01447e18f9a1f828fac2572a0528067638a00a3d72cdc1d751c9a5120bc26a6ce9721f533c66a68cf0a38f071c0644fb5a1aa2d9c7da51a789ae4b9a00ecfc3201240847f5801d2051048e0919074a33f0044a42518b84ae50d2640c03719013b061f88ec092a340544a88f6ca2ff073c73d452b80de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c0814b078772040a511c01b08812646908898f813e040a46ec5110a1e3c3a3c3d1150b3e38bc9d146b98d72069c0218e012ac2477426394e300de028235cc2d12b224772354c12f052117762fd85530d5218e43ea94b48b671d8ca5b4459806244d21ffcb670a660d8218ec45105750c5e1bc908e85db015c15dc0552512005415d831706d60dec02a9289002a078c6ce83ff07de0bb48fc92e10dea1afc86a8b9685db0154944801508b2078c1bd831707fe0fbc760837f06d636741dc831d05da53642e7855d2ab21be435e86b929c61c2c00e448f802238f222cc3eb07d2029a18ec20f1d82367418e83ef29b2192446e431d80fa0ee4053941305d20c72201c6f713e50ffe6ce807d0772029ca0982e907e20fa4970831da31a0e9494b92951f3a3f0c8288d0510264c6c18e87b918210e9620694d106624c6c2aa433197922f8c2778a4c862f078c02a9289002a14e20f1c055251200540f182bb808234744c7899083c7015494480151b3a0ee437c86f70a6a3b040f183eb07de0aec89e921b1e950aee13186390f5e21fc6f7888300fa365c8d28f4f05822ccc72e82bb147e2dec5ba9439170d0b06a718e6a83c7015476086f903c644f490d8b2a83c714d402a9289002a504c6f780a707d20ba48af919f1d821bdc37c8d9d0772006c1bd836b0cf21ad40f187310f5e1e7c36c92ab1c72528c7dd8df5284e246a0f1c679282637bc053807d0036365ca0584031a9642640f182c1180e301451795c285833b7c8da8a2308be230c42081d9124a1034a7084051791078ea09919f003644bca71891b284e570c51782c10482076c0f18a328583010c0b4857b16a1090675c8f410a0e3cf202ac3b900360dec1b5837d06fe19e402a80cb01c234741608317002a135c9c586f7258234bc0268d7521e61cc4395857d142210649818d970dba167437c85331b5e533412086bb0806376c1eb8e9e862f0b0402a8d1d01c24d7c29c86f90d6a1bdc19882c10dee1ad437c837d07ae0bc44cc83168663533433c837f06f6006c19887250f5e1e7c36c900507fa460445843318cf20df46cb86dd1a961ae48fc8e0b29b20b1477142c180aa038400d921b0df21ad46cb9207227a3c4c9e640558cf20df400d82c107ae0fc402a801509ae1bdc17886f90d6a266468d87351b2e1afc35e848f0afa26ec201405585820df4178899905820df402a82f107ae1be435a86f7062f19e400d8d970dba14e46a595d50d7647e47e98ea91a590b0602a867906fe0df41b5837b05821cc43d787a70f3e083c19880150dee126411e800d1c16395c1628e8317062bf451f8b6f160e192476483171cf10cc616087a70e620df437b899915b60b1491791688583015433c837f06fa0dac1dc801b0662005426b8d7f0dee361c6cb86bb0d7e1af437c8f13047a1cd4247857d1b6a26ec67082c5058253643db433180aa0df433c836b06f61be435a833107da0e92198c6b50df219e402a837d06d60dec19883a58772365c36e85391a9604a435c91f9074a0b141b3d41b0b650cc61be836b06f60fac1ea94cd251a089c33c801b1b2e14e46a595d50f0e3ed41b340558a6e0df41b5837b00aa0fbc1eb83f105e2266414591730cf21be435a85351a361ae439a8d972b821afc094875722b60ffc6568a8b08b101561bd91730cf2006c37c86f700aa1c9436c87af1dd618e413183fc80ab14d435a86f906f645cc33c837f06fa0dac00d8d970dba352c78995d50d721cd48ad833100aa177471b4331a2e632b454586391b6a08ac1628ee706612e262428b888483103433d86cd0036365c8ed8cb517321f8c120824f05d62f6ca16918f18292f6e5ed923b18210bae3f1824112362fec17585d30bbe3142771d59116ed3b7e5288a4d14c210145124c6b888e110c6354e9f858a1eda74cd18104c6009c29a826326aa12fa741c6bf0d3e361a73bc087252d39ae2588edc9cbb479c57e4e578faa382c1998e4f046610721d2c3a5056138de1fe90c110223a6c74082d11d5a53645bb836121990ffe78283ff1a012e5e29c8b97253253ba5cbc5390a5e4a645cb45b38b662de270ec5530fbd381e84f90169bb708f41d28d2c9b7b36f499390da9b7b3cec77a81dd20fd35c628490889aaf587424a4d438aee1262695c01f06b24f0a68bcb23292e2c52682d1cd182534066118be5180a0c7c5574301a3aa3052046c47500b60232032c31700ca0c02385c5950d221c2c3ab4c8ba1aa410a61fc17b1bb52fae33a92232ae51dae3b58e6a8d1b1a3426144ff8c0e2ea211dce5d0475031664590768047149c06284ff00452f66b1291248beb11545eb45e98bea17a42f38b2696bb2f946028c23162e066c61245f598a217d4591470d818a13f21a3c28b068e560c639870c8b8739ac5ae876b185d13fe2e184fe977f0dc43c34ad7877e3022393cbf718362f9460e8727183d29be1b0905c81c7015c0714965a97a466c897493f9cee226c751444d8a1e113246ecb0f15fa2c5c5918b251ae22c42459c5bd22a522964528efd1e2a143c78848a5914a426c28890be914b1454289909685a353a446382d08eff3f6c83f904921763e2c85982fb8d620bea28dc51b125d1dee45988a48ac722cc2b1824f14dd1ace123877a8b173a0c81b90131dbe25947e2428d851a2e0a2b1c8b3114a2b5a2abcc331632) (ReplayFast.packedGroup 6 0x2bf404283c724ba2c541dc83c116222bf404f83e1045d08560048b2302ee2c9c3f7821b164a28cc1fc940d00fa03842a283f707ca2c5410a8b1087f3086c59283b907f21cdc87443f982e600245918177164e1fbc12986331262245c2c8849b163217ac1fc8a330a662c5c04383b9126620fc497895304362c944008009164605dc59387ef031e036438886cd082a2c3c4928b152c5a1b542119363162510566588f97178a1b5458a43f982e600245918177164e1fbc12986331262245c2c7853b04362c9449688011466186406c8b1b01de1cac58e86170a7a2c849a68b13088a4da441086e3036e2c3c31e95b523c5086e0048a33164605dc593821b163e05cc20a8afd08960f2c1fc8b1488971fbc129953e882b02141e6925c8437086c3aa8b1114660024591841529761b0c57e421b8436105658a83cb00122c8c5198177164e1fbc1298633078e15244988afd0676256c58786450829086e06c844b101208f43b78009164628cc10d83f915f9086e0048b2302ee2c9c3f782530c6624b448f8085079a52ec92e8b110436128488a85530a7611fa250c177164e00245918253163a507c1ea842308d111fe5909325236110e63b19448882b139c588421580122c8c48689a3126201f4454952482ef00245918a3302ee2c541e3821515f90f1e1e39268842b0854179439388a21c4436c86db0ff108560048b2302ee2c544868939118a24c44ad87f7146603644d383cb2b3211fc1c98b1f161e114470186d90db627cc7a982a304290fe67008b1882ef05dca8d8afc82ef05dc179c725164905de519800916461ffc22994bb16224e3c1ea8468801328cc20a84a10576002458780ed049e0fe40bb8b1f02e6021c179441580122c3c0bb8b1f02e62c5451984150a6e2c5c04392f310a620fc492441582ee2c7c1fc8dc7164a063c1dc84e917890fe60048b0f18062c5419d8a3285e74bcc90a8852801314dc1fc95bb162a11440c780d9082a0ee41e58bc5164a0a7c3a58803001208f479a83530d8e0c44a09837305e5105658b95bb162a28cc0bb8b1f010e094429a8b1b01de464a1fcca332b762c540bb8b1f02e62bf41e38537162e4bcc429883f127607fa132c1731cc505de0bb8b250e92200c06c8a330a6e2c5c0438535163610541fc82650c722c54114822b2b2e126cae08471107623e4924843888e30364492843986662c3a20aca3301b208f4438844b20be2c3c58a849b09e50fe629a89a701b214dc3a488030fb60fe4a90864d0cb21eac50b43f98fb61dbc2e78a330a6a2c6c0778b190e92200c06c853b0e1e16dc59084e30b5a248c47f851f093615e4a57417782ee0aee29b8b1682ef0364263817700ae201c51983f9162a397419d8b0f087203e407e80e105762c443aa90c125ce0a7c11e8789082a2a7441a42bb879628cc02b84c7031e0cdc42688a7106a4cac15d828b0202151221cca3301b208fc1998b11051622aa1fcca3302ee56eca448438842b1884adf417782ee28cc0e08b152b762c3c37181ff8a6a2c6a0bbca33010e093c0e08b1502ee2c4419b88532b7620fc8b28b0e82ef070458a8177051658a20bbc1c1162a05dc07695bb161d05de0e08b15049e021c088883b2b7622340bb41c1849e021c3fa83cb2b4a4d2a06cc19901b22c5c0e08b250dd21bac5198b1b161e07fc5438087049e43ac41e883b10a2245c47c8337294e492458894ab163d07fe3758b0f0dd22c6c51981c1164a036458b81990dbe1f740ff8b2307f22c7c39e849d0226537447e89031622245c44988430b2225cc10a828b21d639040448afc87f3098c37386e901b206643f287d70f9e1f740c092a72a7218e4a908f4f1382038415d8e99138615ec8a98b190cc2181a0ffc6eb161e1ba458d8a3303822c9406c8b1703321b7c3ee87f3268638b4498892d0112256c44688f915fa25cc92483f50516133458a8e4103fd070e07790eb101620ea08bc941163d03660cc87cf0fba269c08b86e50dce14dc59180d9164a2b0c8748b1d07720fe438a81c327062c5206cc6e90a6e2c8c58d8a3301de066412b8e3701b2043a0e1c5cf172217a2095c1c30725045e5438537022e070459241179646066437486eb163638bc58740d98332095c71b90eb005a03bc3f986190dbe26a44d293d525da24b4057888d11f2148c24d805b02562a1c4f18085162a2bf470080d91062227c406816d0bca0f1408b84708bcb2bf40cc86df16224bd44ab817792e62c3a095d3d51262245c057802d0fba26a44d292a71c7a2c7c58e873d025603640bb883082574f54496888d03321b7c3ee85e51bb62c540958549077e1bac57e8b11161e4b4c7204e3da7aa24e44628b191bb62c54b15898b15f938de41f893327a907064d381c09c5f28cc3f989e327aa38b458a892d00fa02144468afd1bda0fa49544ddb901246445938ddb23bd38061f4951b164e58b46edc7f30bd628cc12b91f3125e254c6ed8e010d9a1fcc4048f81150e38bc8f18b0e9c5f095c8f98933107e24b447c80ed051e0444286808725262c5c2998b1a9c031b347224ddb88464d8c2178b129b5f1fcc3f78c529b3b551c1d887090cd134b6358830299c32acc5548351154d2f6e5f492931791237646e93128d1730246028bcd17c651ec60640658d1601925cbc7cf2385237646e94f321292d46870810c9657)) (q (ReplayFast.packedGroup 6 0x110c5f14237846e107c17c823c825b09cc09683a718ca00a22bdc7f507920cf49d6457383be4e0a2a0c3c92ae9114641f9164859f4614a269204851308e43688d23008248d20eac4510db21b6c00d86f705123d4c1b086f923f24b8453783ff1f2e0a8c0ea8433059d14f67a9859a8a471aec3be44f3a216262c56542d585d2027a0c5c18b1fa5051616a814489d301bc26c80a0895b01b402080a2894f19c416c93ab1b3d128633893b527f911f6928833288e335ec206444b8b6a3792210c4cf0cda34cc3208488883735a487a4415979e0ce452943f98cae1afcade43e59e12352c2d5842087c7121474d43e1890e13f21efc52509bd0f4e85590ba8777043c43585628757021c52243938c3a186c673437985de027a1b7c037272e4ffa196c2b9013e08ba192c64900110c8e3fa9162863b010c0d7420d84120de410642f987563a92179c5f70bda31420a6c1a102990aee17b8102852b083c6de800883ff1ebc7a541cd89b644c208bc1990e21036606c86eb1c9d036606c8045063a291a06cc6eb0cfa0cb435f919513fe07346958a9513dd020e4ca8102810326b429c40098102020c58e82f9164614dc58b8b19022e3ccc08b8009150e28cc17c8b2301b22c9429a8b1b01de2c641a685cf04c6020447088e311d623e44a988430a3e148c92484e30f7a1f0c5878b212b761ff458a8b2704aa042c2868794822f0be45918009150e03645928535163614dc58b849b093a045a06ccb1900122a1c5198323163603bc0418b1d05f22c8c29b8b17100e098c040848501b207fc7998911093a2bf458f83f503024b9c58a866116221fd41df934b257e084e176883483ff03640048a8701062c7417c8b230a6e2c5c24283231636238c48781ff093a2c7c765935d0a76173c2b941ff91d6210c471895311c223e45198323163603bc17c8b230a6e2c5c040851f0a4649243de87c70f862c3cadd8b1504aa24ec088810b15fa143428581ff08aa11f43cc8b2683ff239c4af876081b3020c58e82f9164614dc58b848514660c8c58d80ef100e02044d3849b2b82134447088eb11f2210c28f924909c2138c5878b212b762c54238823300e6514432686591b2e285a041c009150e07fc1098e5d07de0364403808281b30364109883500122a1c0ff8e5d162a1cac5928a3306762c3c225954f131649449448b1706664afc04182a31e9d084e0418009150e28cc0ff8b1504aa020413183d30a6e201c29a8b27162e18e458c8b1b0b9e17ec07790eb164220ec3ba84e311f2247c2d6851f0a76126c24e8ecb163d07fe0048a87042607fc041800924ca2a1a0ffcafd03fe2c5c34e82f91646516c5908b19162e2bf40408009150e14d4add8b1b161e53142718d6d06a212745888b1f07be58620ffc009150e14dc2508b2281030024543807d0102553c17c8b2314662bf404482ba81070be4591408185f22c8c03e8a330a6e2c5c044808101062bf414a8b2705e628cc17c8b230a6e2c5c0448afd00fa0c940ff8b1100fa0be45918009150e14dc5198b1701122bf4131836f21a107fe58f8009150e28cc17c8b230a6e2c5c0448afd07ea2c5448981fe86df00241f78a86864b002454382f92a622c8a14ac009150e0be4591953105f22c8c0048a870a6e2c5c1318295164a14d49bb83fb1196015c8bd957b0e8e3ea214acb1d05f22c8c0048a870a6e2c5c58f861d07ea2c543f88a33088626a44d2873d06462c6c0778913093a2c4411f8b0f24921b8c19d88fd120623fc8ba891712b6224c3e4858d0ebe0c943b987710a821a6434d829486470be429a8b2285f3002454382f91f022c5217cc2f9162228cc12b8393164e264c49c88c51262256c48b862906de24dc2a488cd15fa0efc5898b250e560c8c3a483f9163d0dbe588836f09ce2c921b7c4531cba2c44593862901b21c4436683230e922c7c58c85eb094e2c4c39583f8864700249bb8a8685f300245438a3304ae0e4c59389931272231406c836f162a0be459283e70e960f8472e833b25962c3a17cc36f162a00245438a3304ae0e4c593899312722314496888d0c5258ac57e83e3077608fc587833b01da2334589841b27b20be41458322847f0f8c14f823f10ca220404b88288777002454383e3162a05fc5198423087e345c1a9833b082a0eba1b7c00906de2a1a1c9c009150e0eec1c9836f16290e4e1dd839315fa28cc4869269125a0f2448f83e516490eee1c98afd00122a1c5198b1123222c541dd92688943376c58c447f8db21b6c500439380122a1c1fa8b15072615241dc890d126620fc3fd8a3301b21c9459283bf162211f4587892500fa1bec6e782f488fb1c945928009150e0fd42258b148727002454383f5162a243449c88c5126222a43fd8a3304ae03644d3833b161e0e4c59286fb0db21b6c225924108460a243f08ec7163e2c4496d934106860a2c955428988a21fec11e862105120a8cadf444b877e19145884415853e2c3a1fccb1d0c8611f429d95e716410f960048a8723a203647c187230f061e0458e8b13164204d42e88979095a2c7a1f0cb1500122a1c5198b27119a2d8458943c787aa040a1e0c74b2595086e17686fa82ef0884929400984362c940048b1f0e9220040bb80d9134e1c446bf8d970cf2015c6f04215877243a2004c21b164a00245198b2302ee2c9c0c78173042a) (q (ReplayFast.packedGroup 6 0x19e0cc89790aea03d41e080f500ce2ac44bc857517ce279c8748749185604fc090828b01b20bba09fca55049e15d4add85350a6e301c6138c17077a03bc0439192824303d439290e90e6e019c5588a55049e30cc5f38171185e1fbc319893111520e741cf83bd0686301c69b881f0aad03d64bc857501ea19145f340f59862019c558897901ea019c558817118621cfc0908c0707961fd452a824f0a6e305c043948e8243019c55889790aea255c8b78be701eb2adc61740b387ae25e2039c71d0e5e19a2033c979027e0bdc4bc8575013a1904039806703aa24da033c57512f202444448073029a075c09f82ef0516387c04e807d07ea274c4eb8a55180e305c17c8be704aa03d429a89bd184e30ac30f80ef0e86127492281791232247441f88e711fe019c45688590216134428f839f0166048401c8815250903d64bc857501222224039814d027e190470f809707ea03d435f8ced132903d64bc809d0aea47e429c40738aea0b843208979012e04fc17780f5047208cc1518091111201cc1ae8db680e7015c2ba897905c2190404b813f05de0a8c04e80fd00e620a419582332abe0fd46038c17186600242158123087e0d6437e8d1a85c325e42ba813f0c820bbc15191fb05c23d3c59486410aea04fc4bc8e1f013a557c1fa8725182e581c95f42e192f2190404e857505c2075429c42e192f20fd4320813f0aea387c8fd88890d7e33b4b03809d2abe0ae44d28361257e0b824d2c575111225e432091fb0d7e33b409f8e1f012e02441fa8181132206944ca499180ae1544093464192f2025c04e809107ea15d444489e70c820a7c8f181db0d861fec8fc8991230e26524d1c05704b633924cacc072832581c6178c33285a52cc2118303001126462ba8305180e581c617941728590d768c3835c8c83495c2ba413f92f215d409f809d05ce4b8406c81db8d8614e209fc05712f20fd42ba86eb11120bd4145829f0546076c29b813f180e581c5f38c31185e19046198e0313e630ac9a093351219190652a897907ea301c12a8537185e514ca598c290c8200220edc9790aea0bd415181db13ce1c9433e8d7f06da28820edd2c512f215d417a829f05420fd44448a55180e581c60b84cb0f125704296836118da14d40d58e33185e0024083942d18fe108c0ed89d5230e397a4bccb3313222ccc40485750dd6086a4b9ca0d21d1246ea6680088aeb15d44b9891b2a3630ca4b9c91b12e615d4a448c2e92e715d43148791123653343bd85568ff3201c3fc476d8d261db24b4c7fb08ad257e02b928900a922de26388b586963c123c9d5611b560b0a216c0571a450c0e12d8a14858753ac16282c305ba0c0a161c42d29d60b1473982c3060510b6a7582c505b60c0e1be94e68003100433a87930d6210b445a88b721da21d418180010505250e9d1911523ad24ee5df843e910b19cc2828885113524de90d853890a7250c429430f80ae0c3a28dc0d10bda146c316457b8d3a15ea493c091012e2722491c92318de2ad2491cc7d15e51f663ec8a351519244e04880970051243e87c836e81170ae4045447988f204746cc408b95ba02240458a2c81ab041c06a40dd817a149406e8539124213ea481c401016a34b2166c4cf059a316247ec2550e7e15ea471c9dd07f923865478a36919b30ec1498bde915717b4004444f889e1d54243489fa0962dda449c65912d20ad224cc881052e428a13cd2870aee1264007801104f10bee33a82fa910342b42868f0d215a1414849938b215a142485c48658c6a1ea430b41eb8cea07aa429c66f25990dbe26d836e909b0df404144e9808e13a23bdc3e924bd13de07b84f68ac7158c314877a8d67093435946f3856a1964139864d0de60aba425c25923e9210e0078af6906322246a6480b8d2636d2244c6730911200e44492788fff1fec56d47fd819619aa3fcc2632a950c3e2a8830e87f319e41fc86dc8fcb361c00a47db801251ac51f47d9848e09241258a288f934b8429c47c79d6a3b9477781db1e711f0e2cf859d0d2213023dec25b1ba51e6633d8dde8f2b2ad46058c411b8e30f23bece7710251dd63ba87f30fea32523baccd10fee325a3b7ca3100820fec0514763980e2f442778c2e8bc70fa417a456582020bd2097d3930b6a197c1858565275e04ba1b7c52528150016267866f000907ae28680af2ae607ac357850d06de178c5f544218a261082002d167000a49ea38dc50508411c5605e801b0082484c32d89cd1b491c3e3418d5e8dab0104a2c46d18a4a4f4221dcba914e6316c6488c7508762492363c05b1aa24dca361c807106919c660a8bdf09de298a330cd971afe1b746a586bd1fa647e482041438d12050a32dca311a9e01a40358da4864b083c192464182b6583a31ec00f017a45fa31cc233045608222f4c01b0e35179689285ab2919177e8eb83b08bb7061c1d742ff88020bfa210c0330841125e02b84968ba702f46b745878b0e55ea246c7d90bb631420a4c1df0ae200f40a4884b0919174651885b780da0de2105c1b11a8a0a720fec25b0036026404981a303fa374a099c25b003638d4099926b2301071612d801b0416083c8c080b9038a010492545ad84b605641f991852b2a06c46a2930a8b33137432d458d8b1a2f1c2ef8bb48b1b174c49344438a1a446c057929c847b166411e42f9888e) (ReplayFast.packedGroup 6 0x8240e585b909ae14c4903935b19ed16e633f861b0c3a33242488a8b1bb244f227dc4950b9e4ab430d861d052e13ec12f820922ba072c2988cc91516167227dc297092a173c956867f0c36187430c84fb092233341ca8cca89f70a5c2e792ad041e12ae33f86050b3a565c2be843d27190abe38084950cfe38ec2c08cad2c6e135c006800f002612ac15785b90c46181429885ff09f5188e29e89151b4d18162998cf88b731e4490d89fe855f186c30e8619055e1ecca76921b1aba167468342af8c3e186c30e82af0e6a369c382853d1b9a368444242af8c3e186c30e8915055e221430642af922a17fc0e58da11cf633e43ea87d7230a1a5c5b383f107b60aba255d6370026004465684d70b0219fc30f86191be21a9c13c85b90bfe18145ad959704723574585852f186d125633f8d591abe125426b84ab0ad215f43118d151a6234d494584c88c4735cc70c81bf837e236c3118e308957356424a8d5909562b2c6c884d71256237c500492baba2390a255cacb09ae19fc6af8d411a3234c425588df10f224ac69048858a6233da24ac67f195a124424a8a8b002622146b981dd1c752216656867f0c3e186c30e8619168e2d345a48b4b13ee12ec14b8c2c8e0335643808e0909ae161a380c70121ce37fa380d0e71c1e12ac46f88791c1e36ec49583871b09132625581bf1a81017e380812500bd12a62648885095128060df95cf1c4106fe30f861d037d27fe30d86191896181462849f7a62a1f342ee49298c3a186467445f9815e187c30d850b125217e24f9c61f0c36187466c8cdb0aa6335a4ecc0671b8517e630d86190a1617e24ebc5071c4d274e2888e3a910b44a42554827899212aa40dc61f0c3230da3c7c53905fa18d43e847158c3e186429b8533186d189628280668c47206c2a544eb8a0a13aa2fac47b182111362268d7121290f4e1e990908ac3187c64d86190a6a327a21dc099012627dc4a5441b813e2c1a1a3c347148d104e4ec84bd0c4a07243c742cb801a005c51e42c5807a3e147c788851eb10a0e01d910f050508d612a958482fb14dc12d82c5059605f41f7823507e60f641f5841b0826069c30489d324360dec43f820721f2362c92c879329b2506c0908b7888370b140be81a3034e096c41382892615104e0be88070dee086a11ac04103e2188a0f7c8070df505f612d8235058a0b2c0be815704b606bc118843b1c6a104c0f780a322de275c29a932102fe17fc304856113a6106ca718c1b2c3e0e0c813924c8837066440388350706409c20d443b88260b2c0be82c503de096c0ab81af02f6006c014916f13ae14d4990817f0bfe18242e789d32436081438a80bb0c6a10ec4f98d970cf24ad439394e302464afc2fa8bd493e720d431d443b80ce538c60b4413859605f416281ef04b6055c0d7817b003600a420980bb23f5104e29a82cb0bfe26ac12d82c502fa055c0d7801b03de486c50286351652478a0f7c2cb058a096c0be8157035e05fc118800f012e010471a81ef0c6a44048fd8413071d07be16282cb02fa055c12d81af008214d42ff800f09f6025c8b789d7264205fc4e9807d29b2538c235843a82fb006c006801702fa07bc4a541578036055c0d089a293bb006c04b80911345274e16289d3109d25e60339590858b0b14165c25b05950b160ac81b107e60564afa81b112f2182490d837d07de43e4a2182c516ed25e60ac86092bc225e478247e9a1f21fa478249d9804e12fa4ebc1591379274e12d860905952736043824f126224cc428883f033a0884180431d8302096c4d1831d22ad272636d86d9242d270e86284de8af709542bd49c18f161e0427c49a9909646da0f5cf6920663b7481781eb20410be615182f884970024125824914a1269e1788d4905ed106e3d8893680af015c20d412f80ae04ba4d2c0571ac5266602b9054846f015c11b423d80ae08f20fec05703f904b602b812c8e2b015c38a465b80ae196a4cac0571599154602b85508513015c14441ff80ae07fa29ec0570a790b3e02b82ce87c3015c1f0440380ae100a4bcc0571d31015602b80548d1b015c34646a980ae1aa24abc05716c524de02b8f4a83df015c0f7491d80ae3e2248cc0571d49242602b8d248fff015c3ff48ff80ae3692456c0571f751b0602b86c089f3015c27c485980ae4812415c0571055207e02b89f28f5b015c3d6478d80ae1e3240ac0571c71049e02b81268fd3015c7d347e580ae3f323e8c0571d991eae02b8e7c8ebb015c4cc46fd80ae346a35ac0570f55009e02b80268d4b015c35a465380ae1fa22b0c0570ac1190602b87d08c4b015c3ae462380ae1a922bac0571211155e02b862489a3015c311448780ae121a24ec05713b10f0602b8f2686bb4be42a9955c83eb137408141ed80ae07b48dc81f5004d0cae0e482be8603093c93142f9ab6237da170c2e701b1078e19e8a6280c3094403041db82b20a720a6d29b06424af409fc0091b620c02090d00d1daa144c80140b395d6535c5c7406780ce25e41f8805700ce02cc0f186c2816725e4090828b0166019c1f786528243019c4bc8575024204fc3fd91e30e62005456591c8827f15d40908537185e06641978067027e30c44f386bf0fc904fe03380b317ce25e41f7837d287e2ac2090c57525c2019c17681da816702cc03340f5865e1fec3108a9d23c5)))) (q (q (ReplayFast.packedGroup 6 0x21c55f400b830a386410f81e900fa077c10c80a91bd636441178e31028a35cc1ba8dd50016354c02f40a983be364438381e9043200cc10f807d03be08bc0548e431c76133c2bc812f037e392433c93cd0eb2002c709886f0d0a43dc6a595d31b5902a610c81e91c86133c68f80a90a06143c71386d11c91087e10c81e903be390c6c882231c62087c12e4223844609761bf8d728447133c4cd85690ae204bc0df82ed1c9107a60ef8219044634e412e80a90082566c1748d9b1b8636440f49119069109760c28e18844737ac69c82191c86077c6c882d703d2356c47a41e98152061470c85d303d2389a10cce090cfe08620efc6810432088c03e837d0706390c6fc8dc31bd60e1c22a8d730362065410f81df155a38c471d8469231215e443241df899e19bc0ca857103be20e2111c37d01520e0c02581850c3e186470c8df91a72370c6f5806f09b61154050934f1a1e534429a8c08843f15bc8e08974843306140548e191c1207fe26b910a837f4e2489184ea830f136c0378a30830b06fc0c2818709363c1426488df10f220bc69c8e431ae6023c6cf8deb06fa36420dfc38706fe0aec0c2c185037e390c6b98827070e237c6c8887906fe36546f54185837e06140548e311c86209c25488d90ad215c4477812f03d3574c6a28dac825f02a471d812f1c4d06fe70481878cfe061405490c50afa38c20c2c0a90a7606149c5867f1c76439c8858d731abe131c2b681bf1a71061670480a9030a15bc2b58d73226638ea0c2c1850a96017c6b983751ba9061648388d7104e390a054c2af0152086470c81851ae615bc2548e42830b06140f481870c6e07fc7184219830e061429284ab03d107fe2da830b0d5107a60548d731ab20abc0ff8513030e14d40f480a9055e120c30f8cd713e616220ffce491c76061c37c920703d20abc6ac861b0c3a14440ee8b5516b207dc5ab41e9855e07a42b88e3a83d302a46b94187830e18646174187830e356430c8db8832736e46174187903602a430d821904461efc30c8193041e108c0c3849119d6019c0e5911d04122ba453e825d0ac211844618841060214cc65d41878152064c107861b0c3219e43d886dd15aa1af491581868327206c29981930c32186c625419383d2206c157860303261ebc33c86f90dd22dac176896e83d3276415785b91ab1061e67582af1ab2141c2888e2a815302a40c2c2af1ab2275c4ec40a983fe14d40ff8187015206141ba813906fe0e141648321257a579410f81e906ba0d3448793fa86bb26744698da709f907a60ff838505924af40f4421f8f8a187c10f82190f7e187467a8b5f19f610a464642c98c3e186c61a41e9830a02a424881ff06ba0dfc1c29177030e0dd430f83212bca0e4c89281e915da329459d8c7b077a37720f4c375070a579405481ff06420614248835d06fe45dc09c87c50c3e087c10c87bf05920f7c59f8ca9190607a2164c7c50c3e087c10c87bf15222bc416481e887bf07fc1c2818501521244190861f19be061405484910f8a187c10f921f16a50e4e3e2861f043e187467a8b5f194e2bbc90f8cfa86bb187c30e935d19b107fe0c280a90922187c30c8cdd030a02a4248852503fe24a430c92e718ed07fe29285290a4e06140548491125204e415784830c3207fc8d485c109ee28241ef83930e924534021835c87bf18642ab835d87be0d721c9c61919de08643df89e915d107fe292818501521244494813903fd0d767828cba83ff186c10c87bf0c32166c48a859d1d961f5411885c91a1227a457a41f78bba1f341ae4187830a02a4248861d0c3207dc6748807030d07de0c280a90922187c30d81f70a6a201c2ee8cda83ef006c2bf81850152124430f861b0c323374675852509ea1ccc29e40a9830a19e435e86f9015215fc38a801b03fe07dc29e82290a4a3c0a0ffc2af1ab2187430c818713a633a20c3cd590c3e187429a9207092902a635e86f90cf202a4383919d23520e142df802513c22052054c6f9030a02a429982af030a02a4293853503261af433c81870f621e7c01288148327187430c85bb1995061e0c280a90a4e1af433c86f9003624dc1bf897281531af433c80a90db906161c9853507261614157861d0c3206142dd8533199506161c985250a4e061c0c9858502720abc6ac82190f7e18640c289151d961f340ff8e490a262ba463b89e919dd0e4e09c8585032616f41c981870c3e08643df89151d962fa461c89e9156516f640d84ab91660bf431b8635004e14dc3e84429885207a20c3c1930b0a061c88a8393855e356430f861b0c3a33dc67c8cf519b217fc24284ab1981061e0c98585055e120c30d861d0a4a35ac2fc85bb030e0e4c2428cfc8b77187430c8ce9090a33fa0c3c4c7032614946b585bb09ea16f429485270b0a18dc31a85fd121227ac313818725de1fa22fcc1930a4a35ac30e86190a6614d466545b98a263922248c2af1ab2144c2888e4c855f38241578d590cfe131c24885810ad24e142c38d731a7238ec72185f9099a389c14b8e1881ab00b406a435d8f960d7227dc52500de1e3a255c61f0c3a14c424acb5f19b2034454042af9c121c0430f861b0c3a186433f8495055e173c27d85b9095633346628ccb140657ac0e58a190de2082425d91208957173c956820f09ae12aa2dcc495255a187c30d861d04be) (ReplayFast.packedGroup 6 0x136c29982c31a3a04cc2b582f107ae0054a6682b9134e478c37593b706d6037c015831505161c84000935303ae0ee426390cb04ba18ac8ed831121f608e46e2859f052215e43328df10b4a01fc7908f491e323d040318f3c80ff04f403f82c51ef501fe134827f10de43b449f807f071a11cc406856d1fae411483d90af0d620bfa2b6c505016a3f7a1c6d08911363f42188c4d703da0054390818909b6131c2939395062205143278da7227e15a4845838d102d15ae29384db09ae14dc0f685610586533400a957700020ff4aa482d107720d9a099d4cd002a55dc77f84c505e2195c1fe95492b7e536409942c389b614dc0c481ed299a0ee41ec83ef246a43541618ee70f6d15861be81ed8a66136c52391d703da02dc05d91fb274644941b982ba83db136c06f932f0205062629984db00360dfc523818903da23b20c4d1d7070e02dc05d91fb05ee06222abc14504b914f6400853c8a97200422b453d81521bea293c0a916d114468f486fa89eb1cc46bf41b9898e504cb1181b889a3287c4d7421998be086453b439387261592264c067180e2ac461886b907963fea25fc21f149912ae02f8670895306944c844958676318a23fc47308ea421221eca61149a087c52f443580020382216ca390bde4fb454244299b82181a200caaf18462f94a508c20876b2fdc93a8c2486374c5c0338edd1ed240cc59c90208617098c4f541499ffa3fcc8008fe31ff23c947f8850f0ce604940a4417782ee4c3217dd0911a3e3e2a159c29b05650be668f8f6e85c30ea434982b50032194a10cc0ed0469085e00d89e08267040c1dc82e08003086410b8001013e118417682ba800304cc38e843d0432096c0ac800107120be417d830b041610d217dc15904b610f494f90f31b8a0c6c8d58641133201044fc806d07690be621e81590002096c09987af21e646ac141c0410859000617687fb06d654d46bb815904b6063c0998731087a086410b917103ae0be45cb929f1b8a20ac597834d05f60a0c7b39007205a3fa40008fc0850710a41418f171ebe3d5c2008f5a88533cc48068fef1f8e10062b6840117f90a0e33a82831e463cec0008f1e8507047414142fb9ed640ac81b8fc520160bec7f642f982660f6410b825b243645c439881590b9e4e2c0f887a109a235dc6bc8df105120ee47738f93207d04ce21e921b05f2056410787af0f5238d40e3813308ad0be621e8217013e0be43d7820f06fe040a17cc72522e2085c10c916b2436027c70182e08433213410bd171243611843d7879f0f620be41c3820f21e6343c214873106564bfc960837306fa1cc439283870f621e7c3d387af09524df410b8199081a534410c878b0fe6538439b8761158a511a17cc2f908c219e43d8879f0f4e1ebc38e849521e6006c23f89e1043613aa24ac46105f219e400d837f09ea12ac25f42f9892a11843d887af219e0be426487dd21f6006c23087af0f6219e4107905b05f20dd41bf816309ea418c1d786bd054a310a27ac79f0f4e13ae17782f700da0ada264c71d08c21e7c3d3878b225a1ec43d7820f0cf2006c334868f06fe0bba17cc4610f621ebc107837508c219e43d8879f0f4e006ca9a869f05f23a5c3c542f98d7e19e43ee870305f2352a25fc79f0f4e1aac3c544ab8db23b1a254c01b08fd125624a84610f621ebc2548dc523f512a624a84610cf2006c5058830892f46ac8798dc513b91256230867925fe222ca9a87091a960a8c44c400b80164b42112c00b044912460058820891b002c43641c18382304210bc2171e4a3fcc7fe857117f9118680d801b0d55113638e872f0de1111e2238ac71ec1111e01f803b1e5110a61c189ec86bf05641af43df95f6411a1e9cf0509be168a1e2cf291e56141479843bd89ba0bda1c9c06f05e9082612d8209255a08cc4ee8c7286bf4ab412d81ad041208cc4ee435d80d64bba1a6d1fb29b10d2652f833d17050c2eac1817f0082255a170c2d10f6d0b3e0bf89a285930df417a42af85c2220a12ec0670b41094e1fb82f6845b19e4af942238d0e3e6a10fc7f3144a094c0b883c5043e088c498822d14c645c400491ef0e622962116c62f0b9e1cfc87f90d70baa29640048a5d0396198a111c21f0e7e0f140b887f310a222a44ad931f073a1d9403e828b0bc628fa10fca51043e2944498890c843f256c27342198eb218a41af41e983321fec10d41df801605e42238931125a245c41094690c8506fe3e184be828b11341e940c5839648ac2e686031a5102a600d80c501524a2496087231b2e1e3408140a985da03140a2809f015105160a284970153291c3ae80c523e21bdc33c8d1d0dba1aec05441459f0206fc06286f70d4a20040a281b10082566c4a081df0f2608b430580e11af205f4a6c825b0b5a0a2448c91f10e560e24456895d2852411a0efc0c510021db491841bf9a8a1afc37e8a46828b200487d909901f20b3a062c0c50e564b02062c0e1233235e468e93a705721bdc40081450096343c1c1837318da3894a2c80df06fa1c9439590e9230a34ec3a482f5115a36840df85330a6e136c6e683871bea2f543f1848d237a2f5c19d90a1018a214c7d941bf9a3a28c462a817d030b2e2c29c41459af2347437b812f008235145a09027002a1dba097c6f705e20bdc37e86bb0f5502a640082f710b2291a02fcc2514c6)) (q (ReplayFast.packedGroup 6 0x2ab202ed2c5116d007689284c50d22177a00cc019077234dc9be8019000200740b28da72bd200740b2808f0772106c1ba83c3070e0bdc9778537003244949e284c70002369c1c281530c8a34dcabb86fb262255243f584c90e420c343b5877f0402018a00ec41b0c8a023c00c83b91a6e000400e80bb084619541b880bd026e4d4c1d992ad0b9e0ee49a983b3030608e417b81ef0ac61bec3f582ef039a0ae4759872100c6131c73a94e30a723adc13f806729a214bc3b395c310de2c242558291190a06d4a70854d247e1bfc02e40638ac60ae40319317247250f4270863324fa4bac0624137817a02ec1b8865508360ee400e82ef054e0bdc322808f00320ae469b801b0002075c33c8d7f0a46450caea85690df24a243c583ad03be44fc09b9413098e018c2b58c850481077e1dc841b05ee0ae491593b1233e131c0c8d42700c504de0008d7f228619e436684230b9e07cc89f8609026e158c93e9239227612aa05ec3b90836007417b804101be0ee400e841b05ee174429b80bb03f2081417780191a6e000405e8641075a06440dcc6790dba1be489640bb88360ee400e82ef054a0bdc00c8d3700360e241aa8353074e02ec02085d1143614dc4ab81910cf22ec20c8c3bd0aad02ee1dc801d07120d5420d82ef07520d5c15382f70c8a023c00c82b91a6e006c10785cf01761384aea82910df607bc584836f0fd6158c91c825d1ad647cc498892d122e23e406288c924fa00ac023943d2b861d9ca3a847f1f3e39d409180cd081a538422a875b0322303499f8591023a129454440c59612003ca0996370a663e7c20694e10796535205dc20f0772106c00e838906a6191400c82b9000202ec937830d1b4e160418d40bb840e0ee400e838906aa106c17783a906ae0bdc0478019057234dc00d8d03119249f4023943d0636106c1dc82ef05ee191400c800122862d94744915b08ee06e200ec0190836006c00083b906e60e0c34082850786284405d93530ea61d3caea8d4b003a3e846ae8d0316da27f200ec00100321a0405d93530ea61d3c6a5801b2baa1f54aa4841b050a0e0c35083730c8a0ee469b80df1af203142b381df12ae0ebc32082e704be48e4584825d003a46ec6868e8b010e0654a1e8f2f0a660baa00ed2391612007483f8d0d29c1077e35080bb26a61d4c3a78d79003657543ea80c50ace032c3408d4b0d9a5524047800100321f345b583b908360dcc1e183830c8a34dc1d690f305ea04042e7860900fa14cc2b19239161236bc335801d05d603bc89d8c3a8177006c1dc841b000200641b983c3050a1a041c1808f07660ec44e790f31aba0a9c05e913f017618f40ef86b50df5077e34087cb100e183438f86f90d95023e047816380361c7c39989e0811f058c37386e50dd21bac20d81990fae1f3c3ee801b0772077c101808f03da278491593810d020bdc8aa83b70caa0c92101c1630dd6106c00c81990fae1f3c1dc8d37000213ac4918681050a4e341ef41ed8772006c20d80190fba1f3c3eb81990dd61b940b181df0dce1ba469b808f13c21a0433f82f70a562f644e890470f29077e1c38153070a0dd417782f709d626fc1d9912500da0c3482d93c5143600720b1c6e50dd21bac20d801903321f5c3e786df0fba0ee469b801b000207b40ef8201070e080c0b1837509d626fc1d9830d166e13848049239161236bc9768bfa83db1b9c37286e9003206643e787dd077234dc12f86090bfe157427c85372bc207b4a71863b28c9077e37386e50dd2106c00c8199077234dc00d81df0cd2023c9be41df83be0ee469b85630b9e1ba4375841b0032066434082f700fa11ca0efc019077234dc91c408f87721f748e5838b0ca21c24383897f1b3a47847f590311e5a4074814834f114622844168875011e23c47408ba51ed1006600d84bd0032197c1dc8cec803312f400d83b90032195c6764019897a006c1dc90e90e961d243ea8561015220043ac841b057234dc0eb8ced2baa1afc395801905de0bdc27581cd05424c4418a8a1f1c360dc40ef84c700c63a844b68eb71b2609ea0efd19f01422e8c694802b1e7e39d4a718c8504f6019c437856b21da0b0a00cc4bd0772006c67686bf2b2a1bdc2b080a908360ae469b80011f420e0c56582850b9e081c8fd856d05ce00642b28a152546131c29982450c1a077c7ce8b2d08d640c462c901083bf019ca688bbb240218b422a8bfb17c6303407781de8033173c00c809500de031429787270246538c22a868a8adb006c67686bf23f6173c17a8d3b27463bfc00c8f05018a1c9a2b5c2411d42342c4b645618772106c25e880100360e1c17785610dd60a8c95c8a0b143d158681382f6897b0ee471444739612216c0ec43c3854a176a0e1c173049e021c0e1438d8fbe365c76142bf80ce3fea13ac0670a91079611381e48187030c35f830d071a4632061c73105da000435f830d0f064634061801f002e003c6e492ff04ea10cca528e0d056e0afca6c87af0e4a3a4c3248df1078621ea1c6c0c31c450afe17686bf061a1e0c8c680c3057e0bba188c26102fe4f2217fc6f30f250b1698b8066858712141c641ed8f9e130425e8af9003215e48a48df083132d449ea413d8bd62f02099c4df0cfe270a03fc7f50469005600a80e080c7019c8ee401583da0dec29384d70a6e06240f68d790ac2) (q (ReplayFast.packedGroup 6 0x4b846c781e283371fec0cc86fb0db210d4000800903364b8407a8d8f0ea21a440f1d4370fb63ba20cdd0d505361e943c187a31f2e1f1cadc82ad0965035e01a801b033207b201ac0d70069056e215824a806b00d440094d903320fe437d40d7806a150c04f83db020500d6a6c80350ad2056c0cd8aad01ae304429b880702fa019c07095ad113e12145178ef881af056c0cd8aad182600d460a8a5116ea095c2f381e300121ddc5fa80d7068a0b745b087371351035ea2990ff01ae2f8a0f1c15b182a00d40cd8aad04b6304c0ac81e31b060d120f1ca5104ae2dd4a2990ff0b6650d45f187370d3a30340bf89db115e227a0cdc15b182600d460a87ed14a22dd4a6c818f049e0f340429105013e094c6068c1108ba4c342f389c7087243fc95091ed17c60884211869d0f8204e4004866b113e493c06591a70d9a386c1078067222a08ec22591fa82b700d42b494d9236a056c51f8b85170e09540cd81e3013e45ac54d81f9220a2dfc10182450691080e5c38629093e0d9c5b894c32a920154abb41e3947e09541018349090252dc5b98931125e256c4a984e716e22d8439b87d521fe552422a800903c61e6a101c56929b214dc403817d00ce03843ed95ad295a227a0cdc15b170e28fc01a856929b201f40cd8a9b04060d2429b880702fa019c07095ad1712227a101cb85147e0954a5b893112b6139c5b883d90205078e36693528337056c5c28035170e28fc12a818f079607e4408853706920d9c033945321fe2dc43e0954914821b34abb415b806a080c0f1833d0792056c512825103360b7c40885b30a6e0d220cdc33d040600d40f1815b04821cf452d91b5144a066c4128009013e066412983772a92530c3e5821a84a715a4a6c82458a6e201c03395ad07c6227a120c33d144a09441e4953b21fe25841a488b90a6e019c44f8811090a24420cdc33d144a094404f820307920ff41298a4702e21cfc145948f05be25ea0adc2030792078c01a815b04a6066c7468348833705f40cd800882b7080c1e4833d03c600d42b494d902b60d2429b880702fa091403395ad113e002452d848508561d54671907482b7080c1e4833d03c600d4314825906ee43fc06bc73716c100d612080d7006a0f2410140358482499c01a815b02fe035c1dc8161235e0d2422a819929b20aa48da801b04ca001c0044265947e05840d8807d049732cc03340d782b6090401a926704962e145c3826501ae0022132cb8704f62dfc51f825504c909ee0bf92c7222a4b9c13d8b80849700d40ad817f0482499c10181e3067a092c52d92c7222a4b9c52e827b8a76103c2a793030011092e122834904b250d2122c73d0a6e05f444f800904961a74998415b848246d401a834504a6056c122820303c60cf452d827b069214dc0be889f0012092c34e8a6684f709649ab424582b609041298345006a28fc5c28b8716fe09540bc8245001209960be943506910916a599477069222fc29b8535122e227ca4f8b7a82b70d14120803524ce056c0048245170e035ea5994770692230c29a87f911d2019c5bd80d7170109160f1833d048a51dc1a488c30a6a1fe4474806714ae035c52e425396e20cf4526415b82b6096cafb89a1081e4a9c1769352848b078ca59800902b6096c1324241806a499c6098c1516ea29443f6824102fa056c12d8c1104ae480c8f98931115209141a28be304a63034132caa31b1d094e19482c72681091612d815b1b0509065288b75182a00d493380090496090460885370a6a1fe4033889f1812303c068808901de1eec06b4241849600245288b75182a304c01a926729b2066486b892d123e090403e82df05b60224194889f181a14cc8ff80671812040c06b8c0f258e49842a9880b11c509060048c1518261fb45288b75006a090444f869d08f62f8c3bb8bf516c21cdc5c642418a66094a01ad267013e45ac01a8009049609046098c1516ea294455687ed010a091429b85331822094e0338f77181109165ba8a51010a304c3f694d9113e1a74883910917c630341228c11295629aa122c7550a6a4b1c43889c52af23a8a120c24b001245ac0fc8a3f14c62894a599477069222fc46185370a6a201c42888e900ce227c52b826501ae296c2ee8a5c83f300248b5833d170e119421585370a6a1f6c408921d16f500d68b5926703f2227c408824116ea28fc4db89b3170a2a6c8da8035135a0d2201ac1d7292a4a8499b816d02de00d46cc80cd00cd09060fc889f22d6499c101869d04822ab44d684391821090634e833d144a26b421c834883c7078c60a420394c20cf460941f98a6e027c10187cb04822e0c0fc81028483080c37c926702ca019c299809f29b2040c1be88c71d62220436b89ab069a180c1bd8dc48407027c0cc821b020507e61dc8b8716ea52cc0048b8515360ff4a199549283505ce1f8817283e719e433041738e4a07e40f9918505ee0bd41c392c505163c146028c25183a2abc12881730b52168ca968be517461d0c1ce88a7117651dc4b58009084e0cac5fb41f9900a0fdc234838304a507ce1fd88f283db272422041df85ee37a426f41d1857219748f182b10f25060e01c8033007e39420a9c2b91ac2027c1f68102826f1f1c00440c5827e0744a9e866906124a0205ecc3915660f2c60440bba91a0a9c2f2408f9f460bda031c255049e) (ReplayFast.packedGroup 6 0x1f41eb83e902be2ab409ac2ed0269057e98d943317c5054601a83d717de08f455d412f9112057c4fa8151025d094e9be8004848f44bc8ac424587e200d211ec03507d206641be82f10436201c3fd94d1220208ac11c823d0506386a11ecc11006a3d5420241e18dae1b2448441dd89ba046e33f938481cb1f74385852e81b3011402781b081af26ac9cf40c38f3e035a05dc13d205d02ae0688008805f212c3238b42800b165c0028e911abe41642cb80051d2200bc4aa8f7504e602ac37c86f71ff641bc01a867720c2136c34a81cd2b82100c05d81f28157165c0028e91005e255405582b9048d02d660b869d186102ae83890591eea02ac0028e91008251640f09064815741c482c802f1dda09144cb9609098e1abc832834b257d00be0178ffb05de00d2017c0051d22165c02280e50156036401786bf0df2030c4f7402f800a3a44055928920b2165c7fd8199008a03943c982711f4a3f2c693802f28b20384832806701be34740008a110d6e02d428180b713de365c032906d0df21aec83081fb047a136c4a2402f800a3a44055928920b2165c02280e50f263fec8378fa51dda214c830806f09b6159408d84fb005d046e77680051d22165c02280e520da07741af800881573fec838811b20b202ac1228066815700147488ffb008a51640554247806a3fea122c0051d22165c6af953283c3141415f411b800a2c0c74840ab8c4a4192017c94d00cd0016837802f000a091403e82bb0156133c32540ab9ff6066415d81031f4a09cc3889601203607bc52985a322b244bc2a2864505424edc14291b90da61002017c0ab20ca0014838807d1ff60aec017829720b210843968eec81570014838807d1ff60aec01784d70e364162017c00520e201f483084df07a202ac776400583c209147d2807d02063fec0cc82b9005e416426785970df2046c776854514a6001477f8533221a141c2f2866720c9046e0708d0f1a6e168c083c01509bd00be0f082451f4a01f42cb92c5159614dc26b85690df2040c8308de91ff6553c398847500b6019c4f78df30f321aec8968fcb20ca1cdc13680b5020e3bb41c38d7901c23cdc0eb9595005e36645d8811a820f041c52f8a2514c2102c53141e180fa0aea0eec1dd03c23cdc1c0904e848b0a2c03e8a468237046c81d41ff8e721dc43f6848d280502ae2cb81ff218a41842b4838718da016c79b8fcb005e09b468880e10156075c23c857d20d5062e0c5913083ef17ec0fb408b95ba022c1d58aa08483524c5ee41bf8a5a06fa11dc04104ed087e39e857a84270acc3c94203806a1eda0fcc6410746391a09ec58d176604f45e141ed95fe07a67a68bc70be22ef20ddd3850c9a4e420cdd1d70b2a250a0c8c5eb130d05ce7fd801901c104be2a88b40800f200437591e30e56066c32b912d0d761af435f916d0e920ffc19a95bd000e2b2c15784df02e5001e003880123c61bac395819b0cae45b435f95bd0c9e197c510822b2672006c0f682330d7602a40dd893b083e04fc15c912d0e921af41ff8335025e4c4409181e90f0a18540c841e980360e244ef8e7b0c2a242a0ddc8010435001e40086eb043620048f186eb0336195c327865f144203e411c86bf23f244b43a486bb066a02a400d8759000e006470d838303763dd4263906f20c23fec6408eec8377006440091e301521bac0dd91fb21321e248fc823901f21bbc0409597245e066c35d885903d241947fd90591dda141c03341e985aa05ca0cdc01b1002066a0ddc6eb1002478c00d86bf0337086c676413593ce1bac0f786450336019ca1d81348337289412a845308aa108c8f187eb13ce2af444386eb03de19148d691bb15522aec4ea90cb06860d640cd927d176e47cc49888a907320a2c19985a705e2012c70d419b932624c4454839905161f2209ac2bd157504669739115229204d408c88552181055e076811123fa4a4a0a9c42b11f503d60ab830281af1e9c3c54035806a035c0f1916e81af035c07a8b87006a20240cc821b1c1903d606b8035101206643c894cd01ea3bc206bc0d7006a20240cc80f5885e086cb1640d7806a246c0eb80e1006a054c7c080f501ae2af45128aab157653240dd87f303362acc07793431262256c033920f0c7e108c16f82db2c5a1e5c4e5419b9f2e14cc24d84d3155d035e07a80d70a6600d47c086b3013e075c0a988111b1e0a2c033819b01a236e42588a610c561fcc53583cd0d3a442424d948a8337396c16e82d31caa0df472840d781ea00d47c0809f01ae066c52f821f078e29320cdc0f501ae0f34042819b006a078e4048212833700d47c0809f1caa034403340d7806a3e04359809f02a629846008c39010a03bc08181bb088a0ee4a1580d681eb00d47c081532b7614d4a64819b01ea29820cdc247006a45bc1dc95bb1f0203d45258a4f14ae112407981bb0a6e204420a80d70d3a44ac6b68171299d03d6123803522de0ee4add8339010a2f4c5e580ef088a06ec06b817107aa2f2206bc4910a8d00d601a87fb29b2006c0cc86fb0db21b6c06b8ca305563b1c07a40d7806a1fec0cc86fb0db6019c36c843501ae536400d834503d2066c29995b90206027c50984dd09661e8c1e0847c8337035c01a81e9068a1fec0cc86fb00ce10d400094d90036227c0cd881f06c2078c8d282b509960034adb41e386c2))))) (q (q (q (ReplayFast.packedGroup 6 0x39c3fe82068153158c4098d0520a203b41dd883f126623049ea8db3182100ee00385a28023096c14280a9013a0004008817b035a081401a84c70f263da47ce90310076050a0d6cd83056a193434990e904c905ee12d8c3f1b0605f4105838901b61832054c37d2c1e2132008c1c5035a027400d801104b60a143de8a11082e360cafd837b02f6351450d80a9068a0012054d0e90e5202a43a241ad838a0dec0d84011813206c4008837b0389004612d80992bee06c40d6801104da173c01a83eb077257740be82ab2706311462780352b550aae6098c1123163032136c09904da06c2142c01b059509b61f783eb02fa00d41dc881283db0fbc01a83d907e60fac1dc817d040607b4136828514be29844b18a4c850b152462788fd17dd09b65288be30bea304a0f6c03504061a74682418f87121c244cc418583da0a12057c25904ae29c201ec7f7196d000e07082b106fa0ab4025945904da0e1ca0c80df000600647f98ff71f72400479b82af007a1adc28284888007012c06f80b70036347450880af056207bc37d837d04b615d400186590ca22a4c155916128da0612001d067050e35e4158957700965064aca801b1a3a037c05b82cf06c6063c05786fb299a00040eb82ad28b209b41c395ef070615a400183c5282e3cea001c003108a43b415f8fbd201e3f9c8018903202d0afe819803d0006211c467896720410ace1c18ff085630004293804b00361be48f88d971afe27bc68e80df225a284405b82b104b615d4167875685630df40a442af898e504c9d942ad84da02bc025803501c200046bc8d1d2832037c5a082ad02fa14dc36185350032504c6cb84c106fa1de426585a2855b012c06f80b70036038468e8a11015e50646bc8b4100ce000401a94590a4e0e1c065837d0ef21034a688cb5031a006412d89a30aea0b3c0b5847118ce0cec07693d5240630341568931125a1cf403e891711f2291c1a3858f2746365c29d8b8b2aee368454c42ad9b0219ac63340af815e09b68bc837d04da058e070814980320012057c0e100020e0c0cc86e50fae012c1c3868120ce0dcc10b837d02c61c1c1569459029237340be80ae8293125c00c8148855b000436e42ab802a251213ac27505ed0aa63e682e0806700cc16641bb89b206ea139c27307c90a266f382f6850b019caa1428380ce2e72010c021108509fe23a86c684f71e1c2ce42778846259213ac007204d09c6115828884db0a1c27940238d82008a132c8930e6909167da92e0847b1fbca27412f847208ac0978dd084770ee4595422f898e564424994f084370ee413a4211a4e21bea0efc08b1d01068604288d482e71d8c52a406b900e14dc9888599014e01ac8d78583172101560b992c50236439c02a4173a1ce137403381b10b522ac202ac1b100ce0bdc117821a804b4a24012802d80aa040a012c1df0342006c37c86f709ae4a2433d806712be0bdc5238acb00a613d439881e113de262c0128d97225a08440b9802c815f00647fd402d80ce2b644dd8757071616ac8108edd1d0240747e18feb205202bc016805b04da0d3c092881884234a244af82f70afa2b2a0efc1a109ae4a2402a81df020506869629289034219ec96282112512019c176822f0362086e2d48aa083c70df44d341e18e621e620cbc5250a7222cc17e86370c6a009c3e8416980ce40c20b2c58302d100966cb8d4a802700d417b86f9251200d4177806d004a19e4009856902c20594398898325de131c7808d970189004e0cc803500260bbc69d875d126d004e01a819900260e1c0cb882902aa0bb4177875d0df2001c49b41a185da0bda0cbc679033243ec199875d1be506361be800482cf059c4c041839ec239942678f6c82cf07843034049a7460f4a009c16703060ee40c68199006a010c0248013001e00340d083d7230e46e410d87fb100e065c2e187d31d1e04fc18b8610834309140c1418d83c6060e021804f05ee00d20afc18310fa39a40168ebe807f26548c34037807e3bec01b8f7c807f00fc4c6415183420d7201dd2c3007611b209ac6eb0dce1ba455c8d128023004400683ef07ae0632085c9cd268503e6176810b01f22af462783b90332580480d8c1318a604d415e8066826b0ee401a81992036314cb008c13296600246d791e314c2095c90c89d521960d0c1ac83d706fa2fc40b88719184649f403382f10bd60a2c99491f2821703e42118c4f006a0ee41f4942d182503e601a83b9062a06641f483d706fa086c2b187eb01f2108c09a810b157650b4556413597de50b45f1410b806a0ae4202879d18220cfc0af94a12812225207cc199006a086c3fd83d707d203e4880828b02162fbc55d8c1104760c7c0a88f54821700d41eb80f922020a2c0cc821b0ff60fa41dc8135021608eca508be3296600240a8c36b219504d601a819904361fec1f48aad026a2afa07cc199006a086c3fd87cb07d20f5c1dc823d02a203e425f423d84660a2c50e841f23b608ee085823b17de2ffc608423ba9422f8c5f084272865042e9148c5081f3066401a821b0ff60df41eb82f100fa054407c8bf326362afa07cc151006a0df4178807d01f208e411580e70332086c3fd87cb07d2158c1eb823d0476512498d893317c620fc2158427021600245f080cb080d08ee3e591ad2376101c11d90ca847b054401a837d05e2) (ReplayFast.packedGroup 6 0x36e07680ef18b901be92890fa809f01bc299804f00de0bb48eb84db148d013e037801b096e013c36c8072809f0bb44b78d7f228601bc25a80db02c201bc6bf82ed0df219e4af484db131e291c8968df305ee066c02781551005036e03782ed01ca01bc26d806f1afe12d425b801b0cf20b74291821701b6135c176806f02da291c08386f9040e1e2c8fd819a81b705b4176810300de036c4b7853701c2184c17b962d026e1a849be40db80de12e425b82ed02da006c963855301ca036c33c82dd0dba1af473d8231046609ec52340db9afe14dc00d82ed09d2162433c95d50c0637cc291855b22fe036c022838881cb136c0d8406f82da0bb4072810311062cacabf848f008605744b7806f0cf234f48ff838902de4b1c06d92610d22352a0b7c16d01ca0bb40818b2b02ba01bc89b957f00860a744de80350c260c92037c2ed01ca040c762806f00361e7c3f2415d85da03940b7810281cb0bb4072815d0dd205c4a4687551b9e06e20b8d13102e1039600d80e50d2a44c4ae08fd30dd21afc40f95e881cb0bb417781ab258a0bd41c986571e9e502c35e86bb0db205c44b7816d0006076c762806f008a19f400d86f90a5a1e2c072917f0c262dac1c38588835705c417682f51d8a0bbc33e839300361f8448e86f914fe19a425d85390d6a36a20b8c2ed05ea05be03784c31d8a1ffc6cb416d85da05b40b7817105ea44c426b8efe82e31be426d93911d760ac20b7c16d084600b403784db039a1664053840f10fe44dc99087931f023e4429a846b050505b6176816f02da136c081416f8df21bdc0b787ad056905be176816f07060bda0b7c75100361d3420195e90d7e0bb44b787551fb216543ea806f09b606fc7e982ef07263f941fa831d087d05b601686f700360bb403780a72b3621fc0c08f81008606bc0f28dd104b61ffc1b891251916463433c8d971275050e7fa8fff1afa3fca07ec731245d03c62db9456807705b40b7881c802700d419785a300260bb41f783f10d8603e2009c32f0b4619140098725249a0012009c32f0b461bac01d81ef0c8a30146128d970fe203f412f80f10846109c5fb81c9060e0bdc009826d261503c619785a30c8a2f940be8aaf02e22e8c12f8a530a6a30640778c0504aa1bac0f78c6b08be22fc46188a9044a06dc07881431c9e0a2c680934111a630720a1c2b908620c1c829904d00263dcc2508f3a81fb001c5ae403b865e168c32286eb00763014529912f1842002461287f101fa019c65982bd00fa2e8c29c945f0cc20bd207ec711048d00ee01d835b039210c419785a30c8a30145298c21184a1fc412c80670bd608f449888a901fa365c18382f7002601f40a18a1e81fb2f942d186eb106a1c448658539249a308c1a181c525c100ee01d832f0b46006c033853925c20a8407e8c05184230945fb8f97084e0d8415e81ab003100ee19785a30c8a00ec123d24d048d00ee01d832f9c8a0bb469b877b00123914176916f2a36294c1da8c208047008c386432b898e065c782432985164b846304321a3ca301a18fce71185d0c5e5fa9237181d0c3e70e85c2861b2204a3c430b86fa0b42092c88121790166092805886130d644fe42ff8dd607ba170c6ed0a7108260ac820885bf37bc29c94130df22e4216ec7311be50b6e53480d116622cf20a7c01b029e00fc2268da285ab02145bc4201840a08041c442d38276555a167ce051361096612a825914bd0b368c38dd085970bb400242c783320c9a161c5370c250afe35f830e856b44b4af442b180de1a32142c09d05090abe0ac927681eb024c04c80f4855b0564afb40c78a72201c6568b90817f02fc063852e816b02d45bc42aba19210fa142c159119509b60708d1d02fa28c2135c9e319a509965f48ad71871090e513840919662b22110c5430206024ca26832f24a21bca105d147027d07a68b58202826f083c09b41e78bee38120ded2251e0d051e96e930c82770434000810d0b9e04ec7a881e8827b096c6c1413b827617ac5c18867021904ee08689ad021a173c09e81cb0cc62e9c09d81bd1492051c5e341bd954a2e9c1e5872b1709051e12b87f70c6624e44628035228904ee4248423006a434a087c37b0641043601a87db01c23b72075d17b06da0c2a074c10d00122e0c01a85cf01d22dd47d59383084a501c5b990fd0e4a0d12074c10d00122e0c12680350b9e28fc074860116f21f6c5be814701d6043c9a2821d01da2dec2088b6f0dea1fcc7258b850e8e090cb0040eb849a216a074c00917062e1c86b8933107e24bc42e893111521fbc51f810d136e00d45bc87db25fa079c783821d044203ac07680e921e22dcc03e8411085e1404af2813916e20d0c0de8a9b032a04ec1cd83970e8209aa0dec3eb0361043651f810d0c1d051e0a0919115350436309800917061f6c070810d0fe61c8c5c2410d97062de42b48b81037a09344d989b7006a173c31891f3126224b44998917123e20fc087810d268a088407580ed01d243c45bd8b6f0dea082c2708b6704ca09b408e880d108a14cc5bb9255028d09b624d89b50b6254043e08b730b262dfc25d8621103e165485b426596f214142c08ef8841709348f9892f11ee24b448f81bd0c621e442eb85af0a2e1464356811d0ce620744a786ce838b0a2c1cc41ad85720bfa0a5c159029505ee0be8c108287)) (q (ReplayFast.packedGroup 6 0x284445889570a7227c4a0c8271031614ba078c01b00424372016cca1005900ae06180f1000600849a980f1008a504c70a8a07233e169c035807d024e00ac22b8101130220241d24127804203c4022806b1c2a467c2d3807d08ae20240b940f1814e008415c82ef0ba203c4093834b0635049e09880a705721744078812729c6019c2e880f1004200ac46e4131804201ac56841278042004c03d8d8c805700849a9957700d6030c22b87fb1012049c00c8617005604a6211937d137e04fa093c0210cb604047539537032e4afc009402b80d6029c010845710121fec3f589f101864d4c00d807d0032184c12192cb239600ac1538733227e1c7c23b82e10cd1040696280f081fb08245c5894a81f7010c25440c380d600842a540758042478cabb84ea80d7008440380c300d6478c29b92c50df603c417782631b5201d414c81ae818714dc8b78807004200149a986fb21d214ac0cc80c281ef025c1318091024d03963fa87b9127a03b462e40d994e632e46488c5b21ca1b8c27840c991aa32f2061d4e300f502ee6088a5f127a30da052cc1314c2313c2778bdc8143301c6188541185d023e06892b280f749341dc803900f600845e792d523c501ee6028a5300f64934a1e83b90026385c047807d124a20fc499890d1841023e0bf927f22f644bca5294bc80f750f401c924d14a601ec11f8bce80f70ee49268021287a05f4009802901da4d4c0f792330dbe0a2c19388911082044403e80ea80df3ec4187902e809f056409e4039aade2dda01bc021110d00b67698ff30072050a014c24904aa2cf2010c02100521ba40618029009e008429980fd000210d40168035058100b601486d90db6006c76387d50df2013c01680211f0214cc07e8001086a0bb40ea84eb01b20b041e9800901221574116814f1b7900b6014801b05da283c36c86db000a00b47638e0d26f900b601080290dd2030a015c101148d00a601086e9009e378c29780fb01ee006c17682cd05da263c6f182ed00421ba4027852f01f614cc2b28de30df20bb401086e9009e14bc1159151047208cc5b38533003635fc6cb95e9057e19e40f982730a46001400c80e1220604fc77a900900ce02ac0b74025814a254435189471292234443c848b05023d82010c2ed005201bc01080250052220c17386790df21bdc01682ed006e006c001888305ce01141768373011e0e0c03d802b19da094a015c0031f420e1c17686bf025204dc09f937d00561cac29b85c320fd023e5d086bf211901ee173804f00360bb436c92170abe094a01bcb91277d00863d780250052000c01682ed004200dc037c3832c5900de4418679008a0b9c6f995e90d7a0b2c00c800300360bb41c18373025247ac09f802b0a6e01bc395937c8057004c80440298cf21be437b802505da00dc35a87d500523514070940f03f650a40f880b7046e0802014c0370cf20094944802d009e0bb4014898f065a0de413a80e500da1ebc03d80130a7202840b6916f005651940a1407b8cf20bb44c783790f5e1bdc37c86b50faa0a6c036801b013614dc03780050032184c2bc917e80df052430b4029806e1ebc010c01b004a3e0401086f70cf21be435a87d5251200b4af48d7f1b2e37cc35e8029002605b460b4029809e006c1768099012614dc50286170ab6184c1ca8029039e1e146e880c8804319e4176800102b205f414e95e91be6374429c86bd004210ea01bc025006e1be404f8b91006a14e404c809300de1af436a8def132a57a43d8832480df027c7c080350cf24a2437b801b00de1b6490b843525061d7421a8001006a1bdc027801b05da1e4c2af87db171e3b4a037c6f9013e2e4401a86790dee006c6cb8ec300de1e4c05d406f9b2e37cc04f82ed00de48c201bc025251201ec04780e5006e509c03340e585da0bbc37c86f70d7a56e499195e90f02373c2754037804a0bb413a82ef00f6023c29b809b013a01b415c8679251200b4027801b2506039401b875d071903961768d3704b9023e04e82ed02c501ee012807b04da14e203dc025005a004c17682ef2512057201bc03701c900b62638025009e0bb437b86f925124afc33c802d0a7245bc13686372b8605c435a87d5009e538c033803505da4afc00d80ab145e11540918e110f6a10fc36e816f012e02444938c3f16822a7c88184ea805b4a2402794e300ce131c16f92890a7209b4a134025809e0bb401284c7011e00b2012c2ed02060584012867b05da0bdc0018acb00a61cc40f086dd02aa1be4896807b1da63fdc28586e11ff901ee00d867b05da0bdc56587311b2e148c9628df303c2262c27a8de900a6000c012804f00322ebc6a182c313762e6403d813082ab19ec17682f7258a2b2c39886dd1be6365c0f0898b09ea37a4029800305ea013c00d81551a861be44dd912d0eae0014152801922fe0b0a0aac2ed000a006c33d82ed05ee2b2c3988d970a4613d4962853703c2262c6f48003004a120c366815500120bcc0cd932d0ef6089c11585cb09a233c43f1419b8d662c2428d923882c3013c0b084df002505be584916d17750586016816102de305a0b8c17d003105be176853922de0bdc00196390dee291c00d816d0db2485c90d8dcf000a0b6c76e416d8dba1af42354161809e137a0aecc1725061af437e40e581ca40d20aac2090031039680f8d7d2025) (q (ReplayFast.packedGroup 6 0x1cf46b240bf91e600d201ec03511e600d404e8013033230fc0d080211f021c4407e86c300220404abb935329a24a9c017803d000a18cc49688f90392048c22a813f18922f345b0819f083e044c05f826483933e0401081990e221b0ca688101007a002403e842319c6092c63341c5813a01120d9c24d0492297a017c647109606cc0174131ac1e027409841c185de011417a4181900200840c086fa837f00844d741bb8042288a0dccab105aa29520dbcf81013d06ce12a8a3a835f004c1f781ab87ae03e421e8555010e0e9207bc2f9202d006e00d80f68343006c4894073803601ca01fc01b007d067e00d89268337006c2e34197803632aa0c6c01b20ad062e00d91408303006c561417f80361c5a0bbc01b142d05ce00d8a1082e3006c8a6416f803612720b6c6e92c01058e74a908105b23de20b0d1f7189d057676d85151619051e2ec876882873bdc2e540c5804207ba022c04522be00aa052c07d18ce02946c04045808a12bc1c3838306fa0314804934f03ca004407e814306e609da0a1c70f29c503161c1837d269e0e1c0f28e150036004c01a802101220a1c008957726a637f407e8c69024604fc0628309083904e6010871082470774091412b80f603f4a714111849e021408881d918722f745f88e6710750446127808501b607645f7828d224e20f2087c02108c104363fd8533138103ae988822e81930084abb82128117359c12e40398ac6341440992970efa036c0e04029807211bc045803900f6032429a8c93173629b4569808501de004c0148111107622343c9801300420a2c6f682ff18ad03261ec80ea807301ec08680c90a863e0401c410d819201ec11d40c98116301423380c881cb039461040dba89224cc41f8146819301ec06d80c907aa2caa072c01314a62abc61188110fe605da06dcf810193022c64a8b3d0192036c41f89330a861dd476740db81162cf406d807d01923254536801319220344435821d01ca1dd4208813907b206c406440e58a4e0f9c76940db94da004c06d40c981162cf4536807b1736004c56980850192036e7838c908193022c5698b3d192a20fc49990d7289232647c38c96811701ec009845301b603941dc812b02c21f640458bad14ee2b8c042815d107e230423183db0ee9022e229812b02c21f6407283b900f6004c29a8a53011605b4064883f118236cc0b140c98026032447090eb168d032600981431e0d022e07283db14a614d40b0812b01ca0ee403d801301162d3c4708322811701ec07283b902c214d4529808b0042043c095801302de17840868ae119860684667408b8026022c0648cb882df0084072816108a601ec0878a5302561f641dc801301a205bc1678425172a1cc45678c87010a2a5c0cf416f900e0084219821082c30f64072412b81ca0f6406d8c2101ca0ee403d80130a6a486c0b0816f02561fd40b88811269505c60b0853501de30620b7c3db01c905b6009808b19721b1465f416387b604aa0b0d21b14f61fc407283b9002628ac12884631176223429a8a75100e01ec52180130042478c3c9839114c905760098b4d1e0e32ea0a1c013011e2b7c0428baa81cb050c03d84530eb203920aac151029104ae229807b007204aa0a1c0db028601ec59541438a86050a075c06b01d5050e0bf814319a105460bf8d3e8287098c03581b28257004c5c28a7919aa2b943628cc681cb00e400240db88a601ec00980db0e960854009854881b700e42a4407b81b603c40a1845300f6063206dc1510f2203c40a1845300f6004c5298c2304aa36cc46180db01ca468400481e7182d0396009817d2419036e0788c230286114c03d801314a609546d988bb111a230c49a87f100422abca248c21100e14d48f18c19182e2f3c06d80e5025613b406580ab00fa307c145825f039617fc1068a4682a303c40a1845300f600840a888070a6a478c0aa84b101b7004c5298c2301b601fa0aad21b18490546078814308a601ec009815101c200042a48cd282a300840a180f102aa0fbc4b4801302a233520aac0f10286114c03d82b90042004c8008f5d05ee3b4c529827d002202aa0a8c26b15cd053e00982188287050c602402984ae093c0148c9502fa2b4a0a1d489101204f60108456826f00849a94131870e0aea093cbad1736452c5828faa81f7006c0a880fa81fb0fd4762810101fa01ac29c852500d6004407081bb004201f41b0931702e50406010901a81fb01ac29c8525012e0244008806b003603f430b8613039e49843ea924681fb046c03580970122004407e806700360084abb8e93086d03f6008802101c225da008c0f1002234dc07e802b000a04041a282ef00060e0c0ed40a584ae029419893d5077e24cc2288bcc8203013c01540fd81e2004469b806b0292056412d809d1b060d143c9820280eb095c95b90ea802305240088e1504b6056407e930b1a6e01ac00d802100fa30fc0d78dd11b06052c0c085cf2262437400283451b02319c489807504ae18b43e7892d123e14e47cb852f09ee029419884e1077e0c5a008c25b02b203f40368d3700d6006c010809d013200d418187bd002237446c184230b9e223c37996371bca181c18f40fd84b6056403680fd013a35146e88d830de503f66a2804100d6040410284ad04b6056400d81af031614e44f880fc82030104a2c806d0036) (ReplayFast.packedGroup 6 0x234a0980978a2253c2046c00d002e3e62032c17504fd016e5ef92931875014608f87b9187606ec61c404b8fe246d41fd8abe807701ec0cc801b02c204e40d54031822e060400384dd15960bc433f8fc8801700c400580e100a20dec947804b0572008429b810705d2026c04e86d50a4e506400a81cf04b900c600580cb0096014429b81cc8017002c025805107720fa403385371bf5002e786804b0a66008400586d70249002e046804b00a20ae406785130016136c26b8e9d1faa00c4ab9803b1efd00c6056804b09ae136c74e81d710ee20dc06a90148017033c28a90b9019e144c005803080770b9480a83411f5d00c624c90868017033c28988810096131c02883b9057211d403284dd06fa09e485a8e3f1f1a3ab47ee871304d200c4ab9805b0d6202b443788771bae116440680b10076041407f811d0015019615c8fd509be1ac405682e91f5e019480a408d811a002404b806700a20ae401090391dc24094357960906fa3db204bc04b0a6e14cc02883b909c2309c617809725262f440df80370641025e47c892d21ae043c619408d811a0084092408d809614cc02886d7011a06fc37591fb135656e401b823306ca4a0409f9080811b012c29984e10a6e02347868009036603440c98a4b14ae1fdc2f691392525023602585330dae138429b8051011a0fa4517408d809614cc7688ee10332056c0b087eb14a22f346048c1106324bb2025c16900f6023402580cf11020a5ca7880510123066409c8161018a06ba025c08d00f625e404680cf00f6014401088810122012c19588a480970dec1bf804b01ba3c12048c0cf1102023403d88b505e10236067807b00a2008409b808d0a7204f40b687eb05d24b841dc903100ce22042928529012e011c9c2864f01a602440c589a481a7011c241807d2826158c0b884d511d6239c42b89330c662b049168a83092a32ba04bc06707de424ca3a850f0cb642e2046c17b20610146028809705ea05a40678881011a0d2c0ea40cf804242f2046c0971726014601090bd02a205a40e88f0d03c202ac0ee84c7012e0ae424c8515001228944c280d3019e3ab400290b9011a065408a8f4700a205920f0c14903bb05440dad0e72c1d0546299809702d20084523828b036a34dc0e888a520e60c340ee85370b9e138436b801b02a249fc142890504ca360411c8423052647ec7d58bcc836b025c523828b0a6605a401080e1114a41cc186853709c20784055819314ae06d4055800900360fd41498a2f1496054c01b8a6283c303840f0801b1dc1078607081dd82d2008418688a520e6025c0da41c1817a48e49be862d053e24b4a378240836b291c26f91d9036a07049d181bf26f9025e0b480210022025c26e81dc812f00ac04b90d90056006c008816903b700840ed41dda8ea484c09241dba0724054440851324263b820ecc53300220024035807d00ce29546178c2721d620fc499944921ae30c43928c3283ab137c0e9cf0500f5074600180e100220bda0e7c8812072429c7f090b121c63eda0e6c3b900423c3485e80e106f634bc440928f00ce37ea0e5c06b05ed0726a71940b2b21071e1a5869506de0a5c73681c58a4a476400e837305ed07064cf91151a8e0a420accc2f1866295493a8bf882973e045954141804240ca089c807026103d60ac814b0c7203d41574109890e17a207cc6df058d023e00485f30fb20ee40a080f90ff6056c047886308b5023e00481410be62944517873b10be2184428883f011e042460480870a66301207cc009028217cc1dc80f9145e305439d897110be21846088851107e201c0ad8a51011e042460480870a62301207cc0090be61f641dc80f90e76217445e845f08b6044c8da40f980120ee405589b914c503d607c80f4836b001c69d41a7a8325042047c249011d008e3608022828f051c3f340af900202ba0d2c0211c8905de010817682db00840b6419f8cfe074a0c7c01b0aa905f63ee82a882f70084361417982b238d20b0c0212c01056e0108834829f4b54098414d80421bea098c02123c5048e0109576822f008432e40fd8846053207dc0132ab103e60d381fc817f006c07c40af8042074202cc0450ba1013e1f7837d077205f41688202807b07b40be83ef006a00f42e78f810772556201ec04f07e605647c0803d06f622c40e381cb041e10d40be80af006a01640bd897d205d02be29c8313048901660ac8f81007a0dec10780cb077205f401a854903da1dd40a7403d86f627b200dc03507de00d41fa8123022600f408b8035017e07140cc847d0542494487d80fb00260a2c322801b004201645f88c4f18a602bc9a980fd0022264c953800923a624c462381610eee44ec91f8917115205e492186430e861c4c3b9839f094609ba02cc035007a19140cc925121f602fc23e82a1022e03ec091801b0042044c03e828b062a0ae465a935301fa00449538009000a36046338ecf1262245c454895b02621d6c0ad83bf067e303460a889524ea05e432181b500b20e7a0adcc6717e6056c5f141318ebe4d645f6401b838a49440be826300360c1421f818e824700dc01e4117826200d2089c199027100f60cc8035007a098c130825b0042045c20694d10012406c9a98cb5017e02740e281a501fa004c0e092a70516001476781c91262048c1c488a9027e312422a834316c2)))) (q (q (ReplayFast.packedGroup 6 0x381c0c180492ae6181c43b8b3911a2403c9ef8e7e806300e401582f105160bdc1dc80011b9600740af81310fd6001c01b81bf0226002c01085330062181c4c084e101ae1b5c2e791fb01ce01446098c1114a22f8c60a825725fa514c0048603207d014612c938308c6297c4f28c4f17de02ec61b88bf118608d406688a91202430c9a080650a3d00c62998039005600040038037037e044c60380310dae47ec11c8c2f1866022c0a98008806300040df8113180e14cc263803900560bdc1dc801d02be008439081310fd600dc15c8c2714aa30bc07b8c3301de08d40a9803108863d92018cd1f00623b5a01cc02b05ee00040038113017d00ae015809d003a000400381bf0226008412e803905d202fc2149098807300040df8007029e094a015c001022600ac17487c880632ce4807402b803a0184015402380364df200ec001003a053c00381bf04a600740da92c502360bda00ec001000e00dc0df8113026e048c01083b9003a0a5c26b807b06c2008c05f8051006200f401c4051857207aa018c6131f6208c46384023913a00761be80230002001c08980bf0039008e00086eb142613741f79456803b0074a78807a803b002c0a0866d00020c5415c84c70a6600c400e80231ca500c676c8f632ae621bc43990ed101e4f6c6c48fbf0dae4062011c66d05724f5c4a48879003a367c75e401d8d0e0142000c0310282008c000803100b6002c00e868700a6078c76c405380161a1c15c81e300964064172850d16723d8a00ec05500a6131c011801d00620ae4810850d16724b147b4405580623b72029c00b000200c476e8051857219b4351894910f255cc1be8f6880971a24111402380020df400e805b00620a5ca78807b0a660bc400081230046053414d949b1a25008e00e805b00620a5ca78807b0a661fec01140498a6614940e9402389c200041dc803100b6012c178828b119a008c0b08b350511008e8288dfb0526302444b8c36803b000402d81e303a9003e2e1922b028d000602d82f7001e0754565805500a60004018804b02460084873857d2c6e06c42d490230b8a1cc4419801900c5003e007853300b60bd417b93a300f20dcc00e400f80b60bdc018807b258a5642000c05b05ee0bd4000805d00f5000602d82f705ea012c09b81230a66017c01180010ff60f8414d800f002e030415b805104ce04b400e81090091014602d82f500461fec09181370a660f8400b82b705ee071c4c5804995960752011c05b05ee0144024898b00be012c028802f0046200429984e100b60bd40188021010e01540028edd206614540e04087811a016c04382f4811b016c17b80510092008c400805f0a660bd401893a301ae262c0ea8581033e4d349be813f05650146299805b05ee0bd4018915d02aa4e8c06b805100320e0c0bc405180424004769805100aa2b2c28a86031ff9008e02d82f505ee048c299814d1a26005c15b8023010f07140ea40238a660534689800f026e008c27c8683159605dcb1b855880bf14cc02d82f705ea04dc091880922a2058423482291a26005c83c82b6809314cc36b84c70062016c02580211596185c2e1858a806303c4025805b034a00c41be83ef07ae0bc4145840d29a2063c043843c8063069402d82f5006200840ea804900be57040e282c480bf07540108525058900c602f8031033204040d2806700b604dc091808d0036063c1be800500322c2409480ab1dea0e0472c408d811a016c1eb82f6811b017c01881a500b6012c00d840d29a2063c9be843d000a0df4178828b010f528464e8be280c7173c0ae8edb0a1641a2018d3a70061017e02d8b93009600ea02dc04b00be016c26e806280b7016c078805f0096008404383e90a7d021e02d808700be012c0108011001206cc7cf81d91561016e043853301e2017c03e804b004206640d2818f00ce0404a68840d262e512498d84e1125a23e402d8bdb07ae004400280090482256405e408780be012c031c02b0076017c01583b900f603c4025853902da00e202fc3ef00be0274030c01b0255017e09b83ef21d2027400d83f5009604dc00280a5247a161c65683710529014615c80212a6e00b2025c53700f603143738535100e056c0e4809b100e056c29b807b0a6a0084962808d03960ee406380f3009601445318c3b1866017c55f824f060202b40ab883f182a138c4608c4d01fa116a028c53700f614d439880ea809714d404d8537258a03cc0e580c7100e056c03d80c50dbe002c0258a57144a2954028948914a101464c289890772112415c82510fe20fc42318a61117e230c45d86990d3607fc4288901111a49242908327099a1394030882310d1012e3c88535013614dc9628021011a03cc0e580c70772201c0ad807b018a1b7c091800b2912018c0288087155a012c08f8463099a51f2043c3b901e6014403180870386055c08f8c0d09c2271460380fd27ea07dc0478c0a80a33024559808700a102b629b92c503960f7429a809b01e60ee4403815b00f60314180883d1076214444680f905160bc49828edd109e2f9c89e80aa8137201c0ad853700f614d404d80ad258a072c1dc80c717a6292c55380ef010e0c0408f883d179a21441fb83dd17ba0cdc5e440ad900e056c29b807b018a1b9c29a81c88137043c5ef408d8a6e14d4063880702b601ec0628021255e) (q (ReplayFast.packedGroup 6 0x400c801b0a6e003400e8011012600fc00286d701e2007c3c981350132063417e802305ae0094013880906220e3a013c3452206082c7bc402580025394644817d0219008e00d8001003a004401a81da803f000c000813b01d21f6c785401d802201f40048067003214dc36b84e1000230bc5bc8a55184e06cc0ab90eb17a220fc0df82211182301cb158c30803700044c740198a72000400c800d001636fa00cc135018900566178c0714aa01d4613400f818a14e2006c37d0002020a005c00d000a00040538f81001e003403580c3001600040538015182201f400d8c1314a228bc0c44015801a030c005806b001e0004053807d003200741e4801b002900763fb806b005e01f400d800914c217b40de4019801a030c0358001189e0f245c1400f801a030c035800b001e010c0228001014e019c00c801d0296301c0119497003d008e21183cf2acd006600c800b00120034061806b001e010c00080a71e6e008c7c08c068047019c0118cef19762ed453e821f19d1008e2b99496803300340028019001a030c00080a725ce007200fccef07922ed200ec0010039006600680050002029c005800f008600346e881e50032195c9c8857504c2030c0358009171e530c2278158803300340618001014e00643268695032e001400ecf81171d0066006806b0002029c005800f008637440f2800900ce4e442ba8261180e00645da815300e62ee200cc001014e002c0078043001a37440f293910aea0984061806b00ce0282006cec10002029c7c0800d0016006401783b900fa007460380670a7200046778cbb176a29f4009869d0fea03b419482e2803b00040538f81001a086c603401380ce33bc3dc8a7c801b002c007804700060004010800d006a181a006c01d0026006429c8001014e068c0d48f810772002c0078047001a000c010852900520b4c0b381ac803b002c00780470002029c43f801b1ade538a00cc0010a6a201c005800f008e003443f80030042031409886e71a2600d406481c909fd002e000800a802b2e143ed8a3f03122e0a007c001014601b424785a7006a029c7c080692afe01f4001802121b2003c403806b0a6a2e44a7189a5116600a430380d8801f1e4c7c08001027a1feca7181268017029c01e80108007000c01580030002015ca0740038032000c007837b0a4e002c0838015086a0004010837d07fa0e2c0148f051cde468c00e85350a5a149400f8023024a3abc6cf84cf10de47147d6402380f21a548988e0b288623fc7d8401f8042051200ec00107fa0df429c95c1003a201c1b483531602097c49080811ea20464209401da182431a007c00b020e0054000806703bd002e001837b26be14cc070801d00320df400a8d1d003e002c01181630a7a000c0118d11017235d468e8d2f000200d41bd8563009a0ee421a80cb07fa0e840cf938b0832323c0cd91bb17f6003ca0b92b3010a20f44288e8b245a064462240238002149c0f4401f8002149c3c981e8803b201c29b913d24b50066070800306f64a3a00ac0031f02013c070400f94c6293c2138a508017000491340078002040a001c0e11e860522000c01d00020044003400180060054000800b24b601ec00780912b2100560008015001e002c099400f80020dec1dc800b0a4e10d4091802100fa0104174931101c24a3c0118537013a51642b1800f02d608e488081a723b609740ce863b10a2056ca6889310fd618ca007c0010082255c00080410046516429b84c700164c44010843502460ae4007814505f5002e005838700320dfc17b401980160dfc018400b8032009c2b4801f001600940d08001030e009403d8d1129c5009600080b9016e504c4d2802a8017000c000800b0572131c00a84dd088e00c4174804b0049007e00f8019281e0002013c0010a4e06940bd8019008210d40918021004e14cc26e809500ce00e4070837b02e651640a180bf034e0bac8414039803200c6000802b80220382013c0190002009c00d8058804f0064011c0011aaa000402081a3035200f407140198032008c0bd802700762e4a013c023000200640268137002a000c07080270aee07ec2cd801b03f2037a013c001003201340019459002a131c011806700160ae40108027005600c425384a11cc100c68778f8e80574294284909c804f428475584a71f15000e00180008047000400c80231726000c1de402380020384011801906f643cc6b38f511b8a4a3c00083b90a4e032c6ba91fb0151008e0008019009a15dc00e860903e207ec011807b258a02044f894f105e214b40138d5708ee4edc0b74023800200740fd804d026e00542cd837d01be0fbc0fc401d81c2000200cc0190072041c00040198002041c0bd803b000f000400182f6800300c41be80190002001c0df814f0046001200cc0310056007400080210092131c29980510dae42641728b450002012429980510dae426414f803105ca47ec0388239135600ac00e8007006e1bac0df8113026e048c010805300aa49fc00c40559302185c097812905560482029c36d13f501460248533005600740008007006e06fc08981370042181c0ea8051053e0a8c77f805313f6460c156807700dd014e018805105ca0012028c03100560b22024c02b003a00e6ac8807a806300e4015801d0002044c00582b9004200c403d8539173e) (ReplayFast.packedGroup 4 0x29840858abc803b007434e8a3e803b00d49a1810b12622a6c47289108033001429a8001006a3e0400c80a116f100660028533007a00247c0800d0a6a000401a83b90016000c00d80192152064c627869d1e1900665288c13145e0224a69400d800a14cc29a83b90002003200bc0050a6a0ee42998001002e00366108c1701ca003401e88aa802f0014299852500163c12006c3b9000203947c080fa800b00140018001006a003429b801700323e0400e801f0b9e17b407a8008803b0fcc1dc8a5f186e313c60880ef00fe1ee400e80aa803f0fcc1dc93831812294460980ef04ae1fcc8f9828f126602ac41f90eb003b01f4027401b806a007200cc005001a14dc00b8001006a0ee400c801b003b04ecaa2401b800a006c1ed80ae8037003429b80190ac6000401a8005077207a46828813252e021406d8c3711aa304200cc00d0a6e001400080350772138408783ed07aa06fc21e801902222e0c5bd8b6f1b5e31e200cc03519c22a6a00bc001006a0ee46178a5504ae005c55881b901b600541f68c30802f000401a83b91f0237ea006c017001a306200bc0010032005c29c8807001600d40108096803314e440384fd026e1b02006c001006a13845bb802917ca0d445e781130a710016000801903ea001c00d80030002008400e80351302))) (q (ReplayFast.packedGroup 3 0x14dc00383b91cda003c0df8037030900461858006801f00040108035000a000c30395910012137c299851d000e15e42bf837b064900260028001175200a43c9920b1f6a003a003c007000a000c010800b09ba4c5c000809f001604dc8748093001a14cc26d84dd002201ac03e800300ce301c00980090ff6040401b9571019202cc016401399ba29f46778bb501de0f2400940098012019c0a9801717720f24679401780124e0ca59842d00ea337a006c001036d00160028533000200340058102801b00143748139002e120c0028535077214cc0058001001a0064408810f1d5a0074627869d1705007601a8daf003a) (q (ReplayFast.packedGroup 2 0x2429b82d116f2000401a8007077200140018021003604ec81194cd01d10026007813702461e2c37480c70dca1b9c0008035000a000c01088111d0e39fc7298e850a1a002405a817f045d003e0108001006a00140018607001e40c48088e8100663e72007c0110042000401a80050006181cac8800909be) (ReplayFast.packedGroup 1 0x12002c003800109ba14cc29b800d00fa0ee40028003004200d43038014801300244038809000e0ee4000801104050026003800106fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34430 : (runProg 6 (evenMask 217) (s34430,get4 s34430 0) p34430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h44 h72 h86 h88 h90 h102 h104 h108 h116 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34430 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u120 Z3295 120) 127),(R Z7510 u88 88),(R u1 Z4 1)⟩,⟨Z715,Z4550,Z715,Z715⟩,⟨Z1452,(R (R Z5361 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2380,Z6540,Z2380,Z2380⟩⟩,⟨⟨Z148,Z3506,(R (R (R Z7724 u44 44) u108 108) u116 116),Z148⟩,⟨(R Z888 u26 26),(R Z4877 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨Z356,Z3686,Z356,Z356⟩,⟨(R Z1046 u22 22),Z5061,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1923,Z5843,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3978 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1331 90),(R (R Z5203 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u122 Z2179 122),Z6190,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3153 127),Z7255,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3327,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z735 15),Z4718,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1499,(R (R Z5378 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6591 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R Z189 u72 72),Z3559,(R (R Z7787 u44 44) u108 108),(R Z189 u72 72)⟩,⟨Z949,(R Z4928 u102 102),Z949,Z949⟩,⟨Z1772,(R Z5723 u102 102),Z1772,Z1772⟩,⟨(R Z2669 u56 56),(R (R Z6851 u44 44) u108 108),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u1 Z423 1),Z3735,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1145,(R (R Z5083 u22 22) u86 86),Z1145,Z1145⟩,⟨(R Z2001 u40 40),(R Z5975 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 Z3002 122),(R (R Z7077 u44 44) u108 108),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z593,Z4078,Z593,Z593⟩,⟨Z1369,Z5261,Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z6302,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3209 122),(R (R Z7317 u88 88) u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,Z7593,(R u65 Z62 65)⟩,⟨(R u79 Z755 79),(R Z4773 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1553,(R (R Z5401 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2514 49),(R (R (R Z6678 u44 44) u108 108) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z974,Z4962,Z974,Z974⟩,⟨Z1814,Z5762,Z1814,Z1814⟩,⟨(R u113 Z2738 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z472,Z3774,Z472,Z472⟩,⟨(R (R Z1205 u22 22) u56 56),Z5141,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2087,(R Z6019 u116 116),Z2087,Z2087⟩,⟨(R u63 Z3036 63),(R (R Z7147 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4262 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1402,Z5303,Z1402,Z1402⟩,⟨Z2339,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z7405 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,(R (R Z7655 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u79 Z790 79),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1630,(R Z5477 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2535 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3652,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z990,Z5016,Z990,Z990⟩,⟨Z1871,(R Z5797 u102 102),Z1871,Z1871⟩,⟨(R u63 Z2823 63),(R (R Z6956 u88 88) u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u90 Z501 90),Z3863,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1280,Z5173,Z1280,Z1280⟩,⟨Z2131,Z6110,Z2131,Z2131⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z7205 u88 88),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨Z691,(R (R Z4290 u22 22) u86 86),Z691,Z691⟩,⟨Z1427,(R (R Z5340 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2357,Z6456,Z2357,Z2357⟩,⟨(R u127 Z3259 127),(R Z7486 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u120 Z3299 120) 127),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u1 Z12 1)⟩,⟨Z719,(R Z4606 u102 102),Z719,Z719⟩,⟨Z1464,(R (R Z5365 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2387,(R (R Z6551 u44 44) u108 108),Z2387,Z2387⟩⟩,⟨⟨Z160,Z3521,(R (R Z7743 u44 44) u108 108),Z160⟩,⟨(R Z913 u86 86),Z4908,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1735,Z5667,Z1735,Z1735⟩,⟨(R u49 Z2598 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z374,Z3703,Z374,Z374⟩,⟨Z1069,Z5066,Z1069,Z1069⟩,⟨Z1932,Z5864,Z1932,Z1932⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7022 u44 44) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z3987 u22 22) u72 72) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1335 90),Z5211,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2184 u108 108),Z6202,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7278 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z743 79),(R Z4740 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1510,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1510,Z1510⟩,⟨Z2454,(R (R Z6612 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R Z193 u72 72),Z3575,(R (R Z7803 u44 44) u108 108),(R Z193 u72 72)⟩,⟨Z960,(R (R Z4939 u22 22) u86 86),Z960,Z960⟩,⟨Z1783,Z5731,Z1783,Z1783⟩,⟨(R Z2673 u56 56),Z6870,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3742,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1155,Z5090,Z1155,Z1155⟩,⟨(R u104 Z2007 104),Z5986,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z7085 u88 88),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z608,(R (R Z4127 u22 22) u86 86),Z608,Z608⟩,⟨Z1382,(R Z5268 u102 102),Z1382,Z1382⟩,⟨Z2313,Z6318,Z2313,Z2313⟩,⟨(R u122 Z3215 122),Z7345,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R (R Z7623 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u15 Z760 15),(R Z4783 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5407 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2522 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z244,Z3632,Z244,Z244⟩,⟨Z978,Z4987,Z978,Z978⟩,⟨Z1821,Z5774,Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z6928,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3800,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨Z2104,Z6042,Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4270 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1412,(R (R Z5314 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2344,Z6410,Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7412,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z7665,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4828 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1654 u88 88),(R Z5589 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2540 113),Z6754,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3658,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1004,(R Z5025 u102 102),Z1004,Z1004⟩,⟨Z1891,(R Z5803 u102 102),Z1891,Z1891⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6973,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z507,Z3873,Z507,Z507⟩,⟨(R u90 Z1317 90),Z5179,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2136,Z6130,Z2136,Z2136⟩,⟨(R u122 Z3101 122),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z696,(R (R Z4300 u22 22) u86 86),Z696,Z696⟩,⟨(R u90 Z1431 90),(R (R Z5344 u22 22) u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2361,(R (R Z6474 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u127 Z3263 127),(R Z7495 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z21 65)⟩,⟨Z723,(R Z4620 u102 102),Z723,Z723⟩,⟨Z1470,(R (R Z5369 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2397,Z6562,Z2397,Z2397⟩⟩,⟨⟨Z175,Z3542,(R (R Z7759 u44 44) u108 108),Z175⟩,⟨Z934,Z4913,Z934,Z934⟩,⟨(R Z1759 u102 102),(R Z5708 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z378 u40 40),Z3710,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1074 u86 86),(R (R Z5075 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1942,Z5954,Z1942,Z1942⟩,⟨(R u113 Z2956 113),(R Z7031 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z568,(R Z4018 u72 72),Z568,Z568⟩,⟨Z1351,Z5245,Z1351,Z1351⟩,⟨(R Z2214 u44 44),(R (R Z6215 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R Z7290 u116 116),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u1 Z38 1)⟩,⟨(R u79 Z747 79),(R Z4749 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1532 90),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2478 u40 40),(R (R Z6655 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3589,(R Z7815 u116 116),(R u1 Z211 1)⟩,⟨Z965,(R (R (R Z4943 u22 22) u86 86) u102 102),Z965,Z965⟩,⟨Z1789,Z5746,Z1789,Z1789⟩,⟨(R u49 Z2707 49),(R Z6881 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3760,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1179 u88 88),Z5117,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u104 Z2061 104),Z5995,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z7093 u88 88),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R Z615 u108 108),Z4186,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1389,(R Z5278 u102 102),Z1389,Z1389⟩,⟨Z2318,(R Z6338 u116 116),Z2318,Z2318⟩,⟨(R u122 Z3221 122),(R Z7374 u116 116),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,Z7639,(R u65 Z70 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4788 u22 22) u72 72) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5414 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6714,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z262,Z3639,Z262,Z262⟩,⟨Z982,Z5001,Z982,Z982⟩,⟨(R (R Z1840 u40 40) u44 44),Z5784,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2776 u22 22) u56 56),(R Z6943 u116 116),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨Z489,Z3817,Z489,Z489⟩,⟨(R Z1260 u26 26),Z5156,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2109,Z6066,Z2109,Z2109⟩,⟨(R u127 Z3061 127),Z7180,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4276 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1416 u26 26),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2349,Z6428,Z2349,Z2349⟩,⟨(R u127 Z3251 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R (R Z7680 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4857 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1659,Z5604,Z1659,Z1659⟩,⟨(R u49 Z2545 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3666,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5035,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1896,(R Z5813 u102 102),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R Z6979 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3879,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R (R Z5195 u22 22) u86 86),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2154,(R (R Z6150 u44 44) u108 108),Z2154,Z2154⟩,⟨(R u63 Z3125 63),(R (R Z7222 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z706,(R (R Z4312 u22 22) u86 86),Z706,Z706⟩,⟨(R u90 Z1435 90),(R (R Z5350 u22 22) u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2365,Z6486,Z2365,Z2365⟩,⟨(R u63 Z3268 63),(R Z7501 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R Z7531 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),Z4660,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1494,(R (R Z5374 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6583 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z182,Z3547,Z7764,Z182⟩,⟨Z939,Z4920,Z939,Z939⟩,⟨(R Z1763 u102 102),Z5716,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2655,Z6840,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z411 1),Z3721,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1133,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1133,Z1133⟩,⟨(R Z1948 u40 40),Z5963,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R Z7048 u44 44) u108 108),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4048 u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1363,Z5257,Z1363,Z1363⟩,⟨Z2235,(R (R Z6274 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3201,(R Z7309 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R (R Z7564 u88 88) u116 116),(R u1 Z42 1)⟩,⟨(R u79 Z751 79),(R (R Z4759 u72 72) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u90 Z1539 90),(R (R Z5395 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2503 u108 108),(R (R Z6674 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u65 Z225 65),Z3613,(R (R (R Z7843 u44 44) u108 108) u116 116),(R u65 Z225 65)⟩,⟨Z970,(R (R Z4947 u22 22) u86 86),Z970,Z970⟩,⟨Z1800,(R Z5753 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z459,Z3764,Z459,Z459⟩,⟨Z1188,Z5128,Z1188,Z1188⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z6011 u44 44) u108 108),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u63 Z3019 63),Z7114,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4192 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1394,(R Z5284 u102 102),Z1394,Z1394⟩,⟨Z2328,(R Z6362 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3232 63),(R Z7399 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3443,(R (R Z7647 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4792 u22 22) u72 72) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1624,Z5463,Z1624,Z1624⟩,⟨(R u113 Z2531 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3645,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z986,Z5010,Z986,Z986⟩,⟨Z1848,(R Z5790 u102 102),Z1848,Z1848⟩,⟨(R u120 Z2781 120),(R Z6950 u88 88),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u90 Z497 90),Z3858,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1267 90),(R Z5160 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2115,(R (R Z6083 u44 44) u108 108),Z2115,Z2115⟩,⟨Z3071,(R (R Z7197 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z677,(R (R (R Z4280 u22 22) u86 86) u102 102),Z677,Z677⟩,⟨(R u90 Z1423 90),(R (R Z5322 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2353,(R Z6438 u116 116),Z2353,Z2353⟩,⟨(R u127 Z3255 127),(R (R Z7474 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R (R Z7700 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z864,(R Z4866 u72 72),Z864,Z864⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5623 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6789,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u79 Z343 79),Z3680,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1023,Z5052,Z1023,Z1023⟩,⟨(R Z1918 u102 102),Z5824,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z6996 u44 44) u108 108),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u15 Z531 15),Z3883,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1326 90),(R (R (R Z5199 u22 22) u86 86) u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u122 Z2168 122),(R Z6158 u116 116),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3136 63),(R (R Z7243 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z711,Z4466,Z711,Z711⟩,⟨Z1439,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1439,Z1439⟩,⟨Z2370,(R (R Z6515 u44 44) u108 108),Z2370,Z2370⟩,⟨(R u127 Z3291 127),(R Z7506 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3296 127),(R Z7512 u88 88),(R u1 Z5 1)⟩,⟨Z716,Z4574,Z716,Z716⟩,⟨Z1453,(R (R Z5362 u22 22) u86 86),Z1453,Z1453⟩,⟨Z2381,Z6548,Z2381,Z2381⟩⟩,⟨⟨Z154,Z3510,(R (R Z7725 u44 44) u108 108),Z154⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4890 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1712,Z5655,Z1712,Z1712⟩,⟨(R u113 Z2577 113),(R Z6802 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z359,Z3688,Z359,Z359⟩,⟨(R Z1048 u22 22),Z5062,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1929,Z5846,Z1929,Z1929⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z7011 u44 44) u108 108),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3982 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u122 (R u90 Z1332 90) 122),(R (R Z5204 u22 22) u86 86),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2180,Z6194,Z2180,Z2180⟩,⟨(R u127 Z3154 127),(R (R Z7260 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3328,(R Z7542 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z739 15),(R Z4733 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1500,(R (R Z5380 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6608,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z190 u72 72),Z3560,(R (R (R Z7788 u44 44) u108 108) u116 116),(R Z190 u72 72)⟩,⟨Z950,Z4935,Z950,Z950⟩,⟨Z1773,(R Z5724 u102 102),Z1773,Z1773⟩,⟨(R Z2670 u56 56),(R (R Z6858 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3738,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1150,(R (R Z5084 u22 22) u86 86),Z1150,Z1150⟩,⟨(R Z2002 u40 40),(R Z5976 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z3003 122),(R Z7082 u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z599,Z4114,Z599,Z599⟩,⟨Z1375,Z5264,Z1375,Z1375⟩,⟨Z2241,Z6310,Z2241,Z2241⟩,⟨Z3211,Z7321,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R (R Z7600 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u79 Z757 79),(R Z4774 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5402 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z975,Z4979,Z975,Z975⟩,⟨Z1815,Z5763,Z1815,Z1815⟩,⟨(R u113 Z2739 113),Z6913,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3793,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1235,Z5144,Z1235,Z1235⟩,⟨Z2089,Z6030,Z2089,Z2089⟩,⟨(R u63 Z3037 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z643,(R (R Z4266 u22 22) u86 86),Z643,Z643⟩,⟨Z1403,Z5306,Z1403,Z1403⟩,⟨Z2341,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,(R Z7657 u116 116),(R u1 Z103 1)⟩,⟨(R u79 Z791 79),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1631,Z5495,Z1631,Z1631⟩,⟨(R u113 Z2536 113),Z6748,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3653,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z995,Z5017,Z995,Z995⟩,⟨Z1873,(R Z5798 u102 102),Z1873,Z1873⟩,⟨(R u63 Z2826 63),(R Z6957 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3864,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1287,Z5174,Z1287,Z1287⟩,⟨Z2133,(R Z6114 u88 88),Z2133,Z2133⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7206 u88 88),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z693,(R (R Z4294 u22 22) u86 86),Z693,Z693⟩,⟨Z1428,(R (R Z5341 u22 22) u86 86),Z1428,Z1428⟩,⟨Z2358,Z6458,Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R Z7489 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3300 127),(R Z7518 u88 88),(R u1 Z18 1)⟩,⟨Z720,(R Z4608 u102 102),Z720,Z720⟩,⟨Z1465,(R (R Z5366 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2390,(R (R Z6552 u44 44) u108 108),Z2390,Z2390⟩⟩,⟨⟨Z161,Z3522,Z7744,Z161⟩,⟨Z917,Z4909,Z917,Z917⟩,⟨Z1736,Z5671,Z1736,Z1736⟩,⟨(R u49 Z2610 49),Z6814,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3704,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1070 u86 86),Z5071,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1933,Z5865,Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z3988 u22 22) u72 72) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨Z2189,Z6204,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R (R Z7283 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R Z7553 u88 88),Z35⟩,⟨(R u79 Z744 79),(R Z4741 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1516,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1516,Z1516⟩,⟨(R (R Z2475 u40 40) u44 44),Z6615,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩⟩,⟨⟨Z194,Z3578,(R (R Z7808 u44 44) u108 108),Z194⟩,⟨Z961,(R (R Z4940 u22 22) u86 86),Z961,Z961⟩,⟨Z1786,Z5736,Z1786,Z1786⟩,⟨Z2700,(R (R Z6874 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1167,(R Z5093 u102 102),Z1167,Z1167⟩,⟨(R u104 Z2009 104),Z5990,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z7087 u88 88),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨Z612,(R (R Z4128 u22 22) u86 86),Z612,Z612⟩,⟨Z1383,Z5269,Z1383,Z1383⟩,⟨Z2315,(R (R Z6330 u44 44) u108 108),Z2315,Z2315⟩,⟨Z3217,Z7349,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3420,(R (R (R Z7624 u44 44) u108 108) u116 116),(R u65 Z67 65)⟩,⟨(R u15 Z761 15),(R (R (R Z4784 u22 22) u72 72) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5408 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3633,Z247,Z247⟩,⟨Z979,Z4989,Z979,Z979⟩,⟨Z1822,Z5775,Z1822,Z1822⟩,⟨Z2750,(R Z6929 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R Z485 u26 26),Z3810,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1256 u26 26),Z5152,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2105,Z6050,Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R Z7174 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4271 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1413,(R (R Z5315 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2345,Z6414,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R (R Z7673 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1655,Z5598,Z1655,Z1655⟩,⟨Z2541,(R (R Z6759 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u15 Z305 15),Z3660,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1010,(R Z5027 u102 102),Z1010,Z1010⟩,⟨Z1892,(R Z5807 u102 102),Z1892,Z1892⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6974,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5183,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2141,Z6134,Z2141,Z2141⟩,⟨(R u122 Z3110 122),(R Z7211 u88 88),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z697,(R (R Z4306 u22 22) u86 86),Z697,Z697⟩,⟨(R u90 Z1432 90),(R (R Z5345 u22 22) u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2362,(R (R Z6475 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3264,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R Z7527 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z726 15),Z4646,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1482,(R (R Z5371 u22 22) u86 86),Z1482,Z1482⟩,⟨(R Z2398 u102 102),Z6570,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z176,Z3543,(R (R (R Z7760 u44 44) u108 108) u116 116),Z176⟩,⟨Z935,Z4916,Z935,Z935⟩,⟨(R Z1760 u102 102),Z5709,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6826 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z379 u40 40),Z3716,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1075,(R (R Z5076 u22 22) u86 86),Z1075,Z1075⟩,⟨Z1943,Z5958,Z1943,Z1943⟩,⟨(R u113 Z2958 113),Z7032,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z577,(R Z4028 u72 72),Z577,Z577⟩,⟨Z1355,Z5247,Z1355,Z1355⟩,⟨Z2215,(R (R Z6216 u44 44) u108 108),Z2215,Z2215⟩,⟨Z3197,(R Z7293 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6656 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩⟩,⟨⟨(R u1 Z212 1),Z3595,(R (R Z7833 u44 44) u108 108),(R u1 Z212 1)⟩,⟨Z966,(R (R Z4944 u22 22) u86 86),Z966,Z966⟩,⟨Z1791,Z5748,Z1791,Z1791⟩,⟨(R u49 Z2712 49),(R Z6887 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3761,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1180 u88 88),(R Z5118 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5998,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u122 (R u90 Z3011 90) 122),(R (R Z7102 u44 44) u108 108),(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4189 u22 22) u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1390,(R Z5280 u102 102),Z1390,Z1390⟩,⟨Z2319,(R Z6354 u88 88),Z2319,Z2319⟩,⟨(R u122 Z3222 122),(R (R Z7388 u44 44) u108 108),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3436,(R Z7640 u116 116),(R u65 Z71 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4789 u22 22) u72 72) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1606,(R (R Z5417 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2528 113),(R Z6717 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z265,Z3641,Z265,Z265⟩,⟨Z983,Z5002,Z983,Z983⟩,⟨(R (R Z1843 u40 40) u44 44),Z5785,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2777 u22 22) u56 56),(R Z6947 u88 88),(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩⟩,⟨⟨(R u90 Z491 90),Z3823,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1262 90),(R Z5157 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2110,Z6070,Z2110,Z2110⟩,⟨(R u127 Z3062 127),(R (R Z7183 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1418 u26 26),(R (R Z5319 u22 22) u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2350,(R (R Z6430 u44 44) u108 108),Z2350,Z2350⟩,⟨(R u127 Z3252 127),Z7449,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R Z7685 u116 116),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4859 u72 72) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6776 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3668,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1020 u116 116),Z5040,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1897,(R Z5816 u102 102),Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z6980,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3880,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R (R Z5196 u22 22) u86 86),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z6151 u44 44) u108 108),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u63 Z3126 63),Z7227,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z707,Z4368,Z707,Z707⟩,⟨(R u90 Z1436 90),(R (R Z5351 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2366,Z6494,Z2366,Z2366⟩,⟨(R u63 Z3270 63),(R Z7502 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3324,(R Z7533 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),Z4672,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1495,(R (R Z5375 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6584 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z183,Z3553,(R Z7766 u116 116),Z183⟩,⟨Z940,(R (R Z4921 u22 22) u86 86),Z940,Z940⟩,⟨Z1765,(R Z5717 u102 102),Z1765,Z1765⟩,⟨Z2661,(R (R Z6843 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z414 1),Z3722,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1135,(R (R Z5080 u22 22) u86 86),Z1135,Z1135⟩,⟨(R Z1950 u40 40),Z5964,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u122 Z2997 122),(R Z7054 u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4058 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1364,Z5258,Z1364,Z1364⟩,⟨(R Z2236 u108 108),(R (R Z6275 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3202 u58 58),(R Z7311 u88 88),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R (R Z7573 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u79 Z752 79),(R Z4764 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1542,(R (R Z5396 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u49 Z2509 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R (R Z7844 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z971,(R (R Z4948 u22 22) u86 86),Z971,Z971⟩,⟨Z1808,(R Z5757 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6901,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z460,Z3765,Z460,Z460⟩,⟨Z1190,Z5131,Z1190,Z1190⟩,⟨Z2083,(R (R Z6012 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u63 Z3023 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4250,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1399,Z5288,Z1399,Z1399⟩,⟨Z2329,(R Z6363 u88 88),Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R Z7400 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z7648,(R u1 Z92 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4793 u22 22) u72 72) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1627,(R Z5464 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2532 113),(R Z6728 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3647,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z987,Z5011,Z987,Z987⟩,⟨(R u104 Z1851 104),(R Z5791 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2790 120),(R Z6951 u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z498,Z3860,Z498,Z498⟩,⟨(R u90 Z1268 90),(R Z5161 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2116,(R (R Z6084 u44 44) u108 108),Z2116,Z2116⟩,⟨Z3080,(R Z7202 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z688,(R (R Z4282 u22 22) u86 86),Z688,Z688⟩,⟨(R u90 Z1424 90),(R (R Z5323 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2354,Z6450,Z2354,Z2354⟩,⟨(R u127 Z3256 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z139,Z3498,(R (R Z7707 u44 44) u108 108),Z139⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4867 u72 72),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5625,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6794 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3682,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1037,Z5053,Z1037,Z1037⟩,⟨(R Z1919 u102 102),Z5827,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z6997,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z539 79),Z3884,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z5200 u22 22) u86 86),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2169,Z6162,Z2169,Z2169⟩,⟨(R u63 Z3140 63),(R (R Z7252 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,Z4470,Z712,Z712⟩,⟨Z1440,(R (R Z5355 u22 22) u86 86),Z1440,Z1440⟩,⟨Z2375,(R Z6522 u116 116),Z2375,Z2375⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3297 127),(R Z7514 u88 88),(R u1 Z8 1)⟩,⟨Z717,(R Z4600 u102 102),Z717,Z717⟩,⟨Z1455,(R (R Z5363 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2384,(R (R Z6549 u44 44) u108 108),Z2384,Z2384⟩⟩,⟨⟨Z158,Z3517,(R (R Z7736 u44 44) u108 108),Z158⟩,⟨(R u90 Z904 90),(R Z4900 u72 72),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1723,Z5656,Z1723,Z1723⟩,⟨Z2594,(R (R Z6803 u88 88) u116 116),Z2594,Z2594⟩⟩,⟨⟨Z364,Z3697,Z364,Z364⟩,⟨Z1063,Z5063,Z1063,Z1063⟩,⟨Z1930,Z5849,Z1930,Z1930⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7012,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z3985 u22 22) u72 72) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R Z5206 u22 22) u86 86),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u122 Z2181 122),Z6195,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3162 127),(R (R Z7267 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3345,(R (R Z7543 u88 88) u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z741 15),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1503,(R (R Z5381 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6610 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z191,Z3561,(R (R Z7789 u44 44) u108 108),Z191⟩,⟨Z951,Z4936,Z951,Z951⟩,⟨Z1774,Z5725,Z1774,Z1774⟩,⟨Z2671,Z6859,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z426 1),Z3739,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1153,(R (R Z5086 u22 22) u86 86),Z1153,Z1153⟩,⟨(R u104 Z2004 104),Z5978,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z7083 u88 88),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z602,(R (R Z4125 u22 22) u86 86),Z602,Z602⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2295,Z6312,Z2295,Z2295⟩,⟨Z3212,(R (R Z7338 u44 44) u108 108),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,(R (R Z7607 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z758,(R (R Z4775 u72 72) u102 102),Z758,Z758⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5404 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3619,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z976,Z4980,Z976,Z976⟩,⟨Z1817,Z5764,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6914 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3794,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1247,Z5146,Z1247,Z1247⟩,⟨Z2090,Z6034,Z2090,Z2090⟩,⟨(R u127 Z3045 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4268 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1404,Z5308,Z1404,Z1404⟩,⟨Z2342,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R Z7407 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R (R Z7662 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u79 Z794 79),(R Z4803 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1645,Z5499,Z1645,Z1645⟩,⟨(R u113 Z2537 113),(R Z6750 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3654,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z998,Z5019,Z998,Z998⟩,⟨Z1874,(R Z5801 u102 102),Z1874,Z1874⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6971,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3866,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1315 90),Z5177,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2134,Z6118,Z2134,Z2134⟩,⟨(R Z3096 u44 44),(R Z7207 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z694,(R (R Z4297 u22 22) u86 86),Z694,Z694⟩,⟨Z1429,(R (R Z5342 u22 22) u86 86),Z1429,Z1429⟩,⟨Z2359,Z6462,Z2359,Z2359⟩,⟨(R u127 Z3261 127),(R Z7490 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R Z7520 u88 88),(R u65 Z19 65)⟩,⟨Z721,(R Z4616 u102 102),Z721,Z721⟩,⟨Z1466,(R (R Z5367 u22 22) u86 86),Z1466,Z1466⟩,⟨(R Z2395 u102 102),(R Z6558 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z164,Z3536,(R (R Z7754 u44 44) u108 108),Z164⟩,⟨Z922,Z4910,Z922,Z922⟩,⟨Z1737,Z5681,Z1737,Z1737⟩,⟨(R u113 Z2632 113),Z6819,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z376 u40 40),Z3706,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1071 u86 86),Z5072,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1934,Z5868,Z1934,Z1934⟩,⟨(R u113 Z2953 113),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z562,(R Z4006 u72 72),Z562,Z562⟩,⟨Z1343,Z5236,Z1343,Z1343⟩,⟨(R Z2210 u44 44),Z6212,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),(R (R (R Z7284 u44 44) u108 108) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R Z7555 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z745 79),(R (R Z4742 u72 72) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5385 u22 22) u86 86) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6616,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z3579,(R (R (R Z7809 u44 44) u108 108) u116 116),(R u1 Z200 1)⟩,⟨Z962,(R (R Z4941 u22 22) u86 86),Z962,Z962⟩,⟨Z1787,Z5737,Z1787,Z1787⟩,⟨(R u49 Z2705 49),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1176 u88 88),Z5101,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u104 Z2010 104),Z5992,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 Z3008 122),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R Z613 u108 108),Z4164,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1387,Z5273,Z1387,Z1387⟩,⟨Z2316,(R (R Z6331 u44 44) u108 108),Z2316,Z2316⟩,⟨Z3218,(R (R Z7357 u44 44) u108 108),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,Z7634,(R u65 Z68 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5411 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6695,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z251,Z3635,Z251,Z251⟩,⟨Z980,Z4991,Z980,Z980⟩,⟨Z1828,Z5779,Z1828,Z1828⟩,⟨Z2753,(R Z6932 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z486,Z3813,Z486,Z486⟩,⟨(R Z1257 u26 26),Z5153,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2107,Z6054,Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z7176,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4272 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1414,(R (R Z5316 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2347,Z6418,Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z7436,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R (R Z7678 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4849 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1656 u88 88),(R Z5599 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2542 49),(R Z6761 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3661,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1017 u88 88),Z5029,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1893,(R Z5810 u102 102),Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R (R Z6977 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3875,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1319 90),Z5189,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2143,Z6138,Z2143,Z2143⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7212 u88 88) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z702,(R (R Z4308 u22 22) u86 86),Z702,Z702⟩,⟨(R u90 Z1433 90),(R (R Z5346 u22 22) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2363,(R (R Z6476 u44 44) u108 108),Z2363,Z2363⟩,⟨(R u63 Z3265 63),(R Z7497 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R (R Z7528 u88 88) u116 116),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4648,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1491,(R (R Z5372 u22 22) u86 86),Z1491,Z1491⟩,⟨(R Z2399 u102 102),Z6578,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z177,Z3545,(R (R Z7761 u44 44) u108 108),Z177⟩,⟨Z936,Z4917,Z936,Z936⟩,⟨(R Z1761 u102 102),Z5713,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z406,Z3718,Z406,Z406⟩,⟨Z1129,(R (R Z5077 u22 22) u86 86),Z1129,Z1129⟩,⟨Z1944,Z5959,Z1944,Z1944⟩,⟨(R u122 Z2992 122),(R Z7034 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z579,(R Z4030 u72 72),Z579,Z579⟩,⟨Z1356,Z5248,Z1356,Z1356⟩,⟨Z2229,Z6220,Z2229,Z2229⟩,⟨(R Z3198 u58 58),(R Z7307 u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,(R (R Z7561 u88 88) u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z749 79),(R Z4757 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1536,(R (R Z5392 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u104 Z2494 104),Z6660,(R u104 Z2494 104),(R u104 Z2494 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3598,(R (R (R Z7834 u44 44) u108 108) u116 116),(R u1 Z213 1)⟩,⟨Z967,(R (R Z4945 u22 22) u86 86),Z967,Z967⟩,⟨Z1796,Z5749,Z1796,Z1796⟩,⟨(R u49 Z2717 49),Z6889,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3762,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6007,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u122 Z3012 122),Z7107,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4190 u22 22) u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1392,(R Z5281 u102 102),Z1392,Z1392⟩,⟨Z2326,(R Z6356 u88 88),Z2326,Z2326⟩,⟨Z3223,(R (R (R Z7389 u44 44) u108 108) u116 116),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z87,Z3437,Z7643,Z87⟩,⟨(R u15 Z766 15),(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1617,(R Z5434 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2529 113),Z6719,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3642,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z984,(R Z5003 u102 102),Z984,Z984⟩,⟨(R (R Z1844 u40 40) u44 44),Z5788,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2778 u22 22),(R Z6948 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u90 Z495 90),Z3830,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1264 90),(R Z5158 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2112,Z6078,Z2112,Z2112⟩,⟨(R u127 Z3063 127),(R Z7185 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1421 90),(R (R Z5320 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2351,(R (R Z6431 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R Z7450 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R (R Z7692 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4860 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5608 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z6780,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3670,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5047,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1911,Z5817,Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R (R Z6987 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3881,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R Z5197 u22 22) u86 86),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z6152 u44 44) u108 108),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u63 Z3127 63),(R (R Z7233 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,Z4426,Z708,Z708⟩,⟨Z1437,(R (R Z5352 u22 22) u86 86),Z1437,Z1437⟩,⟨Z2367,Z6498,Z2367,Z2367⟩,⟨(R u63 Z3271 63),(R Z7503 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),Z4692,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1496,(R (R Z5376 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6586,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z187,Z3555,(R (R Z7771 u44 44) u108 108),Z187⟩,⟨Z941,Z4924,Z941,Z941⟩,⟨Z1770,(R Z5720 u102 102),Z1770,Z1770⟩,⟨Z2667,(R Z6845 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z415 1),Z3724,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1141,(R (R Z5081 u22 22) u86 86),Z1141,Z1141⟩,⟨Z1977,Z5970,Z1977,Z1977⟩,⟨(R u122 (R u90 Z2998 90) 122),Z7064,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4060 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1366,(R Z5259 u102 102),Z1366,Z1366⟩,⟨(R Z2237 u108 108),(R (R Z6276 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3203 u58 58),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,Z7591,(R u1 Z44 1)⟩,⟨(R u79 Z753 79),(R Z4767 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u90 Z1545 90),(R (R Z5397 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2510 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R (R (R Z7846 u44 44) u108 108) u116 116),(R u65 Z227 65)⟩,⟨Z972,(R (R Z4950 u22 22) u86 86),Z972,Z972⟩,⟨Z1812,(R Z5759 u102 102),Z1812,Z1812⟩,⟨(R u113 Z2732 113),(R Z6903 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z463,Z3767,Z463,Z463⟩,⟨Z1199,Z5138,Z1199,Z1199⟩,⟨Z2084,Z6014,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4254 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1400,Z5294,Z1400,Z1400⟩,⟨Z2330,(R Z6364 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R Z7401 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3452,(R Z7649 u116 116),(R u1 Z100 1)⟩,⟨(R u79 Z787 79),(R (R (R Z4794 u22 22) u72 72) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1628,Z5465,Z1628,Z1628⟩,⟨(R u113 Z2533 113),Z6729,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3649,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z988,(R Z5012 u102 102),Z988,Z988⟩,⟨(R u104 Z1857 104),(R Z5792 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z6954 u44 44) u88 88) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z499 90),Z3861,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1271 90),(R Z5164 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2121,(R Z6090 u116 116),Z2121,Z2121⟩,⟨Z3089,(R Z7203 u88 88),Z3089,Z3089⟩⟩,⟨⟨Z689,(R (R Z4284 u22 22) u86 86),Z689,Z689⟩,⟨Z1425,(R (R Z5325 u22 22) u86 86),Z1425,Z1425⟩,⟨Z2355,Z6451,Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R (R Z7718 u44 44) u108 108),Z141⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4872 u72 72) u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5636,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),(R Z6795 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3683,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1044 u22 22),(R (R Z5057 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1920 u102 102),Z5838,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2927 49),(R Z6998 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3885,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u122 (R u90 Z1329 90) 122),(R (R Z5201 u22 22) u86 86),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨(R u122 Z2170 122),(R Z6180 u88 88),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3151 127),Z7253,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z713,Z4530,Z713,Z713⟩,⟨Z1445,(R (R Z5356 u22 22) u86 86),Z1445,Z1445⟩,⟨Z2377,Z6534,Z2377,Z2377⟩,⟨(R u127 Z3293 127),(R Z7508 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R u120 Z3298 120) 127),(R Z7516 u88 88),(R u1 Z9 1)⟩,⟨Z718,(R Z4604 u102 102),Z718,Z718⟩,⟨Z1456,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1456,Z1456⟩,⟨Z2386,(R (R Z6550 u44 44) u108 108),Z2386,Z2386⟩⟩,⟨⟨Z159,Z3519,(R Z7738 u116 116),Z159⟩,⟨(R u90 Z905 90),(R (R Z4905 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1733,Z5665,Z1733,Z1733⟩,⟨(R u49 Z2597 49),(R Z6804 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z365,Z3699,Z365,Z365⟩,⟨Z1064,(R Z5064 u102 102),Z1064,Z1064⟩,⟨Z1931,Z5853,Z1931,Z1931⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7014,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z3986 u22 22) u72 72) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R (R Z5207 u22 22) u86 86),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨(R u122 Z2182 122),Z6196,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3163 127),(R Z7269 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R Z7544 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z742 79),(R Z4738 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1504,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6611 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z192 u72 72),Z3572,(R Z7794 u116 116),(R Z192 u72 72)⟩,⟨Z952,(R (R Z4937 u22 22) u86 86),Z952,Z952⟩,⟨Z1775,Z5726,Z1775,Z1775⟩,⟨(R Z2672 u56 56),Z6861,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3741,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1154,(R (R Z5087 u22 22) u86 86),Z1154,Z1154⟩,⟨(R u104 Z2006 104),Z5982,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u122 Z3005 122),(R Z7084 u88 88),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z605,(R (R Z4126 u22 22) u86 86),Z605,Z605⟩,⟨Z1381,Z5267,Z1381,Z1381⟩,⟨Z2300,Z6314,Z2300,Z2300⟩,⟨(R u122 Z3214 122),(R Z7340 u116 116),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R (R Z7618 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u15 Z759 15),(R Z4780 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5406 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2520 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z977,(R Z4982 u102 102),Z977,Z977⟩,⟨Z1818,Z5766,Z1818,Z1818⟩,⟨(R u113 Z2744 113),(R Z6918 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3799,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1251,Z5149,Z1251,Z1251⟩,⟨Z2096,Z6036,Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4269 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1411,Z5309,Z1411,Z1411⟩,⟨Z2343,Z6402,Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z7409 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z113,Z3460,Z7663,Z113⟩,⟨(R Z810 u72 72),(R Z4827 u72 72),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R Z1653 u88 88),Z5502,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2538 113),Z6752,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨Z999,Z5020,Z999,Z999⟩,⟨Z1879,(R Z5802 u102 102),Z1879,Z1879⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6972,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u90 Z505 90),Z3868,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1316 90),Z5178,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2135,Z6126,Z2135,Z2135⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z7209 u88 88),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨Z695,(R (R Z4298 u22 22) u86 86),Z695,Z695⟩,⟨Z1430,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1430,Z1430⟩,⟨Z2360,Z6472,Z2360,Z2360⟩,⟨(R u127 Z3262 127),(R Z7491 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R Z7523 u88 88),(R u65 Z20 65)⟩,⟨Z722,(R Z4618 u102 102),Z722,Z722⟩,⟨Z1469,(R (R Z5368 u22 22) u86 86),Z1469,Z1469⟩,⟨(R Z2396 u102 102),(R Z6559 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z165,Z3540,Z7755,Z165⟩,⟨Z923,Z4911,Z923,Z923⟩,⟨Z1753,Z5692,Z1753,Z1753⟩,⟨(R u113 Z2633 113),Z6820,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z377 u40 40),Z3708,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1072 u86 86),(R (R Z5073 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1941,(R (R Z5935 u44 44) u108 108),Z1941,Z1941⟩,⟨(R u113 Z2955 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z565,(R (R Z4014 u72 72) u102 102),Z565,Z565⟩,⟨Z1349,(R Z5238 u102 102),Z1349,Z1349⟩,⟨(R Z2212 u44 44),(R (R Z6214 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R (R Z7285 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z746 79),(R Z4747 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u90 Z1527 90),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2477 u44 44),(R (R Z6654 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u1 Z201 1),Z3585,(R (R Z7810 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z964,(R (R Z4942 u22 22) u86 86),Z964,Z964⟩,⟨Z1788,Z5739,Z1788,Z1788⟩,⟨(R u49 Z2706 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1177 u88 88),Z5116,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2029,Z5994,Z2029,Z2029⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z7091 u88 88),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R Z614 u108 108),Z4176,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1388,Z5276,Z1388,Z1388⟩,⟨Z2317,(R (R Z6332 u44 44) u108 108),Z2317,Z2317⟩,⟨(R u122 Z3220 122),(R Z7359 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R (R Z7638 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5413 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6702 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z256,Z3637,Z256,Z256⟩,⟨Z981,Z4992,Z981,Z981⟩,⟨Z1834,Z5781,Z1834,Z1834⟩,⟨(R (R Z2775 u22 22) u56 56),Z6942,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u90 Z488 90),Z3816,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1259 u26 26),Z5155,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2108,Z6062,Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z7178,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4274 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1415 u26 26),(R (R Z5317 u22 22) u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2348,Z6426,Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R (R (R Z7679 u44 44) u108 108) u116 116),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4855 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1657 u88 88),Z5601,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2544 49),(R Z6765 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3665,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5030,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1894,(R Z5812 u102 102),Z1894,Z1894⟩,⟨(R u127 Z2847 127),Z6978,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3878,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1320 90),(R (R Z5193 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2145,Z6146,Z2145,Z2145⟩,⟨Z3124,(R Z7213 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z704,(R (R Z4310 u22 22) u86 86),Z704,Z704⟩,⟨(R u90 Z1434 90),(R (R Z5348 u22 22) u86 86),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2364,(R Z6482 u116 116),Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R Z7499 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,(R Z7529 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4656,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1493,(R (R (R Z5373 u22 22) u86 86) u102 102),Z1493,Z1493⟩,⟨(R Z2400 u102 102),(R (R Z6582 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z181,Z3546,(R Z7763 u116 116),Z181⟩,⟨Z937,Z4919,Z937,Z937⟩,⟨Z1762,Z5715,Z1762,Z1762⟩,⟨(R Z2645 u116 116),Z6835,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1130,(R (R Z5078 u22 22) u86 86),Z1130,Z1130⟩,⟨(R Z1946 u40 40),Z5962,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u122 Z2994 122),(R Z7039 u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z586,(R Z4046 u72 72),Z586,Z586⟩,⟨Z1362,Z5251,Z1362,Z1362⟩,⟨Z2230,(R Z6222 u116 116),Z2230,Z2230⟩,⟨(R Z3200 u58 58),(R Z7308 u88 88),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R Z7562 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z750 79),(R Z4758 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u90 Z1538 90),(R (R Z5393 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u104 Z2495 104),(R Z6662 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3602,(R (R Z7835 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z969,(R (R Z4946 u22 22) u86 86),Z969,Z969⟩,⟨Z1799,Z5752,Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z6891,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z455,Z3763,Z455,Z455⟩,⟨Z1187,Z5126,Z1187,Z1187⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z6010 u44 44) u108 108),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3018,(R (R Z7113 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z618,(R (R Z4191 u22 22) u86 86),Z618,Z618⟩,⟨Z1393,(R Z5283 u102 102),Z1393,Z1393⟩,⟨Z2327,(R Z6359 u88 88),Z2327,Z2327⟩,⟨Z3227,(R Z7395 u116 116),Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z88,Z3439,Z7644,Z88⟩,⟨(R u15 Z767 15),(R (R (R Z4791 u22 22) u72 72) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1623,Z5454,Z1623,Z1623⟩,⟨(R u113 Z2530 113),Z6721,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3644,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z985,Z5008,Z985,Z985⟩,⟨(R u104 Z1845 104),(R Z5789 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2779 u22 22) u56 56),(R Z6949 u88 88),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,⟨(R u90 Z1265 90),(R Z5159 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2113,(R (R Z6082 u44 44) u108 108),Z2113,Z2113⟩,⟨Z3068,(R Z7188 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z671,(R (R (R Z4279 u22 22) u86 86) u102 102),Z671,Z671⟩,⟨(R u90 Z1422 90),(R (R Z5321 u22 22) u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2352,(R (R Z6432 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R (R Z7463 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,Z7693,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4864 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5621 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6788 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3672,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5050,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1912,Z5823,Z1912,Z1912⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6993,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u15 Z525 15),Z3882,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1325 90),(R (R Z5198 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2167,Z6154,Z2167,Z2167⟩,⟨(R u63 Z3128 63),(R Z7235 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z710,Z4454,Z710,Z710⟩,⟨Z1438,(R (R Z5353 u22 22) u86 86),Z1438,Z1438⟩,⟨Z2368,(R (R Z6514 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u63 Z3274 63),(R Z7504 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,(R Z7535 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z734 15),Z4706,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1497,(R (R Z5377 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6590 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z188 u72 72),Z3557,(R (R Z7782 u44 44) u108 108),(R Z188 u72 72)⟩,⟨Z948,Z4926,Z948,Z948⟩,⟨Z1771,(R Z5721 u102 102),Z1771,Z1771⟩,⟨(R Z2668 u56 56),Z6846,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u1 Z421 1),Z3733,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1142,(R (R Z5082 u22 22) u86 86),Z1142,Z1142⟩,⟨(R Z1999 u40 40),(R Z5974 u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u122 (R u90 Z3001 90) 122),(R Z7068 u88 88),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R Z591 u44 44),Z4070,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1367,Z5260,Z1367,Z1367⟩,⟨(R Z2238 u108 108),Z6298,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z3208 122),(R Z7316 u88 88),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,(R (R Z7592 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u79 Z754 79),(R (R (R Z4768 u22 22) u72 72) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1550 u86 86),(R (R Z5399 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2511 49),(R (R (R Z6677 u44 44) u108 108) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R Z7849 u116 116),(R u65 Z232 65)⟩,⟨Z973,(R (R Z4951 u22 22) u86 86),Z973,Z973⟩,⟨Z1813,(R Z5760 u102 102),Z1813,Z1813⟩,⟨(R u113 Z2733 113),Z6907,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z466,Z3773,Z466,Z466⟩,⟨(R (R Z1204 u22 22) u56 56),Z5140,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2086,(R Z6018 u116 116),Z2086,Z2086⟩,⟨(R u63 Z3025 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4256 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1401,Z5297,Z1401,Z1401⟩,⟨Z2338,(R Z6366 u88 88),Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R Z7402 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3454,Z7650,(R u1 Z101 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4795 u22 22) u72 72) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1629,Z5469,Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6736,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3651,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z989,Z5013,Z989,Z989⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5795 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2806,(R Z6955 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z500,Z3862,Z500,Z500⟩,⟨Z1274,Z5166,Z1274,Z1274⟩,⟨Z2130,Z6102,Z2130,Z2130⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z7204 u88 88),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z690,(R (R Z4286 u22 22) u86 86),Z690,Z690⟩,⟨Z1426,(R (R Z5326 u22 22) u86 86),Z1426,Z1426⟩,⟨Z2356,Z6454,Z2356,Z2356⟩,⟨(R u127 Z3258 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z146,Z3505,(R (R Z7723 u44 44) u108 108),Z146⟩,⟨(R Z887 u22 22),(R (R Z4875 u72 72) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5648,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6798 u88 88),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨Z354,Z3684,Z354,Z354⟩,⟨(R Z1045 u22 22),Z5060,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z1922 u102 102),Z5839,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),Z6999,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3886,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z5202 u22 22) u86 86),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u122 Z2172 122),Z6184,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3152 127),(R Z7254 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z714,Z4546,Z714,Z714⟩,⟨Z1447,(R (R Z5359 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2378,Z6535,Z2378,Z2378⟩,⟨(R u127 Z3294 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34430 ok34430)
