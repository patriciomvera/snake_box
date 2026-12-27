import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s36144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 909375) (lf 1004396186532397094) (lf 57349)) (node (lf 417827) (lf 107213926793256) (lf 7969930265536739541004) (lf 417827)) (node (lf 565315) (lf 7896134284241535614992) (lf 565315) (lf 565315)) (node (lf 9445746397716005191840) (lf 12885426228) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 79174032212100) (lf 3359007) (lf 1004406083345154104) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 1116999921649516590) (lf 9003001990056021557284) (lf 8633913991695749628042)) (node (lf 44535523139599) (lf 136349911810076) (lf 44535523139599) (lf 44535523139599)) (node (lf 66528037642341) (lf 8265096213702441074752) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7674566190327676371080) (lf 3244369) (lf 1098987168514957382) (lf 7674566190327676371080)) (node (lf 133602945163411) (lf 13826023502) (lf 7748515317645549535288) (lf 133602945163411)) (node (lf 51133264076869) (lf 13825065000) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248952529) (lf 9150566962934502342742) (lf 17248952529) (lf 17248952529))) (node (node (lf 14698111123) (lf 3383707) (lf 9002758780282980319240) (lf 14698111123)) (node (lf 102816351084699) (lf 1135039058432458864) (lf 9003002008747719229510) (lf 102816351084699)) (node (lf 67626072694859) (lf 8265006130714777223212) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955257345633878072) (lf 1004400582834143244) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1335431) (lf 1827007) (lf 1004423674323501094) (lf 1335431)) (node (lf 1368103) (lf 119859854393384) (lf 7748398213060121411620) (lf 1368103)) (node (lf 1630279) (lf 8855446040869469945872) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1008922871206674484) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3309867) (lf 1004410481660166204) (lf 1155085)) (node (lf 12684992683) (lf 138549404860468) (lf 8560136018197622521894) (lf 12684992683)) (node (lf 8781650092016033906830) (lf 8855446047466539712540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7181262891) (lf 136353267253326) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013756563) (lf 3391835) (lf 972891881539829840) (lf 12013756563)) (node (lf 64325524299813) (lf 963883580894396494) (lf 7674728343549600366652) (lf 64325524299813)) (node (lf 14564368581) (lf 1117010363385823272) (lf 14564368581) (lf 14564368581)) (node (lf 2007157) (lf 122609103093823) (lf 2007157) (lf 2007157))) (node (node (lf 10805813389) (lf 837759150552727568) (lf 8560226073697495678984) (lf 10805813389)) (node (lf 68723570860077) (lf 837748699420753936) (lf 9003002018643323879512) (lf 68723570860077)) (node (lf 68725987057749) (lf 8043735273822407524396) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854496202495295672) (lf 945832893937762316) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1122437) (lf 17249018097) (lf 1004417077522071594) (lf 1122437)) (node (lf 3825541159) (lf 837764099630121004) (lf 7231970443788607258660) (lf 3825541159)) (node (lf 12175328513094792527882) (lf 1134992876326158364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7047258149) (lf 9150539923744552026166) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3440955) (lf 891820484734795844) (lf 1171471)) (node (lf 1071961176664260750) (lf 1135014320695902262) (lf 7969840210036866383914) (lf 1071961176664260750)) (node (lf 16174948497) (lf 819750793317302312) (lf 16174948497) (lf 16174948497)) (node (lf 2072817) (lf 131956428636256) (lf 2072817) (lf 2072817))) (node (node (lf 1237127) (lf 3309923) (lf 990910678095855704) (lf 1237127)) (node (lf 7010591510958326464662) (lf 981901280086278228) (lf 7969939299124273365052) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 7822203208151649861676) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028053) (lf 1004403881100640264) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319055) (lf 1080953530431176720) (lf 8117306059743079727116) (lf 1319055)) (node (lf 103916399599773) (lf 7822194185559232315408) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218709) (lf 837765192095268910) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 860285396368900132) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 891817741525762098) (lf 11208302727)) (node (lf 1400875) (lf 1116999921515298860) (lf 7674737337554715590692) (lf 1400875)) (node (lf 14832722061) (lf 1134992876326256668) (lf 14832722061) (lf 14832722061)) (node (lf 7986815079) (lf 8043744288718243676218) (lf 7986815079) (lf 7986815079))) (node (node (lf 1187857) (lf 3342661) (lf 1044942872669577284) (lf 1187857)) (node (lf 4362444817) (lf 1116999922454822970) (lf 9002857882564526833714) (lf 4362444817)) (node (lf 118211795902611) (lf 138546787024936) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194287) (lf 9298167932724164952142) (lf 16175194287) (lf 16175194287))) (node (node (lf 1515657) (lf 3252619) (lf 6936606350433440595976) (lf 1515657)) (node (lf 12953526455) (lf 1135024764781297750) (lf 9002920942854914785348) (lf 12953526455)) (node (lf 123709622509781) (lf 7084369473998944649260) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880279) (lf 972852292678778888) (lf 16577880279) (lf 16577880279))) (node (node (lf 4362346513) (lf 13087506460) (lf 7969822179145682452492) (lf 4362346513)) (node (lf 516143) (lf 7896026197850478526480) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 7822284274044454305838) (lf 1827031) (lf 1827031)) (node (lf 17249050813) (lf 1004417077119418404) (lf 17249050813) (lf 17249050813))))) (node (node (node (node (lf 548869) (lf 2105583) (lf 1004403883113906214) (lf 548869)) (node (lf 1466531) (lf 100066497314856) (lf 6272640672762163413028) (lf 1466531)) (node (lf 1614019) (lf 8043735258429244735504) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 14227767348) (lf 876645) (lf 876645))) (node (node (lf 5033271307) (lf 3522847) (lf 1004413779926663224) (lf 5033271307)) (node (lf 3020251149) (lf 107214866432052) (lf 6936777503711955402790) (lf 3020251149)) (node (lf 100949364644900102929465358) (lf 9150512887853136592924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196222757368004648) (lf 8043744292016778559552) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 936836693155217544) (lf 3195219) (lf 1004418179181199434) (lf 936836693155217544)) (node (lf 1089971177395601554) (lf 14362894422) (lf 7969885253729721565240) (lf 1089971177395601554)) (node (lf 12544308438262711230546) (lf 16107044904) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7852679219) (lf 9298167937122211463254) (lf 7852679219) (lf 7852679219))) (node (node (lf 8043618171440365453450) (lf 3539327) (lf 7969822176946659196936) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 6346382602065745772560) (lf 8117540281008563880010) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 113261241024556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 1004406080392364044) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597579) (lf 8658067569) (lf 1099000915765919782) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 131954482479144) (lf 6789203550022498926628) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 9298275985030361579536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892547) (lf 1008926169741606964) (lf 1892547) (lf 1892547))) (node (node (lf 9887652990688889487364) (lf 3195187) (lf 1004413780195098684) (lf 9887652990688889487364)) (node (lf 11611185293) (lf 864791194952532022) (lf 8117540261217354580006) (lf 11611185293)) (node (lf 62127843434513) (lf 819749693805658152) (lf 62127843434513) (lf 62127843434513)) (node (lf 1925323) (lf 131955623329876) (lf 1925323) (lf 1925323))) (node (node (lf 1745043) (lf 3277149) (lf 1044957723055947856) (lf 1745043)) (node (lf 31339772796967) (lf 1008919577168183374) (lf 7453376421863937851452) (lf 31339772796967)) (node (lf 16443416773) (lf 1117012562409111592) (lf 16443416773) (lf 16443416773)) (node (lf 66528305913909) (lf 860264503768612872) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121508719730829) (lf 10939924496) (lf 9002983960264349253640) (lf 121508719730829)) (node (lf 68723839311925) (lf 981863889644093456) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861204) (lf 9298113870836938735660) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255266907) (lf 1004421473555382284) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 11074117765) (lf 17248952513) (lf 1004423674591936554) (lf 11074117765)) (node (lf 57728185999399) (lf 11544059948) (lf 7748479277853414228004) (lf 57728185999399)) (node (lf 15772278987) (lf 6862963500321660567580) (lf 15772278987) (lf 15772278987)) (node (lf 1908965) (lf 8265123229802647207990) (lf 1908965) (lf 1908965))) (node (node (lf 5301723143) (lf 3350935) (lf 1004413780731969604) (lf 5301723143)) (node (lf 4362461229) (lf 927843788759089210) (lf 9002956957358282653738) (lf 4362461229)) (node (lf 50033618231379) (lf 1008901980485435432) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980418733) (lf 138554572243056) (lf 16980418733) (lf 16980418733))) (node (node (lf 12282159239) (lf 3260777) (lf 1044957723592818776) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 1080980471888609364) (lf 9002983988851651575868) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 9297942734051098345516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982863572) (lf 882810539452432392) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269903) (lf 1135014318145765392) (lf 8560036924712169029644) (lf 1269903)) (node (lf 139101174472877) (lf 9297933711458680799248) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103322218653) (lf 1135002771930906670) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329235005) (lf 860290893927120932) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 945860937054306354) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 878301994572759086) (lf 7748542328248197529636) (lf 90068884478223274941366282)) (node (lf 14027366541) (lf 7822257242551085383708) (lf 14027366541) (lf 14027366541)) (node (lf 7986798663) (lf 9298140900131284402234) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 3260743) (lf 1099000917779185732) (lf 44531361882121)) (node (lf 7583834153) (lf 13087801408) (lf 7969903264829696196658) (lf 7583834153)) (node (lf 8929206034056162730178) (lf 1008906378532012072) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040911023) (lf 8043744303011894837332) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563942537) (lf 3449251) (lf 6789140484234552836104) (lf 14563942537)) (node (lf 136352328261814) (lf 1080983768276009050) (lf 8117513256112264724548) (lf 136352328261814)) (node (lf 15101272279) (lf 8855256905078282829868) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 1044940126038065160) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805813393) (lf 963859940924637212) (lf 7453331359479384997900) (lf 10805813393)) (node (lf 1564847) (lf 105562780467216) (lf 1564847) (lf 1564847)) (node (lf 70925010313305) (lf 117659421818926) (lf 70925010313305) (lf 70925010313305)) (node (lf 139104664395965) (lf 972882533879054372) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 286739) (lf 2056431) (lf 1004410480183771174) (lf 286739)) (node (lf 88255274414894044227608610) (lf 105564055535656) (lf 7969741127546529169444) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 9298113855443775946768) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 16107044916) (lf 843843) (lf 843843))) (node (node (lf 11476770955) (lf 3260709) (lf 1004421476508172344) (lf 11476770955)) (node (lf 4094009381) (lf 113262784528436) (lf 7969822193439333613606) (lf 4094009381)) (node (lf 131405532717255) (lf 9150539909450900865052) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621465828) (lf 8855419045659984740416) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570453523) (lf 3490133) (lf 990902975072010314) (lf 5570453523)) (node (lf 31339638579237) (lf 15033983072) (lf 9002920936257845018680) (lf 31339638579237)) (node (lf 134705007206611) (lf 1080977167783411752) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662547) (lf 9150666047623862812768) (lf 16443662547) (lf 16443662547))) (node (node (lf 51129505521677) (lf 107212047712272) (lf 7969840191345168711688) (lf 51129505521677)) (node (lf 35738222026805) (lf 6862891436130552741904) (lf 9002956978249003581520) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 123156845821996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185305) (lf 891817738975625228) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1089541) (lf 8658034785) (lf 1004406082405629994) (lf 1089541)) (node (lf 1035927981531652258) (lf 138549404860456) (lf 7969795170742057713700) (lf 1035927981531652258)) (node (lf 963883583311200390) (lf 837755296490520604) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925283) (lf 105565330604086) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743109) (lf 3424565) (lf 972882535489667132) (lf 95117487743109)) (node (lf 3154468903) (lf 927848737836482614) (lf 7305739408983605051434) (lf 3154468903)) (node (lf 1513271052884099088) (lf 954857684640038952) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 15772246187) (lf 123159664394326) (lf 15772246187) (lf 15772246187))) (node (node (lf 1745029) (lf 3440993) (lf 972892974609006674) (lf 1745029)) (node (lf 93696104730989123407855638) (lf 1117005970372755534) (lf 9002902924058358759484) (lf 93696104730989123407855638)) (node (lf 65426915254355) (lf 1117024657037197352) (lf 65426915254355) (lf 65426915254355)) (node (lf 112434676557187077582389300) (lf 1004392885984198664) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 270351) (lf 954852740864573456) (lf 6272631652368769122316) (lf 270351)) (node (lf 33538661785629) (lf 1134986279256391696) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305051) (lf 8265123224305089069100) (lf 15101305051) (lf 15101305051)) (node (lf 16980599003) (lf 1044912086343999500) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1099000916034355242) (lf 1105927)) (node (lf 7046766629) (lf 963877534184423468) (lf 9002857874867945439268) (lf 7046766629)) (node (lf 8634058124478159274122) (lf 8855211860285916020764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007269) (lf 8043645209526441345082) (lf 2007269) (lf 2007269))) (node (node (lf 11745239183) (lf 3506497) (lf 945863686705791044) (lf 11745239183)) (node (lf 3154452497) (lf 963872585778118714) (lf 6936804531906789441586) (lf 3154452497)) (node (lf 63228026216531) (lf 100059182432296) (lf 63228026216531) (lf 63228026216531)) (node (lf 1957999) (lf 8265096221399022469198) (lf 1957999) (lf 1957999))) (node (node (lf 1515671) (lf 3285391) (lf 1044956066809110620) (lf 1515671)) (node (lf 66524279136309) (lf 1135023667417153620) (lf 7453376426261984362564) (lf 66524279136309)) (node (lf 53332287348821) (lf 11543150636) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1004411577682149384) (lf 2023543) (lf 2023543))) (node (node (lf 1564823) (lf 89620667072540) (lf 7748398199865981878284) (lf 1564823)) (node (lf 1135012671898730668) (lf 7895990169053459496976) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9298167940976811344028) (lf 7822239238048180518958) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020102025499227422780) (lf 1004410480049553444) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1122313) (lf 3326221) (lf 990896933328093234) (lf 1122313)) (node (lf 129204361732267) (lf 11678277678) (lf 8117504231320823922724) (lf 129204361732267)) (node (lf 1810629) (lf 8043645193033766928412) (lf 1810629) (lf 1810629)) (node (lf 15638257863) (lf 117660629778496) (lf 15638257863) (lf 15638257863))) (node (node (lf 82209907356971112272592904) (lf 3244363) (lf 1004418178912763974) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 981890282822516800) (lf 8117540267814424346674) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 981886979388424232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584211049) (lf 8855419056655101018196) (lf 7584211049) (lf 7584211049))) (node (node (lf 3959660571) (lf 3219847) (lf 8560027915313891016712) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 1135026965952036954) (lf 8560280149878373056580) (lf 94905178124558541550665770)) (node (lf 16711885013) (lf 102266124582956) (lf 16711885013) (lf 16711885013)) (node (lf 70926621122649) (lf 1098953083654496264) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1581217) (lf 1008895937198424092) (lf 8117414146134136815628) (lf 1581217)) (node (lf 106115557171361) (lf 116557896908816) (lf 106115557171361) (lf 106115557171361)) (node (lf 106390194929471084095537232) (lf 8855364992568851546158) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056887) (lf 990882084351082532) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1335429) (lf 2023647) (lf 1004418176765280294) (lf 1335429)) (node (lf 94569074278532) (lf 116561319460904) (lf 7231889378995314442276) (lf 94569074278532)) (node (lf 11953940565910645915652) (lf 9150548910053085855760) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 981897974504865844) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 3211559) (lf 1098983324787834936) (lf 11476885643)) (node (lf 103915460059301) (lf 119859854393396) (lf 7453331373773036159014) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 9298122869240100470812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136355549880548) (lf 117661569302606) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1466515) (lf 3211609) (lf 1044957722653294666) (lf 1466515)) (node (lf 64324987412517) (lf 16644595832) (lf 8117540271112959230008) (lf 64324987412517)) (node (lf 16443416787) (lf 1080980466318344232) (lf 16443416787) (lf 16443416787)) (node (lf 16846315731) (lf 122607492390962) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361549) (lf 89619861766160) (lf 7969876220142187741192) (lf 10537361549)) (node (lf 33539064504365) (lf 9297861653864642740240) (lf 9002984000946279481426) (lf 33539064504365)) (node (lf 53332555816989) (lf 7896134299634698403884) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 909804096918732812) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483134469) (lf 17249050873) (lf 891817740988891178) (lf 2483134469)) (node (lf 2751782949) (lf 94568939159596) (lf 7748461263454904713252) (lf 2751782949)) (node (lf 1663051) (lf 963856087935942684) (lf 1663051) (lf 1663051)) (node (lf 8929278100447367282850) (lf 131953610063926) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11611021453) (lf 3506487) (lf 1044940129527726140) (lf 11611021453)) (node (lf 131403384971431) (lf 1008913531129298998) (lf 7231970447087142141994) (lf 131403384971431)) (node (lf 14027448465) (lf 1080958476085461032) (lf 14027448465) (lf 14027448465)) (node (lf 16980467885) (lf 123159932829786) (lf 16980467885) (lf 16980467885))) (node (node (lf 3691175955) (lf 3539297) (lf 1044957723190165586) (lf 3691175955)) (node (lf 135802102669491) (lf 963886879429279828) (lf 9002920938456868274236) (lf 135802102669491)) (node (lf 47834326425623) (lf 6715398563727063498796) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 1004396184519131144) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 188431) (lf 981874338628845584) (lf 7305649320498383061004) (lf 188431)) (node (lf 95509714816837451367415836) (lf 6862963493724590800912) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16980353243) (lf 9150593961442522431532) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 860278799299035172) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 846774592856358962) (lf 4764803079)) (node (lf 3825541129) (lf 1008913530458210348) (lf 7969876235535350530084) (lf 3825541129)) (node (lf 14832722117) (lf 837755296490618908) (lf 14832722117) (lf 14832722117)) (node (lf 16443547813) (lf 131953878499386) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 3195205) (lf 1004421477313478724) (lf 11745222791)) (node (lf 7583686673) (lf 1008908582051905594) (lf 7969822200036403380274) (lf 7583686673)) (node (lf 102158438020455122562727954) (lf 116553870114856) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449731119) (lf 9150548944137946316878) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139159) (lf 3195253) (lf 1099005865245966440) (lf 14564139159)) (node (lf 35737953542185) (lf 1008923977362178134) (lf 9002902928456405270596) (lf 35737953542185)) (node (lf 12691900407449987498068) (lf 1008900880973856812) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712130803) (lf 936853734980976648) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140627507527822) (lf 837759151358033948) (lf 6789203536828359393292) (lf 8191210140627507527822)) (node (lf 1135012671898615964) (lf 963849490866274320) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 778327) (lf 7822257252446690033710) (lf 778327) (lf 778327)) (node (lf 16980598973) (lf 909832139095752740) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1188972292462395396) (lf 3391773) (lf 1098983324385181746) (lf 1188972292462395396)) (node (lf 6862972516324592599178) (lf 963877534318641198) (lf 9002956954059747770404) (lf 6862972516324592599178)) (node (lf 990906280788394124) (lf 117658213859356) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16577781959) (lf 136352327729216) (lf 16577781959) (lf 16577781959))) (node (node (lf 88520417976457) (lf 3490127) (lf 1044943972181205062) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 1116998271643877440) (lf 7969840217733447778360) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 927847081589604392) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194321) (lf 9150593983432754987092) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537361547) (lf 3441021) (lf 6936723444023752441864) (lf 10537361547)) (node (lf 103916399648923) (lf 1135030262339436640) (lf 7969939304621831503942) (lf 103916399648923)) (node (lf 51133398278219) (lf 9297996777246626889772) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 1004392886252634124) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15101075617) (lf 1116999920441557020) (lf 7674728317161321299980) (lf 15101075617)) (node (lf 9445602264933595545760) (lf 131951059927056) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 106390194929471083827036192) (lf 864793387331960884) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007711) (lf 1044957720103157796) (lf 1007711) (lf 1007711)))))) (node (node (node (node (node (lf 90117) (lf 115457138689183988937637950) (lf 860285396503117862) (lf 90117)) (node (lf 1351843) (lf 95668450738216) (lf 9002947933666353479692) (lf 1351843)) (node (lf 581699) (lf 8855364976076177129488) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 954868679756480564) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1138699) (lf 3408159) (lf 882810542673657912) (lf 1138699)) (node (lf 1417261) (lf 1135014320159031342) (lf 9003056033251550101540) (lf 1417261)) (node (lf 61028197556295) (lf 138548935098396) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528037642281) (lf 8855392024062220468288) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 936828446616682632) (lf 3293521) (lf 1099000917913403462) (lf 936828446616682632)) (node (lf 133603213598867) (lf 14228414548) (lf 7969876246530466807864) (lf 133603213598867)) (node (lf 64327672078421) (lf 14227767336) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731804368) (lf 9298140915524447191126) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627467) (lf 3408255) (lf 6936741458422261956616) (lf 12550627467)) (node (lf 138001260109979) (lf 1135039060579942512) (lf 9002947967751213940810) (lf 138001260109979)) (node (lf 104576584825608357357961242) (lf 8855301941074556616748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 1004403881369075724) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1597575) (lf 9445859000902036996286) (lf 1044940128051331110) (lf 1597575)) (node (lf 30239724216359) (lf 123156241842216) (lf 7969759141945038684196) (lf 30239724216359)) (node (lf 47834057990151) (lf 9150593946049359642640) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 1135023662652096564) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3326251) (lf 891816085010505788) (lf 24740957921293)) (node (lf 11611234445) (lf 138551552344116) (lf 9002857875967457067046) (lf 11611234445)) (node (lf 1712209) (lf 9298167905236374257692) (lf 1712209) (lf 1712209)) (node (lf 13355992209000575352874) (lf 117661971955796) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 14161240211) (lf 3490139) (lf 1004421478118785104) (lf 14161240211)) (node (lf 11363464596172608782372) (lf 963883583041880142) (lf 7748515319844572790844) (lf 11363464596172608782372)) (node (lf 16443449557) (lf 1135024762163740712) (lf 16443449557) (lf 16443449557)) (node (lf 68727597867093) (lf 122609640030271) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12684861581) (lf 878304191582781456) (lf 8117513223126915891208) (lf 12684861581)) (node (lf 68723570860061) (lf 864770297587630096) (lf 9003056061838852423768) (lf 68723570860061)) (node (lf 53332555767837) (lf 8265096202707324796972) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 1004418175020449804) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 17249018081) (lf 1004418177033715754) (lf 11074084997)) (node (lf 2751782921) (lf 878304193461829676) (lf 7305757420083579682852) (lf 2751782921)) (node (lf 12175328519691862294538) (lf 6420241642551826022428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852564549) (lf 9298113876334496874550) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154255887) (lf 3506491) (lf 1004411581708681284) (lf 3154255887)) (node (lf 1071961176664227982) (lf 864793393975787578) (lf 8117414162626811232298) (lf 1071961176664227982)) (node (lf 132506252353681) (lf 864786790262095912) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980517037) (lf 136354475212896) (lf 16980517037) (lf 16980517037))) (node (node (lf 1499287) (lf 3342691) (lf 990910671653404760) (lf 1499287)) (node (lf 9076653869361651925158) (lf 1008922875703066708) (lf 9002956967253887303740) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 8264925065921484406828) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205973) (lf 860290892048072712) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1564833) (lf 1080971122617221136) (lf 8560027917512914272268) (lf 1564833)) (node (lf 139100906021037) (lf 8264916043329066860560) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890928797) (lf 864786790262145070) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727732084829) (lf 1004400584444756004) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 1004411580500721714) (lf 13355786375)) (node (lf 32438747504683) (lf 1135001675037114412) (lf 7748524313849688014884) (lf 32438747504683)) (node (lf 1663117) (lf 100066027552796) (lf 1663117) (lf 1663117)) (node (lf 7047274567) (lf 8265105217603160948794) (lf 7047274567) (lf 7047274567))) (node (node (lf 9346855575561) (lf 3162439) (lf 1044957722250641476) (lf 9346855575561)) (node (lf 7583834157) (lf 1135009371618508858) (lf 7305793456577180106802) (lf 7583834157)) (node (lf 133605361361107) (lf 864791188308672552) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943823) (lf 9150666037728258162766) (lf 16040943823) (lf 16040943823))) (node (node (lf 1777801) (lf 3375481) (lf 7969624018563054534664) (lf 1777801)) (node (lf 136902151184567) (lf 1135024766928781398) (lf 8117504248913009967172) (lf 136902151184567)) (node (lf 136903762043093) (lf 100067101294636) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577880247) (lf 1004421473286946824) (lf 16577880247) (lf 16577880247))) (node (node (lf 6509830161) (lf 927848736091652124) (lf 9002839847275296391180) (lf 6509830161)) (node (lf 1581247) (lf 102264245534736) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 8855301942174068244526) (lf 1827023) (lf 1827023)) (node (lf 141304224522429) (lf 945860936114782244) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 90119) (lf 2105567) (lf 860290894061338662) (lf 90119)) (node (lf 1351717) (lf 107214597963816) (lf 6789149506826970382372) (lf 1351717)) (node (lf 1630403) (lf 8265096187314162008080) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 14362001460) (lf 942181) (lf 942181))) (node (node (lf 5033517067) (lf 3178789) (lf 945860937456959544) (lf 5033517067)) (node (lf 33538124898341) (lf 105564055535668) (lf 7305712385186817523750) (lf 33538124898341)) (node (lf 100949364644900102929432590) (lf 8043735265026314502172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803303) (lf 8265105220901695832128) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3227987) (lf 972888583004946506) (lf 1204243)) (node (lf 1089973376418857106) (lf 14631067738) (lf 9002902921859335503928) (lf 1089973376418857106)) (node (lf 121510599237843) (lf 16643981352) (lf 121510599237843) (lf 121510599237843)) (node (lf 7718199347) (lf 8855446081551400173658) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286173) (lf 734172510832263184) (lf 8560117987306438590472) (lf 1286173)) (node (lf 9224227824150619963546) (lf 6420169578360718196752) (lf 9002983996548232970314) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 116559775957036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238745) (lf 882810539720867852) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335443) (lf 8658067553) (lf 860285396771553322) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 136350381572136) (lf 6936777502612443775012) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 774704900767809564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 1080983764853276724) (lf 1892515) (lf 1892515))) (node (node (lf 9887652997285959254020) (lf 3277107) (lf 1004417078730031164) (lf 9887652997285959254020)) (node (lf 12684992653) (lf 12215148598) (lf 8560262118987189125158) (lf 12684992653)) (node (lf 62128917192721) (lf 837764092583575592) (lf 62128917192721) (lf 62128917192721)) (node (lf 1925291) (lf 136353669906516) (lf 1925291) (lf 1925291))) (node (node (lf 14295474323) (lf 3318163) (lf 1098992666072973375) (lf 14295474323)) (node (lf 65424633258023) (lf 1008919579315667022) (lf 7674737350748855124028) (lf 65424633258023)) (node (lf 9003002018649834406084) (lf 1135026961187029032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329300533) (lf 630578720997998600) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8117414157133615939724) (lf 13087408144) (lf 9003001974662858768392) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 1008885487810969616) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839366271999406669852) (lf 8043744281021662281772) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8255135803) (lf 990868890211549196) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1351813) (lf 17248821441) (lf 1044940128319766570) (lf 1351813)) (node (lf 57727112241161) (lf 13087637548) (lf 7969840206738331500580) (lf 57727112241161)) (node (lf 15772377291) (lf 94568469331996) (lf 15772377291) (lf 15772377291)) (node (lf 16443580645) (lf 9150566945342316298294) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301985295) (lf 3375425) (lf 936856487451033668) (lf 5301985295)) (node (lf 3154485265) (lf 927848738104918074) (lf 8117540263416377835562) (lf 3154485265)) (node (lf 47834460741651) (lf 1080959575597105192) (lf 47834460741651) (lf 47834460741651)) (node (lf 1876141) (lf 138555109113976) (lf 1876141) (lf 1876141))) (node (node (lf 14429642887) (lf 3309929) (lf 1098997064119550015) (lf 14429642887)) (node (lf 1515577) (lf 1117009268907638868) (lf 8560280145480326545468) (lf 1515577)) (node (lf 9076798002144061472918) (lf 819749693805723692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117027414004498644) (lf 882780300131205128) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1564827) (lf 89620666974236) (lf 6936741460621285212172) (lf 1564827)) (node (lf 139101174472861) (lf 783705503489703952) (lf 139101174472861) (lf 139101174472861)) (node (lf 16980353237) (lf 6863008546213539004462) (lf 16980353237) (lf 16980353237)) (node (lf 14020102025499227619420) (lf 1004406082002976804) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13355901063) (lf 3178765) (lf 1004418177570586674) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 878304193596047406) (lf 7969903257133114802212) (lf 90068884532266470469812234)) (node (lf 1810641) (lf 8043618171436002656284) (lf 1810641) (lf 1810641)) (node (lf 6912794663) (lf 9298167921729048674362) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435957261) (lf 3342663) (lf 909835982755938374) (lf 5435957261)) (node (lf 7583637521) (lf 927847087293972544) (lf 7969930286427460468786) (lf 7583637521)) (node (lf 8043744303020015894674) (lf 1080963973643681832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040714415) (lf 8265105231896812109908) (lf 16040714415) (lf 16040714415))) (node (node (lf 14564139145) (lf 3506553) (lf 6936714436824497684488) (lf 14564139145)) (node (lf 1531963) (lf 1080983770423492698) (lf 9002956971651933814852) (lf 1531963)) (node (lf 16711885015) (lf 9150404810258172526636) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 1044909887320743944) (lf 2039929) (lf 2039929))) (node (node (lf 12953329821) (lf 963877533110681628) (lf 7674692288364302270476) (lf 12953329821)) (node (lf 1581121) (lf 7822284257551779889168) (lf 1581121) (lf 1581121)) (node (lf 53332555800609) (lf 123156980039726) (lf 53332555800609) (lf 53332555800609)) (node (lf 16980353213) (lf 972867685841567780) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056415) (lf 1004411579695415334) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 107215269134376) (lf 8560036937906308562980) (lf 88255274378863047984037892)) (node (lf 1459221260487139394) (lf 8043744265628499492880) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 843811) (lf 16643981364) (lf 843811) (lf 843811))) (node (node (lf 13624254603) (lf 3309861) (lf 1004423675531460664) (lf 13624254603)) (node (lf 3020201997) (lf 116561319460916) (lf 8560118003799113007142) (lf 3020201997)) (node (lf 113813078204559) (lf 9298113862040845713436) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957033582820) (lf 9298140903429819285568) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10109185075051814371347) (lf 3408215) (lf 1004423676739420234) (lf 10109185075051814371347)) (node (lf 64325255864371) (lf 16107462768) (lf 7748569360841078079544) (lf 64325255864371)) (node (lf 14832804051) (lf 963886874261880872) (lf 14832804051) (lf 14832804051)) (node (lf 16443662515) (lf 9298240000213807661152) (lf 16443662515) (lf 16443662515))) (node (node (lf 51131384569869) (lf 774708755769425936) (lf 8117414143935113560072) (lf 51131384569869)) (node (lf 35738222026797) (lf 85771570872336) (lf 8560262142076933308496) (lf 35738222026797)) (node (lf 1810525) (lf 131952938975276) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 891789698409218060) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 872488965) (lf 8658034753) (lf 882810541734133802) (lf 872488965)) (node (lf 1035923583015338118) (lf 138551552344104) (lf 9002812838871671652388) (lf 1035923583015338118)) (node (lf 1035941177349128326) (lf 10469310492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990851) (lf 7822284278442500816950) (lf 1990851) (lf 1990851))) (node (node (lf 9731940485) (lf 3359031) (lf 1004421476776607804) (lf 9731940485)) (node (lf 61026049810471) (lf 954870335600754742) (lf 7748461266753439596586) (lf 61026049810471)) (node (lf 12396716473473078771728) (lf 963864884028997672) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980517099) (lf 131955757547606) (lf 16980517099) (lf 16980517099))) (node (node (lf 14295474309) (lf 3473761) (lf 1004421478253002834) (lf 14295474309)) (node (lf 93696104730989123407757334) (lf 1135020366734786638) (lf 7748542341442337062972) (lf 93696104730989123407757334)) (node (lf 48934106587159) (lf 1135039055815114792) (lf 48934106587159) (lf 48934106587159)) (node (lf 112434528969722038816768052) (lf 860278797419986952) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 778273) (lf 954870333050617872) (lf 6567779557548658819084) (lf 778273)) (node (lf 68723570810925) (lf 6420241635954756255760) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853205) (lf 8855419034664868462636) (lf 14832853205) (lf 14832853205)) (node (lf 16980598971) (lf 1044957718492545036) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 860288695843356722) (lf 1006706695)) (node (lf 31338833158153) (lf 981879287706239020) (lf 7305793448880598712356) (lf 31338833158153)) (node (lf 14027415749) (lf 9297933718055750565916) (lf 14027415749) (lf 14027415749)) (node (lf 1876165) (lf 8855301948771138011194) (lf 1876165) (lf 1876165))) (node (node (lf 13892722831) (lf 3522881) (lf 945863680263340100) (lf 13892722831)) (node (lf 7583686697) (lf 963877535123947578) (lf 7231952437086679138354) (lf 7583686697)) (node (lf 50033618214931) (lf 102258474123304) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584211023) (lf 9150539936938691559502) (lf 7584211023) (lf 7584211023))) (node (node (lf 1777815) (lf 3457393) (lf 1044957723861254236) (lf 1777815)) (node (lf 35737953558569) (lf 981902377450422358) (lf 7748524331441874059332) (lf 35737953558569)) (node (lf 66526426882133) (lf 927836086473228332) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 909832137216704520) (lf 8121147479) (lf 8121147479))) (node (node (lf 1826967) (lf 107212853116956) (lf 7969759128750899150860) (lf 1826967)) (node (lf 1135012671898730652) (lf 8855220860888101011472) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1826911) (lf 9150404811357684154414) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 891817740586237988) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9740061023700435124228) (lf 3490065) (lf 1004423675128807474) (lf 9740061023700435124228)) (node (lf 102815948431499) (lf 13087653934) (lf 8560226089090658467876) (lf 102815948431499)) (node (lf 14832672909) (lf 9298023790048298139676) (lf 14832672909) (lf 14832672909)) (node (lf 15638257831) (lf 119859653066816) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724190736521) (lf 3260747) (lf 1004421477447696454) (lf 79724190736521)) (node (lf 30240126951443) (lf 1008911880586788928) (lf 9002983983354093436978) (lf 30240126951443)) (node (lf 1744981) (lf 1008908577555300392) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 9150566961834990714964) (lf 7584161873) (lf 7584161873))) (node (node (lf 6107144219) (lf 3375485) (lf 9002749773083725561864) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 1080987066810892384) (lf 9003002007648207601732) (lf 94905178124558541550665754)) (node (lf 16711950553) (lf 7822257251347178405932) (lf 16711950553) (lf 16711950553)) (node (lf 66528306077785) (lf 1099000913752653832) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1843361) (lf 1008913529384468508) (lf 8560136003903971360780) (lf 1843361)) (node (lf 141300197728441) (lf 117657408552976) (lf 141300197728441) (lf 141300197728441)) (node (lf 106389051217826615441096736) (lf 8855392014166615818286) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056863) (lf 1004423674189283364) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1597573) (lf 2023615) (lf 972882534013272102) (lf 1597573)) (node (lf 125355869642914) (lf 117658683621416) (lf 7305676355290286866468) (lf 125355869642914)) (node (lf 11953940565910645915652) (lf 8855419019271705673744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892581) (lf 1008919572671742004) (lf 1892581) (lf 1892581))) (node (node (lf 13624369291) (lf 3326247) (lf 1099000916973879352) (lf 13624369291)) (node (lf 95119232770189) (lf 123158389325876) (lf 7674692302657953431590) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 8265123215508996046876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925227) (lf 119860592590926) (lf 1925227) (lf 1925227))) (node (node (lf 1728659) (lf 3227993) (lf 1098989367538212938) (lf 1728659)) (node (lf 33538930286629) (lf 16913031292) (lf 8560262128882793775160) (lf 33538930286629)) (node (lf 134705007239381) (lf 1117009263874179112) (lf 134705007239381) (lf 134705007239381)) (node (lf 16846315699) (lf 122608163479612) (lf 16846315699) (lf 16846315699))) (node (node (lf 12684861595) (lf 107212047810576) (lf 8117450172732132589576) (lf 12684861595)) (node (lf 33539064504349) (lf 774698303698042896) (lf 8560280157574954451026) (lf 33539064504349)) (node (lf 68725718605909) (lf 8265069181109560524844) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812229816) (lf 1004413776973873164) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4630618117) (lf 17249050865) (lf 1004411579963850794) (lf 4630618117)) (node (lf 31338833174565) (lf 107213926858796) (lf 7969822192339821985828) (lf 31338833174565)) (node (lf 58829979639883) (lf 981870486713860124) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876069) (lf 136351656640566) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 3522871) (lf 1044957721713770556) (lf 10537246853)) (node (lf 131403384938639) (lf 1080963977066709046) (lf 7305757423382114566186) (lf 131403384938639)) (node (lf 132505178595473) (lf 1116987273641295912) (lf 132505178595473) (lf 132505178595473)) (node (lf 1925293) (lf 131956025983066) (lf 1925293) (lf 1925293))) (node (node (lf 5838659603) (lf 3162467) (lf 1098993765584617535) (lf 5838659603)) (node (lf 101717107859607) (lf 963886881576763476) (lf 7748569363040101335100) (lf 101717107859607)) (node (lf 65426780905495) (lf 6862972516317008347180) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320661) (lf 860285394489851912) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86441664369572614215221262) (lf 981891930814890000) (lf 7674584201973245181964) (lf 86441664369572614215221262)) (node (lf 106115557187757) (lf 7084324422609508073488) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832853149) (lf 9298167914032467279916) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 1004393987374891044) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 1004406082942500914) (lf 4765048839)) (node (lf 7046897705) (lf 1080958479508570156) (lf 8117450188125295378468) (lf 7046897705)) (node (lf 1663173) (lf 864776894657495068) (lf 1663173) (lf 1663173)) (node (lf 15369543845) (lf 138550948364346) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892706439) (lf 3227973) (lf 990899676537126980) (lf 13892706439)) (node (lf 4362444841) (lf 1008913531397734458) (lf 9002839868166017318962) (lf 4362444841)) (node (lf 102158438020456222074355730) (lf 119852807651368) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194347) (lf 9298122896727891165262) (lf 16175194347) (lf 16175194347))) (node (node (lf 1319049) (lf 3277173) (lf 1099005860212703327) (lf 1319049)) (node (lf 66524816023605) (lf 1080981569252753494) (lf 7748542345840383574084) (lf 66524816023605)) (node (lf 1549291054346977364) (lf 1080958476085526572) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16712130791) (lf 1004417075240370184) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214830097) (lf 878304192388087836) (lf 6936777489418304241676) (lf 2214830097)) (node (lf 532543) (lf 1008885487811067920) (lf 532543) (lf 532543)) (node (lf 778319) (lf 8855274920576303972398) (lf 778319) (lf 778319)) (node (lf 139105067049149) (lf 909817291058266148) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1188972292932182020) (lf 3440925) (lf 1098976173398679602) (lf 1188972292932182020)) (node (lf 8633913991695816810658) (lf 981891932828155950) (lf 8117540260117842952228) (lf 8633913991695816810658)) (node (lf 1695823) (lf 119857237147676) (lf 1695823) (lf 1695823)) (node (lf 16577781927) (lf 138551351017536) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697043081) (lf 3539279) (lf 1044957722384859206) (lf 114908697043081)) (node (lf 92487031319405306755432466) (lf 1116999922857476160) (lf 8560136028093227171896) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 954868679756480552) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192074449) (lf 9298167936022699835476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550643867) (lf 3506557) (lf 7674593206973476683784) (lf 12550643867)) (node (lf 103916399583387) (lf 1135030264486920288) (lf 8117513257211776352326) (lf 103916399583387)) (node (lf 51133398278171) (lf 105564659515436) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950812216) (lf 1004393985764278284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 303139) (lf 1134996726765027356) (lf 7748515293456293724172) (lf 303139)) (node (lf 1153027620231151776) (lf 136349106503696) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890961617) (lf 12482723892) (lf 123709890961617) (lf 123709890961617)) (node (lf 1007679) (lf 1098983323445657636) (lf 1007679) (lf 1007679)))))) (node (node (node (node (node (lf 155653) (lf 2105595) (lf 1004400584578973734) (lf 155653)) (node (lf 1368227) (lf 10939170856) (lf 9002956940865608237068) (lf 1368227)) (node (lf 614467) (lf 9150512881256066826256) (lf 614467) (lf 614467)) (node (lf 9445746397715736690848) (lf 1135012667535654964) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1812045835) (lf 3440927) (lf 1004410481391730744) (lf 1812045835)) (node (lf 3020251173) (lf 107214597963828) (lf 6936741474914936373286) (lf 3020251173)) (node (lf 43435743043599) (lf 8043708243428550230044) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282196226605860044900) (lf 9150539929242110165056) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 936836693155233932) (lf 3342673) (lf 1004417079669555274) (lf 936836693155233932)) (node (lf 837769598262853778) (lf 14228676692) (lf 8560172056890246201400) (lf 837769598262853778)) (node (lf 64327403610181) (lf 14362001448) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 8855446079352376918102) (lf 1990771) (lf 1990771))) (node (node (lf 14698111115) (lf 3441023) (lf 9002776794681489833992) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 1135043458626453624) (lf 8117513259410799607882) (lf 7010609527555859234970)) (node (lf 104576584825608357357895706) (lf 9150449846254446313516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456473) (lf 860290892316508172) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1204363) (lf 2105473) (lf 1044957720237375526) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 123158389325864) (lf 8560054952304818077732) (lf 88858040197222780681601030)) (node (lf 12027736550504854511682) (lf 9150666003643397701648) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925351) (lf 1008923970718318644) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3359023) (lf 891817742196850748) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 837769597188259894) (lf 7969930279830390702118) (lf 103915460010125)) (node (lf 62128917192783) (lf 783720896249823272) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958123) (lf 119860995244116) (lf 1958123) (lf 1958123))) (node (node (lf 14161436819) (lf 3539291) (lf 1004423677142073424) (lf 14161436819)) (node (lf 11363716799950966136882) (lf 981897979403911246) (lf 7969876248729490063420) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 1008926169741606952) (lf 14832804037) (lf 14832804037)) (node (lf 68727597867061) (lf 127558314950719) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14832345229) (lf 864780748316999696) (lf 9002956938666584981512) (lf 14832345229)) (node (lf 35738221977645) (lf 9664004112) (lf 9003056064037875679324) (lf 35738221977645)) (node (lf 68725987057693) (lf 8855392013067104190508) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 972882532268441612) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13221568645) (lf 17249018049) (lf 972882534281707562) (lf 13221568645)) (node (lf 7046766631) (lf 864785697394393132) (lf 7453331372673524531236) (lf 7046766631)) (node (lf 99740291233317385788735498) (lf 774704901304713244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852564517) (lf 8043744286519220420662) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301739535) (lf 3522875) (lf 909834889686761540) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 12483584058) (lf 8560136020396645777450) (lf 8781505959233624260750)) (node (lf 1080987069898670224) (lf 11677319208) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974445) (lf 138553498501216) (lf 1974445) (lf 1974445))) (node (node (lf 1761431) (lf 3178857) (lf 1004423677678944344) (lf 1761431)) (node (lf 9076653869361651925142) (lf 1008922877850550356) (lf 8117540273311982485564) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 8855220876281263800364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040563618513108) (lf 846751503112175624) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1826977) (lf 1116999919636250640) (lf 9002749775282748817420) (lf 1826977)) (node (lf 139100906021021) (lf 8855211853688846254096) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980386013) (lf 927837185984856110) (lf 16980386013) (lf 16980386013)) (node (lf 68727732084797) (lf 860288694903832612) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11208351879) (lf 3227913) (lf 1004413779524010034) (lf 11208351879)) (node (lf 58827026571307) (lf 1135014320024813612) (lf 7969885242734605287460) (lf 58827026571307)) (node (lf 14832771269) (lf 7084387479601361141788) (lf 14832771269) (lf 14832771269)) (node (lf 7047274535) (lf 8265123232001670463546) (lf 7047274535) (lf 7047274535))) (node (node (lf 18143082815497) (lf 3211591) (lf 1098986074036666436) (lf 18143082815497)) (node (lf 7583670289) (lf 1135014320964337722) (lf 7748515314347014651954) (lf 7583670289)) (node (lf 133605361377491) (lf 12214255656) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 9298239990318203011150) (lf 16040943791) (lf 16040943791))) (node (node (lf 1777849) (lf 3408249) (lf 6125057697579801018376) (lf 1777849)) (node (lf 16711622839) (lf 1008926174237950042) (lf 9002947964452679057476) (lf 16711622839)) (node (lf 14564384981) (lf 7822239236948668891180) (lf 14564384981) (lf 14564384981)) (node (lf 16577781975) (lf 990866691188293640) (lf 16577781975) (lf 16577781975))) (node (node (lf 6510092321) (lf 954852741669879836) (lf 7231970430594467725324) (lf 6510092321)) (node (lf 1564859) (lf 7822257235954015617040) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 113261375242286) (lf 1843297) (lf 1843297)) (node (lf 16980549853) (lf 945846088077295652) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 155655) (lf 2105535) (lf 1004406082137194534) (lf 155655)) (node (lf 29140078370853) (lf 102265520603176) (lf 6936723459416915230756) (lf 29140078370853)) (node (lf 1663171) (lf 8855391997673941401616) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 14630469684) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 3195173) (lf 1004418177973239864) (lf 9597722763)) (node (lf 24741897609229) (lf 107215269134388) (lf 9002812839971183280166) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 8265096193911231774748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803301) (lf 8855401031261475225664) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5570224147) (lf 3277139) (lf 972888576562495562) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 14631329882) (lf 7748542339243313807416) (lf 8929061901273685835922)) (node (lf 119311307530437) (lf 16912449576) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896691) (lf 9150593986731289870426) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537051025421) (lf 878287698908119056) (lf 7231970428395444469768) (lf 33537051025421)) (node (lf 9224227823600260169882) (lf 702640710196887568) (lf 9003002010946742485066) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 117659287601196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 882782499154460684) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597587) (lf 8658067521) (lf 1004400584847409194) (lf 1597587)) (node (lf 100617059360903) (lf 136347495456808) (lf 7305712384087305895972) (lf 100617059360903)) (node (lf 127008023109831) (lf 85765396955164) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 1135026961187029044) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 3309875) (lf 945860937725395004) (lf 95117487743115)) (node (lf 846771849111306380) (lf 13087719478) (lf 9002983976757023670310) (lf 846771849111306380)) (node (lf 1513271053890756686) (lf 864785690750451752) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040943787) (lf 138552693194836) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286277) (lf 3375457) (lf 1099000918584492112) (lf 1286277)) (node (lf 93694038668630720082395158) (lf 1080977171206242382) (lf 7748524327043827548220) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1117015860944044072) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1004379691844468744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 270363) (lf 927831143100301328) (lf 9003056017858387312648) (lf 270363)) (node (lf 68723839311917) (lf 1080943082922639376) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492372788973043740) (lf 8265105209906579554348) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599027) (lf 1004423672578670604) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1613957) (lf 9482761497348356702400) (lf 1044957720505810986) (lf 1613957)) (node (lf 3825541157) (lf 954870334929666092) (lf 8117414159328276348964) (lf 3825541157)) (node (lf 14698504331) (lf 7822194192156302082076) (lf 14698504331) (lf 14698504331)) (node (lf 15638241477) (lf 105565599039546) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956875) (lf 3408193) (lf 1004417079266902084) (lf 9731956875)) (node (lf 7583686701) (lf 954865386523361338) (lf 9002983978956046925866) (lf 7583686701)) (node (lf 63228026200147) (lf 1116988373152940072) (lf 63228026200147) (lf 63228026200147)) (node (lf 2072749) (lf 7896161339924160348238) (lf 2072749) (lf 2072749))) (node (node (lf 14429905047) (lf 3342697) (lf 1098997069152944216) (lf 14429905047)) (node (lf 35737953558581) (lf 1135023662652096547) (lf 9003002003250161090620) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 837764092583641132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 1004410478170505224) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1826971) (lf 107212853018652) (lf 7305676342096147333132) (lf 1826971)) (node (lf 139100905906333) (lf 7084333429808762830864) (lf 139100905906333) (lf 139100905906333)) (node (lf 14832803997) (lf 7084369475098456277038) (lf 14832803997) (lf 14832803997)) (node (lf 14020102025499227619388) (lf 882810541331480612) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 972882534818578482) (lf 13356032135)) (node (lf 102816082665643) (lf 864786796906020910) (lf 7748569349845961801764) (lf 102816082665643)) (node (lf 14832771213) (lf 9297996768450533867548) (lf 14832771213) (lf 14832771213)) (node (lf 16040927463) (lf 113262583201856) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957257) (lf 3162443) (lf 1004413780866187334) (lf 5435957257)) (node (lf 7583834129) (lf 954868685058244672) (lf 7969939293626715226162) (lf 7583834129)) (node (lf 8929188018558074372242) (lf 12482723880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855513644349823500462) (lf 9298122900026426048596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 972878685320429704) (lf 3539321) (lf 7674584199774221926408) (lf 972878685320429704)) (node (lf 33539064487979) (lf 1117012567442522202) (lf 8117540277710028996676) (lf 33539064487979)) (node (lf 136904298930389) (lf 9297978762848117375020) (lf 136904298930389) (lf 136904298930389)) (node (lf 66528440393833) (lf 1044957718224109576) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15100813469) (lf 981874339434151964) (lf 7748479264659274694668) (lf 15100813469)) (node (lf 4362575929) (lf 8855301925681393827856) (lf 4362575929) (lf 4362575929)) (node (lf 70925010313297) (lf 131953073193006) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345000124) (lf 1004421475165995044) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1106053) (lf 2056383) (lf 1004413778718703654) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1335336) (lf 9002758795676143108132) (lf 88255274414891845003001860)) (node (lf 1459212463387459588) (lf 8265105194513416765456) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 942187) (lf 16912449588) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3326245) (lf 1044940129259290680) (lf 11476787339)) (node (lf 4094009357) (lf 117658683621428) (lf 7231970444888118886438) (lf 4094009357)) (node (lf 131405532717199) (lf 8043744272225569259548) (lf 131405532717199) (lf 131405532717199)) (node (lf 136355080093924) (lf 9298167925027583557696) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1237139) (lf 3424599) (lf 1044946177043005514) (lf 1237139)) (node (lf 33538661834789) (lf 16107724912) (lf 8560226100085774745656) (lf 33538661834789)) (node (lf 134704470319301) (lf 981901273039798312) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 9298276029010826690656) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020239958042) (lf 878296495001272336) (lf 8560136001704948105224) (lf 10478164998020239958042)) (node (lf 35738222026781) (lf 8855139796094808195088) (lf 9002983999846767853648) (lf 35738222026781)) (node (lf 53332555817045) (lf 136350985551916) (lf 53332555817045) (lf 53332555817045)) (node (lf 136904835801273) (lf 1004411577950584844) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483101701) (lf 8657969249) (lf 882798991828877354) (lf 2483101701)) (node (lf 1035927981061849222) (lf 783720904101576748) (lf 6936804524210208047140) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 927827290380107804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 117659958689846) (lf 1990819) (lf 1990819))) (node (node (lf 95118293082253) (lf 3408183) (lf 990896933999181884) (lf 95118293082253)) (node (lf 91277957943849737030778894) (lf 963877534855512118) (lf 7969822195638356869162) (lf 91277957943849737030778894)) (node (lf 15101206735) (lf 981879282806915112) (lf 15101206735) (lf 15101206735)) (node (lf 1974507) (lf 136353804124246) (lf 1974507) (lf 1974507))) (node (node (lf 116558702723204) (lf 3490145) (lf 1004423677276291154) (lf 116558702723204)) (node (lf 101717107957927) (lf 1135020368882270286) (lf 7969903270327254335548) (lf 101717107957927)) (node (lf 65426915254343) (lf 1135043453861691432) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434676543674628493180980) (lf 1004393985495842824) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 221207) (lf 963859940119330832) (lf 6936714439023520940044) (lf 221207)) (node (lf 68723570810909) (lf 774698304234946576) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766869) (lf 9298140892434703007788) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315739) (lf 1098955282677751820) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1543577607) (lf 3227907) (lf 1004403883919212594) (lf 1543577607)) (node (lf 57728185999397) (lf 981891932693938220) (lf 7674728330355460833316) (lf 57728185999397)) (node (lf 1712331) (lf 6862972507520915324956) (lf 1712331) (lf 1712331)) (node (lf 1876133) (lf 9298023806540972556346) (lf 1876133) (lf 1876133))) (node (node (lf 11745222795) (lf 3547567) (lf 1004418178778546244) (lf 11745222795)) (node (lf 4362461201) (lf 981886984287633466) (lf 7305739413381651562546) (lf 4362461201)) (node (lf 102158438020456222141603906) (lf 105557411659816) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584210991) (lf 9298113889528636407886) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416376969) (lf 3482023) (lf 1098999263142838335) (lf 12416376969)) (node (lf 66524816023607) (lf 981902379597906006) (lf 7969885260326791331908) (lf 66524816023607)) (node (lf 66526963769431) (lf 954857684640104492) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 909801897895477256) (lf 8121147447) (lf 8121147447))) (node (node (lf 1564815) (lf 819744752848519196) (lf 8560054939110678544396) (lf 1564815)) (node (lf 9298023808194401632412) (lf 9150368766067990708240) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 794719) (lf 7084387489496965791790) (lf 794719) (lf 794719)) (node (lf 14020102025498824769596) (lf 891802892548751396) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1188959098322862084) (lf 3391763) (lf 1044940128856637490) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 927848737299611694) (lf 7969939285930133831716) (lf 102816082649227)) (node (lf 1613965) (lf 113260167282716) (lf 1613965) (lf 1613965)) (node (lf 16040911047) (lf 123158187999296) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 3293515) (lf 1004423676470984774) (lf 114908697059469)) (node (lf 32439284424723) (lf 1080969474624847936) (lf 9003001997752602951730) (lf 32439284424723)) (node (lf 51133264076883) (lf 1080966172666970152) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323209296) (lf 9298140914424935563348) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 6107389979) (lf 3391869) (lf 6567788562548890320904) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 1080987068958376032) (lf 9002920943954426413126) (lf 94905178124558541550600218)) (node (lf 1117015867454570708) (lf 8264979109117012951084) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528306077753) (lf 860277698176778252) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329809) (lf 1080953531236483100) (lf 9002857861673805905932) (lf 12953329809)) (node (lf 869299194305118368) (lf 119856431841296) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 106390194929471084095537184) (lf 864791188308672564) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 1044940127917113380) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1138823) (lf 1958111) (lf 1004421475300212774) (lf 1138823)) (node (lf 125355399856260) (lf 117660831105064) (lf 7453250307880231714852) (lf 125355399856260)) (node (lf 15369674949) (lf 9150566924451595370512) (lf 15369674949) (lf 15369674949)) (node (lf 1925349) (lf 1080977167783411764) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3162411) (lf 882810542942093372) (lf 13624500363)) (node (lf 11611234469) (lf 131952334995508) (lf 7748479278952925855782) (lf 11611234469)) (node (lf 8781650092566125297806) (lf 9150566931048665137180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449960523) (lf 123159127523406) (lf 7449960523) (lf 7449960523))) (node (node (lf 12013723795) (lf 3277145) (lf 1099000918181838922) (lf 12013723795)) (node (lf 64325524332597) (lf 954876381639639118) (lf 9002983986652628320312) (lf 64325524332597)) (node (lf 14832836821) (lf 1135023662652096552) (lf 14832836821) (lf 14832836821)) (node (lf 16309182643) (lf 105015977697340) (lf 16309182643) (lf 16309182643))) (node (node (lf 14832345243) (lf 819744752043212816) (lf 9002893888271801679880) (lf 14832345243)) (node (lf 68723570860085) (lf 783705503087001616) (lf 9003002015344788996178) (lf 68723570860085)) (node (lf 51133398294557) (lf 8855364991469339918380) (lf 51133398294557) (lf 51133398294557)) (node (lf 9187586568371679461560) (lf 936853735249412108) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630814725) (lf 17249050849) (lf 1004413778987139114) (lf 4630814725)) (node (lf 22542605918217) (lf 819749701120606252) (lf 8560118002699601379364) (lf 22542605918217)) (node (lf 12175328519692063694914) (lf 1008892084880736284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852597349) (lf 7896161326730020814902) (lf 7852597349) (lf 7852597349))) (node (node (lf 11611119757) (lf 3359035) (lf 1099000917242314812) (lf 11611119757)) (node (lf 855780147877691534) (lf 1080971125167358006) (lf 7453331375972059414570) (lf 855780147877691534)) (node (lf 16175079633) (lf 1135001672419213352) (lf 16175079633) (lf 16175079633)) (node (lf 16980517093) (lf 136354072559706) (lf 16980517093) (lf 16980517093))) (node (node (lf 5838921751) (lf 3195235) (lf 1098993765584724050) (lf 5838921751)) (node (lf 135802102669479) (lf 981901273039798307) (lf 8117504244514963456060) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 7084333445201925619756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576213) (lf 1004400582565707784) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1319067) (lf 1008895936393117712) (lf 7748371178268217606156) (lf 1319067)) (node (lf 106115557187741) (lf 94567664025616) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766813) (lf 9150666019036560490540) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 860280998322323492) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9597689991) (lf 3326211) (lf 882810542271004722) (lf 9597689991)) (node (lf 7046766601) (lf 1080971124496269356) (lf 9002893903664964468772) (lf 7046766601)) (node (lf 13624713357) (lf 10469408796) (lf 13624713357) (lf 13624713357)) (node (lf 1892455) (lf 8265096210403906191418) (lf 1892455) (lf 1892455))) (node (node (lf 13892968591) (lf 3260741) (lf 1004423676336767044) (lf 13892968591)) (node (lf 3020234769) (lf 1080966176089964602) (lf 7969840214434912895026) (lf 3020234769)) (node (lf 120410953392339) (lf 123151745187880) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194343) (lf 9298140911126400680014) (lf 16175194343) (lf 16175194343))) (node (node (lf 1515681) (lf 3309941) (lf 1099005867393450088) (lf 1515681)) (node (lf 66524279119913) (lf 1080981571400237142) (lf 7969903274725300846660) (lf 66524279119913)) (node (lf 1549304248486510676) (lf 1135001672419278892) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16712130775) (lf 1004418174752014344) (lf 16712130775) (lf 16712130775))) (node (node (lf 4362346525) (lf 864780749122306076) (lf 7305739392490930634764) (lf 4362346525)) (node (lf 516155) (lf 1080943082922737680) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 9297996778346138517550) (lf 1843423) (lf 1843423)) (node (lf 17249050869) (lf 1004413778584485924) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 9731907719) (lf 3490077) (lf 1099000916571226162) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 1008913530592428078) (lf 8560262117887677497380) (lf 8633859947400709554314)) (node (lf 44535523139655) (lf 123155772080156) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503777959) (lf 8855365002464456196160) (lf 15503777959) (lf 15503777959))) (node (node (lf 114909770817673) (lf 3178833) (lf 1098987168514752575) (lf 114909770817673)) (node (lf 102816619585683) (lf 1135012670153392192) (lf 9002857885863061717048) (lf 102816619585683)) (node (lf 64327672045651) (lf 963875879145439272) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952553) (lf 9298276022413756923988) (lf 17248952553) (lf 17248952553))) (node (node (lf 14698127515) (lf 3539325) (lf 7969741112153366380552) (lf 14698127515)) (node (lf 138001394393259) (lf 1117024659922944112) (lf 9002956972751445442630) (lf 138001394393259)) (node (lf 67626206978123) (lf 7822284272944942678060) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643491687329514818043960) (lf 860280996711710732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 319523) (lf 1135014318951071772) (lf 9002902897670079692812) (lf 319523)) (node (lf 1153027620231119008) (lf 138548129792016) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005191888) (lf 954865381221548084) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 974959) (lf 1098968476817285156) (lf 974959) (lf 974959)))))) (node (node (node (node (node (lf 286725) (lf 2105591) (lf 860288695038050342) (lf 286725)) (node (lf 1400995) (lf 13086654504) (lf 9002983962463372509196) (lf 1400995)) (node (lf 680003) (lf 7896161305839299887120) (lf 680003) (lf 680003)) (node (lf 843877) (lf 13825065012) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3490079) (lf 1004411580903374904) (lf 2885787659)) (node (lf 4094009387) (lf 102265520603188) (lf 6789203551122010554406) (lf 4094009387)) (node (lf 100948774286038799349235726) (lf 8265069172313467502620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13282160193960349040680) (lf 9298113881832055013440) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 936836693155233928) (lf 3162451) (lf 945866978798223434) (lf 936836693155233928)) (node (lf 1089973376620322978) (lf 14362632278) (lf 7453376419664914595896) (lf 1089973376620322978)) (node (lf 64327672045637) (lf 15033172008) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679251) (lf 9150593984532266614870) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698373275) (lf 3506559) (lf 7969795155348894924808) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 702640709391581200) (lf 9002956974950468698186) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 9298023798844391161900) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 846753702135431180) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335435) (lf 8658067577) (lf 1098983323579875366) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 131952334995496) (lf 9002776810074652622884) (lf 88859811120685952419553314)) (node (lf 12027664488512300269574) (lf 9298239956233342550032) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990887) (lf 1080981565829988404) (lf 1990887) (lf 1990887))) (node (node (lf 9887580933094851559428) (lf 3162419) (lf 1004411581171810364) (lf 9887580933094851559428)) (node (lf 12684992677) (lf 878304194132918326) (lf 8560226090190170095654) (lf 12684992677)) (node (lf 53331750412305) (lf 94561490010152) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056427) (lf 123159530176596) (lf 2056427) (lf 2056427))) (node (node (lf 1286291) (lf 3244381) (lf 1044949475577888848) (lf 1286291)) (node (lf 1499191) (lf 981897981551394894) (lf 8560172059089269456956) (lf 1499191)) (node (lf 16443482325) (lf 1080983764853276712) (lf 16443482325) (lf 16443482325)) (node (lf 66528306044981) (lf 127556167467103) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14832607389) (lf 878307490117713936) (lf 8560262102494514708488) (lf 14832607389)) (node (lf 35738221977629) (lf 927820693310341136) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 9150539918246993887276) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 972854491702034444) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1155205) (lf 17248952545) (lf 1004421475568648234) (lf 1155205)) (node (lf 31338833174537) (lf 878307491996762156) (lf 7674692301558441803812) (lf 31338833174537)) (node (lf 14698537163) (lf 6715389547731715719196) (lf 14698537163) (lf 14698537163)) (node (lf 6778560549) (lf 8265105215404137693238) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301723147) (lf 3277117) (lf 909834883244310596) (lf 5301723147)) (node (lf 3154485289) (lf 13087752250) (lf 9002902914162754109482) (lf 3154485289)) (node (lf 1728595) (lf 954858784151683112) (lf 1728595) (lf 1728595)) (node (lf 2072805) (lf 136355548954736) (lf 2072805) (lf 2072805))) (node (node (lf 12282159251) (lf 3211625) (lf 1044953873624399960) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1080980469741125716) (lf 8560262131081817030716) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9150368781461153497132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982863588) (lf 1004406080123928584) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269911) (lf 1134996725959720976) (lf 6936723446222775697420) (lf 1269911)) (node (lf 106115557073053) (lf 9150359758868735950864) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101304989) (lf 1008901980485484590) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558109) (lf 1004403882979688484) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 1004417078058942514) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 107214061076526) (lf 9002902910864219226148) (lf 90067113590792198824411146)) (node (lf 1712325) (lf 102265050841116) (lf 1712325) (lf 1712325)) (node (lf 7449927751) (lf 9150566947541339553850) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140957193) (lf 3227975) (lf 1098986069003329604) (lf 1140957193)) (node (lf 4362412049) (lf 12886237248) (lf 9002902918560800620594) (lf 4362412049)) (node (lf 120410953375891) (lf 954863182198259752) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 9298276019115222040654) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416458889) (lf 3424633) (lf 6272631650169745866760) (lf 12416458889)) (node (lf 16711688377) (lf 1008926176385433690) (lf 7969939303522319876164) (lf 16711688377)) (node (lf 136904298930391) (lf 8264961094718503436332) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 1004423672310235144) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319069) (lf 954870333855924252) (lf 7305757406889440149516) (lf 1319069)) (node (lf 1564855) (lf 7896044212248988041232) (lf 1564855) (lf 1564855)) (node (lf 53332555800657) (lf 116559910174766) (lf 53332555800657) (lf 53332555800657)) (node (lf 16980549821) (lf 1004418176631062564) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 155659) (lf 2056439) (lf 882810541465698342) (lf 155659)) (node (lf 88253503491431971867082756) (lf 107214866432040) (lf 7674593222366639472676) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 9150539902853831098384) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 15033172020) (lf 942183) (lf 942183))) (node (node (lf 10403029131) (lf 3227941) (lf 972882535221231672) (lf 10403029131)) (node (lf 33538124898317) (lf 1597492) (lf 6936804525309719674918) (lf 33538124898317)) (node (lf 114912858300615) (lf 8855392004271011168284) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117024664621465828) (lf 8265123235300205346880) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570256915) (lf 3342675) (lf 1004421477716131914) (lf 5570256915)) (node (lf 33538930286643) (lf 15033720928) (lf 7969903268128231079992) (lf 33538930286643)) (node (lf 14564368595) (lf 963883575726948392) (lf 14564368595) (lf 14564368595)) (node (lf 16846332147) (lf 9298167939321234718810) (lf 16846332147) (lf 16846332147))) (node (node (lf 51129237069837) (lf 89619861667856) (lf 7305757404690416893960) (lf 51129237069837)) (node (lf 1548349) (lf 6715317483540607893520) (lf 9003056054142271029322) (lf 1548349)) (node (lf 9224371956933029609626) (lf 119858310889516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 1004410478438940684) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 7158066364012550996100) (lf 8658034801) (lf 1004403883382341674) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 136352529055784) (lf 7748434241857140441124) (lf 819750800901554310)) (node (lf 1035945575865442498) (lf 819740897712603164) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925315) (lf 1135030259721961524) (lf 1925315) (lf 1925315))) (node (node (lf 9731940491) (lf 3391797) (lf 1004418178241675324) (lf 9731940491)) (node (lf 1433647) (lf 927841589735833654) (lf 9003001991155533185062) (lf 1433647)) (node (lf 1513262256791076880) (lf 11543085096) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846250155) (lf 119861129461846) (lf 16846250155) (lf 16846250155))) (node (node (lf 1745053) (lf 3408225) (lf 972892981051457618) (lf 1745053)) (node (lf 93696104730989123407855654) (lf 1080977173353726030) (lf 8560181066288524214332) (lf 93696104730989123407855654)) (node (lf 48934106587207) (lf 1135030259721961512) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389332) (lf 860277697908342792) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 270359) (lf 927848735286345744) (lf 6125057699778824273932) (lf 270359)) (node (lf 68723839311901) (lf 1116971880478474256) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890978005) (lf 8855401020266358947884) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 1044940126306500620) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 1098971775352168490) (lf 13221798021)) (node (lf 2751766537) (lf 963864889196724268) (lf 8560136017098110894116) (lf 2751766537)) (node (lf 129207314800843) (lf 8264916049926136627228) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241445) (lf 7822284280641524072506) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 3440961) (lf 945863679390810175) (lf 9731956871)) (node (lf 4362461225) (lf 954870335869190202) (lf 9003001993354556440618) (lf 4362461225)) (node (lf 50033483997203) (lf 1135002771930857512) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135039063198040236) (lf 8043735292514105196622) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1237129) (lf 3506539) (lf 1099000919121363032) (lf 1237129)) (node (lf 31339772813353) (lf 1135023665269669972) (lf 9003056046445689634876) (lf 31339772813353)) (node (lf 1777753) (lf 864785690750517292) (lf 1777753) (lf 1777753)) (node (lf 1135043461982748884) (lf 891817738707189768) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237135) (lf 878296495806578716) (lf 7674611223571009454092) (lf 1237135)) (node (lf 864795044787617948) (lf 95667175669776) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16980353181) (lf 100067235512366) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 882795693293994020) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7305658333200028598407) (lf 3293453) (lf 1004421476105519154) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 878307492130979886) (lf 7969930278730879074340) (lf 96218878664843)) (node (lf 1712269) (lf 105563585773596) (lf 1712269) (lf 1712269)) (node (lf 16577798375) (lf 116561118134336) (lf 16577798375) (lf 16577798375))) (node (node (lf 5436088337) (lf 3195211) (lf 1004417079401119814) (lf 5436088337)) (node (lf 1466419) (lf 954870336271843392) (lf 9002956961756329164850) (lf 1466419)) (node (lf 8929206032956583854226) (lf 963872580610506792) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1974385) (lf 8265123246295321624660) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 3187075) (lf 7969732104954111623176) (lf 1269787)) (node (lf 67623924949035) (lf 1135026963804553306) (lf 9002983993249698086980) (lf 67623924949035)) (node (lf 15101272277) (lf 7084387488397454164012) (lf 15101272277) (lf 15101272277)) (node (lf 70926621122665) (lf 1098983321566609416) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1319057) (lf 981891931620196380) (lf 7969840193544191967244) (lf 1319057)) (node (lf 96718788228421268288241696) (lf 113259361976336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332555735073) (lf 136351119769646) (lf 53332555735073) (lf 53332555735073)) (node (lf 1056891) (lf 990896932388569124) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1138821) (lf 2023663) (lf 1004417077253636134) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1597480) (lf 6936741473815424745508) (lf 88255274414894044026257412)) (node (lf 1459221259480481796) (lf 8855401004873196158992) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 876579) (lf 963883575726948404) (lf 876579) (lf 876579))) (node (node (lf 13624270987) (lf 3162407) (lf 1044957721445335096) (lf 13624270987)) (node (lf 33538124849165) (lf 117660831105076) (lf 7305757421183091310630) (lf 33538124849165)) (node (lf 131405532684431) (lf 8265105201110486532124) (lf 131405532684431) (lf 131405532684431)) (node (lf 136355549880550) (lf 116562057658446) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1269907) (lf 3490135) (lf 1044946171204460618) (lf 1269907)) (node (lf 64325524299827) (lf 16644333688) (lf 7969939296925250109496) (lf 64325524299827)) (node (lf 14295916741) (lf 1008922871206674472) (lf 14295916741) (lf 14295916741)) (node (lf 16577880243) (lf 122606552866852) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663781805736280076) (lf 878297594512916496) (lf 7748515291257270468616) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 9150287701274697891856) (lf 8117540285406610391122) (lf 68723839311931)) (node (lf 68725987057755) (lf 138550008840236) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 909832137485139980) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4630585349) (lf 8657838145) (lf 1004410480452206634) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 878297596391964716) (lf 7674674287159932289060) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 954848888546983964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603))) (node (node (lf 10537279629) (lf 3424567) (lf 1004423675799896124) (lf 10537279629)) (node (lf 96218744414351) (lf 981891933365026870) (lf 9002839863767970807850) (lf 96218744414351)) (node (lf 16174948559) (lf 1008900880973791272) (lf 16174948559) (lf 16174948559)) (node (lf 2072811) (lf 138552827412566) (lf 2072811) (lf 2072811))) (node (node (lf 1237015) (lf 3514795) (lf 1044950569250971730) (lf 1237015)) (node (lf 101717107957911) (lf 963886874261880867) (lf 8560199080687033729084) (lf 101717107957911)) (node (lf 48934106488855) (lf 783720896652492844) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676557187076642734132) (lf 860280996443275272) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 778267) (lf 963877532305375248) (lf 7231862344203410636812) (lf 778267)) (node (lf 68723570745373) (lf 6715389541134645952528) (lf 68723570745373) (lf 68723570745373)) (node (lf 121510733455517) (lf 8855446056262632734764) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315707) (lf 1099000914021089292) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 860290894866645042) (lf 2617319431)) (node (lf 57727112224777) (lf 1008900885470511148) (lf 7748515306650433257508) (lf 57727112224777)) (node (lf 14027415693) (lf 95667980976156) (lf 14027415693) (lf 14027415693)) (node (lf 16443547845) (lf 119859250413626) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892706443) (lf 3178821) (lf 972885278027612228) (lf 13892706443)) (node (lf 7583834159) (lf 981891933633462330) (lf 7748461271151486107698) (lf 7583834159)) (node (lf 102158438002440724053245970) (lf 426024) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449960527) (lf 8265105228598277226574) (lf 7449960527) (lf 7449960527))) (node (node (lf 14563860617) (lf 3178869) (lf 1099000919389798492) (lf 14563860617)) (node (lf 66524279136297) (lf 1008923975214694486) (lf 8117459212916736180292) (lf 66524279136297)) (node (lf 66526963769429) (lf 981879282806980652) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 1004413776705437704) (lf 7986667575) (lf 7986667575))) (node (node (lf 1826959) (lf 878301993364799516) (lf 9002776796880513089548) (lf 1826959)) (node (lf 1135011022429847708) (lf 9664102416) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 778331) (lf 102266258800686) (lf 778331) (lf 778331)) (node (lf 16980599029) (lf 1004411579561197604) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 9740061023700435124228) (lf 3375389) (lf 1044957721042681906) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 954870335063883822) (lf 8117513238520078680100) (lf 129205167055019)) (node (lf 1810573) (lf 116558702215196) (lf 1810573) (lf 1810573)) (node (lf 16040911015) (lf 131954281152576) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 3342667) (lf 1044943978019749958) (lf 114908697059465)) (node (lf 92487031319406406334308386) (lf 1080971125838446656) (lf 7231970454783723536440) (lf 92487031319406406334308386)) (node (lf 48933972369477) (lf 12885426216) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194345) (lf 8855446078252865290324) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537361555) (lf 3416479) (lf 6789149491433807593480) (lf 10537361555)) (node (lf 103916399648939) (lf 1117015865977405536) (lf 9002947965552190685254) (lf 103916399648939)) (node (lf 1794139) (lf 8855274919476792344620) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 738667311078342668) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15100813457) (lf 1080971123422527516) (lf 7305793435686459179020) (lf 15100813457)) (node (lf 1153027620231151800) (lf 123154966773776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106390194929471084095471648) (lf 1135007169977434164) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007727) (lf 1044925280483532836) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1204359) (lf 1958079) (lf 990896932522786854) (lf 1204359)) (node (lf 1026915284114751620) (lf 119857706909736) (lf 7674611236765148987428) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 9298140877041540218896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 981901273039798324) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3195179) (lf 882808887433527356) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 131954482479156) (lf 8117414160427787976742) (lf 103915460059277)) (node (lf 8781650092566125265038) (lf 9298140883638609985564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255266891) (lf 131955220676686) (lf 8255266891) (lf 8255266891))) (node (node (lf 14161207443) (lf 3359067) (lf 1004418179583852624) (lf 14161207443)) (node (lf 64325255864357) (lf 954876383787122766) (lf 7305793462074738245692) (lf 64325255864357)) (node (lf 134704738771141) (lf 1008923970718318632) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 122608700391487) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386186381) (lf 878301992559493136) (lf 7969930263337716285448) (lf 103914386186381)) (node (lf 33539064438813) (lf 79168327188496) (lf 9003056058540317540434) (lf 33539064438813)) (node (lf 68725718605853) (lf 7896161321232462676012) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302006923448) (lf 1004417075508805644) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 9463472261) (lf 17249050817) (lf 936853737262678058) (lf 9463472261)) (node (lf 57727112241189) (lf 878301994438541356) (lf 9002839860469435924516) (lf 57727112241189)) (node (lf 12175256455500754599946) (lf 1116978477548240924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047258181) (lf 8265096208204882935862) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 3391803) (lf 891820491177246788) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 1116999922186387510) (lf 7674692304856976687146) (lf 1071961176664260774)) (node (lf 15101206673) (lf 95661001654312) (lf 15101206673) (lf 15101206673)) (node (lf 1974501) (lf 138553095848026) (lf 1974501) (lf 1974501))) (node (node (lf 1237139) (lf 3260771) (lf 1099000918718709842) (lf 1237139)) (node (lf 135802102669463) (lf 981901277938794580) (lf 8560226102284798001212) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 95669054717996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 860288693024784392) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319063) (lf 1008913528579162128) (lf 7969732107153134878732) (lf 1319063)) (node (lf 139101174472891) (lf 7600833256674315042832) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101305045) (lf 819750793317351470) (lf 15101305045) (lf 15101305045)) (node (lf 9298289549712696230074) (lf 1004396186398179364) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 1004410480989077554) (lf 10134560903)) (node (lf 57728185999369) (lf 1116987276527599660) (lf 7453376408669798318116) (lf 57728185999369)) (node (lf 1810635) (lf 981870486713958428) (lf 1810635) (lf 1810635)) (node (lf 7449944167) (lf 9298113878533520130106) (lf 7449944167) (lf 7449944167))) (node (node (lf 7600842263877932630150) (lf 3293509) (lf 1044942878508122180) (lf 7600842263877932630150)) (node (lf 7583670313) (lf 1080971125435793466) (lf 8117414167024857743410) (lf 7583670313)) (node (lf 133605092925651) (lf 131948911951912) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194319) (lf 9150593980134220103758) (lf 16175194319) (lf 16175194319))) (node (node (lf 1777825) (lf 3342709) (lf 6051162634893771505672) (lf 1777825)) (node (lf 66524816023593) (lf 1117010368419266646) (lf 8117477227315245695044) (lf 66524816023593)) (node (lf 1549304248956297302) (lf 6863008545114027376684) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130743) (lf 972882532000006152) (lf 16712130743) (lf 16712130743))) (node (node (lf 6509830173) (lf 10940022812) (lf 7748461250260765179916) (lf 6509830173)) (node (lf 516151) (lf 100065222246416) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 105564793733166) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 936853736860024868) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9731907717) (lf 3522845) (lf 860290895269298232) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 1080971124630487086) (lf 9002983975657512042532) (lf 8633913990596238000266)) (node (lf 61028331806795) (lf 131951865233436) (lf 61028331806795) (lf 61028331806795)) (node (lf 1908841) (lf 8043735284817523802176) (lf 1908841) (lf 1908841))) (node (node (lf 720655664502898824) (lf 3211601) (lf 1098987173548294214) (lf 720655664502898824)) (node (lf 133603213631667) (lf 13825761358) (lf 7305793459875714990136) (lf 133603213631667)) (node (lf 64327135158341) (lf 1080969471201902632) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175145169) (lf 8265123247394833252438) (lf 16175145169) (lf 16175145169))) (node (node (lf 12550627475) (lf 3359103) (lf 8560036922513145774088) (lf 12550627475)) (node (lf 138001394393243) (lf 1117024662070427760) (lf 9002983994349209714758) (lf 138001394393243)) (node (lf 51133398212635) (lf 8043645201829859950636) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445145505848) (lf 1004396184787566604) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 352291) (lf 94568939094056) (lf 7748569336651822268428) (lf 352291)) (node (lf 1597507) (lf 7822347307946563190800) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 1135009369000722484) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 974943) (lf 1099000915631702052) (lf 974943) (lf 974943)))))))
set_option maxRecDepth 524288 in
private def p36144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237aa3bc1bd038e05b2a3ac65b009e087210cc049043151ce32887e70e8d46ae28d8748a347013c9e7519ba34646ac27f919aa8e3189431387bea78b19f49e2546f8c9219cc3d6546d8aae17d2a35c3e3109607e41fc5469909612fc3015467909607e41fd546581a20412a31c3cb28c320fc1fd545f905a0fbaa2ec5d5106a12ac2fb545b83ea0feaa2cd3e31115515e3d688391045515620585e30bc210daa29c1f7287518164258604a8a31e1c3c98822914f022c134410992de229a081c1090382040aa10c203284118162ee81f90c09513e09284f086630f7c198544d90a22362a25c64f279d512601b8416860300bc0a483010689511e02493ce914b26044525445925e510e4bb8878a88307c4a1fc14502d91eb63d787ad0c7150f60fa943b81a2041a119c20504654f1610293c4a8730f8c422836307f950de1f183fca86b07d4084449d8bc6037424e54338f6a138c2c6543191a224d649b8934a85f011ca16c115005d50ae0a181f106c205b2a14c7ab02ea0dcaa13c3e50f76509636d8822a847177c1f287bd10455086025821ca83f0344a09c1f501fd502e38686390eb61d2a984c6410429251e335805b0855238e04c862b0c521894140889782fe00ba431ca6f10b701dc429c88d10a325c4431441b81f60202109d4130c76188c30f8651263a084c8c4885b08364c3c2028655247607ec12b93092522199402b86532606502c428889704560c9c429821506321d3c96c4853911a214c431894711c54c263299308a83b016403c53098426462432a923b04ae07ec42d8651263a18ec311861f26064c24a0e8a6f042a0a0c190831925f24b6408c830b06120ddc0a692b5281a47840d1816d03e21b1c1ec541d84264624981885b08364c3c202863b2839502e0fd888b11ae251410a84190e521a22984c21323124c0c32a923b04ae216c20d930f080a18eca0584172612505646c805910a6218c03c540b8c42186c036843491c707f4332824b00ae08a403b82d90d0d1e863d988228f3b1e84403879c90b700dc01a94212605106e42d84010835216e20d88e311be216c449865504264624328931d0c76188c30f923b03f6095c10a846306420c648f092f925b2503408c830b06ee4ad2471c63b082d227612b8a6e8427194c98186552476238c109863b2816237c42d8893113a478404892b5281f09441428a6e913b18ec328931d0426194c981940b11be216c4498655247607ec47180250c46187ca07930f113a4ad41288a6f042a0a5c18c92f9282a4b6244ec8df10b6224c46b8851113a195491d81fb0ca64c0c041801d0c46186ca06828d0d4208fc1349291055e08caa07d08f2122025e04d80972811502e200841700764784047940a8427084c20dc6532605084e0208655247600f40fd82130ca24c7431d86230c4200bc20d88df10b6224c12882150632046496c441b8802106c27f811b262d084e10988e38caa194c91d803d2605068605f819903420762109c8e3281e018494881fd003e194498e863b0c46187c11f8213042a0c8418c92f925b20c2c1bb82852569238e031930900a2007c4719303283e508632d923aa83f014403193091116214444b8061252207f4331823f0452507c15892b491c7224c42d88df1116214447186630806194498e863b0c42187c21584190a5a13cc27f84ed262d507e03193090cc60184948888b10a2225c02881fd047e08a415786230c3a1b2c13e541d9126216c46f8416a823504444e541b91be216c449941984a229baa0bc769029a0d12a0ac3770615504e324931a91db23b4a08c96f11ad503e32a923aa81b00ec0ff828d0c8e084aa05c401211e424420b803b006e47848c4808d2813056c0a781d8a80f1bf437b8822a80b1c6c3de830aa8071da40a68548a8031e0c3c48822a7ff1b8416153fd8efe22cc4c08962a7f71ec42c653f98c9e086a9fbc091017d4fd62ee86048f231e143c88822a7e719cc19d80690469045608b811503b14fc61018218a7cb4f9444b449d8dd612729f7c3e905814fb62f186eb09414eee10493ba9137178c24e485f90be226a9f5c96f11d94fa642888e2a7cf001c000866504514f964b78944a7c725bc44e53e191ca23ba486c14503b1215e42b890ca7bf002400093dd8cc610a29edc853128d22ae42b88aa91cb214c4724899913225c445453d992e2226215ec3e9057923d642d88f4a7af22644b8889ea7ab14849e853d392de225a9e8c409083d4f3e101821ea79b199434453cb8236143c09a41498292051c017413f828204fc01743fb87c60fea9e4c7b102fa16329e3c6490e054f160368234a7870ef40f583faa78322f44c089728e9f046418447498e9e187c3a453bf840a0adc13c53bd8732393a9ddc1190e260c229dcc1bf038e06aa9dbc1e7028605b29dac63d0eea1cba9d9c17b02f24ed29d8c1c1039206aa537c1fb0425269e53789a727614b868ed91b5063247d24d3c9a724a20c449704a6fa7660c74187831b2465270e406880502f60e224d3c313063e48aa4cbc99715ee269c16c8a6e932f265c53f82d513854ec69d993b0a76b0464017863306154ece9d98317064248a29d9d23f062a4b6a9d8d23525a20c6497e499785ae0bb44cb53af901a202c9d6c06500d207629d5d3ab0aae154c77f53ab9e1a154478053a9808e04d29d3c1e507dd) (ReplayFast.packedGroup 6 0x51a24b0c20528dd256e1ed945e92ab1004a2448a78d42229a49bc40327b924ae0fd9308883700fc20d49238c82503a107c1fb041d09ae0ff826a84d307fc1344445880a11122fbc5d50bed109620184248857100c215433387be0cca115c1fd0455089e0fe8226845307f4114422583fa0892220c40508810cbe1ef832e865b0f7c196437187ba0dc215ac3e1056908560fd8214842307ec108421783f6085a17dc20105f50bde10082f691ab0f6c9d343ef87b60fba20bc401082d104e200841289af101c26b44278806109a214c4030851135620384d489b7101c26d45858bae1612244c5db0911220646a888091a7235446948c591aa231245dc8d5117506ee49b81ba922324dc488487d926e21f247cc93711f1232649b892290e724dc43940139192004a44ac8c9112921c6464887090d32324434485992562162481c92b120521be495886e92a725544a948b192d222c248ac9691229044e4bb811292a325dc4ba492192ee248245fc977117d22be4bb88ae927b260449e485d9302217248fc981123d22f64c088bc91672604459494f92a2256a494c951125124764a8891c918f2544463492792c2249a480c961120123c64b088f090db2584436491992e2246247fc97111fd22264b78888909f25bc427490792de241a401c9891005250e4c188029283261c401493f930a200a49ec97f10051a8e4a786a28c3324fc30c493b927a1862444c93b0c31221e4a18618910b250430c41bb910e06ea440c889037521d644281ba90bb22040dd411390ea044a009c85d0025216642c801290ab2154009484f909e004a43cc1df0baa17dc497897710f253721b9c3dd06e50dd61ee83748b07175c2c1453d8bb214f229fc5d90a7d121e2ed8486891b176c246448b8bb6122a21fc405087d110e2028442887b101421e44d9880e13622fac5d50be917c62ea85f08be717542f954e583ca5392a66c3e52999107e204841ea7f7177c9fd54a987c652a21fec1f907f952ce10294b2a8f71784a3d54ab87ca52aaa4bc0b7292d52e620794b88433080c10c545d83c65172a3cc6a128f151960fa9464a89f1c74a27540584125012a14c3dd28514fe610193f8928f100c4a354338bbe50ca9ffc3e927fd4f5632693d4a79316f49e454ef80964fc215fc3e9057d0b161f482c4843b080c10e421b8406086a250c5e3094109e6103827884fb081c13e427b840e09ea2c4c5df0b11114620684508e9f08243a7449b8bc6126a24cc5e30931127e2f1849e86870f9c1a1434787ce0d1a1a4c3e7069113a620784e8871b0f941c6438787ca0e1a1c2c3e5070908d61028234846308141184237840a08da13fc20704fd4efe04a93be860b0824182430984120c22278c40f09e113ae20784ea845f08141174435881610d22a6c5e10a99152e2f0854a8a9317842a4434187ce0d021a2c3e706894f0e1f293c2861b0824186430784120c1a185c20906150a061038280886f102c21b4433881610ca217c40b085d10c6205843089df103c27745458bc215122a3c5e10a8d0fde1f183f687f30f8c1fc43f587c60fd2300c5dd0c0116462ef85908b1b177c2c6458b8bbe162a2c7c5df0b1d17fe2ee85fe8bfb17742fe46038bba180aa73c40b29dd52ee1b294e68093195402454b1881e52c2a48c207292118de31b94baaa0b1964a105475840651d2a31c1eb28c5500e2f09402a82f0f9ca0b53f3840a4fcaa81c6e10e05540608394ff80ca08ca160c22f046a19dc1604883910606eaa7ec19b03b1245e49b8916916f25a445b54fb83de041aa7cc22f0462005430d821ca9ef1ccc20c895d91be2572a7ac1eb07f553ce0f883faa9e31acc35e86388577208c15d81d8a9df01b433e8436a9db036406a802e8833100420c54eb803618849e754e98c52008c11954e787ce1d7c0a18344a9cb175441b85f497db0b7416f8bec89db103c27654e387d203449ff54e18406010ca59861b279d537e0ee839529bb05c40ca54db830a03340ec54d990621764a6784c9123e24844c08977125a244ca3681af0a79535e3248694a9ab20c42ab85a31d22534e0ef94d19272065443fc8d510fd533e0ba87ab0992160aa66c7b3070d17e62ea85f8a997155c2a98d1e883f011420f54c98bc217742ba54c78ce61a52a62c6dd0db618e2a61c3e702860d02a60c93112cf25a44b34e918baa077c2d185f49d1b3a0c74684c91d2152fe3398690a347196c8d144ed8e3a049427654bd90765094a5786388093012415493cea97718a4011823487130f941c448a39192228aa5cc11b09dd52dea5794b2a96b3fcc7f384f51fd952ce0308234a963177c2f084e8a95f19ec33b882285f3080417c54ad881e046c27654ab8f660e22a12c83b284952a641f83f8a94f103c27654a58cc60164a51c68900f252864a588679256219aa4fc1ef02d952760a18346a937102c3388432a6cb4d649b0847d26c9526610286730461525e0f483c50b9e524a1c5c3e5071552561f287b30715524e0bd81aaa9231ac404e827ea91f209c39287cea91b07a405a810485870fa4161548b87c607ac1fa421f8406196410f54898c7e1a22133c1ff010e099aa43c2bf290b1ba43728638a90714bc2ae441588021052a40c1ff010e09aa1fec84b07f951fe31f8418a8fb203c402879ea8f705142a4547983fe022c13548df9256)) (q (ReplayFast.packedGroup 6 0xf9c1789671abde400ab37c3e707d259b6030822eacd70ea44ad566987ba1e9c49e4dfbacd238041cb8dfaacd30e741d48e4caccf0e5c09e875705e20d34198895b1166232ab32d6652cce3a742548bf6accf12ac2528beeaccb2fe474f84a71d81598e62e8e15074637eab30c03d08265564537471b840e081415f47178e361c5ab2fc75505e20d4419755c1805e53b4ae0565d908e07dc2618602acb707dc261884727e959660e0889aacaf071c2c855e78b2e1e9441581df2afe0ed4af35655816e07a40d5565383e20fd2b28c07910a60852b27c057006e01e4b26d44d0829592e0c387bd0b19592641c87410f3557a641595e8ac8f210c3cd5645819a033c0175643908658ea0bbc17902ee565e03f9596ac8307cca9bc83d2a6d58fe0b887a706e557460fc95d0ac7b20ac2cb85f6ac7707b43005639908616fc3005637878e0fea9d7c809275e0b0ab1ac757027a0ccab19c2c30dca20249e15577876e098cabb56318b4a065a460c8b7118158be25f943c917f22fc4a1562d912a221ab15c5a51a3958a62d2954cac4f191c20c54cfa99e1f52aa6c3a32a995896b12825d049e48f2b12d18b04a245a23fec9311266259c4a9877f0ffa1bd2a17c091040e50ba611cc231d8d588e2528c7eac43077c0b985992a4b54942fa4eb79d6e155475e85971d953ade63c85a51d6d587e0a6854cac3b1e94a9f41238ea61dea08fc123023e0762788c3e502f60762771c17b0715309640287b70f764f1c31c4133826604ac0174c23894a3a82602cc051e2230942538ee2980b301425584a91dbd301661184a51809586e37580dd093d5866321841712ba1cbaaecc13d2bb1585eaf789a6ac2b0244b0955b5ab6a105ab09c6ab04f958465fd84a71d41583e0bd94aaac1b1c4c3a5560b8b9207b4a49469982e616740ca46978d2e186c34c560981b208b41615607825204c4017560589ba1522b01c2a3071558063288746abff015c11555dd8dd65772afec2bd039e0d22afdc6af04fd57e63d287d0ab9357240ca55f7901e50141a255f5817a0f04a4955f385e250a2af8c2f106e557be08c8304abdb05342a555eb828a152aaf4c5f52bcf533c3e755e59176200aa9fc82b2a7d578ea7682c2abc3103c206858aabbf073c9f755dd81ba0b0aaedc71328e557663ab8330abaf1274a489516889b24b42fb4185889a06142c755cf888e573aaeac88111f5574e0c081d8aba3212c30155cf900a20242c795cd8392226a733c7a70f4a399aae5d54b032d572643e88c2ab8f212c2df8602aa9b05c43d3954d032d54562df9514ab8b18fc20b55c3808e02fa43cc5a510f1570613793eeab7f07242c755bda7b624eaaddc67d00da10d2abdc3bb2af5545e06e9516ab7302a4adbc87111c156d634495b3a7b62362abac1ed2ae956461f29590a8df0104a37802eab63533c2fa55af8392041aa99c7b12a6556b629493d0ab570334082517ba34245b411f917aab53079c0d555a7924224baa35c36128d55696aac8418aa7320f4a9c55a3909253caad0c64f2841567e0e083fa85fb08b417e802eab3b2124a2d437582e20dd2acdc17702f200baaccc17f03b10dd61d18374ab2f01f4017546183ea5182acac17d0355564e3b08822ab231edc1c487178e2e208aac7c1eb2b1b21241fd558b83ce524aac4c1eb2925087e025821eab0f1a24ac2d3db1119560e46889350bf155e60bd9578ab03076cabf94d987465362abfc5a5105617daabec83f29e555eea79826d100a20241c581c92aa155e6136955110220e2aabbc17106eb1e9c1ba5575908e180aab9c6ab04f555c632b93d0a39f0a4c8e7490d8bc22432a5ec847297955be4248702aadb2544466556b825a049c017556984c60dd2ab3c93f122a14faab2c569287d558e0be9532aac353b49f75521907a1714a9046e5857a0b0c372827eaabf191caaec03d2ab7104c10a9559912a2382aabc1f30c0102c63de8590815b02c4056802ea9b31e9c2d2882b29b155560f780feaaa7050c1a243038f6e05fc181838c81e30314078555184da4fbaaa7c91f10ed55363e8954b90fe25f2aa4c1750f560dd2aa3c1ef020955160308232aa871b7c06981052a83118c44d553fa9b217daa9ec673046554ee0f98602aa7307b42e48602aa6f171430154bd83da52f2a9ac17d0b1d16163d28584aa67111c2c7553182d650daa97c1870f7a163aa96c8170a9554ae05c8104aa5303449f7552780860872a92d445032d548e0689518aa4307dc25f8602a93b010ca4e551fa8de0202a8ec1730f4a13242c1551b81a209b4a8cc6e127dd545e37593eeaa2b15bc30055138086195410e55118ce652caa87c7a70fa154361528218aa1712fc9fa550990ae2372a83c3bb061553764a88942a9b7073c0b654d98fa2533e4a8892e87fb0f8c1fe54bd8b8e180aa5bc8a3110d5276327821ca90f24f4496547f90ba24b2a37c05d00be0762a36c6490d2151a60f89436a8bf06ec4a054498c8653daa12c04327e1503e41585a50be94f7637082bea76722f41b953a7824a1c741855309802a007c09a4bed840a52f215dc3e90575068602381a086030f9c18042c1840a0b024c4c75329b1261e1f3949c930b0fa4a434983840a52da4c0c83128d925fe10493b292ef0b6c5f649758bbe536a4b8c5d7299d25be01b947e8f5f1ebca1249698bba) (q (ReplayFast.packedGroup 6 0x5b643988283051a42b48255075adb21cc4b5690f700b224dc105860720e2119c22d9127222a11f404493e10851401eb6c8faf126e3da401a820b0e620f9c1f496c714de085c79d82312d32194c313907506320c548039158ad8f5b6439896ad21ee222c44993eb11be3f4c86f846708b6449c88a847d1fbf02242204fd3926e00d420b4937926e1cc4b6f8fd32d8e59bcb6a4fd3926e5b7c39896ad1fa65b647fa881f03aa20340e18f7500763f7c7e656e1adc200dc0198f8aadc33d2401d8f28adbf1954a1056c788ea3f3283cc6630d0d300e0ea881f093e3d3c7ac8f530de603ac23e8c029fbf119c22d849f1fbe3f6423e8703020a1bcc0758c02926f5b1cb6c87312d5a0f941f383e9045e08c4028801d0c4a0a0483c8ff51fa63ef47e684751eea021c233845b1fbe3f6423e86a1126e4f869f08440ad8f1cc4b3790792d8d5b7616c82ed1bbd41e683c8730ad8f1044b6c87312d5a41c47fa8fd31e5e016412e96c6adb71cc414190ad05260a14b6884751ef95b661f3873107d25262b63c41711c221a403b96c701da11bc7ef56d783a2070c0b656d5807a00dc79756d38a4605b2b68c283050a42b481956cf810e022481996c521895b1e0738f74ad8300dc20c944d00ed5ac615696ab8d560a02adbd68914dd53e637f868ea96f1a84a5b9478a1a3097c01b96c0a17321a4a0e50b5a7c609aa856c3e507ce0fa413d96ab04f1429614e9572a0ff219ca0e5079840a0f9c1f494f8a0e341c4320863f1f9941c686f86471fe921d645b8874a0d3329416a8cac9c830d4c72050618ca21f943a2502b8f323dbe3ba8e129e87148c3cf4f3bad5a0f941f196991e7642fc7e6905d2d9e100c0fd831521ca42747b786510fce59bc83083d307a23d2428c81a305060a8401a805921a23e2cb5890329e775a6479d8fc11e863f1480d8f3b2d323f047a18fc50ca25ab47e9966f1e5e016401b8ff50cc6074440d81650a963fa481587e51fde140420c88d727d210ac2978fe320af1c4408d8519294d40ae0b28fe92d5a3f4cb378f2f00b200dc7fa866320d2418446b851927d23f8c297842a9e870f941f18313061e3fec7e487e707a60f440c581a305060a847ba8fbd0076105cadb96949e770f941f1803d2da23cec18a83111ede40ac32890571e860f441418a6f1126237c834d02320c30f9c1f4874d0c4e08c27a1c03d2d5a429483f8165216259bc7a196c7083213cc27b874d0e2242b282bc03d2d5a1f9c3f290a520fe42d40b290b10a021064b63966f1e8540ae80d90989edf0f9c1f482312cde186c313900722b2095c7b7500787ca0f8c12890b90fce401c3a64f3bad325ab483c906120ea40ac12b966f1e7540ae815803d20d229ba815c3e507c60a0cab9902b0516375c82b50698ca2224c44688df27b61064b3884f30ed61d2c3a487110fca41a427d9070ada35a643908319063e414c80dc3e707c6406ab67cfcd2d9b0c6482e569987ca0f9c1f48307060a189c00f8236a1ff0f941f390e52d324172830c3e507ce4184b4c90fead97024414056c9810e02a2b63c03528295b161f283e92d871ac404e8280ad832384b5fc86900f15af601a8319125556f6ade8688ad771a8422056b98856135c42b88e8ad6f1904ac3892aad6b191418c8214ad670a4c537485390a629baa52c63d0ee65292b58c087022229bc42cc85911255abe40f880d09461c0c0ea849f1f5e3e447cb847d0de6300ab56c3e707d219f40368236a28f5ab4b57914d0eea451ab57c7790eee4562b56d08f212a1dcc84c56ab8c4a007411b55a5ab4a085ab54c66308495a9e2a096a580c610d29eac04d27a95a8eb4880a8ad4311bc381567587ca0fa4b3a404f809e5a7e32d93d0aae70f941f49572ad3b1304082569b83460f3ab4cc713060d5a5e1ca8dfead2b021c05556938f1605b2b48c86d111d5a3e0268fb8ad1b5a2410a568b8c961d2ab44c89311be105ab43c1a527515a063f2874898b3316c62c839718c159ee3b98e12acf31fac1e95675812209e2b38c6632911409e2a094aca04713cc20c500f8e16044426b5007825e0f4a801c6570a3e107a7dcc6572b591cc61f283e70e6259c2799c2170e6633064a788908e63400c7dc900f0e620f9c1f483e320460c44803836902c23ccc01a967519c63304b4482c914dd408e1f3873107c637d466883e92045400ea82902707ca0f9c1f195ef009659ec801821d0626193c803901bacf20da2807d00f204e1914321901aa01f18eca828fb90c8e403cb3fc5292cfb01349e85023859e36fa80fc62729ad406e7dc9475201d1cc6b4081610e61402e32b841e9baf1f9c1e84731acfe3ee4799824f07ce0f94b4383e32d0257bc801967d1e665a2c811878d204e1c24b3f8fb90c8a00d480d876b1bae334c66a82151122253c39987310a061f041cb901f2016069c1e9568bacfe3ee401a83e31bae0fa412b892b19aa32fcb44c89310ce0b5403d568782ca5a02b42c64d083d5a06803967f1f720934b4056838e2252e2b40cdd719ad59fea828dd72cf559f66eb83e707c6384c1b4900706aa0d5c66a567ba04e0f9c1f1804b043a193c81196791c260da43ba9006acf3203440d96738f3239360b287969baf59cc1f283e907c639346eb82cf19d919660218659043959de1f283e72bdd59d612b831920461e34813567387ca) (ReplayFast.packedGroup 6 0x174c1b0836707f60eec7128e471e0e0e3c7318755105e1eac45f95f29b5f17742f08daf1b5a3c1416f8d1e9b5f1784b448daf279a44a42378fb305260a54b56cff92c4642ea9e6c4a327995a262f0968905be3412b44c5e11b1959c62ee85e11d624f3689485e10bc64f342f08eb2a79b129474c485390a601ea634c5e10bc63ecc31f96891f525abcb5696d118d21de47c193cd0832238443481611e5a5054b3853cd807a54147bc4c69ad123ea4b6896af2d5a3ecc31f8c6927995b4627984f72daa3e8ab56cfb32a0a5ab2b57d6891f523ecc40588191f6e1e5c28287732d5d5b2e08d84f0ad5f18fc2008e132d5e4f344a588df083225bc01e96caad5f5abc7c483212dbe3de2b4cc6ef0d9d5a267d996e32d325b6cb6a8fa32da218fcb44886911c2253420c93cd09f61dacb408facad335b8cb6a8fa31f665b4431f8fb72db613fcb4c56d58bc2177cb6a56e39f665b4431f84f32db65a66b4c8418adb700dc0b18f2cadb3225410a54b18e2252c2b6ac11b09d55b46128825d2d973de4a898f2cad8f103ca2756afac465ab61288f78ad571facb51c1a70ba15a6647088692d1158eeb1d8f94ad1317842f181631e5a5074b38c0791f2a015cb1dd4e71ef5588e15394eeac3f018c21853cd8c7e17842f196711f2a539c9e68f7aac173eb48a98ff321ba0a4c31f82512cc157fe41587d48b9320f42e4963aa9f3165c64554bd897a52f28acc1f106ce50da638c5930b2e163463851278baa16843918981222b53043bd4c75ac4631d287bc8410f3d1e8641d87a0a15b18fc26286ef082641fead98686a0eb18fc3bc82490d1141c61b5827ea09719cc7ce503f81d602a27f1c6ab1fc52ffe23e8bfea0730cd4161500789ae00342154ffb8d42021c146844311ee228c438889504d202a41688a6e9fdf0c8414b82169fc70ddc13f4fd98ee615627e9c7b10b113f063b98684810b101c0878085109d3ef60be85909f5f198c02c84289f3b0cd411a4f978cca57fa7c8c6630d113df619a83089eeb1da4b0f4f69807a085a7a9c3c52c153cee139818307092266088831505f6226410b4f37847229ba735c3a30e6939a639882b1208939461f78c6b0ef5375e1f283e31bad2266084888a8c17394444582150c16181c17c8899044d39469e981091e6d393e81982b10e6137d6088870b09b1374e15888a69ba30f941f18d4d1a9e0e546224c0398061cc26e6c7e519a319443a64c6b91a625b25f2c36d1be924deb3b8fcd1eea33446e88fc91f8a3f0479d8be506da24dc7de4be59f9a3f2418b8ffb02ca3fa46e6881507ca20340e181cb07c62f9428c85271fc616347f78601025e393c6ec8dd31ca20e9c6354e4f87ca0f8c1d483b518c937667348e6b0b3231b2634c94b11be104a5f2cfc907ca0fa41f18dd91c9e0e9c1d28c691ae602d416a8be49b9b011c27984f70a02373279dc3e51ba23f24b3b8fc11eea24dc7de836d0e620fa46fac2b11b81374e3f284631fde15e47ec4dd19eea36fe1f283e303460aac1e74cd19eea0f941f18cd11b7e37440d183d29ba337447e04dbf9f8236fc6e8cfc9061e1cc419483e707c60fb46fa4dbf9f82374c7f1873106520f941f383e907c637447f787e903523fec1e78313053e36fa6e8c5011fd2011c6e84dd389fe13ec7fd87e91fdd37367f18fef023637326e8c1a3279537360d2813499a33f047ba8cd10e620ca41f283e707d20f8c18783131f923fec0d183d3079e0a7c7de82b11b9a37441ad87411ba5334639883290e620f9c1208cd09e6f089c30782f89b7f3ef41588dbe85370a6cb3a4f29a7a608a273ec2390e6137c632494f880e7015c0394c038472085249bc3e507d21aacb65492b811215e42214731925611d439848638cc63d62398c92b1ed25b6439896ad103e075440681c307d20f8c233845b093e041438188631f223e747cb96af0de611f473e82d51be1218e398966f103e5b64406892b08ce1c0c0ea81c3020a116c79d8f29126e3da432087312d5a0f941f48c0304ae039c537889310de5b24054886301065aaa431cf3b1e5224dc7b486410e625ab47be90391e6e40fc02c825701d2218a79dc92b08225b6c49b492b926e1cc44958f3b050642b47a982851ef93d4e14989369e9f3e2c14690329e773ca449b8f690c821cc4b568f3b04ae29bc449886711be3f4ca0e90be9e773ca479d8f29126e3da4320889311be105c7d7873092573ca4398892b1e9e3d4c7d7d66f1e913d6637986869ea73da439896ad217e24dc320825714de41fc4494f4f92563ca449b8f690c825a2479dc9371ed2190410596d90e623cec10b492b8e6259bc7948faf0e620a0c85689371ed21904b56841711ae4fac4958f4f1e6e118c2378f531eb2022c350847d088124ae47088950e623ca449b8f690c82082cb6c82571e7624aa7d7c7312da224da794c937006a00e401e87312cde3ca423a8f489e5359bc7944f698e6259bcb6c87312d5a43dc49b820b103e07541f483e31ed200d47d7900708ea118c2378f3b21be128488a91271fa611f46f28e6d11c222541648216a00f24dc10596d908ea41c27d7d6d91ed23ebc803860920e9401eb6c8faf22b224dc7b4803504161cc4803869b2d32412c350911508b63cec86f82172ab23f4ab4cd159126e00d41f283e90502020c12793e181ce5a8c5375159926e)))) (q (q (ReplayFast.packedGroup 6 0x37d483b93bb068e05846774e7189963ecc738859322ba376427984cb1f6611d423790e30c8601247fc803d0832235c47088dd021222544a78f25209a0c6484b907702ca343c2954f2589963ecc6ec80491ff204c409784f31c2e44642ee85df042e08541418f2520ee343c89c87070af21cd462f85a51c513c9640981cd05de1c2439987350f821f2485d83d907ae0dac1c682f70122584c9fb8357287a058484b4dd99bb25b5489c4e7188ee454a6ecc4cb1f6611dc8a984cb1f66385c88c85792aa213ec64cc47521c5132e70b9119099632648a9968f21c63764a5891390af213ecaa84dd99bb2146489c4dd9993204bc279968f21c600ec70b911922a622fc0e985e11032178c2bc8523229214bc87d94e7082a235c4838df520ee4eec389834706ca51cc64e819321753666328967c99331f9405088bf03ae17740e285df0a4e5b542e8913908d6069c8948dcd2176189c3898c9920ee05940b190971eda040418780e917ad132e70b9119011245746ec91531ce25b5489c84cb08e2438c27f8f250076190c20c904d11ae425c0b28d9922913c96b6a913908e2438c27f8f251ff2191401c841900721914b6a91390e0e17742ef88e111ba22544a782170e6a0a5c3e096a321753c96b6a91390e0e385c88c80890bba177c32a847121c600ec32184ff0832238446e8871129e1cd43e085d10316086c14180aa89975b5489c88bf1016206426584d31e4a55c60b293cd8f325322826c31f063a5ab2792c5dd0bbe3bbc405881922921e5c2aa8ef29ce3457470b9119011222fc40588190bbe13cc29285130a3a438c89c91490f2e00ec321841911ae36642698e711d7a17742ef87250aaa172c7874e718bba177c70985551c5136662f185e1117e14bc87d94e7204a07f470b9119080a36626eccdd9209a55c47928e172232164c8ae80890bbe4f3487186430a0e10644708871112a02ac0c990bb054239c4b1191391ff215e410b8da1063e14ac0b29096aae300ec9e690e29e4b0a0c2f085df279a55c489c811b09e2187c10d8f24aae3457487185070c861064470886911ae241c70b91190b26177c26387070af213646fa810b20ee55c4295816502c615c484b8f6d2ce243eca0e8ebd06ba3832b38c1d30bc220642f194e7085e0d1c3138308aae3385c88c857922ba438c28395518bbe3a929e6ce172232194c0268ffb227215e49e885dd0bbe14848a48eb90bce119c8944c9d8bba177c64d855519393fee28b96d49e4b0a4c7fc4dd99c2e44648ae8dd90512385c88c96231e4a00e47fc4dd984c2164c8ae80a11026202c2ee81c5039a177c85d838b03561fb40c987c91bb2327c1b6857920ee343c89c4f259ce2588c89c8ff90af219147fd4e718bc2177c207944f20ee5b5428b962309e6438c7fc803b0c860c64ad24e178bba17842ef85e31d6e413473891392daa145c08d84f30a1e144c28c90e309e245248a9915d0c5a190c22880931f6600ec20c88e110e2115470b91292d92179c0708d910d8a5992738ce7108c63eca782c5dd0bbe324c77a85991df53ade2ef85e3013a1ac42284eb38fd21742738c5df0bc61154354845b08be44a422890e322a6020c04e803b09f6413420a88e110e240fc70bc28f051a5ab26d7c4850906517a6ccc84f00a210c2064c0c70192213a691c94f0e5d347e4b3877e9a1f17842ef96c699df2f847b64c998bc2178c8a4852f085e43ea5f0c23d2c9d22fe45f8be108d6117c894911917ce44a40eb85e1038a178c080807d086243ec23e8e9897c311dc45fcbe1117e454c2f085df025e326463c85991d5d32660979153212e204c40585dd0bc2177c77f8c971c4a167c7848c990a4645743f6831f2c463fe264cc80b0bba17840e288190f3e3c1c1ad94371d152f862ee85e10bbe2f445f0915319323bfcb6a91390af213ec88c845b21c532662f091530b2a177c2d18c952daa04b489c84fb09fa438cab8915c97c311ac5f04c3981fe13125f0cbd108e2438c45f85dd0bc2177c2f191292ce21b1436086bf08ee117c2e88fb322322f8461c8d991db6069c85d83b31c2d30e6044803b0316129c053887111c2105c323821b1ff12f8684b81d30bba178440c85df0bc62d6476b847d21f6539c81283471c8e0ca483b944f227213fc9dd915c97a3178475148bf917e2f445f0846b22a617742f085df18723bfc775859b0d823c2261cd15318321b046094c198bc2177c2cb85a11dd1304e2f085df1dda16547814be197a222fc2f085df17c211ac360812f22a6304c78185991931304e2f085df0b2e169464a4be1917e2f445f085dd0bc230542ee85e10d8a11bc6d68fb3025e028c64b4919923223625e8cbd1117d2f9e2ee85e30bc22fcc75884a71d312f8645f881d10162f66260870297a32074405870290db01d4053886d10c922fe2f08daf1d663c9440581c5117e2f641fd83bb2c6e0e3c1e48be105d63c9445f8bd9038a202c1fd83bb2c6e0e3c1e48be105a60d9c1b0883503ae17842ef8bd12a5602e407f816b22923adc235915297c320d42f085e31a1e33bc61c8d23094a21e25ecc5e117b20ba46824bd98bc239c25e8c81d03ae17842e985df0bc630045ec8c1317a22f8460c86d3058655443aa822117ce597c3d595e4917f17742f088bf1d160ba468f48bf8bc617742f08ed70da6177c77f880b038a) (ReplayFast.packedGroup 6 0x3c6e02b824b294537d62f08eb4993b13cc2668001000a00ec01990dd1ece3fec29088bf226a451487a87070a5e5ae22d6c5ad006200ec01c90dd2d3e3fca2d6d1570b5a132a645c80b103255c22d6c5ad21ba2f460268b4d8ca64f422d6c5ad2daa44d438384cd0c7a444c04484050bbe13fc20c88d711c221c444a88890d422d3482484cf1fe62f441498da097a3177c14186cd054202ac64e8ef5076a42da5a6d6d5226a10142f085e321c610ec76645ad83f607fc7f99049099f195414e821a899b17842f186650cc6121e81094e721e9082e265820b296236642438405011216b489a90dd0c7e00ec5a68bd109ee45140b18f67082e235c47088d927d622549ed8c8b088613342678889109e198c7b490f499171944306869b0d4241246388ff304ae29bc3438283052e1bbc36787e7216d2f46050820b0996366424385ad21ba00ec31f94b1226a02240e281cd0bbe106446b93eb120e2f442218df50d4241cc82490bb18e20ddc70f8ff3035642dc78d83b119152f465a694b1226a10145e890e389a6213c7b490f50a5e01648a281631ecd3da602885e10bc610c25a6c1fb03fe3fcc63890488b5b121c04485ad21f62d3427d84f521b244640b18f691e9a00cc27d91190112438c05551198506087c1498fd0a1c713ec27a90d910d621bc9f5889312561824350903718e23f44b59825704aa3d340b59084969b52c486a8b4d0c7e00ec7b490e2a1f70224a5885790b3a43545a6863f0076438e055909790e2238420b4c9382c63d722d6c487011252c42d6857921aa18fc01d841911c221c45a680ab0316064c2cf90af0fce3c125a6c283043e2cf247dc6ab0d9d16b62438089296216b486a863f0076106446b88e127d621c422186a111f6410c0558c71167b0a4c7f345ad8142121c0e281cd0bbe16b459e81ab2142064c6454b3d8bbe17847748b3d0bc63b3c3288089080a588c3f38fd10e9a00e4313871320be23dc088890f002601442119455218516b62f185df1d9e177477780a10ca2121c0448721038a07342e9863f0076106446b88e111ba4fac4838871125224ac47b86150d3e1364086810f11f6322c2d680a703561f0441580c503c60e3c3e6874d12f61c4c78c81ba91f717742ef8eef0316064c84b85a51e0a0a0c3f3821f05263f2a243d4b10142442488990c90c7e00ec27d841911ae241c3288479090e37d483287130e9a1f9c87181932151121e25191132962442427d803b0c7e106446b84870f1d1a8e24488f90d451e3e2ee8ea6890f52c488491130af619442038f21014217840e281cd0ba6178c2cb859921c6324c7768b4d1daa06ac26980c92c463f74711874d0e921c4c832831121121e3c88785330a5e17ac44088fb090d438e05081c5039a1b343f3821f035642a47ee82971899425e2ee85df1ed23bbc6d085a50d9a3bd27b4c5dd0bbe168c2d38db10d9a3c3a64ec6410072085a47bc5791be9082e26584f30a521464291820b193a021c0ff88f7228a44d488990dd080e1a8431f803b0832235c47093e3120e3da485d907302221c2c26b8013111214bc028865d28aa43d27b4c813039a0dac1c594812c460a347f948f7899613cc29485190a46082c64e808703fe0734409880b103223dc884910f219218fc01d841911ae238448388951ed2185487190650e2642ec1c5962328e63f743cf940d069608fc84b50e38a3244242038523221e13cc2f085e30222135c009852f00a210c48764f69920e4f8c203808703fe3da485d906502221c2c26b8013111214bc028865d28aa43b27b4c813039a0dac1c594812c460a347ee48f7902607343508f6921aa15e449588f711e6228c42b8df520be42ec1b5838b2902588c1468fd09ed31a8431f803b0832235c47093e327d622544958f69217641ac87189231fcd438e10f9623050642bc1b69478a1771c4c826c11906153da640981cd06d60e2ca409623051a3f9a64ec8130bc207342f19037207a410c82390490c7e00ec2bc841911ae23649f5890727b624ac6fa860d0c2a40b426a871302320c2c297838b2076588ca3994e71f7e1dac800823f2911082e28c852909e6028426581c5039a177c1058c711fa23fcc7f38fdd0c7e00ec20c85790112235c47088dd120e21c44948df51f861c4c08c830b06ee06ac7e58193015616b41d98c5e98e30a7410f420b8a3214a427980a10996082c3208039052631c4150960b193a506c20c4c9d8bbe435486485791b1d31c627985290a32148c14980a11026202c2ee85e1038a07342ef81ab1ed2436486a90c921ba42842bc8193192a326c64e874118be327c1fd83a918e13da601c864108323c6e01c864111ae23849f5890710e222547b48a6f04aa08fc12b90bb011202ac82690b7215e15e478d50bba1520c5484b4f1b8e4237d478d9097a02a42248329077866a4eea78dcdf5011210fc0558443015218540ed80c509b204340878f1b209b064c7b38ff982c2424a78dc5d31e360c9445788829f67191c7b44f6d89a22222792c615088539c602d866b0851385e2528ec89bb3143cb6a4cef80c6515228ac51529613266b5f8886917f17842f1961e8997132c7d98c991ce2376445f8523229122fe7388dd909e6132c7d98e17223222fc0e985e11032178c293851922a6012489c8ff90af214bc01e90fb082a539c46b9025120e)) (q (ReplayFast.packedGroup 6 0x14842ba40558996447406380550eea1dcc8448165221d031e40588192ce5015688e8ffb221213f4009c5dd0bbe3af47618eab0b3204bc64040118a42322a007c5ad0416132c0fe8dd90022100431f803b001e004c884911d09f61c1c20c88d700a622240fd81ff1fba133c81e40538bc2178c3328663202a539c87640138076132c31f84011bb217842f18053227e004c283896f11c221a412e941d21e2539cb27901880a700ec27d892b11da1062009cdd91925003e2d6820b03fa00442658dd90c1a003c884913f01121a7434f8c931bb2039c2838013007618fc20c88e110e2039446c93db1e46174c0538193031e42bcb118fe704ae197cb60876d0ede0154a2f4013807618fc20c88e110e2014c07196c10152095c14194ef1fcd003e30a85ad041607f4008803b099618fc2e984fb0832235c470890710e215f4790911d0d463d5c00984d9001e0034086810f018e1b5c06480e50322038cb6080a904ae0a0ca778fdc8323575424440e58076064407280a6819302842518478818f177c2f18e9a802700ec31f84fb0832235c9f485e10bc6004c7d790ed29ce4054125964e80271ea4790803b0c7e13ec20c88d711c2185c200854f0ba6031c24684d30026032404381b0891b17742f08eb0802717842f184d30bd2004c876805729ce40520d8c0a10cc1031e36b857b0f5200ec31f84fb083223744a788e110e2235c48393e90c2a165c397876d0ede24f44a0892d11f2031c24685ef0a7217aa063c1b1018e15fc2fc45ef91f206ec2f784888d47058c0fe46618dae11e425186a28bd7185430690068bd3134c211884e8aff00ec2cc84a7014d15f62d6820b03fa004401d84cb0c7e13ec20c88d7120e1854350857909b200342be9051099e3ffc2bf81631ee515fe4708869007615fa2bec615041616b40fe801109f600ec265863f0832235c483857909b200342be81630bd217aa32fc63f04ae1a222f5c80b1032177c0b287991d7917a631f841911c221a43ba81651e8215fe12b80788afb082c2d681fd002213ec26585790d42177c2bf877502ca15f22bfcea50ae23af22becfc7099e40ba008c4cb219243a4008877502ca4212278c5e10bc61994331813ba022539c8614011a1d2376486a84fd0e0e132c31e8f1f0a9e174c278905f023200447e881fb0276183434d86a1206e15f44ac93db04a21a222bec81d03ae1cbc39987c9063e4284842837705420c1481c827a827713f42bc87070c7a101449588f311ea253c42b88850e5e135426c865f0cc2198c3e187c70276559a008c63d09fa15e438384051e3e174c2be84d509b2004409d857f125623cc47a894f110a1cbc32f86610cc61f0c3e395668aff1a8426790368afb241c4ab872f0f92588c85044f189fa1c1c47b890712ae1cbc39987c906324284b118fd083fb16b410584cb101620643cb84f1219243a486c85030ee615fc2be901103fa40440e985e11032177c7798b6d0a56513c82f834902c2392c194908483fb19940fe87730c7a10142bc90d52daa324464487050c3e24ec9ed8689047e17a22bed0e921b21dcc78f85e10bc6539c2be90c28bd3549c7e8457d8bba17842e985df0bc615f22bfc4cb21d243643b98f1f1032202c3cb85dd0bc2174c2ef85e31e9a00cc64e901129ce430c2becea11d863af475a8485090617ac2f4857f0afa14dc29a945e993b436487487730c7a199478d460f80ae528a278c8190416202c3cb85ad099617742f1863f0076327420c88d727d2348c27887750ee64244307866502c23d8c12580572d82038407490ad2245183e2658df5221e05847b18faf08fa448c12e80590cc618fc2ee85e3215a0384b6044f1807618fc64e841911b24f6c30784f09beb17842f1901d29ce43ca691c4cb1a46199433186849a47132c8a7803b0c7e327420c911d11b24f6c47088691032202c3cb84f10ef2426c6918c910c4e187c6fa94211ffe05847b98257283937d62f085e3085e440a691d14f0bba17842ef852b227e15e477785551dd132762838501229d183e01d863f0bba177c30786650cc61a1464e85070a5610647798ef911ba165c6914c9d807617842ef85e3081e513cb6a84f3083223744a7872f0e661f2464e94e7214e418cb1183191fad327680690052c460c647dd46858bc2178c81494e7220513c601d863f080217842ef84f1223a453c280841911ae4fac3428c9d081e513cb6a907d0402222475e8c898bba178c21d8edf0b3204bc6444c9d8bbe14ac89f85791de532462f085df2d951a162f085df0c2a1c1449596cb227d13c601d863f1026202c2ee85df0a0e106446b88dd129e13c42958ef31df2165c2cc872f1dfa324438287090e0e1fb41e2904d20d513c6283863f080217842ef840f289e046c27887050c5a187c39787330f821f24a108c9d03f60c64444906520b61a84816868505425a6264ec63f08023f747e18fcb04021a1444486ef0d421b3c1508fbe8b5b082c26585e10bbe455c31e85ad09e632746fa90dd1ed244d4207944f1bb2046c839914509e21c243b9861f29ee0c64a108ff29ed3082c2d684cb22ae32746fa84c70a56437431e84f3083223649ed8f690eea05948494f698996133431e868902c609747b34df58996455c31e880b10323fec29091350f2e45143b984cd0bc2178c6fa852f21ea539c45f90211ece) (q (ReplayFast.packedGroup 6 0x44d4266864102ca451427b841911b24f6c61087c692471b5c49d8fac8023000426586410dae5a3c634846312460044864803d09f6106446c93db08c6014c61089589247132c3208c891016206486a803d082e238444a892b124605843cf908d06220c6c83595db215d248e64484cb1eba15ec4918291215d248e6448f5d0af60a0c023865103ae07143f381a31246410c35593f70d9e1304083492b9912148c0b2908d06220c6c83590af115304640d193a880231b5cb478c6908de0042307c0350c1d00462bc968f099619042ee85e10bbe178c49588a91d723abc74d801129ce10c445f80511b9a43648918f63094e095cb604dcd8bce433480b8f5b047e593a008c579002214bc2f390ee8023448c00890f29a47074c40c93bb02c20d1a454c4fb115124aeb4785dd0bbe178c2918ea51d723a6c27d85a1219a3afc25286c11d7522ae45583110636416a455d081062a4152454c4f521b108ae76785a11db90006691892b18e21944265967f0c8232240e9881909e243548088dcd068e42149dd905f0e16044419482f9115222ac9ec88910456000410a4dcd82c23d3401a80572ca124ae64486d71a4624ac7d1847521a924ae2f185e129ce348c36b8dcd12563e3a6e6c46308ea4324861847708de43748668579002136ce2978f009a4731c42658c9d8c82324e01e968c99131464b6a4c6998d23e3a495c6d70bbe178c7fd847108b611d47d18fad12563e6c7ca857908fa3862638c2510995308632082511eb1306e01e8416980b177c2f1809308a115f660284770af9305e23e8e9e980b15f436b893b98d211c47c7457d8dae15f449d495988de441249dc049125731a444ecf8f08ce3e7a3e3c46f224915f636b84a30caa2074409880b2c4615f4355829d18e21fb438186ce8afb588c25184cb103a204c0eb880b0bc207140e685df07161f1c44e8ffb125601247bf8f891f464fbc082870307f61bcc49d90bb0a523e042be8e8d06da0b546ed493b9f12204c40585dd0bc61fb47db87c91e26385c772492b88ea3eb244ec0491f1d1f1e0248c688daf132c2ef85e3000e3adc007845f0d52115422d8451010622743e38fbf209240dcb1195c5206223840c988710dae02aa44ec0a1099620740eb880b0bba07140e685df00763f4486e90cd020a1c0cb1180eb0de6306c61081ab0b322e523e3c5df0bc61aa4228808308b6115422f84cb0f8e3f8489290cd2c46571485588e110e222123e3c45b08aa117c265889d0f8e571244ec0a1038a07347e890dd2c4642840d5828f032603ac05084cb03ae071444e8105171122760eb81c50d8a04143798b94910b0a3c0c980aa8f8f2384438828901d65b223e1c51129611ea643f88028edf56cca44465b8cb6012cad6420b84163142330c6c107b1082e2ee85df1b6e16646d9400f8072132c32080070bbe178c1498619112621bc46f86a908aa116c2288417010640fc8664007801e082c00345ef831602aa2d6c5dd0bbe5aaa105c20b08e200e4265864103fa186444988df0bde105c2d690d48417132c27985270a3a11c401c86410416106447088950c3300e432082932831082e01c864109e243a486c829304a21dccac38a6e801311ac8664007801e07f4265820b000e002401d84710cc2432486a8fd109e2588c85085ef0ede13cc293851d21d2436431e87070ee653bc14e90370d4252dc30c894f0e5e0e74399476f83fa11c486a84cb0b5b11ac05081d7038a433408286f301d615f62f085df0af9133e292969e8417082c390800f0142132c40e880b0bba20642ef85ad0ede133c14a8fcb034e1fac2e8851d0f2e17a40eb85dd038a178c2358105180a3f823b7c28329dd1b5e14a8289206119867e89623052a42822d6c00f08e2082c33085ad0d475b7c7e845ad8b5a1a8ca7745ad899618f40fe8fe71fba13fc044846b083216b47f046a3899618f440e881303ae202c0e281cd2c460a741fd93ef07161b5c3b784190d462384438846b015203ac855476f8e4207f427984ff0a0a322c899476d88fa39c2351c4cb0c7a07f420c88e111ba21c44a780a90d4603ac383846b223d1b5e044808720791a8e05480ab0d461b5c1d78e5305b2375236bc6a30e6a0e9c3668e548d470e6c7354661801e17be405881d0bd311ac381420b801e198426585ef0bd2082c88e466185060a5433084d3043e3f2a330cfff2c4642f22f4c5e90bdf11c47e8950521d117a604484cb0c7e082c235912d082e16b607595b8841718fc84b820a8aff199402b824b045115f66068c1b0992305a2bdc641113914e646e891d2905134e0d385dd0bbe149c75944cf8ee61dd4246cfed02ca3f1a244c6ab04fd082e2ee85df0fca149c2e8818b01565a54044903d18e23f720fec5132da906c63508888831f199433180e59f76539c7eb40c98e26149c6e640558ee656f2008c5df0bc611f474d400f841616b40078055019200447fd880b1032177c3cb80e5031e06c42bc84f51de506c62ee913f0a063be42f38467223d063e279801281cb177c89985791d7903262d6820b001e01547fd84cb019203943b991330af202840eb81c50bbe178c74d818f21e622fc7b18467224604040748bf4831f11f4233912281cb17742ef914f227e15e475c85e10bbe155475740e381c61dd43b9909081c7453c3bc909a81931dac063c5dd0bc2) (ReplayFast.packedGroup 6 0x63c4ac485192ae222c809863d099a189c30d82510082184c10a803d2186058430887750e6613cc9e8461386320c7c4ac8611066a1d3a278c4cd0c36549a266c67f19de13342be8fd6899b13344ac84f10c2233bc008867f0c820954309831f06361b5c34290a70362046442881a321864ea401e85231bea1de4ada4613899a2564278861119de202c40c867f0c26430c42f88519016206442886570a521e7cb064613899a2564278861104aa3272266ccef202601840e9881905de05841a28234831f3adc876840505de0804048818f053e0424100888905f61a6c838418f81223adc87684051026073485383890522084444588890d360a8c13f40538c820944610958504290046332866300a61f1c00889590c26058430840118cfe1974332866300a61f1c677857d031e13342788611110e0c6c34290a70e260042309c4cd0cfe0c4430940539152153c03881d3038a05b433f80529153198c3328df502ca22a24acc5e10bc62562454c6630cca37d426681d30bc220642f1867f0c22221c342857d031e148c18888a929ce0d1c64cd3bb200922a626686630cca19fc36b857d0362063c188831b20c622a48534887899a19fc18f8612899b198c3328887099a05946fa4a2d84ae0852309c57d031d13363318665099a1a142a7861289e322fc80980611f391336b4784f1099a221c33186650c0e19fc2be818f2aba095c0b087c6899b198c33284f3099a1a14a588a2d127613dc27844cd8cc6199427c8503127607f42664a2d89e6198c332867f296224ec27a86d7099a11cc0d84959a0c6539c802493b8bc2178c80c94e721e1221e44388a38cfe0002443c6650cc6184440588190cfe217e815868490a3147c405881920164f323e3c5e10bc63d44a738f348c271c8433186651016206433f87972cf637d2308c5e10bc6421ca7390088c1f118c0298055000215f4265881d03ae17842f186850c7a183c35582a3012209f423784750c22539c16146119fae43bc861803d082e56cc610460f89961a142be860f099615f4342863d1f7640548099005200207ec20287090d42221c44a82fd117e3cd2307c63d0bc2178ca738fd721da418c81d81fb080a1c243508887112a0bf40b08f5085fb095cb5e405380aa00042be86d70996197430986110c0e1994331818f0d0a06c4231805305fa404c802945500a2007403182651e6a00d4b5e888b1126219c46f807701c2183c800808b109e044480c8ffb2daa408c278460f808e204c0e686ab054609fc9fb81a307110bf62658663103a202c2f085e329ce418c18c825108de1c0c87786f319bd06c62f085e32c75015626580550cca000433186850cba0bf440585e11032178c0b281610f2e1f1c217901280ab132c17e80010dae01547db860f205208fc231911d1a1e44fc203864103f605847b9803500ae01e4430885127a622341148f9714de0abc19382830e9e585438281b120a1183e231911d1a1e44fc20384cb0c8207ec11083350c1e1a143a790510c4e1c1435094b311123dcc4308257006a507202ac2fd0002202c40c8055066a1d3c31394b31c9a1f1e19a95ef0bc61784a7381191a1e204c0e687c70716217c0d193a902ca11d423b852a90bf1b5c2658f2d1f2a095c01a816510bd1f1e19a95ef0bc61784a7386d709960ddc3078f9502ca1f1c12b803510bf52947d4460f866a1d3c31682a310bd015617e80010dae132c405881902ca05843cb860f1276099402a86ab2c2a0244157827f06ee228c3e3803500ae01e411493d310c11f1e7b187c71e8d099611f82571e6901562318165099619040fd8d0f04ca406480a9001203a101c38386a100a90996231816102ca132c32081fb1a1e09943b99047221e44cc7b184050d421c1c01a8057193109960b08d0f099617842ef8689128a25249e9894f12b20c9c7cb8227197634846948a2d1e723d741328f6c92b3046440e8813101607343a795ef0e0a18b430f838b03464ea4279872f0f825a84367493b854624ea307c6411ef63ea4796823f0ee6183a49dc1d7103a0b142658813101607140e682ab07f609441c588a312760c8466a8cd3072e0e5436680bd188124ee81890b305621dcc66648a3a01a40743e3c3212cf50bf668780010afa1b5c265881d03ae3de47ff8fe70c7a1c1c17e818f0f8e1aacb0a82c310bf024413f83771016071440c833507f639341b4418f8bc2178c0c747c788c63f747df86a103fe18f46878fe70e0e101c08c8889110e235c45187c703464ea40b084f31e6225bc23a8fd08f8f3efc2318fdd102607347e5838b2bde0cd47dd81ff050e374a17ec4631fba343c7f384071026073415582a307163efcaf781ff0d420c9c19a8fbb0cca0914158888710be089a000c57d0dae132c40981cd191200047f38f7908c611d423b8fdd1fa23fcc31f84fb0826235c48388f71f8642ec38993bb05fa1f1c49d82ab2c0524ee40981c5039a58541c587e7034651cca1c83d89257024413e47c7a7760cd440e81d705850bf69dd87132176082436b857d1ef2011c265881303a6202c0e281cd10323f1c1a380111f960fe41c586ab0546024413e82fd04b60fb450940118ca2202c40c87e728e63d0c3a640018996202c40c80010022248c23b87c721260c4418d9073216e046438981a327523d0ca3947c788ea11dc86e803d1912))))) (q (q (q (ReplayFast.packedGroup 6 0x24cc0aa81d90132559aac1c811103a20241b08982aacf559c499557f8562329219dc33b046955e65cd82d9194955c60b581550a9551360f2944caacf0dec37255659af60ba46575563995e0bac5de555b8ad257aaaa8c8d727d210aaaa1c4bf28a554ce07696c0aa570dec04c86e4aa3b0dec13f54f786a20d6c6b054b78b7e322aa52c3bf0615528e1df8cbca9431d543bd53c9a79252260e780fea90350f4083945581a61bb2a27c0d129f550c6a72943111a9513641b958311a9506ea508076a83335ec16b8d3ea7ef07d4a1b53e78f56521a9e6cd551b521c946d353c98c3a186c40f915901fe385c06886eca75f1d543bf4d1f8eaa347a9d6c7551ad9467e01b919ea57f018ca4d520185c20b7467f4d9d894e3672725ce4b17760ba45cd519f80ee51344aa5187a98217e24a9c083015124ce06882bc8deb24cc4a986f4a2c7458c1d483911af1458e6b7839d1b0d457645990e2a2b306f40e480fea2a73d6403dc03711c221a403d514980c610ca89cc66522531a1c4a2894b27a6237c9f38416a24f1bac746507fa0fe105a88ec1e901fd44660ef9074a1f70b9c6c150e392c61dea856c2d31b2522663858898a12f15b4b1c50938e365702612c81118490c0631983008be716542f94885810e221283bc03b082d3b964138ee4a0eb165cb0e50718c8e5982832c1df2c61410e2609542931315544c44879873a21e24c1d66f13053db67cb8f6c9e4714147914e19824238626edc1df1bb540fe3238c04945b190451647a187ca1e8281cc66520e9306601d841898273064609503781b24eba818c3c12af140b62ce951c930317544c04c1b8c8e306a815c849286d15ee01a857aa0530e8cb1f50278a1e409a812c1f92b8d408e0ef957ea03716e4a99501583e655924b7c5bb2ac525a6200896e914f07d44b441ff83fe229a46ac83711a9010e021944a99ab12d466a500f85465852805c5192d05401e2ef93c88027004c812500185220a149624fbf837a07240824fb99f723efc571839513f53efe1cb83af13b13ee65618afd074627727d7c291050a4afa7cbc2d1059627fa7bdcf7b05920b3c4ff4f7b94220b1c5224f6d931e0b1c4c94f698412081c1e883d902f60e327acc63f12a93d5eb12824d04b645c2791c64308313c8637282789e3f069c09a4f1b822a04d2789c0411f713c1e3b495ec9df319b433788229de707acb1b4ee58aae449a76ec75506613b3e048808d27dd2fd675c8bf5094e3a6a759c6290c421a3a750c06b08613a3633a84328297207c40b85e10296152c735c06703b1395612c96249ca716845f84e4d9c9a03b407591629c9b467c07392009c970bb46bd4e2b8e6208fc11d90949c4f5414a10864f20353876a5793ad046938660e681cb0e2e0c2a70bc5e301a607623d6c205081619f43d64ddb8b3217d232cc5550cb1374e2ea85d91e0d37368b79187062a4642693c2f10649348e1e494609a271b8c31c4cd58b62111c64ed5cf0c0606f40e0858f1933204444d448b818a12a4369848a991707e44258600980b00f4ad24957812209fa49dc8390f2d22a60f789752b2e177cae94889908a4562443c4b901a607d4a95485f83d60fe22f9c55112e2569c2f9485183be06523fdc1e3094e58f2399c1d7038a5a7232cc83102450be638482f88c2717742ef8eb918f6169475f460f8fce0f622f5c52f201d13c62c187fb10b9134668985551a2d13362f08e0a887711bc88f440790625882009c67f0026407436b8f7b1bb240642038001205213fc27e843b2021101e009901d0cfe15f47dd84070c820594804825509a24044266955a89a319fc36b84751ef5101e2039029063e0594804440783a620640b29009068e0c4464c4013800e19fc00990110bc2178c36b8f7b1ff6117480c90150a5e3a6423e8469202d004e003854f0022202c40c867f0c7e13342be8fbb03f6134480c96d503fa146427990210f2e101c00944d1880614bc27b841911ae4fa448385eb0856222402c87070e163cd48148d232009133601e857d1f7510ee2399020880f40a43b9901c85fb14bc2bc8eae81cb0ddc9f740078cfe001c2be800f8bc2178c0724007800e1f1c40588190cfe095c451868505fa1b5c00781b10c1e18443cc87751a350bf64518685000e1f1c01a86410cfe101c51682fd063e256402a8610880f13cc21d893b11461a1420380070f8e095c32080111126223446f93db12de1a2409d87730a4237d221dc43b19121a1221dc0070f8e095c2f085df081e513c4ac96bd1122253c18c87090c82003c6ec87330ee637d209dc5e10bc604ea0c7c1190269003e33f84f32daa24ec451868509f2322c6fa4007917e003c877867f08de115400381b0801f22fc27890a70de6202c251867f103a1c0c809818f099a189400886591fae19040078251052206c460290ed080a07ec2f085df0bc6322449d86131c3a389c715821108761344b164613862a0c6c4ac90770c2113c645f86f31016128c33f881d0e06063c26686250bbe19647eb82510dae06c464484d3180a24ec87a90ed0af2349a007c67f001d063e26686290d0a13c445f818e89e317842ef87070e1224eca278958831f13c47eb81fb20260184342863d099a18ac31486270c4a004433f88510dae09440d880411922184c602893b21da101c44486a120760244017810b0232) (ReplayFast.packedGroup 6 0x3e5c51a4d498b4e5baa6a0cd491a815bfe41396feae0732fca6056bd82b25af2b7fc1df2dfd5c060b8839b032954060e3838ca79b54049e68d5ca9831a943674343840a08241a1477da9821df2b7fc3b50b4a1c94b7785f4adfb176481687a5128724844a155c9a0520e8c0b895c89a271b9c68944df8aca137ab7ac8270e461dea263c967098e1c840915419869a5062b1ac40f081629447ba8a3eac5f1cec3cd55ff881e102c2a2556588ee040a88ac209081e1c7431c4a618e52445252cca5f14c218e248aca5714b218e2263c757027a204440b8915116e131a6c4c14306ca527a0acc6e11b260564ab24781a87a11bca0f41598f0205646c88d89097e18126c4c80927ee05acb1741598dc21e043748cbf11121a446c98caf1b2a1a0cada8a4b290a20249fb83611ac61bac6c481f507f60d2c10d80d1102e1294aff8d8b02b2137c6c685552a571fc49d7c24f24f905663708d93105e0d2c40f881d0a9e05642b293af03b236344b1952b11660884b1a55ffadea16842d18d9728c6312aadac207040a24ca3f8c811103a2024aff89830a7b56d412887f0898f14f4aec84c705de1c7a3f8c23925551e0637096fc89bf137ca3d477d8f021fc43be56fdaac6364a7abc995132618e272ace551ead3336b7e82c919995bf66ef82cb17d1052e40b842f086651ec00f814b0a26067409a56fb898241a2b79c7230f9d4ece39288312de533366ef82e1179d06b64b981ad27652f5666682dd058e2f52666cccd05962ebab7cc7290e4a34729e6c72927995bde6548cab0eaa1e9cb348973291d5bd641885570be224c44b396f50e523542b7ac77b0eaa358a9d6c93112ce1ca43bd96ef27595bceb7785f0ade3128c2f84bc785a232aa5c4cb89185526065e38bb510622f24a808d490aae1684b77898103c62ef2b77c931125e259c4a8877b0fea523a6a4cbc105a232c25e4cbc91979351e2ea88090da235046a38d391a6e155c394883107be1d543bd896b12c624d449e8e9118864f0ca318d3b0f4e3522765c09504f93ab67658ead0e523852b76c7a502e65bae3e796e9aa960652b73c72d1c2556c6ad8950eadcb259c4a887cd8e4a1f32b71d6e305b60b1c6ef56e3998a0b2467b56db9a160b1c6f756cb875250c2b1cc92b04fa025407f55ffa2de09448d35567a30232baa9ac251047245fa8c0cd7b059e34fa661ccc32301540639287231aa9461669b82cf194d46069398239254d438e081918112560ac48c25069aa8a5402661c251048a483a5e6c25d0486093c90945bd8b7a54d25ddd66921c52ece41885f89747330c5d18bb305b60b1c5e64bb397760b3c5d94ba399862e6c5ce82c91745330e66182dd05ce0b4469e4cc3a0d20b841658cc2a9032f3c1638ba49bc712f40fc9536997f1afc6f14bcb997e0b741638bca997f2e7c1658cbe999f333c1658bb0a8ab56c4aff4bb5976a329c1688d36978f32ec5e382d11a8d2e265c482d118852f265e482d11a914f264188725299d378e6f195670d8e187430d93c90dda20240f8943707f6188c310881f09725204a2a8155016e02bc70b963907ad559eab395bd1b255b0609e853ca99f169481183b5299d559e4048de32ac607d49fb861d0c364f2437684b902c252029e4c80903ea0fec9fb95672791534ea6985f6ac6312acb1856bfa44e0a248e25631894a2efa3e6c7cd0fea1deaab1d56305be58c2b5ed5d3195e0b4c69f53c983ea4f2423794809bc733fc6f156b98b6217f2b59c291052a46fa6f1cde31b255abe23586009bc7378c17195649bc7378cab251a1a3420974128916cad5b071c1a456ab802a10ca0c0c58f0b120604a5351a1a4e6093c8d056a3906a17c2b28c56f0b821802a0cc3a72899360eb288ccb2832360c1678d44ad3f11bca7d568f807a1062b46c12103b1214e01a8852ad130e9ca185683806a15ec02c885aacf705341a35673807a0852794cf29111556de01e95b6a7fb4ff4b1a567186ce4fdab1ec8092c7959860ee83af12b559466659419197158fe0fb84bf020957e601c96c92d2229baae5c1732b9657e2b1ec3fb2ace4fdab1dcbd30b1d58e60bf95968f5317543d49064abcb5794b2f4509898e1422b1bc9730f9952de2b794b6ac6332bcabcc2e5174943ee5d6957919722f141688d449c9725dc7258cb921f62f1243cc82b10f158b621980d90579449eae3806d224d589617182e517d558760689546ac2b096c1209212ac1701a411a5603ac06462c1229176ac0709741219292abdb09641209164a8ab187430d946528aa0412ad2c27507a14e9e04795a4a4034e9c1a44bad975a0b9416682df173925de900897705c60b945d14ccb99960b8c16682df1985576eae995d59a120b1c6f655d3859a0b7c6624cff99fe0b8c6f1c2df19ed33fe68482db1ced332e6f18cff0592332aae3c06d046557168b2824522e10cee034833aa7cb45bc1219210916b22bc45a457f8cca15fc9f286868eff0fbc635877eab831c9488a85f8aa570724a9582bc97a7061c0be83d6975b57045d682c717a5570616582dd199556f668482dd17f1378e16d82c71bc548069008977175956e61788edcab07209c392877aaacf0fc406895832acd56d693e8245242156b69f981d8ab4b067c05f5579aaf20b4c1758bb2a903187430d9480ab0f0d9c34b53d7a7ae08a2ab3c81f103a)) (q (ReplayFast.packedGroup 6 0xe6c1ce8c7282471c9441381e106b659ac63581229adf07942fc46c98d9218e26b6c12509dd359eb2087489ac7191cadb4d5f93820b5c4d24d5383e64fd26a5cd532dba352a6a9cbf917d20b5c5e74d4d873a319a6a5cded05aa39da6a3c2f12b9109ce2d295b0813f09cc04f4d4590660fba6a1c71306113506069849a8eff20cc3bf4d3990b6083a693ce151c1e165c7064c6d8b32168c7524c5583d202d407f4c538cea10ba628c1f70c01313e0df948898930e441d383a918d9311e0df970898872c64588855516112f2605c810292c70e9c1c88c54811b023c04681d88297052c4b180cb0dc22f1eab195bc92c7052c18080ca8db7019c219430192c60b2ca40414b83de032c65f881f10222074404881702961b6c03f807d178e1b8406895b52c7a1fc4a42963f01f64fd40b5815703b2023c017830102fe260c3724bc78db6052c0f78809178e360c9fb816b2a152f1e36d814b0196596c0b583fd2dc51b6e0a595430196576c36d8bbb88ee597236dc4bf0205052e0a586ef019607bc36d8bc717751b6e0a581ef0db62eeeae980ca8d5b1ab413e493f85e257620a5c1ef0196052c5dd893f178f58f467f4bbb829607bc49f86db81a21b6a49fd5d501951b6ea7d846f01fd056607f80d11b05052e65f86dd0d2a1b8406596db0dba1b7c404881717764fdc0a58159229255c20acc14b0dc2567465f86db03de58e426081070206056405b86c107ad131e26094fa829720249fb8361069632fc10d86e101961b445e4816b178e310c62285d90ea60f7c41885550296285466b8a17298a131c49f86c11a1a5bfc3d38c33278633b25e4c6e110124fdcace838f0696032c4088bc7188a15542608103014202dc5e484070d8211dc231963b1d7e5bfc7064c459a0e0b1c6f54c4399ca0b1c6e74bc998660b1c62b4bc79a0a0b1c6f44bbb8dc25b8c0654bb9813207625dbc1bd2b5d2ed620784090a550c0e016802b060653120acc6db0dba1b7c40888170392073c067815907192e267d79247050e487a57bc5b30b11291e2d283b72aee28d69e0950e930318fc8cf4963979e0b7466249118baa4f9c6ed48b58f4a167c0b9954a915f103cb258b70914b204440484770fd91fc63f88af705b628a23f8c2df05c6284a284c99105ca28a21b7c207040a0824afe41599d1a44542a640cb819605644449566868749bc11c92a485ff19b434940cb8196365215ac1f32a2906b6010843281970bfc06594b7019632fc40b81ad0db61b7415a8d91149629242aa863909be363215ac1ad0dba202465f81f1286e086c1b082b50d2a052c65742b582b220240f8943706c206b436e8231197e086c0b586951ac634fc6578223179a45fc1289164829754ac12e87f08197365406581ad056a153cb2d81591a82154c0a58d8c856b0ad417f414b83e61b7436f8809102e15a4aad86012d56052a197c1dd074e0fba17fc1592acd0ad606581ad07fa0ad4b2e965b098605acab242b5819606b4a5e8159035a032c1fe8361056a1d546c58bb50e5228d41a58b8905fe5bd46f18bc885ff056406583fd176a0d8415a9467071e0d2c408881712d6259448888af1a4e0c945dc82ef077e1d245e4871f0b4e142215acd3919520b445db41adad7a364a065cd951b160ad46c880cb02b20cbc62880cb1b161b7436d8cbf102e0dbc1a5835b29ee0d0caa98a4705de18e417f86c11ade1ca46c391630b421e9ca4781ad2bd10dbe62880cb1b1635ec6b486c11b2d0cce0f184a70bf10cbe8c28d4e8197032c6ca41a9849e45f2065c1f1101250dc1b08c510dbe05643688d8b0196518c9e181a90aae350c6cd8cb71ace35646dd8d7507c2176c3aa8223104e35120d4c1f1101250dc0659463279a4f0c6288d8b07f60e3c1b0834b0dbe0564368832f035235742d08bc6865f366c6b38dbb1aea176c3aa8827177506a60f88809286e056436d93c304f6518c3a493cd0dba0d841188cbf043655fc0b583fb071e0d2c36888311a8e26040d48cbd1ada35e43aa822322ba597a0d4c8310baa0e3c2d096f72766128c08190e30352090c95740cb98a2362c0f88809286e056436e836104620fec36f86d101960ad62ab8d9081970d841a580cb189e310c6158c47188a20c411187550e521dec4b188b32cbe0ccc62481af077e3b9462940cb86c20d2c45a8d591a6e354c6538d4b0baa20c474881df07c2032c1118755126224b477288b7114a24f4b82832f056a0dbc6a648b5871e0d841a587291aee0efc6af8d43196e359c6ba82231a4e22d4b2f4d5f8e5220c474894d5126205c44b394a11abd35de394834b0e9235dc6a18cb71ace088c0b292ac9aef20c474885a3275935163d395e498a35af40ac88091a8a36f46db8da518a2360a6b4c5a12d95356e1ad968898a3155c41881f1286e0d2c1b08cb91ad2356c11187550e521dec4b58963126a22cc748965f18a24f0c6bb4bc7904e34dc6a98d4d1a960f842ed87a70eaa53743e74a35997e1b6c36e8f5702b23e5c51a4bb997722f1c69d554b832a552ca47570d9d1a153251ac6dd0db6056465f8f57146a5312528c40f08163dd45285501874e273a5f6c81f1022207440b94c517da081c1049500ae17060c13e5709839e041aa80d501069155fe966927f255a08e4abf57078982040ab82c3bf1ab95bae0de83fa9f2f28dc1688a00946b) (q (ReplayFast.packedGroup 6 0x9faae0cc1b11b612b2a4dd49b0ce21b6c03693feab5f19cc11a55a5857e4fbc03295618ce6531c1b1823491b7240446d53b9897a1c0a386c70f0e1a208a849c7b3071942463d2859b0f95423e848908f03b11b263ad87590c711ae635c86c8a02b2104a7887590e721e627a9c1f7109650da198c365130d0bce17983309c2b211c3814e03908a4fda6fec83503c612ac2fc4d35a5b24c7418c923a98a71d742a54afb8cf2208a50dcef90d1d284e35484508d6f212c7794179adf234d2091c5c70d6e05e409194bd1a9525fe5a684788d6f56bc2e381ed097e17fc138c163020505e6645816507f9048e0f685c7132256bca5e8127025a048c0bc93b101aa286c7a986b682f3284c0b283fd02a615a40f685c71322048c103812f2baa0fa4ad794bd0bba58fc78881d902f2066c244897f2bf22a34037822d2bde0a743668749134e04bc0f685c713221d2450994bd0bba054c0918f1107d207640bc84890ad22a3434b827102fa5794228812709d6384c70a8dfd19ad2a36add82c30dd6314a4bfc19b02f204bc0968621004618cc4bf874b053a269c54695c4942707b42e389910246081c09681272baa56bca5e85dd191618042e4880914362bec0b693b9142605b40a0820722ba424cad24afb825e0fa40a88f1103b205f40cd8e032bf258241b44a1b840e4ec4a768a1385422faa4c8c8430ae61802091c1ed2b5e5754a62812f025a049c2e394bd0246059464586010b92201c404871b27de53b4aff8afb16362a3c5748b09135657045824123abaa171c0f681230c0205b440495de82470ff4aea901503da56bcab094c5025a049c1f494bd0bba153c0a995fd055a066c1e686cb03b2286c7598e55142626445198a2f143a048c5034a1b81b253b4849820505fe2f3450d55fdaac204b4365821cabf304b409383e929da57f2ab0d5610ae657e2afec1d902f255aaafcd56102ca0ff4a5e814b27de03447255561825a049c2e394bd03da18042e4880917d61c6cab055e5896a586a35bc3cd0d6e09faaeac3e903da17740a795d502f203540ec55d583da171c0b185ff097e1804404812d024e4ef40118080aba70a8415f4afb96fe2bec17689c4951b2a341768a9ea77b1c6c01794ed00c20b0a69ace131a361cb469a52938472093494942c5840a0b126fece111c12383434187231bf94e7e00c80210101286e5188a05131e28ac50881231435380e3a48b1b1bf62a3c5868e0316094e3eb4896949c071cb42cd934c9bfb4e3c9d28579273d36962cd84c927392fae31786210d9d2f065e095d305da0b846d24bc197822faa606cc0d1bfa35541c88d729bfb0e941c98dfc981b35f49de8e02978330341718bc0aba735f4b128e82835b18ac0d655c7ab8e38041d68e14ab8f0e941d98e7aab8b26644cd956a94932924525802eab83154c09155bd8c4e1b6aad8c61b0c4a1b3aad7d4bd017a02dc2e38e4b08de5742abfc3c728b555de0ed83b70146572aab8c6a70d9d35e646788cb116e22f46bc8330aacf0f24abe5201829a3c1ca019535240155960f9857310864fd269cc0e7052634e2ab1c3670e95556e338869290b307ec11e805710b2083aaaccd251a5e167c61e4d198b4634624c4c5951311552e0f996509e4700dc7914a2d806a28b22dec7b10b79137e3b084deaa871da4b3d55358cfa571a953c3c52c1d06462ed81909d473a8c9538ec30aa23ad2a44d4892a6a0d5c1af8e30a24f19dc89355359c760d4c73c52af8dee4aba955c24104b64aaa953cea30aae4a9a336c66d0c9a1a4a751cea71d561554751552b96ba2dac2648b48aa17018c746520f82aa0762660d20f198237b41678e7699830b4c1748dde8e6f330439b548180c25202649c647192553de9a792a3047e4942a6ec28d207d37ce16782e91be5339e1aa8ce699e305cc0b88cf0a98b034407f5291a636091494854a18cee08c2a44ccf71a160d5467248538c82214a37ac8350dea17da9f3ccad19760d5465452c1989e527a913c46b0fd9484e04596baa3df55647d9518ba3de492c14692c0a2ff489c90c84ff244145c628384fb234934662ca8c3a979b2f34a9a95c4998f331c67d82d71a3129b616982e914d935861af83571ac1459627f9448848f091c8bf917122ca09248b4517fa316095411d917ea3174f9c8c54247a912097c123825324255226a44920b049648f2a44c257047a4a4aa40c67704654f9e11f9176a79b00dca24485b847a216a9e0c7070e694eb69d6919522d608fc8bc53ada75a493c125920ca75b08f412b92a0a55f19b43248692a54f154c75852a5988e2edc0838e170db5483e6628cf705ae34228c3c575230b05142a6517b9a16341c2aa8d04a2c7458c8bd517d9a16340c2ab8d06a2c7458c1258257241d458e939823d254d216e02b82148d5b0ae43564215806a216c10a515d827e05b203dc07b12a935b638e8d6c9ae345741d583951ae14576625839318cd438e0b9859910a13ebe2bc8b0c9eaf39d47ab8e76930301644c04f9787da2ba27abc4a51cd93b96223849a9dbb0a34afc4de9a99a5c2ca554de38f4e05c46de4dcf81420ab26ded6e90fa1308e6118ec2918b20c4ae048bb906215548c3865890070f743aa835105e2200c45d88c51b0f3b746bcc1b506e535de39185570b4257a2635cc6b2b0535d61038203055928d651a837498e7) (ReplayFast.packedGroup 6 0x23b48884003812e223c002863d0bb6175c251806708f2144c26d84b30a1e413c47393e911e2235c20b8003007610fc7cc44b3800a18f427f84b30a9e176c2ea84210a82157c37784ad11fe236420b895500761c222afc0050c7a13fc25988ed000a13cc005891901261b3c08d85b909d512ce7d084b3220d144e4478067012e144c26dcf8d218e136c47788ff1e56058c7a54513800a18f428984128a1f3e4c25990ea80cf025c44780050c7a176c2ea80670a1e3dc4209450f800a223c04b80670bb617647c68c212182157c7a58f2b11fa241c87390d30a82143c79384471d99157e22f90db0bae17542af90d321ce243c4858895124e16ac0c9909f2c4618647e7455f8bae17642ea85412c3e111c774856f1dfd019e22f855f21b613f4869811b1f1a13cc2ed85d90baa128c07584af11fa4fa482790c10a82409c2758627088e5a9c6008ed703ee040403384368abf18f42838fab0076105c46c88ff02c63d9204bc88f000a246c2af845f012e252486b85072285252631e8f6b0a06436a2afc63d0bb217547b087731ed63e3486384db11e624742af491b8c7a11dc231891b1ed6436c2818f549237435c476910c812f223c002863d012e435c7d380eb20f5025e44780050c7a3dac04b8f8d1292246a7b0d0d71f4e12cc886488f80160014447847508b63ed47d3910d09b623cc477885711fe3cac7b0841f09e6439c28b91309ecb3eac7958f649f6b002c290967c9e57176c2ea8f2a9eef176c2eb8957125654bc24e8e9a911f00142ed85d508ea11c422d8f7709e6223a7bbc00b000a176c2ea8f770a063eac88884db11de23fc25780e9083e3d927bbc0051eab176c2ea888f911e025a795c0e9095d23b631e85db0baa3ed42ed85d70baa000c21f886590ca23ba289c5db0baa3dc2259c03b09b623b420b40938c7a024c7cc803b0966236c20b4093850618f41548fdb007a1bcc04985131ea9246628284ff0d511c267d087091f263cac31389189eab3d540b1910c8d5318b4354910721d6409c8864c21a09e239c4a4c9010967176c2ea86f301d612ca329c5db0bae022c35084448017194c0054919ad4e3e9a049c5db0baa03b4049857a921324744a440978bb217547ec400b812e002c484845f218d242632a8fcf0c9213a487040978016025c32490e0812f002c04b80048ab313f481390d2812f436c2ed85d90baa025c86b87730a061564447c91b1202223a04bd0db0bb6175c2ec85d5012e434c38384fd09aa2194484463b91ca413c86044e98bb6175c2ea86f3095a23f448193eb129610f43068c20812f187c81390c10cc619547e7904f27d22514610400b800a025c00584e88a2717642ea85050ee6246420c44e98caa18ec2ed85d51ee213a2285c5d70bb23aba274cc1b0826141c7f8400b812e001430f863b0016144c01d8f6b2202105c46b93e927d6413c26d86551fca3f547ed8feb0b0e150428584e88a27002c23b85129ed717642ea85050ee6104c48cc9190ab1144e32a8f768017025c379800a89b7176c2eb84da812f001404b86490a251c267d08f93204e3e9a17bc70906320bda289c63b1ed6144c8a8850701da41ea289c63b006e440489b861f0a26176c2eb8587222e255446b93eb087e022423b8fb0812f025c0024f278bae3a92289c5132971025e3248ff71836235c9f485db0bb2025c0288063084e43e204bc63b007a440489b811b00823c9c60d88d727d6188c31085db0bae174c0178083087e025c88b510189fe44027fbc6490caa3fda880c4192a12439e2eb85d90e0e135283dc5db0baa12bc46d841291d32474474490580ee21a4482504f8bb61764b544ffd808a02027dac4171ee32364432c8ff111d136e044843e800b001487384db2236219447e85db0baa12bc23a80eb1f69223e37984ac90cb176c2eb93eb087e022423a8fb48e17211c2fe44db800a116c8734005800a3ff432385db0baa306c00588d911fe12bc17282eb2b6d024e2598901111d002e2ed85d52b8100162ed85d70bb21754101804b10ca3ed4827915b0c7e002c7b886f3095a23f447f93e927d6241c46c8417000600149ef843f2202446c2058063012600bc08d8119227a41ec38584da8017413c8ad825d0015413e4328fb500960aa4a254865809603ac01d85db0baa12bc482887127e20a0c14e96c9209d002e02580370bb61754076886500ee002c0248fb5095e241447f887111b202a47ac82832896456a432c5db0baa219448084aead7f20fc1fb56bd852a0db41588266ad7713ec81f56ab80fa527a79bc6471e6d5a560438edd0562182413450d180ae4342b44c76b0e461d249d1567b8ad6314ab2fc8350bed596639c873f1a2559461f3875f104558e60369638ac7f59642ff563d83e617fab1dc68d0d1618e28ebd6bf05260a148eb55a590921b84ad293b8ac7319f421956258eca152aafdc37d2bf5571637093ff2b8a0afab07c6250c3a1a52ad2d5a5097a1812756cead2bca38243928eaa9e6719147995609ac122d445c2872915455826af28b4b0e4a2a4aad2d4672c121b8442485fb0fd64f1c1fe87950bba0f8cad28695297a1b1477c837d07ad582625e95d0ab5b56b49ff55fd857e4fbc06c8234abf3007406a823527fd579639196e68e2b1c6438a8822abbf1d8441187190a99575627e9256a4ef13fc93b55c581aa)))) (q (q (ReplayFast.packedGroup 6 0x112a002c1850bae175475c80050382128c2b493f4830b00140ea85d30006061438681c90baa128c2238cd520361264205842d09221d7441187b90ca22c3c31c449189e61d240014185800a073c40b84970a9615ac40b8005039e125c2a680030e22128c24a855f09e64182002c1850946159c002818509c6150400184a309ca124428985b9235513962b5800489c7128c77244db8c4618d43a244ad8cae4f4400c8638830b136c002400b8dce10b424f4005800a175c2ea84a31aa63ae2002c4a30ace024c00184a300161c4440b95ff0dc61b9c002863881271944001400b902e12b42a484910c7500162ea8cd5161d000e25181850126000cb5c8093000616c400584a3030a024c00184e9100e150c2728805000a176c2ff81bd0b1e138c74b400b89460614049800309d2201c2a1800b2cf9150e2d79605037e17fa274c5db0bb23a64272c00319aa024a271c4e30a0a140c27c90db0b0e434a271d0d709fe141c89885872285000e2ed85d51d3a024c0c2800b000a174c2ea84a30006103c04b84dd09ca2c3c7538d1309c6150c21684e90c72113c24e889b1bd60754069882317ee16a416c8ec08b53174c2ea87af10823b143918ec289c7344c24c849f089e073cb128638812f17642ea8eb08007024c22385d90baa16ac049800b000a128c2d480030b22072444d84e31dd61cb471240038946024c28985d90baa16ac5ab8b590006002c002881109d2126433880970b663baa31dc1c7039e32642c845ab8126061425184ad0b56205c40884912cae15222d5c4a3012616ac0e785668b57128c0c284ad0126152440784930acf111c44d44938392124c2c844ad8a8e15140e78817093d112eab28f00812712bc0c284a3012616fcb1e4093895e061400285d70946112c2fe8843107a024a225c4af030a128c6a984af0b8a00142eb88430125025e279913709fe025a0c2c5d70baa061422585d91dfe12b40028e290e5215ac786450f8932126c40b81cf0a99142e0e485908897142c0c2844b001617642ea85670b56103c31d86531e122de428746538a16112c25186530b72157a329c1850b5617642ea85411d6118ee2ec85d50946226c24c81c90a82406c78445ab8a16112c0c285670946144c2ea85b91d8916a625185130bb217542dc8f088acf12b40c280050bb217543968e25000a12b439181850baa15ac761455f8932126c40895be8a2716242c588112b9902c60c380b08a17061425680050baa176c2ec8ed70ad616a476f44ad830a112c2ed85d90baa12b4289850b1dae3b4477084dd0b6a3f4a285c50b0a2612b40c2844b001617542b284a316862d1477d85670f62344c27285598b721622289c1850bae17642ea8eff0aca3bba256c185000a175c2ea850b0a263bbc2b184ad1e19144e0c2850b000a176c2ea85591da2158c2898ede8ab3128c005844b030a142c2ea8559113612640e4840b0a82159c2c585b316851566225850b1022156426e8af68ab3204440b800b0896061428587f90fe617545a18b451a2613942c48fbd0b221c7c2c98c8d030e0bbc72e9029074622f44b987d08a1f1394689450b8bb217540c28eb089c717642ea8b570bb63b5c2eb8eff16b2204468984e315ed06162af8569000a06142d885d70bb23c042df85c51dd21c8c78141858ad2142c22584a3193a128c2b48003001600142ed85d90ab2176c2ec8ed90ba613cc0c287230a1e3b6a2b3c4991136150421681c90b2213a63da87b90c7112ce32284fd0f920c849e0444b88be000c00580050bb617642ea84e9088e112c76b856709663b642b681851d9912ce27484470bb2112c2ed84a30baa3b5c25980048acf176c2ec844b09d2111c2b38ed90946175476b800b000a174c2878edb0e4615622b3c5d90baa176c76b855f89465592259c4b30ab315bc76644b38bb217542ed8ed70e46590476d444b89d2111c00580050bb6174c251844b096615642b085670a1e3b4caf28ee68ab3176c2ea84e9088e3a72259c44b09d2111c22f80030016001425985590bb6159c0c28ed2889713a4223845f0006002c002844b096615a42ac44b3800613cc26e84b3226d15662ed85d5030a3b42225c00b081a13a422585d50bb6111c2b48b2900ce1dac22f80050ab23b842af8ed10b531ca470d455f89ba4fec0e3854d0ce21b0434745598baa111c2ed85138e4a386a287d537107a1ec40e186c1143513a628584db8ad212ba259c003000a439c42b845b08c623748708fb10c863062257c5d70baa3ae2256c7251c5110f6069849e830b45442838097acfa4382049cea51d7e1c8c75e40678cde1d8431c4003800611dc447809700ce436c23190c7000a176c2eb8093030a1a6c316843d0ab218ec4774185911e025c0018067000a11dc86d809309fa434c08d84f308c6431c26d800b0bb617542518f77206a194c47788e511fe413c25784ad2182038437785590a821b3c38c84eb0b7a0614ae14093911e000c04b806708c6431c26d84770016024c25944db855213a47e744b3a1b6431c2ed85d70baa128c7bb90350ca623cc477892911fe16a425687c12d31024e23190c70bb6175c2ea869b10ca10f2033c46308ee153c002863d0016176c2eb85d500ce104c46b88dd11b24fa4483892911fe413c87384ad0dde12cc88880930b521f0435486ce896723b400240678a0e) (ReplayFast.packedGroup 6 0x19146f8822721ca43fc3c68329210513ae84e90df09d60a0c15582a71f163f3401c8619112621bc3668f8b2d9e0f941f185ef07a513ae84e84eb284a42742498e4f20660a247e68dd721ca14561f283e707d234dcaf796cc89d70f941f1969b1f15124e1509572891f5b140508fcd1e9e00e4b67873103aa070c1f48e4f0472121c02d90bf257e123c865810501d62e72243d0330e62393c11c84928707050c1f3882306920e0c70c42f7a86e212434b41fb820a5992029c0531fe615f402995a11fe506ce2f085e30365014e02990dd08ea07ea029c2f71ece191c029824f2b6d0bde32380532b6e09347fc41fb9f5a07ec7b384eb21ba0bdc32385e30072014c2438c71257e43d428a85430a821a4c3259157207e0c7c7fc4541890e1504638454383ae071437f81048a2b17742f1856721ba3eb42ef85e3224a145420c88e1142603ac438895289d7178c0fd8f6700a6121c63892bf21ea116c28a84ea8a8319cc11c90208a2b3eb488981d7038a128c23e80eb020a17742f196650d8a2efa243c48721ba145422d91128a2b07ec7b3848721ba22fc87a85e10bc61504322915708ce14548019125226a451423e852f1d3115067d681fb1ece121c86e803900a629bc449886f011222fc87a86d727aa3fec8a291350a5e02a40708be709d7119c892448783f63d9c7d6803900a6191c537889311be106417bc5dd1032178c27982f722ae52c489a84f70dae451495f84018f16461a17bc50509fe45146ec913483f73eb401c805303f617842ef82f7090e455c322854122263adc8248087049e29bc445889311be150c86e84010832213c27984ff021613ac89a45439d6e41242298edd01d244922a0c48722ae19147d6824f011200e402993e0890f3eb4029824f01ce121c87a96830996192c2a0967f21b915060298d62890f093c17b803900a617842f194e72042121c8898eb7209212b615884ae890f093c02984871ac64372243c089080a178c2f094e72042102c073824f05ee00e402981fb0a2a44d4054886b27c6213cb4a811120921b5c83986ab0a5219c438984ac85ef17842f1805700b2121a029c2f70a82014c7b3854321ba191c40e81d70bc2178c80782c3049e539c87a805908de467c076912480a7178c02990f50bc2587a029c05300020a4c7d68561224a014c325854321ba00fc231911308fa306c46b88d927d223fc73890210ce6018434980810dde038425845618bba178c2b08fad01f6159e37f84c48ac3014c3258283051a0a5c82490b70fce1bfc47d454388ea0bda029c0530a830a1482442f785263eb2029c54122ae0a0c40e81d7038a014c26586ab05263eb404881a3201e255cae182c306d60ddc23a846f20e64374083951118360c9c46b810905ed014e141867f0dae3eb40488011091211d4237837721ba4494839803d0632014a2a0c291216d144e40e880b08ce1c0a274c82d06b6256c46796e511991396415945489c74dfc27f9378895f021c249c4930c12181c9eb8268892729bc249888b0c1a4f8c13444978c82095c2bd95851f21124e7948a6e89230d4417887a7104e1c94b1b88b3117a361a227d53501ba58e2224c5a503be57a2223c59b12e110b62ce86992a9e25c20dbc9211225024e3a1873b0c7100160ef95248007128c0498005000655946b34005800a15bc04941b38ce210ba002c0050bb6175c74d809303e6128c04985b10bfd024e2ea85db000a3a72005c3c72b19001600186510946001400580930006573c3ef85b30e9906160fa83f48017175c2ea8eb90bae176475785690006194425180050bae2c2c40395ff107a06143b580931012000c3a285bf2c7e17fc22481c1001618e20c2c5d7094612bcab28ebc812f16fc0fb85fe8127001404b883d1086000c0c287210e26024c425854f036615843a441b3900e1ffc2eb81b30fe617647818e891e0210b472885d90bae111c7444185800a025c425883d1086024c0018713100e1c843fc85d703661fcc2ec84a3030a3c0c7448f012c7a164c21681b7088f0d2c1aa95531c8910b62eb85d9071e0ebc1cb8c95138639820dbc7cf2ada35120c2c00500061c44403947a812f17540c2809380061c440028809100a128c22384990926226a002c1b7012e024c00285d50b663a9a0dbc093095d025e2ea8097012606162eb8eb8812f025c04980050baa128c223851309ba3a9a04bc093012d06061b1885e8127024c2df80050bae33547524093894654ea002c4a3000a54ec04985c50009024e00184f301261dac3a4400581261dac27980030e92175c2ea85d9000a3bfc00184a30b72175c2ea85d91dfe1ec4279844703021c442894093800a13cc00187210ff2175c2e981b703661fcc2ec85d5030a3bfc5ac8b571ba6024c64b842d071e352478490570f62596439c873f0fd24fec0c081cb089e502c411442d830a176400285d50126325c7128dd30bae3bfc27980030ba610b478e9057092e52ec248811903de056c9d48c151e8a03a47c344978bae17542ec8eff1c8e4eec82c82f11cc612560c387bd071112463af94bb02861c4c82681870162508c24a81d888970d9c1fb442d876a0e9c7848e8b0e721cfcab183f6812713cc00281850baa176400185d71dfe10b4049874d0e1e17542ec8185000a175c4b78efe885b415c803418599aa00142eb85d90946)) (q (ReplayFast.packedGroup 6 0x12223d7c807286d1dbea4286390d564fba3b0c72309c91d763af96488e871a9435595288e7f20ac2d28a348e772f146ce8db68e3f205c404879e8e331ce439f86388e1f0f1ca454709a4fa1dd493f41f783ee0412373c8092a511b8e66f8d3319ea34c42028cea8d53155c2a88d208a931d742a4469b9be637841698e828d330b0c9ff97028bdf1aac2f7465b848a470a32bc1c10585194e31f91388c77182c90582452479187641d87028c17094494945ef891209ec04a82c28b83324c60d82df23dd16e606882c28b0f034c36f84bb113514460a2875d0ad61522267c1df0b3217da259c6ab0546255a256c1e31765124e2b7963c8897050cb0543b98ede3d62198c39d05e257cc46095d885f7170441e860085371a343644217846a526403293ee8227044c44142118e0e3cca0cbc75f0661064e1da87250fa9046e0b883a3032d04262cf95ca8153211422540a583be1664b2f95a70b05021e30e862d0e99020e08490b1010600340438fe9054e468a043c083001a0424858873107ca0f8c04387e707a20aac11c8fa5007202a402b8f131ebd021e08490b1092641140c98083001a207c0ea880d03860fa48a686450236085c30082111b8e11d422d84671f4a226c890828d010e02942538dc48423042485884931cd1064e08490b107ca0f8c0c583d30d9a0f3a08dc3e507ce16e2085cc59189231cc63241098106003402681091fd2133c1f283e72bde41b4085914d062e04247f4838f102a20340e181cb07c645043f687c91bfe38141b68395208a318414d81aa8217020c00681090cb63fa2084c083001a0844041800d021614a432b83e507ce57bc8368315071e20540e181cb0b2604243a68711225e163423a845b1f4a06ac88581930af2317a084c083001a0f941f395ef20da0c541c781c303961b3423a810903563742085c3e507ce57bc836831501060034026838f102a20340e181cb07c64534085912f0236145c09a821722821fb40d587c91bfe38141c980bd1ab9085e04184710019042e8a683e507ce57bc8368315010600343988815101a0fa41f1810b042311c48a0410b8c8a0e3c2c987c909661fb47028df71b92257c6ff8223112a0e4c1084109851655cc82240a985061cc424984ad2089020e05480a101064294822873107ca070c0e583e907c6588cb3b90b120da0db41588dc11baa0c5c4b183a9229a06ac3f28ddc8153020c0248fa48107020c0548dbf1f4902a60418493208a17bc3f38fe9007a1cc41f283e3051a0f4c0c5938f1e6d020e2f78fe92cee41b401e864707ca0fa4858831507720a5c3058217112621bc08490450d560a0404180a901d611ac8904109862a0a5c10b888b02124f8c043836d04d62264a3c8615225e442c17d87110a22161c08584ee87730ee47f4967720da42c42f78651007a191c1f48fa5201e41141b6828b113244bc38885190e990ee67f4967720da42c418a85ef007a191c1f487c10fca182c7d2900f18064114448836d0516231c44c83b9225e062c08d85192751182e8a08fe92cee41b418a85ef007a191c40a81cb052e085cb5d8893225e21bc80588850b1e5b1482245efa29a3fa4b3b906d06321cc41f283e90bde3e9480790451b7e2f9485845ef87ca0f8c3058507228217bc31d90b08bdf182c27f912f023613ccb3b906d007a0f941f482970ace222c44993e310de194c82286ab0502005c04185ef0269194eb5e87308c1759dc83683190c16124ca6e90448c77069cb3c460ba16217fe14b903e8b730c64af7906c8b5f07c4a9845ab85e24b421b9c5e12b250dc60f480b72d390cb60509064836b0bc4498892d116e22f41b98371036a09841968221057d16a61d1950e801707ac005457b822a04d40a994fc8acf19147f745618c8e30622a1c73104863cba2a0c4b70e050fde42483f68a2b129c81144eb87925afa271d5b128d912be42493f6891f5284a4c8702890f186c313874c880b0e742484181908a060213cc279012a2ee2194cd6d1ee90c965098478860b57fc2a481d902365912052c039042e5a4405242f589c64d52162c62b0c461a42113c6250c3a1a3a112c2070589083e1ad83a90e4a0c92021c3e7028e5a343af8344801b0f941f483e300860034ab990331c9e0a1c69e8d3b072234da006c043001a0a748198e4f041e59dc82e420f8e620f941f383e906da372c1948e27210500360218fcd001a393c1518f8b041e0894190831521fd08967e680390e6208e40b08f4900ae34e2107c00d1f9a010c84183ed07ca0fa472786ab05020094398823907ce0f8c182905d0652338a006cfcd0506010c1f283e907c6089c81996c30d560a8c86282811f161014044800d21060fb418d8dc2801b3e2c01c80250e6208e4182905d062a0bd4107860b111600349e98224860b0f941f3830485eb3e2c1f283e9062a37043988039062a0bd442c81611e91089e7e683e507d259dc82e836d062a3702021c731213a124c8198e4f00863d2402b8243044e0a0c15582a71f165b842578fcc844f42742499033044e0a14b118fcc844f42742498e4f1bae4394b1185151f99010e84e84931c9e40cc39883e909d6089c0218fcd04720a1465242278926393c8198731103e075414182ab054e3e2c7e6848f2d9e00e411c90c5090e07fc02d889f27c642fc9ec888b257e19c4537889b0c0e) (q (ReplayFast.packedGroup 6 0x571413f8189046a54640e081d7039e50dc15dc33d05752ee6206840f1fa52ed63d38856976753648114b79907e0efcb7594aa96af2d5c2cf85a516cd2d5e4f9859713dd2bde57b85a70b4a2d1257bc9e70b4227ca577c1450a8d29be0f99096946b1cb46a44a1b9052169caa647b18e822ed22acc40d081e1ec42ac4a038dd6102c20680dd0941270e204840f12bd258e205840d0dbe12824afd39726da13fc9d04511881e1442494c6df093124660be95e08eff279c024c77f125201240be8b4102f62b3c4af89b303c6258c577946316a224641ce8a9292ff102c20686d10da6128458f49638092257c4d9892902fa2d040bd8acf12fe258c3668b5092ff07941cb891892bf257c5268929009205f45a0817b159e07240de8409081a11e436686c509462d445a489c3298a280c4bf8aee940707941cb9074938729dc4e182d715dd270ea09897f82c2522a4afc04902f61884014862f050609fc4af8aef2b3a25bea3186ce92bf0b2453b952305c62d22494c95f15de24a405e896385c229324afd58f016e26cc05e895b96920b945264953a97a252605e8bea925302dc4d9492781ba4fb248dc9c329e901260248a92923310242068479094641d20c0cab31eea2cea024d5a903022d4402483b3017a2932024c0490eff048c5a240498c6618840c0874d16a257845a08597269a582441585970f4a01243e8924d12fa0c7c46988d501522bba0c0c6330c4206043a5877f0f663b8cac587ed054620ec41f8a4d16920b8c577477f8c4218cc0c0874b169600b4205840f159e0c2c0f381ab0092269c0b2816102a217242a38b4516761d4c2aa8dcd0efe2acc17892f325ba0c84918477f86960d845778a19072207943bf825724950606af08b410c6600b40c08ab306124a9c56787ab05e2103c05481e70a222bbc4c88b3b069a0e445a287571af223520c0c633005a060457794bb06161ecc771958b0546293416d8a18837f0d8c3af8345037e50e2489c17103be20c42aa94d11bb5242eb59924a91fb4f14aee48f3995e23c65d282e119ed23be6568cbb06b6329a476c1e71e21239e5de82e71af5042e1d7810a91cb042c6249696912307c4424888586c250da25dc3971aed113eadd95dd2c3d053644283e9117e018c0a688e30392070406880412a3d05360a6806310dd0536add93c509762214b1c9517224e113c10288bf00c6102c0a647e99a3255620a6c14d07d222440f7807f280624340b580990fd2554a471d5dd1d1a0b0a46dc6510edd233625c9638918f07d4a1c48c191b612c244fd23d207e4c1244cc89905d20bac5f4489997f20b9c73b489187d207bc03f81d9023e02649de4887a49e0914906488580c60014437c041010121ae5fc82d3179d21965e9837f28e1200e43587028ff30d6ca1844bb8cf21da4b524433898255ba002c7f9000a10cc25d82df1a7d12ee25d87f91bd910ce2198887097633023fcc4bb1982001416382d309761fe46c9453d8c1605ac29e47f9910e10ca371c3612985001621984b90009027e0c1809e8c7730cc43c8cec886b30c46208405185d001621980d300c6001421a8675113607bc06987f8800b07bc21980d3020a001440b9540833f33b42028d0c800b05140f7843301a6041403f88bf00c6102c31d83e3011a001408f8a15005d00160f783e3121a05bc4018145020a0284a3d854f02d615942d78185104a0e3c0cf8a151a0e30cc4548c6d000918ee0f7843301a6041425d863b2a6a02e43f24433ac3e018c21986790dc606b40ea81c9117e058c0a2807f03de0c1240ac4a51a01200e2b486048dc7018c21986791d1a587c0d684bb10de54d445f840b0dc6330430d807f03de0f8ca93890d0c16238c40188852b61200e0f783e3028a01fc0b5947b023e00bc0468d23055a0fcc40a46e380c610cc33c961f1d1a06b425d807f03de18eca9a88bf081633041f1890d11c6058c432807f03de0f8c486959b02de0514454861b28f6047c017808d030604142518891102a1b8ca9382ad2b611b8e412838f07e6550c3718d07100634a46958c3b2792336a401c5d5112e310461a8c3f186230bc61687a50da6200a44bc1df0b32534a448c3e3110b20fca3087d9104521961f181ef1096519c2b48601102a1f6c41144bb898212ea40ac14500fe07bc411890d115251c4432889689772054437956f097633dc6ef86c5058e460225dc86f0976221440a888f89863852442c3eb198112ee1f584bb198221bc40a8bd889cf1594a3d44bb87d612ec31d884d2a6a1b343f244bb83de221427381ad01a612ec08244e7910a20ec403807f03de018c2058701020a034c06696452c3e10cc312888f09ce058ca3d44e789ce138422885d112fd223e0f788850e0204142058063019a55aa442c0f3101a01fc0f788bf00c6102c2318587035a587c0a2808d285921be31d886b8ce2535a31dc8890c75215e2d281df2a7d18ee42b8cc08c17182cb0a863a90af130442b465b90d608e432d486ba39209448d74865921a208c0c1947090af215c42cc8891981215e42088150e064afc069858703de1fe240ac6df2a151ffe5138a0305ae28423fcc46302091a9e35286a710451f963f28d828fe728444c782d514051fa6090802e8caf195c1fd47e59c96052c2dc461d8dc218723efc31f06364d223dcc6cb0d7618e23dac2b72b32) (ReplayFast.packedGroup 6 0x3dd45b1487f8946129c3fdc6e516010aee2c985a50b2e0aea3edc559005210242e780b706491b9e25b86e48b0714c42c146e58816103449442a5828a2f120dac4b91a81062605c82ac8017062400581b5054a2ba231bc9db13fa10144eb45e98b265532152c633005a0a94abd830b01a2008c3148591046a24cc161880928b64fdc14f8161283d0a96248952901a20b0c15281f5004618a411a851586c216441bb83f48a172d5c60089fc8a130ed41d88a64892322240a542a583ea00a431783d704fe1b9c1fd4189836a002c574855928c20efc014862f1a4609fca94881d01a21b9441f93f703ea0fa4016862903120cec0ec41b580162ba40688029036a58cc31b81b5005218bc46382a5077a09fc0a59528854b034401481b52c6607a4011862f0c520fec1fa88091f3a54a43df827e836b18a4387836101a255fc62a880929660b0a005cae9054a26ac248800b0a1614540da8a9f05d6281a0dac9ab0b26103420785e90b8e1424abd870f28c63bcc1a58805101221147de8a33036a101450741b596fe2ddc5708e6728ba0e740da45098bd2142450047bf877a246a2f4c023064e18a411a8621003608744d585e9041a2f943878ef3108a3acc0b08bcc8bd3069401183270c5208d4310801b043a26ac31985cf0b9a1d342f48ef3108a11aca369609198603ac8e245e98b9e2faa28ac9ab0a1627dc17589cc8a170c9c42480230c5e18a411a8c03004618a411a93ff2b4a26ac50189e313a627cc25395a513e60704ac6838f20560d2c0e78593111227e428a93b313fa559c28545158816103c2a785550a8e27aa005c49115d20a944d5859307d218cc0118621005218bc31485150bd225bc00583bd078e09fc367846b0dc25714a8c85bb2ade075c3df9407067b0cf411a400b8c42006c00593cf0fb60d84319862115822a141d980a90e8e2afc5058725041a4942005c1eb0c6600b4abd83fb06161fec42286b70016221443f8361157922161b08ab890ff5174497895106c22b045538abf0f4e0e74a4747fb8b222a123edc361147d17a6319802d13ae07c41b0902b0bd255ec3d7c30b0b2117a64fb82e5139d145641f946313ae07c4442449195d20a943ed85e92af626ac5018491018a2cd456588890a2a2a442028b308923280c2f4957b1356164c248851583b6164c319802d11120c2c28a859115622afc5608a85154e209c39287a7074628d43e78ab312f624d42d985bf156e1fec55c459183e20d840a187af06891456016840d081e05bc0b9817115ae2a9c2c88361028657da248ca030a2a55ec0118629081a103c193849102de05cc0b88ad70b22201440894f3046a574a28ac40b081e17542ec85db16562c8c2b48aee89230c9cabd81db1406008c314887f127225b4444897d026e04f46208491046a30d2248c88918620e8c62484911522145454d4c4996ee14545984c418816103c5728a8915c22b4c1a887552b06153c2a3497d87be21740dd88771172230c4be8ae515120ed40ca497d92fa2a8c5c283512b7125f64be902905e2384c41385a890ff55ec0ed887f00460c9c31482351112188400d821d004618a40408695179a283cb808a06986b008c3108629003628cc444821d01021a545e64c31911204f409b9467071e2f1454b8ad309222d7a5e2c40b081e15a42a34bbf900e15322f4cbeb0dc22124310862911121a542f44b79881a103c56380b116191f6e57482a518422efc1b0883f0c6600b401180290c520c2411a8b790fb61b925dfc83f28d1142e014862f0a1640ac1fb81c1077e09fca8c47db8fd6567a285c83f005218bc206840f178a0fec1df87db04fe2efc2859518978b1b841f481c1038a2f149ff8823067a18da610d56715d1305655c8f7516b1267e4cf8f75136d300e00593c32b890a9615289aa8577263448c89ba854b2ba415d82a497a72f4c5bb883516fd2f4e417883116e925be0f583f503d640ac310862f078e1b3a425c1eb079652a215dc84b123207ac3198023005218bc314946312de1b8442493c3286e09fc3df95c506764fbc11a81c903ae0aea4b7c84b0c4218bc4b7484b817a3bcc40481eb078e0fd4011862927620b0c1b08234854b2ba45e98029003602fc60182a5182a02844258c210d9a30066008b7a98432ba45e980a10052006c05f8c15054a300c4258a03184255ec36284c508124d8c15582a90d9a4cf49388ae517060e6c2e0484b94063084abd8b570d8a212a601cc03053e30ba425c1db1096046c50782eb15bd212ea21892f204628941758b74854b2f4c014801b017e55ec319802d0c5e519cad2829f054a0f2461781890f7e212c50b4c218d8a30845ba84a91655308625384ab165d3056014801b17a6305405f4bd397a6273460a82dd139d30564e686c505d627da5e9ca17081a102423c80230c52006c5e986c50dfe53ac0408bcd112208d25e9cbd3081a102423c84a30c6600b431080290c5e1b3cabd8c2105420a9c61787bf03123054425c0230c4218a400d85dd07fa07e442580810d262f3411a833b057530be206840f2bc216240e4881127dd3086a338c1585d62e0c54f8adf10f22dd2601c40d081e57842c481bd100a0fea39fc3a30e7d30062cc8b7097a71b343608bd317cf28045f2c2eb14b92f4e16e8508978b00a431788110f6609fc9f74bbf805a008c014862f0c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b6c3958351156909ae01685270c660d842c8830b294a09ac1bb83bb14a22d8c392828d06ba2872146d23f256e0a348f1420f834e0e3c2c98ae906b620cc0ee83ef119e2344458887d041e239445985550fc616dc5b84323951e0e3c2c9840d081e14e41a581a70eba2ba4191836513f20cbc468887d29be239457080b116d90cbe46a9661065e2ddc5c288252a950c8e0d3875d15d205841a5838f0b2618cc01186290e9e08d42e18a1d13d622cc43d88b1157e0c8a459c40d081e537c4728ad301622d522e1c0230c5208d459885c32bb22afc50545c3804618a411a8ae9071e164c45c88b310fa232c46a87e30b8623944e68abf849e08e48ba47e3871e164c3f1954b0b6a27cc5b388e583ba05cc0ca475d82c218cc011862907d60d841b3800b145e08d43a78abf16be2a045988223049e45d22e1c38f15d216dc5aa8b71156e576445988cb11aa59845b385c313dd16de206840f016216dc1e94539951e25f41c7854f0c6600b4206840f0b9a14e4184830b016209ac5af875d0ebe2d545b187a513d605cc2c985270f36591c4128b5903be36f2135c8e50c6600b4185837706d61024206840f04d62f142979387240a49e496486a126d52f16204840b081a4dd48fe935924ce4b1c350c0890072191c14686a117ca1062135c409081610341358bc50c8a0c7c98391dd25624bfc0448c19051a1a845f2d0b511ad2f16204840b081a494c92f921b2372190c60c88d727c60a24a3c426b88121034207852f04d60c7c92b9269237a48843218c1911ae4fac909847d08d649b2135c409081a103c986923923be4acc9808089051a1a841359411183514e6547840b081e14e459885270e560c7c5e2472b8816103c977852f25cd14e62e58a8f16be149ca5d8ab512fa1024205840f16c62224574834d25b64b4c8ec92d525ae1cac29c8c18978b4b5429792d69663102c207922f0a5e48b254fc5bf13e513c648f85d90a5e14dc2784a6f8812102c20792e50a5e4b8a526c40b081e2bba4bec4f316610a3e045828f052e0a2c8e9428f8a12022c8df828f244525be142829323a523962938b308b7b191cb39450981160a0ca75408b9236022a272c17b07090fd618d8fb284d30e3c13443edaa0228ea11dc84528b5042e08588e482b72224574408b82b60e3c0458633005a188431784090c521034207823b07da17241e283cd079616f42e7830b1476245452a8ae907ea0c44a18859509ca29321f6c6330c420fb4097874c87db1024207850902460fb45518a931536168459889c287db0e540b083ec8477056c045802d003604d4204840f0476172c272c7e70a5508ee31986210812103c11d852b0e421d1c5378b1b16220e3c4f081df0b4a139211dc38f072a18cc31085b30b7e08ec3a3816107da274c5518a99153620ac87194451bb50fb6319802d081210341f6831f06224bcc9c5936f0616306c1b5837711ae25bc96643ed8c6600b4204840d0efe4c0c1858c1b06d60ddc46b93e307d908ee11d852708120e549b7816126060c7c547423b89e60e54319802d081a358c60d903f11ae4f8c293816104760c2c184836b06ee065c1f694e906b2002a11dc0230c5252ec11a877f04760c7c956477fa5b20c6498e43eda61e51e495a415b811618cc310840902b64c9460d88d711c2241c44a83ed0efe2284279897d0e8e29bc293840f2682103499a802d268a23dc28592dd280a16224bec40f2682103499a85590b964d142bc88f58d9a29523bfc40f2682102499286330c42062c097874d0b9e4d1427d877e87db0fb49a445098b9a14aa1f6c409264a3ecc1ca831f02c24be20adc08b02b61424547832106360e54450852707d92286016801b02691426547815b011618cc31080290c5e18a4206831b1142306c46b93e311ea273c284839b074e15640058ae914aa09f464589150b324e24a3c92ca91eb1b344be89e091430e54204816126050fd6206840f25e24bb42bc92e882b7022c1ca8409081a0fd40ad935d1836238444a8fb30636058498743f5872a102420793671836238444a8fb30636058498b415b8116056c547831b06420e5431986210b9a173c3a683ed82c24c720adc9191f5e0e54204936d1836238444a8fb30636058498c408b8116056a134c3ed2ca62ba20add24b072a05840ad923b07ea3e5a045c08b24460a84525408b881a49ac04586a111ea228454f8268966300b400d8f1e953f0abc15894e9242123d6206926b0d42022c2059265081e49d447a8443088215e423e927b08d649ba507c8df183525b6005827c872b10241ca91990c42006c50b824f043a49621cac395001629cc01680230052006c4b68a49058e285a4b6c39515d225b41dd83c707922a3c56389e11636283c542c9db1355283e05c8103094612fc43c8b1092db0a0c1ca800b14e62ba448d802913b626ac05c959d2d622c541b582d316f2358c4b649db93b6285a4b6c91b22de283c4b6927a947f0b844d54a0f881a103c935857924e928061498d62872b246c50b81a905ce0ba416d94e913562c54525952301a2546c62a8ac713c20e54150924b049e46424edc2e705a2002c539497d876a2c6a4b7d3e328f125b62059265081a49ac235847724de46fc23e80e912532c046a089aa9087210caab491b8c42006c10e41a9a7ca08e40d448c7901e20143cd48859582) (ReplayFast.packedGroup 6 0x2d040588bb90b122b3c1ff88c706ce0d945748a932cce2aca146cb090aa200e41468bb90e822d02146c039161a0a342d28b1a851b1c84206840f016257842c490bb02de1e8ca5d885110ee21f445e897b0f9e2a8c57295f115810a2e621840f0a9e00e4204852b0c6618840f9899105f61d1a0dcc1b91612153c01c964305161544588428b825e2c120dcc12f04d606e40918b58807311dc01c426b9632154c58241b99676155c5af413d961215445824039923606e401c813d0a5a00b401180290036310c36288891492285c16d8ae8807304f458a8039162102ae1c783af064502961ed83e1001629f201cc13d037200e41778211106a15442ec852d18862c14a5d85cb0b9a16cc5568b1b13c22c341ef87572046077c3d2892d0156029449e42118816103425184a5095624a2107cb6701622b6a0cac6d30daa2cac5018a7c814b1b5436888010fee15442ec8593081610340b980a50a662174060897f0942172c59a8a75065e002a055c835094a1b4c055413d837200e417785d90b8a16fc2e385b116362c144f08b0d205a154c0b98925163252ecab28aad097e12d41ef813d13562c040ed80c5110102ae4a08935099d029e17682d9032900e61358b090072083c14b828b014e17342e589fc814f00e41078297014e02ac4f982110aaa27e2055c20f00720a5c2e6828a814f0fcc278803b051a022414584f30b9a27cc2aa89f9082a02a44708ae910e202ac17080a6851718cc310840f07ea0ffc14583f3160a141427b874d26850fd61fa85510b9e279a1fac5cf13e50a2e14583f50aa2154c5bb43f58516279c1fa8b4a87ff2dec2a88b50851702a457483a91536154414543f58aaa04bc5a242978b8e2782145c0a915d20ea4549421181522ba41d489d2807300e40dc8553160a16fc01c81b9041e15542a98b450816103c2e58b7b0422149c54d8725268614bc99842118aaa0ed454d41b984d62c220cac00b14f106365018a76807300e42df81138316228201cc18b005a006c09a826b0b26103420781b900722d645aa81df016216d456995c916c500e60dc84f3041e102c2078481007213c4089818d0a5e46e4190852723f906368de83210a4e4812089c0290c5e102420781130a5e46f48fd903f05060eac145800b04fa4742089c0290c5e102420591f7237240fc1458283075625b48e6403989e61024205840d081e065401c8113031a17fc9ad852f26a10636205840d081e497c29792688227103420781130a5e49a41908527270d044e205840d24be0c8429393748073044c293852f09e61024205818d24a64d641908297007208420c6c0890c6600b4205803b082a235c47088dd27d622544a784430c1218540c6872b24ce0a5c60283f5074e4c2c184836115d10636a2483b50e5d044e27984090816103c293811326fa498c9a983210bfd044e044818d03be176420785350a6e044c41583b5076e0ffc01d903f082a49e446b944927d63c921ffc0890812103c92b90cf26d600e43e285671e66222c30a93eb1b5e1112089c409081e044c92b936b064200e432287370acd044e04485d907fe103c01d841511ae23749f5894f088610fc30486150c2e108c242872f109e44ec089419589e6102c207828d01120fcc01d841511ae23749f58907129e110c21f86090c2a1a7434f8195265a11f4235933a832b077c2ec84f30b2614bc29884d92146043c0ca88770a4e24f4998882b0e5d0fce204840b081e0fca240c5b316cd0fce991852f263d06e610781b907e62ddc5958a0314fa02a457486e705ae2dd21f9c1b904d6083c1f984811646280c53c840d0ac226dc2c382d716b9158650182d514f11206107826b03720fcc62184811602280c539448183be164c2a782d509020e9c2b08a910b06034c4cd45838e82102c206849b12c6128425188170da224ec33f86f51629120624080c1106e077c0b9859308161034a6984a309362c02278c40b081e479c29791ec890312041ed81df02e6175c441944321c51206205840f0a6614dc99643f395d202a462141b984d6083c2c985cb090206e40058ae907e602a45af43f3ab46160c2db84f1018a02a40ef817315022dfc5e98b8507c21b643d283f30a6602922dbc23b1885160e25284a709e256740548b7e89e302a44e2444d96ba56744db41b983722c22197c3af106e077c0b994d2837320dc1ed81df02e6175c205840f0ac20a340dc84f1265a14cc2c0885d065e1132278c4f108fa11320dcc28d0816103c0dc84850b024cb22b0c3af074e2a8a0dcc1b9106e0f6c0ef81730bae0cbca69448182e62ddc5bd87a5064607741d7848110fa0652240c3af105a25ec3e843f38bae06ec44189411242160a197c28d0816103c23e847f09024cb40dd853112810c8e0548ae8851b102c206840f265214bc999426b8a9e293211bc6d5165d083e2a78a4d12fa2c1419181a7041e27ac2aa8a9e841f2a3c0168527064625f431980230c52083c1f5800b04d608dc184828d02c20fcc197872b24664a3411c8a1c865f18cc547802d0612008c31483eb001608dc191897d08161c9c392832f0aaa29bc598803d083223844348561047228ccaa58a248ac345d49458539849e5072197c5cb16c50a36319802d06121024205840f051a1ddc94392d323b24b5496b922900b619ac2b0852f2aa10a36319802d0612)) (q (ReplayFast.packedGroup 6 0x136411b8a7482eb05d40d78ae903d6164c3d386e7052e0e3cac6429790921c8c41380391aee1f3c0f1897912f6259c49a88c92dea17c42c2834b08fe4fdc4d741af8f4e079425d418d83022c6409e8ab9080a2a6a09bc13d03022c6401c8137031a2d641ed8b671572065605381b7088d06360c08b19027a04dc14b8ab5080a2a5a09bc32f1632060441387a707ba064c01c8137168a2d0459d8ab3032a05d458f81af11a2250436c8a7700160e5c0c6413d9632060441387a707ba064c01c840b081e3dd4197813d026e2d145a08b3b02ea065458f81af11a2250436c8a7700160e5c46a835f143106be49a8917119217d42f88585035e11f429f41958072280c0da86e714ee26cc5a48dfd0daa521a09ec40b081e3dd41978b190302209c3d386330c42064c024874507ba1034391813d16b20f6c5b38447099223249c3937d1282120c0ca8b2b0dce2dd209ec18116321c8c205840f1eea0c9c41387a7052e2d540ba8393074235dc3e781e512e6002c45e956902790e4e0c980390aea022a14bc32f03022c644c48297073a2a6214bc9890ea61c8c41387a71aee1f3c0f181e512e626ec0059669036a29ec36c8b26831b0d5446a418180922c6a089c2a516c502ae0c98112809315640c980490156548425e818113662d244ad82ed1841060602480ab161a060458c818d097a167415287ab0bae0f7458a8b09105e1b4c3a9894312e10636024812313c1060658080ab096a0122055c0ab009104de58c81930816103c0c040c3a3f2133c8ff40ab881210342e284c708f101263608b190326102c207804916922dd45b589890b2a2d747ba8abd0156002c53f83f5145102ae01c835528620e4c3668a5c80932f4c0c9804916822d9c01c80ab13de077c2d18e91125e510cb808a98815702ac17188f48093012458840a789925b02024cbd31632064c01c80a7135606d402486d30daa2c7c53a89890b2a002c14b835529ca24c43788d1e80932f4c05389ab1632064c205840f0186129409b804903031d4c3aa818080931eac2eb83dd007224f4488892d13ce35bc2e7804907962ba209bcbd3014e26ac06184a50f56175c1ee8b19007226242ca85f1125a24f43a881930816103c8c395ff1611030e0da87ab0bae0f7458c819300722c7c4c48595052e1d5449e8911125a278c2f884a30fb5029e0ba87ab0bae0f7458c81930072078c2558dfd125a029c3a985f30185029e0538b18818724f436986d5031a2c7a053c5d7014e00e46fe8939125a078c205840f09e214cc49e87510a9a04dc44080c3018a14c2299c6d30daa14c614b8a03027913c601c8dfd125a1d5449e86d514e60bb400544d98da61b6453f44cf89fe480a263c029003654e4a9083f38d9a02fa0c9cb1903260fcc584448585ca27da19cc6cd0d822f9a0c9c339032600b40118029003626ac21f84818d9a292221fc43f059629ca21fc2e100150ce60c9838306722c421c1c83d2a950ce60c9883103de10fc01c8633005a00a431784090c522a3c586812f13c216646ad800b15d220fc6918a4b04fa0ec4b10891301422b1c2e581b5064a0efc6f4949500a61304a54830906720cd43768382888b07941ad88ba887f16d45dc4423907e4fda0c9cb1b03262c641f9875316110cce1b0844485770ea41ad88d48327108c54780390506022c2b78b11105618cc3108747163212044b58965126a254415d84a3032626ac1998dfd0ff62c520c9c4a310561024205840d1a8202e423c86c50b2617340c98c74857720ac01c8d6f0be2408c2568ae90b260aec21f812f030a11141dd8636890300e4ac1834b06b60d445748aad088b18cc0168444841f1034207893d2cd21e9410744458b22541cb294443881a103c3d387a5151202c454c44238846110c1da83b3025e273a221c0290c5e110c005827d15d20e3c319802d14760e841db8a8913a605ec7718385100a0c241b0885e88870ea41d68a3a8847110c2118ae903e218bc01c86210a3a0e540b0902b0d9d108e2218ae903e218cc31087470846006c9e78409081a103c295843f02c604bcb29943707ae21240588eb3163239545128a21139a281c0ef88b4888718cc31087470846006c9e7802d081a103c1f58443088a164c21f812f16ae0f64058830b134e2a3a222c03909020b2453e8a670ff22a02221c6330c421d1c211844509020b6c2214481807218cc310862f0c52245451d87f914b11116014862f081a103c2c9812f16ae02c413f8c2e8887281c01c8a2528620d6c517443f8812103c0b2852a88471024207856f0b7e14aa1ffc0d1098d0a2e31986210c5e18a452c828b14b90fd61698b1487e7159452643db8816103c3a9875518290cbe2ec85d716a906d6205840d03690bee204840d08f202e45f542978816103c5588f7516450a36205840f133d0a2e51b83e10daa25043a987552c6909ae0588ae4837320c401c840b081e1dec32c8755110904f6205840f14d23dd453c40398a9e293401c40aba8c62ba201cc0ab0a9e00e409e8843162104f6145826b161102ae2f28c43037227845848551027a0e3c05580a915d20e9c5518297152504f601c854f0812103c14682fb027a14ac3908b1b064716640ef882b2dd90bee5848551160a0a5e01c854f0f610a360ef8297051a20dc0ad4297961215442f280390a9e1024206840f0a56) (q (ReplayFast.packedGroup 6 0xe4204840b081e0bd49c085fb26ed06e60898b190e46209c0ba818d0bb6012401c840d081e2b6c05283db01622d9c3d287cf12f225cc4b3820f2dea1b6453e800b06b62a6a0dac1b5071e06e4a358ae883730ea41d7812313a506d6205840f1eea064c2ba41afa70211ac9bb4175836a00e458c8003022606bc2d08175125e2544197883108861f2a0dac0391632000c08981af0b4205d449c88d31262259c19780490c6600b4206840f05762ba40da830903722a9c0588ab72bce1efc4eb41b98eaa0d44b7a41b580722c640018113035e16840ba893911a60aec5748633005a103420781b501621eba0dac0391632000c08981af0b4205d449c88d305762ba4005892f12a224c44b38935065e20c40c685db036a1fd43d296f506ba28820dac36103e21f3c1c783b307f22124199828a835f0cbc089800300922c6401c840d081e2b940588b710b2a05d4498896703722a8c1ae8a32831b044c58c818d0e4609a459a418d831a06bc501826b14fa06d437389bf05b22dd2135c1af0226000c0248b19007220c413485a102ea24bc4a8909116f109a65018a83036a1b9c4e482d9170507b60248adf14d60b644d141af831a044c0018049163200e4206840f166a2b2c5958827016216840ba8b27125e2544848418d831a12d4580418d854a044c00186330c42064c3a280491632103c58d82370e464e42089c1931609000e0c98b05035e09a40898003032601240c685d0835f0c340898003035e128c319862103261d14024840b081a103c9be847d03da17440588adb15961b946a0829683db2c6458d882708160c34319862103261d14207937d035e11f489d80030946012420682a516f22c044f08b0909321d4c36896fc8227064cb0480030c6618840c9874506da07b42078113273907b60248193081a103c2858af704d5044e2518113035e18cc31081930e8a07b423e836d007213ec4e181930816103420783f50ae90db6319862103261d14024840f054a0c3458d8b791b4a2c22186c30d163107b6205840f03da141c146c4ff26f507b6205840f0725000e08981af094618cc31081930e8a102c206840f051a0cbc00181ed2aea180c404849906da11f41c9d37d09f64e021b6c04907262b2a001c28d06da0cbc48c81af094618cc31081930e8a2c64204840b081a103c1cb80a516ce11e42cd8da503464e745ac800307eb143c5804397851a0db41978919035e128c319862103261d14024840b081a103c2d09381273a11f458086e51a82126c287952b038212ac4d18393abea2faa1b6c4a30812103423c80b706d90a360c996090226102c319862103261d14207828d26fa00e49cc818b035e069490280890076058c8d280e900b221b2146c5bb0b8e06bc319862103261d1458c828d07ea13241cb428d8b8e164c205847d21fa069c998800316e22d9c25384a513762dacace86c515d20eb452a400388fe16042648b1b000600e4205840f104e42444bd8973126a24f43aa83db094e1294a72828d15d256742268f751579044e08983930b76064cb0486330c42064c3a28409081e4dac0898393081a128c205936507ea13242e38397872e1b9c580439783262c04251840b081a103c0da850f136e0e5c5ac43f58946064c205840d081e2c9c2e381b50dce143c5b389bb072f12aca954393822606bc25186330c42064c3a28409081610342078919065e4dcc9b2936b0af22c9c23c86e712910db605e895313922fac43f8b7a822706bc25186330c42064c3a28b190812102c206840f02260db41c983970e4627f4457859d26d24d5c264847d16c6143c59a43978812103c9b9936b0af227bc2d388ae872718cc31081930e8a012458c840915ca2b5c391859b26e50db6319862103261d140248b190812102c206840f0162157c5728acb0e464d92089c6330c42064c3a28b190812103c089830d26d5044e25186330c42064c3a280490812102c206840f02264d9413485d101622b2c56d81b50dce0a5e4d184ab15bd09a602482968227064c0248b19081a103c3918ae501622dc42e884c9022506be319862103261d14204840d035e58249b041af8c6618840c98745081a0cbc0d7840f270e13ec0c081a7267200e49c5816504d24c42197c1932c1106be58c81af061b1c8c58d41af835e18cc31081930e8a0124206840f270e13ec0c085d1052f0a9411bcb0909922de20d7c049031b15dc5bc418188121034207935f270a13fc9c64175906217c209ec039081a4e0c9c685fb271504de319802d06124a9a061c409081e030a024c0ab02460122055c193114101260c080ab00920dac58c81930c6600b409b89f313ce06bc574830b13a6164431b41378302064c09b8919027a2d145b3859b031904f609b891903022c640c981751682165c09e8ab3080a2a4a0bac9191632060441387a70c6618840c980490e8a0dac01c802d005218bc204840d0e4616840d7813d00160c3414092f5259e0db49a687cf034625ec23c89352de104de0c98b050b2616ec09b8b190302102c207818d02ea1d448c24175835e002c2dd8593046e05d453d86d90daa2c9c3738b6a846f175439188270f4e0f7449e89730f9505d60d78ae900161c8c2c988270f4e00e4205840d081e1b440ba82370a1e128425181cf0be21534498892f100e259c4a896f50f9e0d2c1c7885e846f) (ReplayFast.packedGroup 6 0x18ac34941ed817e06e2053ca71040a081c49980a6837706ec51c8a8707422a820ddc1bb073a0ecc52041bb94c60e6457140c1828a59ea053ca710182029c0dd821d098906ee5388225037656d40f68237094e08744e041bb841e29c40dd95b5131d06ee11f8225041e29c41048205040e1c6c9ee82bd101220440e481c1071a289c5068a1107f628140dd8ef30792272c134c879146108fe53882ed043a2c4a11bc0c1040a081c9ee8b2c844b029c1078a22843b081410393dc841f29c4102820727ba083a108d093079d083e53880c12b6a083c10881ed1382129c59642118c4618ac10182050d26330a107ca712b6a029c5b982eb137907b60538a710182083c0f689bc841f029c53880c1095612a459441ed894a26b20dbc1b716ca27c42ce8b42836f06dc4f6859513c906de2cc85a3167d06565228afd07422b0a06ec5bf0ada17f2060c0dd0dd60892053c12314e21c6c1038205057a07040e488111012577431a802b004e18c40f680a708a216c42c686010ad2529a053ca712b6a26a4538871b1012081c10282bd0382065440881c90c02153c2c7881706de07b4104838d0182277c555875716162c0c56280a70b3a06dc4b841bb85ca032a060ca710e360814aee820727ba0af406081c1102e0dbc0f68809032a20440e48021039e180431a802b0b1e13bc108854f04120e343688b21167227a45ad8b530b3a083c0dd86cd05ca293a107c9e903b629c4102820727ba2d6c10482bd03921c6c408838d15a256d40138019014202fc50d86cd16c1065653895b50e360814aee820727ba0af406081c1102e0dbc0f68209039220441c681cf10121b4431a802b0042164c107854f0bf654dc2d884ef042208740ca8477037506564e3899d134226e44d88195136908765998aaf163a2c845648195164906ee10e81bb13aa27644f689e5032a27ea0ddc1bb15aa2a945668add15c60f7c3ab88292df906ee10186230c62081c36782ad071e06ec55d8b69170206545a341bb83b606ec5a7842d16dd06ee0b883dd03b6176c3d388290b5225ec4b988f9037624f429d848a832b1d5c0ca421d96722d8456889e916b62d4c3d283a3105205c40ed8a351529084640b970c841f11ac9fa41ed901254520dcc203040e06bc0dad1b50512485a0d7c2850526472a084c203040e0ab405081088327082410383c3299906360508d74831302f46ba41818406081c0c4415b82c24eb200dc187003504de1b38748811f023c08240c3800607bc061807d2b2e02b4ad540c38006040ca7d80cf015902c63ea87ef0fa502ae2b18c52814b1be4380870c8117532c26840399d8a31f42cf8eb8805b1994320823f0d1100a600187b70f7658ea011c59d0b4e168c787401b8412081c3de838c801707740ed89a48007030c00182e90155000e503800b0186000c171815a801704dc014801b0c6600b4207840d01620c2c2bb85930186002c001803916122de42d88b1104225a8c49888b7127e52ec556401b8072022c0018573162200e404580030ae204dc05280390116030c5848b0d160a1324108800b0006008c31086290036103c989879502d60d9410e8a17046a458a09bc511000500a654280a501861bbc01680230052006c24082fa814b00e404580030ae62c4406186ef014a02ac25180c3001600e4a2682d707520e9c1c881370d9a2a0c4fe8ae501a240c209bc3ed14ca525c52140c393b604dc50b80c3004618a411a862100361a4c0c0821d0c15060601c8137142e276c061818d0fe2022c0b58137142e276c06180230c5208d431086930301030e0c980c30155064e0118629046a538c0c68ae9059e29ca0c6c8890005060600d821d179905d64209670827b0a7cafd41378006002c01c8023005218bc00d83652976065c0a18b15026e0e540458081050653a40f7952301a209fc1c0908e826f000c3af83652976065c055840b081e3dd400580390c6600b42b9857129d21b845888b0506162a3c1b58d69046e2c6c84687a08227128426240c385b61b144ca40ab82b6000a005c003142e02ac00594e9032e2ab41a78a8e81570d6454740a3897e2f22024d3eb2425000e05580a300060124a4b8ac6814709ac0c980390816103c05180c3011615d47ba800300921b3409b8a42818710fc4d540a3814626340018339131a000c3608484814709ac0018193014615d436080390116030c51f800a818700a400d803901160a0c05f8509000618bc0f6827d051e462c1df89968147044c235813d022609ac0c986330052006c205840d081e143cb328175017e418401680230052006c58289ab1492028c06141758d9a000a09ec6c10005044e001813d0d82044a09ec0290812006c20683f308f1044e13580a5898a280c4d58b1505b229ca001cb1b052e2c640c685db104e1e9401c86330c42064c3a2800302261c8c052859b051642444b98269027a120c49e8755037205d49d081b5155905d658c818d0bb6209c3d280390c6618840c987450006044c39180a50b360a2c848897304d204f4241893d0eaa1d4c0dc846b272a06d41528ab4814b044c58c8723104e05d40c685db000618cc31081930e8a0124205840d081e2b6c05283db01622d9c2cd9091035e25cc1078483030211ac9c1429780922de20dcc26b03710a2e8a591550bf644aa135c193005a006c091813484d3)))) (q (q (ReplayFast.packedGroup 6 0x5cc002838f0776269441b8896846f11fc15a80a709020b444e58a23014e12041688237089a1b0c13495811541120611b847f089a0ad44c589bd0d86266443c89c688ff11fc223c447014e2694167898e88ff00141e38236889b001405389c1089a27d40ad82cb078e296a226c2b516e6270400280a702b60b2c52d83c907762e0454e887915b90ad605382b513820b4451342b582460ad2223c0a7055e0b443f942b5908e00ac00c82b5026901be0e981d700dd110e325874c887f382c70785511c1110e632486ce80d701ac735442d8b3e55da20dc1870f7a592c2768388881f0274358827c881b52bc339800081b7036c017440b871a076415b94fe85171e9c145440987d65b8c17080d117490fe602c80ed2836218a1fac62b0c461a521f9c4c1176d0dfe1bf83d287db19cc102864b0f12500438683e18d5e0ba21efc6730d250f7633a8afa87b70d6c635966a8007000c3b743c38006236a1dbc0030e310e8600187b88733000caf1429b80060a6a1cbc0030d71019e0018066872b000c9de43938006566a1c8c00320290e1e00186c8870b000c8ae438180062fb21b7c00311510db6001959682ef000c0bb4369800659121a7c0032ad50ce600196068267000c0994333800650ba197c00329090cb60018c248657000ca3740ad800602b2186c00329e10bee001898485eb000c4b042f38006515a0a4c003029104fe001813e805f000c01742e9800618e2166c2cd050a473a166d21f051246ea049c00328021abc04942c98b7e124a163cb17161e155458342bb915a240c25842b391fe12c2124c7311fea09247e242a590221c0a0cac1df0329042e1f5810a852f07c428a413982720bca147cf69000909ce73e854284c70504b55413d812204f211fc003055e029ca7641ed904e1f320eec8272ddd06ee1d18de28373077ca694195905609ca0c6c283178d06264158a46830320aca67415b814e056c16a82d915e9056e6af80a68213034c44d40b585aa029a002c0052afa029c7bd86cd000b009c00c8005050602d40c081ed0212164c0ad965d0c4618c400282830d9d056e0c0810902b606ec0c489dd0b4a2bca0c4c0050592029a0c0c0b5000a0a9400281bb02df029c16482cb1349042608480050376029c0b782c9158505be05a8005014e081c13192c308ee06e2084c005014e0b240848209040e0e140bd80a1037627740ad801b15e2167c15d8aa9037a05bc1c388050f4602d405383e1040a11dc237860325be4b0c94f8af306560acc41587a8821302d40dc8004816b056c00282830376082410383ad076e065427289dc80170e441a685aa800b06ec084800b016a2bf45228ac3000a0e7454540059aea06ec5088439014e0abc0108203040a0b4c1688af5134a161c5758181241a093c8bc800508364a5c23e929a8303029c1018207056208e490b40b5814e0b3c0dd80a7055e27fc0c087f2801706ec0538f7b001606ec05a818913b902d60dd800b014e0abc16787f31aea02d44e5418b817a0ab2005c1090376056c005821d031605c40ee8ac2831706ec084818b1f72056c005821d040a06344bd81dd15862bcc3d3882b03be16943e78a8b1a8e1c94554819715f10776053882d03ba0b3c6ba8a0d14460284b14418d90fa06ec084818b1f72056c005821d0406081c0c68af31b9e41920c6c87d043a029c1678d75065a288a005c1bb014e3dec0ad81bb0212002c06ec0dd047e2bd405382af14d9037605382af0ffd002e0dd818b1f72029c0058ac3059e2832005c8470376080c31182050c560a3c508800b031a0a5c2c985a72cba2bb49cf84bd275a037434a429794220a5c163400b8376284410182050c56002c261965b0ade55945768af909b6535c39194f6858f080c102929f249a597411e939f23250a5e0b8811b10ee247c2c285b115e10a3e0dd80a7055e20b40ee82cf0fe635d4b2e80a10bd108fe16780a6821304240adca31014e06ec1678afc82130824103838502f606ec084815b13ba0ea44e8415b83760824103838502f604240ad8203075e29141568a45014e0b4405c89a482b728441d789ca821306ec053823f02b6088c08489fe847f0aec0538aa9059e28220adc205040648341049289057606ec10e8109047e0d3c18c928f25460da43c6815a82130824103838502f6006c5088a1f139620b40ee8108847f06ec1048207070a05ec053823f059e277211fc20504064834103928506d608fc94f845f08e24a6494a947928b23eca11fc205040648341048207070a06f41c388050036164c2d285a70b3e2d9481f860308ce4a5210ecf7b014d06ee1048207047e060414b89ff03760e1c402821c837708fc0c08297014e0a3c4ff82230412081452081bb14720bc4944428f847e56740c08225051d0a5e14b823f2b3a06040538a27058e296a15dc209040a081c1c38385101e5ab2152c0b703710a5e16680a6851f029c55d82cd147908fe11b823f04d61b14101820501520b145e6428b82e228d20f5c1eb2b2909ae11b86c5014e263c16c8a26847f08dc36286350412080c31180a90e8e08fc1358a04847f188c31a87470412080c11f826b82c2269a11fc0a705a62a7211bcf6d014d089610482050dc5087605386350412080c311820514c607c405483f914be1d1c51c83610e4a28f4111928d25460c5490a420f8c46) (ReplayFast.packedGroup 6 0x39fc1718ef089070a0c40e81d7038a2f0408283df08aa17bc2268293050a3dfa1f7c1610f350cc67d482931fd90bc617885dd1c42177417883a509063a041de8e5d07de3bec2f085dd1dd6177c777880b038a50dc1a5833106c238fa241c5dd05e20d240eb82e31dee0b841b88c0a89032cf47d143ef8bba0bc41d2834907963a0436082e31ded0bc6b6a83a503460bc41ed86d71f4613f43f38fb687b70e941ed84f509fa13ec1f793d521d211fe3c594c887df1f9c8a743dbadaa0e941e691330a061f9c89f43cdadaa0f34a6442f1adaa0e940d183490506177417884831c5e3e8c36b84c3211a0f6c89f85030a0e44cc9ea90d487b75b5410f84431fce1c4c188906a879b1e2c9ea913f0a0e4352178d6d5074a068c1a482830bba177c2cd8e290e5a0f6c1de8e6508fe0fbc1e683632bde392469282d505e208347e1447fadaa11fc240913f09ea13ec8a793d521d11206b6a8593043e1d2485d878b296a0c4483584f520dd11fe2be86d71ef23edc18890bb1f010f6e2ef85dd0b3638a41d281a31d1e122c2ef85dd0b3638a439696d507de0f341ed84f509090f6e0b28fa90902453a1e6c1d703a607140e6908d1f06426c27a86d70f16423a1a4c3db06920e942ee81a32daa11fc1e683cb093635646c08fa30dae12ec8468359196d12ee2ee85e11b5a12ec6dc878d0f2a44fc28191328977154c263447fadaa0e940d1834908fe166c1ed85dd1b76120c71783c71f461b5c25d908d0987130c263c1652265130e2f085dd1e12154c2818f150f1a44fa25dc5dd1d2a0d64697447f87b60d241d285930bba07142ef8db1017a57d41e383cd1c523a3c23f848b86b2349223fc5df0bba38a4787872d2daa0fbc23f84f5211a12167d1913f09031e3436b447f83ae074c0e281cd08fe3e0c847909b0f161b5a23fc5df0bba38a4732836502ca57bc72482f120dd0fbe2ee85e10bbe4eac3a4909b02ca453a1edc349074a177c2d0859507de11fc1ed84811b6a0f1c7494481879a0f2c6bf447f8bc2177c78183cd1b550fbe71683cd1aad0f6e1a48595074a0f6c1e685df1b1d0f6e1a485510b2a16841d2838f0bbe36d41ed944d06b234aa1edc1d70946523411543498bbe0d2475243b383ca15543a983da86930e941c785930bba071423f8481090a36a405e95f5078e397c7118e8706920d6468e43499d0e17847768e23106e1eac0f283ef1c86074c40c88d5119622f4a1482ef068a0d24a5d83b30aaa3bf2242c3a5079a0e3c1e58d7d0bc2367c6aa85dd08fe120441b83c51ae61eac0f283ef1aca074c40c8485068a0bbca1488bd119623541ac8cb0890b17846cf8d55106e1eac0f283ef1aca0d2c46a88cf1196259c45e942906ca369c16a85550cb20c6424644819b460f3477d447f8b2e1e3a22bd06b0a5e418a1d9c335076600042be86d71ef210ee7db83191f010ecead081651fda09a43c68748874b164c0e281cd0bbe06ac05e848108760e941d98da90b2e36821d9c5a10b2a36d21d2c1cd0b2607140d58481090a10ec22b83b30b42165440581c50bbe38b41d283fb1d250ece0e68593038a06ac24084850876115c40583b30b2e388c1d283fb1d0d0ece2ef8ef50766387a22bc46f215510ee24281cd0b2607140d580bd0bba177c21d849b091642ac2348457214211fc854449b8bba17842ef8dad1b6213246d1448b890210ec24185dd0766122c2cd8e20891717742ef8e28887712142c981c5039a5b5421d81aa890b12042c981c5039a5b540d580bd2caa17741158485215e12ec24d8da309163bea25dc5dd0bbe36c478783b31c51126e2ee859b1d89121624081cd0b26595411585dd090a3a9a245c3b31c41121611584830bba177c2f1859b17e9120e2ee85e10bbe3c2478784c91df508ae2f1822b0b2a165c76a84a7182108ae2ef85e30906129c11544839812168460f44818b2607140e696d5035602f4b2a8813101617742f187ed08de118c3608475043e59942ef90ab220a433488f8fe10af213ec1488da088ff15e427d8eee87df1d5c1a682f11af20fba226cfdd0af23f9a134c269229d111e8598fed0642453a173d10f0af244ca16ad3f90af90ad636b8c6884d70c647e34269863241ba124cc910a5508de2f085df0af236ca112c05700b2001a0c9c63d0c823ffa0b7c5571d21059e1b2875f032e1e7c339954504664edc984415b9c56092206fc6b50d7e0ba205ac09902ce483a013c2d505ce332200cc26b014e006416889988033006401386df016a037c1fa854081bf009c4248446816b222422340279352009c053815b05b2089455d4027804e0014053815b05b20b2c5be8a5b07920eec5c0840515b9009e444815a80372f3450a4019814e0abc010802701be006c4d480b502de1774251800500322b9c1f1860503f240942bd416f95fe129c58740b5816a26a200dc01b02de029c169898e82df029c16c801b800a029c15a823702de09a400d8ad907760b54579401b814e001405a801b07760b44506401b83c600141c78ac30036064c578907515f909a60b7844d014e09a416a8a44889b05bc15a80a7089a0b2c52b444d82de08dc053844d0596290400d8a52889b078c002838f04d229041df907514c509a616580a682df08dc23f82b5000a0e3c4c589bd1342077c00d89b904d2264c0b783bf20ea271a134c01b1372)) (q (ReplayFast.packedGroup 6 0x4c1e5824b02ca015413441a38b26204c40585dd0bc2177c7098d271c16383c70687ed0aaa16647d481a318b91046009867307960594124869306e31b04011812f06e10bf612782fc87b73dcc18c8f3c8493008c2c9861f0c9a0922125c24b089a0f6c0b2802309e6164c20882490e0a187ca108fff0c86104c46e894f0e6a1f242298fca889b004c1e5c8211026202c1e543db87b6092e351947502ca3fb40098221001e3fec12543db82ca008c2c9841107b61134124861f28423ffc2298d0f1f860c5c7e54453804613cc208859302ca1134124861f28423fb47ff8643082623744a7862d0e0a114c24184cb05621dcc39787c105561b3a241c0230822164c0b282490903187c313869288a7008c27984110b26059422682490c3e50847f68fff0c86104c46c93db03ae17740e286ef08a6132c0b08f310dfe041c7f080ed08f3179c5fb445380223f02226c41107b6004c10288211026202c20680010e22192c3c682e90d6a52fa1edc1650026008c2c988211026202c29583cb881a0004325878d0d290f163129544874b19cca6b401382c2004a125cfe70a5e17742f085df1d5e3ac422685e708a63f82009c2d5074a004c011824b0a523f42125c2d5074a0f147f68f311f76004c01184f30bc200dc20a88d727d2092c26581b31fae0b9c82b8fe68497008c279824a878b0e9416a80130046147c1e2424b8496593a1e2cfd11f763cc401184f30416593a1d2c0130046148c1d283c50026008c29490d8874b0f141d284cb0366004c01185dd0bc2177c09790570a524354861852f1d5e3ac42cc8c78878b004c1d284cb0f1a192c01184f30c8e104c46b93e9078a0f2c2a7816119120d2402c8be120321a54297865d08550f363608370879705841e2802309e6191c20988d727d2004c1e5901d19122f841a443cb8a46008a1e2c3a5099606cc809802309e605845f08f50874b228c00943499ec63cd47ae82e78a5e251a02dc6ab0fce0a84367401380260b9c02d86490046164c0eb81c502ca0924313834908de058408343718bba177c01c86130b32165c64143498e661a4a198c3190642416a17ed0e914023eda105c20b1e6208e479a420b8486093c7dd405b85fa0b9c10582d5004613cc2c985dd0bc61314b32816502c20cc489690cd1fc2405c295823d0c86343c02d955c85fb004c011859305ce0594124862703ae207416186c50c920d2434a405b8c8a0c6482f900520ce3cf455f805b2a650b9e105845b08ce008c7fd852105ce17842ef9123223e0bf488242e78bba1784173847d221e44242f3852f1d610b9e2ee85df0bc63a7474d85e705cd0d261b38ba28417004c16a820b0366116c2338fd7202643b4877834921e6179c11c81b30bba177c7fd90f10af234921a4c5210045082e16a820b1fae404c0b291030c8a430c01184f32d1e238444a803d0b2614ac687906304725ad2105c1b3002507ee382870719223f9a009c2d50996064c0fd801304160ac636b8f788417082c36b8f8e8417132c01184f32d1e238444a861918d1004e009881d10165a82009c01309960b540eb881d058607ec2378245201e118c10590cd1fc241041428d62841709140eb85dd038a178cb3286f3020e02e405b88bf04160d2414282b10ca63f421a4c5e3207a305c81d41fb88ea144c36b846703ae17740e285e303f63e7a198c1d70bba07142f181072cca3d6a178d665098a448a16ad5a10af9099605c94128457074c0e2816c8047008c00082f08047008c13241b786be3902011c023036e088416a82f1103a075c40581c50d2e1e34a1b82c30d3506de178864b036e0d24a93802307be40241268fba80471b0401141b785e2192c0db8f3504561e34198422b85e2192ca6382f103a60714b4941b785e2074c0e283492d260d24178864b0bba177c11581b71042204c0e9880b038a2064a82960d068a0dc42068235002a0074a64838486e340241298fba86930bc43c6864b06631d2c178878d203d099616a822b0bba177c198424b844209941258f30866330dc68b85991a290b561788d9905aa13ec27a82f121b2000423f82f085ab0bc4a5882d521aa140489983cd00010b566cc82f0804708ac01182d51e09008e2ee85df00460cc42ca859b19450cc62ef85dd0046327c2d08c9a85e308ac2ee85df05e20cc41a483710046168c3608f0a86e3177c63d43498b2a166c2ce8ca30d823282198c2f10bba177c198859d0b463ae2198c2f1066208ac2ee8349094a31f21a4c5dd0bbe178c643859519090cc61a496d506610d2627e84fb225a119c8744331a27e447c283846721a90bc611582d51e0a1b3436082f1191e313416f8c3685e308ac16a8f050d821b342ef878f0b32368477882df1a290b5611585dd0bbe0b54a7c8c8c85ab17742ef85a50b3e3bba15ac5dd0bc23a8a115c3a5034608ac5e882b484570bc432483c507b6304c2a883a506920a0c16a82f10346075c2ee81c50bc60cc41b886ab0d6a08ac0b18c3886e30d241d281a305060b541b882f0878b0d241d281a305060b541788649078a0f2c1b8c6cf06e21bfc75b822a8797192431286b50d2508ae0eb81c5020a08ac1664371874a0d2414182d505e2304c0d196d50b26075c24086cf0dfe0dc423c822b27aa06cc891852f21dd0f161d283cb078a0d2414182d52daa068c2ef86c10906) (q (ReplayFast.packedGroup 6 0x3c7dd80e300b2520c19a8b371c7a135c2138eeb010a01d43aa810d027203140f1887484930b9c12a423786420104011801300a611cc7bc8161091a1b5c27c824a83270b540b38fe7227e0c848574167802607f402940418046010484d816721020c8416a8fc682cf202c0e294370046064c817801300a6059c7e381a70fd6117c2d6847103460f4c84484f3210a3e0c1b586a08327008c064905506ee004c02981a710160714a1b82a1079d059e0b382a727f1059e01186d703463e0a020c0010c96008c06490550e26082400980531042204c0e9880b039a206426993bb2176149c02083468193008c0e981c502ce0c5c18a823703263f1c2be949d02da059c18a8023062e08dc0c98fc70afa004c0648052846f3ffc1e6857c8327004c02980010f1a064c28d94c883270004ad080010f1a004c0298fed0a4e0ad20b3c2ef02ce008c11b81932c463f1a0c9c01300a6134c0c98237079a56840d282492b42004c02981fd1fce13e40b08f3104963f4479188d7120e17ac12ac1b31fad092e7988f790026014c0eb81c50bc61194292845903663f840808fdd1fae03a45ff42498026014cad08161049211cc7e842499e62004c02981fd1fce13e401b8f2311ae238448388690bd6003c11080570417082c03c42378632004c02984d3034e008c84d82ef0bba177c0b083db034608dc2e8852505f908de00987eb00a5064e009805309a6008c2be819304d6426a0c9c6d70026014c26982ef032610ec0d1c01308ee014a0c9c57d034a004c02984d30afa3ffc2658193034608ae0b08f30834709740d141a5804612320d1c01300a600443b986891296237c79184711fa1059e0b381a305aa3f2a0b3c0232102004c029852700021e34b4040718d5234b2011c0232b4201c2037c1b300dd01c62be802380e2008a020d60d081a0ba41c5878b04ee059a011c34b10160714a1b80410696008c1ac835d1032202c0b1879b1cf1038e7f3852f001d01060d2811900460d74009805301c63ffc18e8fcb009a069c28e8040809b0d2c11540418026014c2ee85df0ba204d43e08031009a0102071c31f04a63dca020c01300a607f47f38fff1fa207ec27f96188047004c02980e300e207f40d2811900823f9c7ff800f063a3f2c0d380230a3a058c09a8f310062013402c8fd100f213fcb26402380e2004c02980411ffe038c00781fd1fce0d2c40585e11032008c3cd852f0eee3ad2020c071034a0464009805303fa038c1a5880b0bc2071418f831b227e1a1485e81a7046e008c297804109e614948748647007a106446e891d0aba0d6ca1b8cfc8083074c0e28040846f004c029851d0b590696189833120f9032628d847e80e30d2c40c81d300e20d1400980c900a5038e1a5881903a608841a3801300a601c4071851d034a0c7c18d85ad21790696038801300a63ffc18e85ad1f95038e1a5881903a608841a3807100460d2c40c81d304420d1c03883130026014c0fe80e3034a3f9c7ff84f90eee074c0e285e302da4afc7eb82e711d2520a0d2c34b0026014c0e981c5063e0c6c83e90bd023257bc0d3837720a20a140d28041826a01040b641a58026014c279852520e243a2071c34b1032074c110834700e20c4c009805303fa071426586d70ef208dc18f8fb7227e41f40d2811927520c240b684f30a4a189c8748cef2072038c881423789961de436b801300a607f41a5881903a608841a381c51fce3ffc7bc8fc309f2069408c93a9061205b429286271fa233bc81c8fd701c72424a4140718696004c02993bb09a622ac7e1830f1f95008e8a7831f1fd9004e12480010562038c12580710046164c2f085df00260c7c1888f73046e41f2009c2490996092c158825501c62064009880b0f32190401184f32aba3dbc87442b181c60924265824b0c8201c4009802309e642147a0909b007a5a3c47088950562415412896b48563008c2c985e10bbe08deb6381630a55038e0118371117e092440c801310161e6412584cb0a42038c70982491032004c4058799004614847fd86d70996038c11b831f056108de00981d703a607140e690871f064234847845d046e42221b8c2491032004c4058799049601c42658f411ee60c7c7b7424b849215f412542b188ea3eda125c24b04923f4423a82b084970924265802309e618fc2be837108262574125437184920002125c0131f8e0924265802309e6202c2ee88190bbe1e647ff877503f63af47618597276901c6124857d0996004c01184f300e2153c290824b210a12344b4803704ae2f8447090b90c21092e011824906e201c4290857d0822132c008825f049610dc3ba831f07723f4221bc249004601c4290857d0822132c27990e91ffe25a401b8be111c242e4342424b8492132c12f802309e6384c3ba90e92abe3ffa038c0710495104603880130046074c0e296d286e309240098023101620647a1879884930924011857106e21a5a1e6d5a11ffd0f2e127955e84d317842f1826886630c7c7e1431386260c447ff42698ce210da124c023025e0f3412481d7103a0b0c40581c5002650dc660424b802608aa124c67304921a4c10294c70496037a124c64b0491092e009802310162064b1741a3866242f418a907c8027092c0b28013101617742f0881902c20f2c20884cb0f2e1b5c0d1826900aa0f6c12b917a84d3) (ReplayFast.packedGroup 6 0x14438380228003003c1a5880b103200043cc4009801e004412980071926004c0298193001200440078253000e324c0c9808521d21914072801300a603a423b8f8e81cb001c10a885b00b204ea042c00f0022094c003808501ca040464990d88203004c02985270f86177440c800103661002072c01300a6149c6cc40858a9e0136026800e8023003c1a581d3038a05b4042876b05aa3cc400380c50022132c3c593d51ffe3f440fd84ff2799021600980530bba206400884cb036607f428e918680230b54798800f04be004433f801300a61b5c7bc84731fa20ee400087751ffd0106470889505263eca007c00f02ca010202ac5c105ba12c2007c0551ec60b547f68085001e4364003824f1925021616a8fed1ec6004c02980851126039423890d881cb001c12785bc810b448c16a8fed1ec6219c1278085099606cc8798059006a001c009805300ee03a47d48c9308e64362042c0070bba178c008822504ae28b43208215111a03849ed86870dde0bc202ac04100aa03947b980850bba1784751878d0001039639080850026014c0fe8f5d0e0e13e4072819305aa3cc47a68023807a008a072c76b0569021616a8f310026014c27980e50e4204047a6803d03fa3d7438380230ed60212080c0130a4a014a072c01300a6149c7b940e382e6225a064c61f0d210316009805303fa3f9a02ac01300a6202c40c80c500ea015404285270f2d031600385dd0bc201be279843e80ab075c0e28055014203fc073800717ad015602080c500aa004c029806f01c611f40648f8f08b23e6a071c01300a62274239846d21990326009805308e6118486440c5800e178c703406f808202143c6876b05aa001c01b806f1ffe07eca244085800e17742f08e0b00f3383c2aa8e1280eb001c704405583660b540038fd700aa430c1e581b30bba178427985051d461e34881406f800e0f2a02ac1b30026014c007847321de004c02981d70bba17840e28f95020203a45fb8bf30aa214945f8404185aa3f1c7a0801300a6075c0e985dd0bc207140e68041211e14742ba801300a607f48468035000e1dac02a878b27aa426c842870722c9015601a80070996004412b96b680a33dcc7ae84ff1e9901060e981c50a9e05b2011c0071e9a51247b94007800e588c011400780820594003402d802611ac029400f802611940294007834a04e40b380550026014c0ff84f30a4a001c007802d1ffe3f9c7e88f310c8600dc20c88d711c223749f4890710d224741738084805b004c029852500a23d3486a8059006a01bc01688ea80df14bc0118041103a075c173842b2022197419a823101ca57ba028c4f30c8e00f420c88d727d2008c020881d03ae01441a483352bde1d3c1bb862727de08c2028c4f30c8e00f420c88e1005b21a429c400f8272004c02981ff0a4a001c21084f3034a059c02a80c90ba641f47e18f1920d60f6c82f84570e0e00d402c8f2311ae238446e93e9120e21a448e842b084e135c26a80752906156c3338669018a043408781e3094e1dc40c8858128bd001e09c801300a607fc29284f3034a0154064800f005a001c1ed905f17c22562016d0e91ee62f8434240078026014c29280071e9a430c09d80e310d225340d9802c800f19142798041007a106446c93db00a201bc5f08007099609a4825901280df1f1c7a88269005b132c3b9802c80a313cc01e841911c2225443488d727c6008c00e81a300a23cb43e382391ac650341418fe31e710146028803d17c201e400381b1041a132c0378023008217842f194e7066a57bca4c836b06ee0abc133903a801f04e4009805303fe14940d280550bc2178c7ff8fd11fae3cc4007803729ce3c8c02b88e110d2082a0ffc023002616b402941a58272008c00980531fda16b47b1801300a613cc29290d9034a2f846fa41a58026014c29290d909e63d8c01a80c920de008c02085df0bc6589c46b88e127c621a4a0e80e304ae083480e84cb066a412caf7874f293200741bb862d055e411c22881ff221d064e009847100a504e60b0804080b7194402d40558046004c269805280470154000802280ab008c020878d0026014c293968080470b54020801300a6064c0118fff217a01548a7829102c23dcc09c81a508e243a20d2c4f720e104e601182d5049e3ffa02ac1650081008e020802300aa05948594055808205840c984f900460154009805303ae17840e28f470272428429281b308e611948538f892156040429780e9180d04e60118f471e46238443482d51f9600d42f085e301c64034a738539214d038e01a8057047a01e202ac0c920b60b547e581190082004c02984cb0dae00447c4968702ca14940b090b321423d1c3b98f232b66197a011c2d5008203241908fc300aa064c16a8321046e3f440648fc30082069409c88d727d2038c7dd8673066a52cc011413980823c8c11540e385aa0c840d281930bc6008c95f82e71fad008e19082d51e62064c11b8fd102ce004c02980230a3a111c7988f2311ba2474470886911ae241c9f4803709fe021402b824300f1021678b87070026174c00780e300b2520c26b84270ab601d43b8810d021e031425381e328fe17da011c321046e3f4401b84ff01923f0c08c8f170e0e059c02080230026014c2ee85e10ba65a1c7bc848d1e46235c47088dd27d2241c434891d0492))))) (q (q (q (ReplayFast.packedGroup 6 0xbf4143922522ce4874084921a85fb493c8b5924524860426379825d05f9012600b8313201e11d418a8025050603ec07c8b892dc65674a3083fb2b6220242318109229255140248287244a487490d86f3182d01269279217248a490c44380488637491423e92428627009400b81b50506584c04a831b01fe07d4189810286370a0c00b81b52c26026404a957304d60cd407e831a866f18fc83f4335802e0a0c0da9613012a551a0dac1b5050e0a548d8433388ce46da18dc15500590c56920828724310c269278295238506f602b866504ba00dc31f81bc802f009400b826b05061924b7181f52b3a0626a3083fb2b621e4c34740258636333200bc02508de005a012c293052209ac1418f85035e584c3558025012a026413d81892dc607d4ace946107f600b436788050c3e0e2419b83088597190418a868683130a4414991f304a22e941658cc4802f0a1414880172dc6519c0c4959d28c2403c5c492c50de602dc23b8c7f25863b042d28ec883135b8c0c48016862b283c4a5401785260a4414181af23e6584c1288017003a02548f596e3062a0204198d16101da2e920dec57f0d0e0b2ca0d41898662519c1428291175a5634ac7956f201e06f44088b89258a460c1c586c104a203b45d08bb1173a2eac0c48b868663053418d80f92b3a03cc1fd8809093e403c142829117124b1495d84630de6094495e847d1a210c6ead18bac862b07d408243138982332a182c46724810bf601b801085e747a48f3847d23d5012631f886308fa01244a242cd90821ecc35e83870082015436e839084d709ac16642e7a1ee1e74328838682d305a40ab802c859b0a0c5d183f717590b261c9802c84f30464017426b830a5b8a12bc7d9021905d6af582b48157380c257869680bb0b9c022801f003a4abc1ca807d0629009e030867302e9008640d880d0f35003eb4282e708ce01740308313001e0bcc16496650042017c013830480bf21242d7402185e6003cb4284670592599495f82e700be008402e806106261934238826b04ae09e4013c027094e02aa013c0271ce909e60f8884902c250da12bcbf72cca19fc5d28bf3179e0c14a938889112209e45fd8bdf0bda1d5412b426bad0a119c17982c9257e0b9c02f8021001e01740308313015609ac5f98bf7060a1554444961084d7129c6f582d11a0d02ae5f78d0105a23792010d6850c9a02ac13586950a1a19bc2a6400f85ce01f4173805d00c20c4c02f801f0042007423392bf2d0a19340b185250a5209ac18a949d02c20bf4249812f02c60c6c80f960f0612003c19586c504fa570c16682b4865749bc9ca831925d5003e66b8e13001e0d0a18dc8410f361ad41c343158d2e22246a54313a7fe19b4161430f97461b146a54305979e2fa41678ba485fb261c0cb866f0d290bd61f2802900810bce03e82e685e30f8c424810c85cf119c0ba862b1ffa0b9cb4242ef9b2a365c6c68d7b07663642173c1ef067202bcad542d59c22381c2528e0e856b36546c685551b210ac62d2859718f509e6954823924f509260c1817f005d05d61248ffd0c9a1a4c26081ef02ea11d4082417582ea5a14066812f0d821b141ec8005067109aeb128c53049109a63b595e50aae16849d0426783ce01f40bb802d04bf03341a7425784460d5c9fe425587ce050c016425383de0344016424b9a122e94683843d102909263268694847b0adc01642378c92556a115c24f04a246b2009c5a7002502c639185a7016101a6034806500590896092871d1ef900261f483e700121cc210ac6732a221bf419682e90ec60102105c6e110920f8c0fa84af01a2082c0c88bd88417548cace81ff86f6026424441fd813200b20fdc7a7074611220ecc64905ea55c20dfc3e3037e04e408083e080030004205406b800201aa0ebc00107d9074e00083dc816b000405a41cd80020caa052c0010149024e0008092838b00043da41b380021a9a0d8c00111d9069600087908347000413c41a180020c12021c0010085064e00095de83230004ad6408d800202320b9c0010e29059e000870c82770004a8f41398002594208fc0011e3504560009408821f000470e410d80023be2080c0010e2d03960008332818f000408f40c580025642042c001034101e600094ae80eb00044c1407180025142037c00105e50156000940680a70004a13404d80020452020c001104500b600081d8804701c468d4013904e5bca008c47d00b2241425840078d560a8413d840f2a5d000601180070bc6000402686d7257e0044016803b0026014c22f82d500aa3f5c7f680c51fba1054297808908fa235c9f493eb084a18342204007809a004401d80070c8e010420b404d8022000402681a32da2058c7d440558022031427b8fec809b068c000804d1ef252742be404d805a004400080070026014c2f1864708be248c7cd92bf1f2a557481f968f08fa236447f8054805b0134000802d02c6448a026c04d000e17742f0806f0a9e000400980531016206403a852707de001c2ee807880a30184a9e404d800e1332008c01300a611c4008402382c60002008c001117e430c003801300a6178c703802d219a11f422f90c8801f383c2aa8e0a801338dc1118dea80030134008800f049a00240008f4d0022001c6494001818e1dac00480110026014c0fe8f5d00021e2c9ea8f731e9a) (ReplayFast.packedGroup 6 0xa548e191bb0de6005c02c915f01da2fe4370861d2ade2ff41d68be880cf11ec4608f5880b300c400882952376005c141814d2c3608a401ec6e10c3a55bcae340358ca20f0c17e86ce802300d400880172bba0a0c01e86ff031100f601a8017002257740188283248e08a437093ff0dfa020201ac031002248349278665110e005caee91b5050600f401a8304807b46d4443924701d62e92019c6490d56092a008c031036a005c15c86ab07d20a0c00886490ce600cc37f81d9035e1b3a019c031013a45ac0da86ab00221924002867305d2005c15c83e9050600ccb1c95bb2bae019c3db80550626392a019c031248e46d401980e7036a1aac32480050ce60ba400b82832486586c02c808900ee218443493e927d6238401e860d0c0e41dc920845b248a0c6c7ef403da48610ac214852d007a0c6a044c0312486016420191b50066039c0da86ab0c92001433982e9002e0ae41f4828305be096491a93f3016a04040b981932456492401e82010222491418d80890962240442a40b58c921e4c37e94be813b0044324809d0dfe0f7a04ec011029a00c40da8005002e0ae41f48283248e586c1358228807b0274509949108be061ca19841a802300c400b91b5007a45ac084924108ce00cc073924f04ba491c379845b093a491400880b4821345ac073924f04ba454a01ec031236a005c01e924108ce491c075845b093a2fbcb1c831a807b00c492781b5002e0ae415b91b5050600f49238109029a490c3318035007711542504035807600d2084c2db05ba0b7c5f495a317f100f631f82b707d21bcc075907711b24f6c47f84b108f600f483c80b5ac72490a01ec47b04b6053491a831b016a284ca48845f030e1ef42c68225071100d619b86ef031100c600b8283021207dc3708031006a1bf401e8291a9c606c69ff80818cae01ce022840919ed011616d82dd17d100f637f86fd0c92024425986e10d560fa40028673042a0cb41748055018a1d8c5db817b017e005411a4035806211bc00b81f70dc21c0c4028109006212cc01a93ff03920e2423194e308ea1bbc3558291055e1afc23b80452a5e020401e9295264e4634320857e807b00f460d88e110d206c48ca92a1267e03b403941b1866e1974332911522f24a6c94f9299253a03b42bc8ba88103001401f8119073101ee0f3890c806b07dc00b86e10e06201408480310dde0a44141846308ea1274022808100f6465499f9337006a03b40089639265d01ee320807b2642463401a83f92c724c7a03dc641007a0cdc33196392656463c076807a81030adc04884b307d2001401f8061005e05fc1c4811d038a03e40d880be808b0a4416e825106924c9c99f9337029a306c99788d908fa0aca018c01703ee1b8408486ab05260a4400282830062538cae293ff2bba471c13a81c9038208e4ac680450c921bf437f80c505d219bc338942314260bcc5d382e119f101160fb8031008a0a4414991c723e6199411c86ef08ce0b2c8f2404585220a4c8f9803103ee005c9ff81c902121aac14195c50dc21c0c8f58807100a0e243208291052600c48e38239002e07dc37782af0d7e194c8f2845b23d2471c33286e10dde0abc00286870afe25148b093e9008a1db41cc91e7024a113c273841e8063005c0fb86e102121aac149829107d2001401886490dfa19cc174816702024b84040426b8dfa1924355867305d20404a8894bb0d29020614882930dfa1b841f486490d56001433982e902ce47d4322817323da04048ed86ff0102324c8f2847108b647c424e91e909fa003c47b9161121e00d4b6c408185260a4437e86490d56001433982e902e647b408091db0222059c8fa86ff23d61bbc14182dd049e4584a888215029a0c9ca4882f305760be2018c1f70062130400b803102120adcaa3403185220a4c8f981f700621c0412894f311e100c6148829323e609440fb86ef23d60cc4030814d01023ff48f3803104d647920fbc0170506063406881f7066a0d0a125c24b0d9d0d0e0028342866b07dc2378017021206340fb82b901220fa40028283066a00fc07c839506d704fc0e24335a87a33fa0fbc017031a034408486ab000a0a0c0fb86490d9e092c95782c284970fa415c8673066907de00b818d01a20a4c14882af000a0a0c8f9825103ee1a6416191c71012204465f814b065e1ce43f6846b08e247ac8f286f30ca507de148829323e6005c0c681f7283e33fa0fbc18d03ee518467f41f785260a44030818d002e03441288109057207dc14188fb2b62119c32891e519fe324c0c28f9d25c107de07081f723d6040c0a6824a86930944127919486871a6416186c702960cbc39c88a4866b1a3c18ac38700dd06260c484c486271b3c3d682e9107e0dca17ec7dd02cd06be4bb946d00e25afa084c2850522005ca8b81af08c64af408495232a324f740e096392b1a4aec17e90010dfe2e2423e8bef05c239b217ec6ef08ea4ae401e825104d7198c19b4109852206bc00b80050506042414881af002e545c141846f171208a6b328189a8ce392a084c7432a5224cc65f814b004b530433b83b71149005e00b96e32b3a009200bc01704d60a0c6658bad0c9207d40c4404980ee218443493d311c208a43038954802f005c141802501c20c4c050900f08ea24dc18a80492dc607d4ace946108de56c45c48463254a)) (q (ReplayFast.packedGroup 6 0x3543709523001e21ba06ac09d007a0a0c67f80d5031904ce41d81530fb201d206ad529126607d40a586e9287252ca04ec09d0d8203543c0818c81ab00f467f9523002d027601e82af014e0fa4001838f02f61b849ee95232a32070406a8065002e5694424956f2056128c2379623004e01043d18187174a343468381e310ae02740998c32830f0b740af8bd682f706340bd803d050654a40408367029505ee01e82831c965c0ca94415f841a016412e915f0512459a0a9c6e1055e029c1f486b310761af43ec8073008105260018283025620fc3ec80c587d20afc9f78065018904aead897032bf9003e00e800e80d701ac218410f99ee51346834101907204e201ec00302021f643f082830d561b1c01e83bf0912007406a8491055e029c1f48041058601cc33d8234807b04043608003050607fc1f48e4b01a200f405b8115223900f608086c10506392c068800303fe0abc05383cf04ea07bc01e80b300fe03fa080c1010506000c0ff83e9025607c4815810f077a12240a880d50059043e095810111121b84ab7845508d6128c00182830112043c1eb952f028e0b745fe8bfb17ee2f5c9e48b92828f000c1c78d0d19ae051c0a48d291a5a446461f4149904e052461e842d1a4905269e481e320ea30ea0a3cbab170e4f245d7412b821e0632088c60508d6322a087c1010506034434c82b908660a0c0688699000607fc1f4810103ea00b4ad8844a82031aac001828307a20df40ff83d904ea040435f86e1055e029c1f481e702220104039810f069e036434c411183ce0abc0539037069d042637082af014e0fa442083870081040615780a707d256c472580d103d202dc34c80ff00d200b411a8147039903e62258252818b01e411a409d9a06343404e8d06802b1edc174400f802a003a05fc3730eca0ba205dc0a528e502d663b8ea31d563a9c2038ea4813b1684a9f4089908e4ee2040d52910124fda03bc469188d01ce3b3876305d1019e41788311d81018e2f782be80b3489414491c280af25bc8df8289244501261c683d6808b0dec0164003850653bc001403d87d204fc129403b838607540834033806600ec9a78777268d00ee3ba8779269100de1c38798806b054c0af802c80674bf497d877325f100c632a88fa804f19ec19e402582fe00b200bc04511e1003e00f83948007003c23780170006009c01286e10dfa0a42013c003002e0094370956f29c601cc9ff40258006003c00b828300760632001c00f08de003c00b82830006009403086e11d9e00cca9180f9004d00960018061001e005c14180251d9e00c4019c03f000a0d3c05f40319d9e00fc1ca83e9000a0a0c07c836b2a51000e0078031002e00d4324867300661bf40248463093a526c001916b248e0c6c0768bee80071bf400b86e107d219cc00280df02ce05cc0078ecf0c9211d40188283050e00dcac780030176072403282b7005e03148bf812b181900de00780170dc23b3c14195c2806700d40078017000a0a0c01980252a2e2e24a948228806b003c23a8031006a1bbc01e916b2482491c927803701da18fc12e83f92486019cb1c403d802e00f401ac031006a45ac923924f04ba1bcc68440358506003c01284750062005c231849d2c7200d41149255234245b49399261006e50547ac403588c6127423b82830e8602dca949453287a255c01a952f05c63d5c73a8e7318de166493840038dc20014a8c8003096605ec0624049800a034400186e12a462edc06284b2807703441a14025800a32fc0a586a50049009e3708ecf007e0e541f48005096607140bf8149023a54441c488050e05003e00780270982005c00780d1006201248da803b283e03fc0f4803505c631bc1d88e0080930a0c01881b50d56009c2338005002e003c068804900660c240708295007645ac12e92411302490c0078017050600c40da86ab01a2009c4668049800a1a6416188091022052c37483b7244d00ee0078cff02c2061201acc7f075639da013c0172c3a003a008c0632c72238a007c031036a005c0028283006a003c37f80332bba0622007c0350062009c00b8011052a46ec01d91b7001e457c07691bb27aa11c48df870b08f24702013c03100220a5400b8035237606d400282830091003e00780272bb900ee0188011052a46ec01a8649036a1aac00b83e900ae457c076803b0dc21bf40d880050ce60ba40b38101238a46cc18b8bd680af00c40088295237600d40da801707d2001414180570dc21bf413580810585015e002804980665774114403b806e00c40088295002e0abc01d91af00ae090c024403b850600c401a8649036a1aac367801707d20ae433981d9035d00d60188011052a016419980170062004414a91c300b201dc8af8283006a57748d781890dde06f201ac031036a005c15c82b700220a548e1863f000a016403b915f04ba1aac1418f5911b24f6c01a91b900761bbc83c4035852a11ac8e083e9050656ec33e9639096e392c01a8313238a1b1c3e48bfd05ca3b2201ac3e9006901de02c803100220a548e18017055e0a0c23391b70c7e01dcaee91af0cb6062433286ef225101de141803100b206d400b82b70572053401d86ef00220a548e18467236e18fc8dc8701011241e44a588df00ee058c4854089a9e6011201dc03b031101de23584130a02470202cc0310022) (q (ReplayFast.packedGroup 6 0x363c2038c4a8087000c1ff804311220652021c00307fe02ec110873103de000c1f9809c803f07bc05f81570d16007c37086fb20d1007e00180bf02ae1a2c2258043293e057ca9180d1003e55520afc1570d1602fc0f796fa82af000c0218119a9de3952021c0bf06ca130402140d58472093c1269176817f000444494e3230102ee00194ef1799000e360800280a30ad40a4880f017d009e1c380bb0fae0102001c07f00fa07bc0d1815f004e0144b0795af2a4603440018254805f0d740ba8d84804f03540a181a32cde081403f807d03de009ca9180d104a602640264027834607bc03e807f2cde03540a18027040a551430d862500e204641b4802f04aa02342608fbe81ab068c06a888f03de01f40d7815f004e12bc0008235022e06a433d81570292061a0afc1a301aa59bc03f807d1082064c34580512b5e112ca91825302721abc0014027834605540d483650002068c0aa81a902d6596c448807d004e07bc0d795eb02bd06be8219638835359bc03f807d046a08bc31295230006094a0d1c1610345069611c8fc4834712bca718195800246020c9c84117b106460348232831b0de41eb418984ba09448b740b58002032c38140439082081424795230dc21d0ca8193c7016a010a0c3c213298e4c6c12e82512312538491d417f90621ca43be816e82f7362c6c885571b2905d61ac835f1c25057e1778d50829705fc1b641498a9e05d20a3c21107b104f612a809b06d9045e6b08d8506a635aa03cc3e5022d00fe11082310e6201e2012c03f004a00ba01cc0390562320c2cc8ebe8267343468385a51865045e1248168821358ac61b40fb873e316a07cc54f287e45ea06cc1932c4a0ba206ac6e1290102d61c382f4812f011c08f405f808e0e1202ac25320d10136026802e803f1e1442082072cea0bd40d286af12ad005e66b8cf7069a3392003cd051a0615446834003813209fc13e817f0dc20e52000c2830006001c0008017175a25dc00f805500be0d8c957814880bf015400080170506000c003801f12ee2eb4422943703824abc9f740558002005c1418003000e007c4bb8845175a0fa432480190d5623ec1c380f8802f015400380170dfa07c4a1b864900020c04a8c93dd01b2558202ac01707c6001c000801900060a0c0ff8055012e0fc40c880952bf60bc402f40b380e60d12052c1f12055017e35586f70dfa192402f94d72bf606fcafc40558d560a0c001801707c6001c0008019014a0154178829b29ad025e00b80070dfa51a2038c0732aa5005e000801680bf0fa437e864902120434a6b405981325472021c27f2b8a19ccafc4001800e000c14180010c92007c0218ccb07d20162021c64907c6380c42287870366010c36740598e861b3c3f080438fb20434349401f8c92138ca5f87e10fca0f8c02140018002001c0018283003e0fa406895b529c61b8432486ff0e8651940818105042a04cc0f483d480af026413f401f8002001c37f81032dc605840554001800e0004444801f0d2d010e02f84e2803f0004141820b000e1bfc021800106c25264141888900060f8c0f780970142535c23a83f5203e19bc1789473016602dc05784630d8211dc09f805907ae2194453952f003e00b40798c45000e407c1fa8057067252e40b2947b1d4606a202bc00707ea407c001838f067252e40b2947b22f602d46198c6d12bd00060f780430506001c0018057199601c41f4814b044e1f94a9489570ce64fcc09e837b06ee0002038c0d507d254a409e807081f31f64957804080bf095ca364053941a28c451181951395010e00380ab000e000c141805f07d2010ca9194e303fe19cc07c404387d2010c07d81170ce6112ca4f869701aa014ca94411781a20354161404383de0344a7d803f0d2e03541618ecf072a19cc02194b281ab32fc17f40978c9e511a02fcccb0506087400180b3016e02bc26080590232045c1ec83cf0d6a24ac849405986da0da4a7d40578506000c05b866080a704f404886ad034900f625f8096802b0f9402080530029001e0018283007a001c02b803f00b22e8c9d383e303e204ea012c13f0049016601e95db000e015c07d828300b222240a5956e80b300f4b714057807a015c1804045808a068a02bc03d2bb60a0c01e96e31112052c1f1805f000e01f40f79425029a000cb2d8849095e22440aa822f01aa016402b8a1522f6342cb128193030e0c34b00405f800e00f4aed805f2dc50356b0981ff2ae6033401640bb870e1e5a052c6af02f5022e32880a50e99016602c865b04a209141449208803b18c431186ce800f022c360803d01aa0a0c5d18889011600f406a82831746000c003814b2ade0f8c05d4007807a03541418ba301162124a3482830296022c01e80d51746000cb11956f17aa11bc00391d71796057c0c64007811600f406a82831746052cab7846b01121ad400183f11092588c25183e32c2609ec0c48007003a0ef41178bcd028d06363928cce831307fc765817b005a0cfc020418780ae01643b991d682f70df413d405980b20a1414991d481ab022cb8380b701165c1c04586c1011605ec01e900f00060a0c1eb81f509821afc05780b3176e0354ab78107071a0c0c0678209005d05ee001808b050619820a9c1c303aa03fa06ac8050549022e01e95da8047022c011409d80d208ba01ec03d013a) (ReplayFast.packedGroup 6 0x1a2c42080030032002c039878503660054ae28ba280e70f8c1f48ba280bf06dc0d1401f8d8a007c052800300321afc35a805f00e500ce000803280e723cca449602803f1b149fc801e80bf01cc4c3401f8d8a029402a80030016153c3608001195a32ec5cd8ca7197a078400f405b8392127a024c09503f901167658044808f037c3cc40298dc207d2005c029001607cc0b68141012651dc12a96d707fa392c1218047058100ce08b93e68053002c25e81b10015009e5d28cf705da3422011d63904e5002ea3b80292dae017c02480230f3a1c840198005000232dc656883703ca002c65e805b185601ec1d785a5064636240dd8cb527761254655400b800a1e74328947d0e3e009c08086ab27765254005407b985632dc65681e5106e0014a3e8cbd01aa16940dd82e719561aac1c54033a8fa1e7430787e7025e0a3c019405b825e00ce3ce8cd1010e0b9c10640238092017c0148001196e32b465d802301c2527c0a18145195232cc1aa85550426462498d821b10a648ea011c029000232ec0248cad196e2e6c0118c2b00b600040148b9b004600cc1c78c2b197601246568cb728ee329c1ec83cf06b61ecc3f588d511a221f48718cb50b1e592c23184dd196615548c4944d01d24782011c029000232ec0248cad196e5b5c0499477276e01ec0979489004632cc6588ca723121ca40768444806700040148cbb009232b465b805f185600cc02dccb10aae168c6ad8ca6806713cca778ca7074e0d6c01992350a5241c497b4049805250aca209653009232dc65988891976155402d8cb1015e30ac42581a7197a1d2413440af871e05bca6a892f02e2254465580b12945016e65494ef025e329c61583512dfe32f43f38256809322240528049025e212c3a480292882008c09681f102da0504a15805f2b6208d45a681cd02f24e8c8d4936f263a4ab46858d090d0209aa024d6532856017ca3b8139000602bc3ce947d0fce4eec02d8048815f02bcb2987e729de07c4a15802901f2342c6728cd706a2095a057d653071e07c40b68141012600a407c80af1a16341c0998c331a1a340c0ef8760815f000c00e8339015e555209cc0a50052096a08cc001001732b46548ca7001632aa042c249048901be160824280bf0214444806f0126017caaa8e4a80bf00a408c81ef015e017a08cc085111201bc72540d5995a32e41768b9a80df0214b6b80930006006437b888900de0462042c697010a03540498003023354645d14085810a1a5a023c20701265554a4f8047012204fa042c0930052000c04294d70dfe19bc33895eb00020462042c207008e0244b3a813f0109046665b8cbb19662e6c2aa8e4c81ab07c417b40a19a1633941a88cd681270704a6d402981aa00a412c406f8d5601ba014c0d527f201543398029111251dc0c380a11c9500a69fc80550ce6112c0b681e70382081406a888928ee210434680932a3208c4a5d875f0f3642ec38981ff00520e2c1c083d88127032c06a811927f20154339844b02da079c3468841030e081444481d7118e04e4049949882334fe402a818701aa00040658841040a4fe40eb88c70f3604e414d949904ee585c6a8406f90821a34345829b00de1e6a06ac11927f20e9402a402f82ea00bc6a74093879e0f6413b819480df024c037405580aa0354af64273aa8610bc7508679068d09ae868895484b755e468442178ce6085a12cc79d043e395212bd23b048a1dfc1df95ee81bf1d6c06f425386220c7c979425180d254f2037c7890f0601bc0b38442849b066c034424ba8064f142a285470cf6582a06fc75901bd09263ef924b063a49fa122d23b25f20c8498e411d823a0c2a106c62d0419048600081208487000c6c180cb0b71048605389ff05a6296a08ec11d0241090640d880d0f3d067e672819f1a150736709822919b207346704239995e36543418d928467018449942299c26335c3418e10844f0f1c0f5422584b6093493941a9835248da06cd52d01b1088e47e961a83f734346768d0703f630ca10ec69b198d032631380c8842b06d468142118b4a34aa013c839004d083630f86ce8417000469f90ad195d0806955929080c359bc030966d01a20b020ffc84105e907de1ce828a83eb1c6c1cc419383aa0bea0c3c187032505ae0c3816a83d3077ca074031853a00c20ecc3e904a505be418816e81bf076406f41dd854207fa0ecc00300310756ada8018839b13ccb4441c5905e1ff20e1c72503b906fe3b492008197000406541b7836e38cc1ab8e84837b025404c8114836b379c1678e6e8363211c6a9410b821637ec73d41afa75e469a059c0b3040a0d020d4c251262906968c9825d2695068e68d8ce719f5065618a83b700410486090802c80bf285402f41938e62090c79f418784821cc20b5c1a50e6103f607e8c5c82bf33a46978cdd1a5a101467940fd81fa3202004c0091a0d055e67b8ddf044638c207ecc671906101463140bf9bde088c71d40bb81320a02001c6c50005014607e80f70059000e0018043800232ba00fc3a909d1000e0018043003e19cc22580508143112c0f7806904a608ca02ac0d522d2090c90540518982088439881ef176e015200fc04327f2000c13994e30086007c00086ff0c921bdc37e81030142118c1fa960f10060654ace838f0d822eec23b80b700a20f5ca978d951b22)))) (q (q (ReplayFast.packedGroup 6 0x34c1dd93f7100e20942518423111202ac04084b902c6005c10281ad0c1657ac1638052802f072c0e481c706de005c305898700b601ea069c003003a034a06ed15900060374366810881bb000c06e83ce82130f4c06ec0dd0271034e09c83d6818756bc12140a982c202a4094813106ce000c06f82c5003502a609481310006456406f820704120014017814680d7054c8ac806a813f02a466b409b979a010a02ec47500b901de04d809e80bb01dc20e9527000601dc02e81750a5207bc0c38521007a1e74094851708ce041406180d3040a08240bc860b02fe2bbc8bd409b80fa01fc08b82090212026caf783e5022902cea6183c50165061e094800300ee119c03f81ef020a060e090836882ff1e740bf822905aa4e4a0bfc79d0656308c69a82530e1105e6b0f91490eca139a03bc17f03de05d403b81788303081c1048147000905fe0f78175189e05e6290816c82eb04bc098812903de0584233810706d200140018207019a033c08b8bb7020602e40a39587003505ce0c481ae82cf0f8c8ac941f0139057e001943b1b0505660018158829707646c14141acda52cc03081d90c4a015a032c07f03de1384783836906da24340c1809900ca06fa09ec003198104e60c1814a81c708940d4405b82be016c67880e3042206e200bd545002e59b209bc6c5005d039e127825d01ce470a08cc2ad016306f419c40af88d611542c54047808e02bc058849726ae0a349c04117841209e2012c3e5004904260f7813c81fb155c0bf40fb8e7658c45e184a91b3503e66b88df901f6353a070c32f27dd02be057919a805f058401740db81aa127a06bd0711f9101061e983e50081025675486831d5500de3ee803680d7385c03540878fd20252020c02d06fe0102032d517021258e430d962c80730d8426280652bb900be01c80b9005e561c0134039805e561c08b8026805f021c01c9467055600bc25f9434805f021c01c802f296e519c1e483bb054e1adc06b8367026e3ab407040d7974a34246868c3319da340c41481db03ed016e21a8c3e8073021c1f18039054e0aac1e483f1078e0d9c1b0805b283e50d48ac84a3013a2f34051405b810e0d8401c83f105420a9c1f180d70946599406c9517179a54d404e94a100b5035e043836106ce00e41e383c9054e028c5e68065234102a6686863b1a0d01969e284c502321154032407b985a33746708bb519a500e604386cd00f608eca2d8265017220140e480cf01a250d4251846b08aa59542c7803906c208bc0518bcd034a0a741c580da80f71b34043807b055211bc23180bd015253cc40480d72cca036424e84992a6a2f3206bd1a1014501ee043836100f6128cb3280d90446024e43582eb05a237b203dc36101521aec36586cd000a01ec2a780f901ae04bc8be8ea3028a024cb6f8bcc81af02a405180d702e6028c0b380a302724f240a040d781fa55ec06b414185d63b2209cc2eb1c2103e65fe8bf717f62f5c392855702f204bc5f8407ba9e620941b080a90d9a0d2c07c813900f604bc0b2814080f701ec0b9c2eb1d8d01ee03d816785d63b0203dc4ad00f6059c392817280f712b40b3807b02e6060463f41399a1a342c66b8d072792078c0ba8c3281f353cc41280a917f22ff45fb8bfb174a01ec07c85f1025e394a07cc0f90272061c0ef8b97170e2e3c5ca840505a62e44abd8b8a830f17e40c981871729064e9e485a5076a06045d79075034a579460e85b3181d061e5cb807b170d04e609c8e1281f32ec46148b99184e01ec07c417997262ff40c08bd682eb17e449789511262259c0b381730e4a23140f687f5073a1f2c2c9859703d6562472b41739c2201ec66b41679d9201ec68641419d5a1d2490380e7235104e65cf8bdd00f62e3407c8bda820308fc15e40f983be17e2051cd0d1a16335c68393c91865021e04380a3004d03b60d594930175009e44c8026810f03e415181171a9603e414e8087020203b41b28222820303e414e8087020204641b293c4810f03e414e80870203577407640878d9a213407c829d040e0ae415b8165010e0464b0d9665020104662628455124d021e1f48a8d0cfa021c1254101a342009a07cc10101720aa407c4117989e45640ec8cc082275b7c1564109aa2e58e40c995bd05790406080815d298a3302080d6df01f303e46a540e9844208bc39880e881f3545c076c027098a59948d040e9849a4c22070c22b22e60974941401b840a080c00d40df86d2555206dd66301b6353464140db876a0e6c72d4065aa6a08bca508065094103665d28d090956341a06bcc5718660b4c63f40d581ae036a05ac0cf0671011e05a80472baa497205ad28124ee496a058d3a526e213fc9cd40afa2e2465c27e919c812b042468b409384424f14398854b100e0362045c4550225021e0b983a080f71a0c0e24073898a0c92023c50709f649e201bc73d0fae074c1cb402f9c22335c1758bd6803f00bc47740178c361894313904d00e100560018019003e065c420801500f6005c36183910d7a1acc3138037060e1f9c054821f048e046200bc6c50196007c00a8841032e01cc0058571008e334410f8167048e0f8c00b407b8d8a0f9400f8003003201ec35982cc80f7007c00a800b0ae20f94420800300321afc35a8037011602d2039c6c5002a580c02140158d8a029437b801f0d1a) (ReplayFast.packedGroup 6 0x2c0f7802300fe01f415780a700660132011c0170016513a00bc0230006005c34b402383de008c01580d100fe001408f4033811e0452015c0030416008c0f7800500fe047c0018859004607bc01981cf001601fc03e8011019a045c020966d000a04d401581c9000633046918f53030a4fdc75683bb100e0684751820103f500ce0b080238046002c0f780110069008e019800b020608641a58011000a000c01b83670c0a008a01bc03303de002c0af4035988e05b2019cbc9001700cc00583e907c601ea019c0110016020c40d8005000600cc34b80350f1a192caad95052bd605ac25f8006806b000c34b880d103600bc3cd40338022002c04183e907c600140f78003006e090410e8033004a0034027815b097e45f2012c505004900ce1208083101a54140ad96af22f900961f383e32912426200ec07f04c607bc0ea801c8017002c07b807f000a07bc08f401d809a09bc119400b803a004400580b9003a0044960401d82c20044001801d0d2e362401b9587000a4c240614023800205ec11c81730065007600e80f5000a07bc04b401d806e008c25f94ef06ce0072011c1ef006e056200fc69707ce0f8c01a805f2129005e444813c8023007c00880b904e100460b18011111215cc2b5876b007a007c141800503de000c05c8c4f298a45640a9806b08ce005ca5d819709da063c128819100963954366846b015e021c24380470439005e0f7801f0172054c00b803d002222242b984a300465b7c02a40238a9e335c6198ce51a0e506467b4017a98a456404e401180061a5c251803d003e00140f780b9097212fc2ba814500220f9c00b8023282e3dd41028025024a25d41b680df0096395436680a28023007c01e80b90972001425f85750022000c34b805b00fa01fc07b966d00ba341c6858d01186633146848d03142a33942ea806702de1b4c03c8755125a33b4b3482d71a1a559c67b405b800a153c001805b1a0e342c6198d0319ca019c0b7875519ae0284530405daa26182a02dc01f007a00142ba8011028a000c34b81ef1caa456407f815300960274b0193cb2842522430d93f70db62efa008c145000a07bc1f494c501a207541b78011004a08cc137836d018e1534403880f102e01d42dc403d803e00de001802e803f058c00f4035812a340a012c329282d007e0f780251112007c0af4025a9de05940018697004900ce65d8ca7196230ac07e8cb6803f11bc00f40259caa010a00ec0010039007e0f780ff01a2000c105401d800608e41a581ef000a0d840b38d5118962f3465b8cb101fa32ea00bd543032e15d2002c12f002e02e40018121025204c400281ef06d2095400e83610b22108c0c68184803b005c0f7800502860f9c04683390006090c1168d82800b005c05c8017003a03cc03f807d003e00140f780330122009409f81411e4100ce00e80030466082a00ec01f000a04c409483690039007e00b8003003e04a4019807d2a1a00d414f80ad00c218ac02d4035802e00cca8680f300fa007c0f7803507c6108c055811501ca0b041eb860b142a04e201ac0f3079e0f94072806e8067005c05c801f001600cc00f838f0006153c2b7857129de1a5c2118e55026634340508d071a1630cc66b81c303d100ce0f7801f025204c41c7800307b20e0c00594ef0a9e15c434b8033020e395450a83688067000c34b84a31caa00cc087401f802e07bc001802f026204a40b0846f0306041a00ed69f002f005c002801d019a02d200ec017000a02a40f7801d04c6555403f801f006a0f9c12a804d0132544c15640358152005cb29801f003a005c002803d09be051401a851909ce2bbc2a4881b006e580201ad555000601740548017003a098c00f803d028a04a400283392a2600d40328c53046e1e72032c28309e65224038403d803e0a0caaa80a9003a098c00b800500ba13cca898129067200f40328d430e823cec08582ad016200340b580d680cb00f400b80050152007413195552a26007c0108118807b005c00280a9003a098c19c81292aaa053ca89801f03de522401e8d430a4e3cec15680810d5602ec058908f101a05ac628917a807b5224001800504c60ce4094828300ba13cc0388035ac2e01dc4d3401faaaa007400b8005003e02cc1f38064803f007401e955500fe4fc40548017000a07bc059814304aa04e400f8651217600d200fc1ef000a095409c965300060214000801e816702a400b96532aaa000c0548017003a098c00280811b0501960329402810b0f9ca5d879d0902047200fc01f056a0212040c3e9016208ca03dc0031b0501c634b8229113d00d603887430165007e01a8001003d00d634b822901f24bea00ec1632aa9005e01a807d0152000c00e82a7002e033419c862b040a016e311869300a7182c50a404186820d1433d9068802f007401a801703de01041f181148083045440d880d103e07443668040803b00d400b80a900a6053c1f1807d03de000c01680cd0672108c00e4053806a005c0a78003029500d605480350ade4b0201ac1ef0152000c01a82a7020603fc96084a3019a033c2b883390d2e081436682471462335c51189cb279228aa01ac0030152002c2b88697002e04c4094805307c600d400d836880a704a4098818101bd005e00b856f0079005e00b951322b1005e06e9159071e02a40ee8fbf0846)) (q (ReplayFast.packedGroup 5 0x2600c808b001100be017870e801f000c136800e80370d84013400b8d8a000e0008caf0002000c175800a8007006c00180011b25006e002801a803f04b400f4023800a006411f826f027e008a018c5932ba1007600e8048805b007404e402b803a01a2012c01d0275008e00e802c804300740248280803f00740f382c8802f095400b401d87d20f8c007401b8002239c6574017846a189c102861b01c208ba008c5bb017a089a007c005061d000e00186c5008500360cf8cd680071b0405286c50005002e0028bbc8013036c192400787d6009a001c1610012001c065800b001a085c15f8003000234fc1688bbc801b222400395a303e2192442483e30196077400685ef06fa043434a400d80d256ba004c00707c653bc5e695a3001a1aac004400d800e2124065800b29de2f3444493c5001a203c062803e801b53bc0658001011205240b2817280172244003c0cb000a43ec725800727de04ac0e0943909c6002c02194ef06c23952005c0cb000a43ec00393ef0382392c095943909c6545c0058001284a0d841fe80fb01c632ba003c0051c9643ec00595b10196000435580310872001c0a6800f03e2586c0068043052e08d429e8cc30a9e044407d400d8d56032c03193bf00ae0954a5940078d5610e4018809b2b621aac21c8031000a002c0008caf21f60adc1f48e4b1caa468419d800728ce07e40ee802c800f0004003400b800a392c444801129de0034021845509c6395400584c48023003487d80391c95003672583fd02ca0442005d0fb029a249a004c05902a2057411e8044800f364c5de84ab1b21001600180050012002c0069505002e05840b180830036192c00884812ab6110c06085c902d6001a00dc0830482056c3a485c922f9003600583e507ce57bc1f180050006005c0b081630106008434b9489003e451c8299099004a384c0068319009e3f1200bc009016e054c005c009016e002c0f780030036083c00b807d020a097c004401b801600240f78003041e1a5c00b80f702ee2224028825502aa54441218009001607bc001820f02ee09540b486971112006a00bc0030016083c004911d019a033c1a7401181925a2a005c017001600240a7801104cd006e00e8cc0802f0584005c00b0012049c096801b01bd0046102820300a5002e05b8009800a07bc00180110016005c406808327ea00ac011968509021a5c00680330042192caad80c1295a001c39883e707d20f8c0048157036a154427b8e3506a6422a015c00b03de004400b880d27ea020c0028033048200aa019c161004500ae8be873107ce0fa41f18009017e155c10a4023801600ec00bc01701a2) (q (ReplayFast.packedGroup 4 0x46c98d09012655ec72c87a704c222247638bf90022230c45e801712e603ac0048c7f1766004c76094b71d5100461ba954918fe004475d401797f2001c73b80011b263424049957b1cb2222434b887d10e600640048c7f03b62ecc00b8ec128ce12d414f82991d3e039c0784019800e39dc0008d931a12024cabd8e5917f2128c0778017001231fa00bc17120ca046c0188ec0802b2f7c5fd8bd717c610145fe400f86c20ff2004c1e7000600241e3958d005d002600186c5024e04b40028009047e352a004c12d025e2d3400c801f000602f400781270246079c0028015002e008c13782b902fa002200bc019000602f4b6f82ad03ce066c0158016802b000c00c80bd001e5b7c09781e7002a0ab40cd825501d1005615080148033000c3628005025a006409381011a9500660078003024e04bc096812303ce001400c802304de06640be80292bba2d34039401980320a84001401983ce000c007801585461aac076400f801e000c093812d03ce00140ce80250032007435580230042054400a8d4a803b000c09781a7024e5a1c0894019800a079c096819d000604bc0d381272d0e5b7c00c802b069e0ab4011801d028600b2007c00f026e000a007c0030e1e5b7c00780030782062a00fd5bb028a049c0968005003201b4b1c80d5003d) (ReplayFast.packedGroup 3 0x50016009c0008007174a003400780d900060b64662957b0012000cab3809e801b2224001800700022e9416c8cc52af6559c006400780060004444809305d6001cabd95670029001e00d800105d6000c049957b17c60ff4275870f17ee2ff45c9800704c21cfa003c70f172613ac5fe83fd17ee55ec5f195172cca21e45eb4001800e00046c98e771a122224049957b1cb20044a8b95671d92004c1fe870f1d8259945d98c7e80273b1c708840506c238e2008c0071cee00046c980112ace3b22008c0071cee00046c98d09012655ec72c8011073a3842008c0071cee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36144 : (runProg 6 (evenMask 217) (s36144,get4 s36144 0) p36144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h84 h88 h90 h100 h102 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3245 63),Z6236,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4192 u84 84),Z7017,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4877,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2503,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2503,Z2503⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3460,Z6452,(R (R Z190 u84 84) u100 100)⟩,⟨Z1075,Z4364,Z7289,Z1075⟩,⟨Z1981,(R (R Z5155 u36 36) u100 100),Z1981,Z1981⟩,⟨Z2658,Z5734,Z2658,Z2658⟩⟩,⟨⟨Z401,Z3691,Z6599,Z401⟩,⟨Z1277,(R (R Z4560 u36 36) u100 100),Z7646,Z1277⟩,⟨Z2147,(R (R (R Z5269 u36 36) u84 84) u100 100),Z2147,Z2147⟩,⟨(R u118 Z2899 118),Z5855,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z657 79),Z3881,Z6778,(R u79 Z657 79)⟩,⟨Z1490,Z4726,Z7793,Z1490⟩,⟨Z2312,Z5369,Z2312,Z2312⟩,⟨Z3097,Z6052,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3262 127),Z6280,(R u65 Z26 65)⟩,⟨Z917,(R Z4236 u84 84),Z7196,Z917⟩,⟨Z1765,Z4898,Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R Z5568 u90 90),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z247,Z3524,Z6496,Z247⟩,⟨(R u118 Z1111 118),(R Z4418 u90 90),Z7350,(R u118 Z1111 118)⟩,⟨Z2029,Z5187,Z2029,Z2029⟩,⟨(R u49 Z2719 49),(R (R Z5766 u36 36) u100 100),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3735,Z6634,(R u65 Z449 65)⟩,⟨Z1306,Z4626,Z7690,Z1306⟩,⟨(R u74 Z2177 74),(R Z5301 u84 84),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2965,Z5922,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z708 74),Z4002,Z6866,(R u74 Z708 74)⟩,⟨Z1509,(R Z4772 u84 84),Z7845,Z1509⟩,⟨Z2360,Z5398,Z2360,Z2360⟩,⟨Z3123,Z6079,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u127 Z3295 127),Z6324,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u24 Z975 24),Z4266,Z7238,(R u24 Z975 24)⟩,⟨(R Z1894 u38 38),(R Z5072 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2545 49),Z5636,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z300,Z3593,Z6535,Z300⟩,⟨(R Z1179 u88 88),Z4468,Z7439,(R Z1179 u88 88)⟩,⟨(R u102 Z2072 102),(R Z5209 u84 84),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u118 (R u102 Z2793 102) 118),(R (R Z5783 u36 36) u100 100),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3773,Z6674,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1388,Z4656,Z7718,Z1388⟩,⟨Z2217,Z5320,Z2217,Z2217⟩,⟨Z3003,Z5984,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z744 79),Z4038,Z6913,(R u79 Z744 79)⟩,⟨Z1534,Z4792,Z1534,Z1534⟩,⟨Z2386,(R Z5419 u90 90),Z2386,Z2386⟩,⟨Z3177,Z6182,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,Z6414,(R u65 Z117 65)⟩,⟨Z1023,Z4308,Z7258,Z1023⟩,⟨(R u102 Z1959 102),(R Z5114 u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2596 49),Z5693,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z353,Z3641,Z6559,Z353⟩,⟨(R u24 Z1196 24),Z4508,Z7587,(R u24 Z1196 24)⟩,⟨Z2113,(R (R Z5234 u84 84) u90 90),Z2113,Z2113⟩,⟨(R u127 Z2841 127),Z5834,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z3854,Z6720,(R u76 (R u74 Z605 74) 76)⟩,⟨(R u76 Z1426 76),Z4690,Z7747,(R u76 Z1426 76)⟩,⟨Z2269,Z5341,Z2269,Z2269⟩,⟨(R u127 Z3056 127),Z6011,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4152 u36 36) u100 100),Z6977,(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4832,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5457,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u118 Z3218 118),Z6208,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3250 127),Z6248,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4202 u84 84),Z7173,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4884,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3467,Z6464,(R u1 Z201 1)⟩,⟨(R u24 Z1079 24),(R Z4376 u90 90),Z7321,(R u24 Z1079 24)⟩,⟨Z2001,Z5170,Z2001,Z2001⟩,⟨(R Z2671 u36 36),Z5738,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z405 u88 88),Z3699,Z6608,(R Z405 u88 88)⟩,⟨(R Z1285 u90 90),(R (R Z4568 u36 36) u100 100),Z7655,(R Z1285 u90 90)⟩,⟨(R Z2159 u10 10),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u49 Z2921 49),Z5859,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z669,Z3886,Z6824,Z669⟩,⟨Z1496,Z4752,Z7808,Z1496⟩,⟨Z2342,(R (R Z5374 u36 36) u100 100),Z2342,Z2342⟩,⟨Z3108,Z6060,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3266 63),Z6292,(R u65 Z30 65)⟩,⟨Z940,(R Z4244 u84 84),Z7215,Z940⟩,⟨(R Z1788 u36 36),Z4903,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2532 113),(R Z5577 u90 90),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3555,Z6504,(R Z270 u38 38)⟩,⟨(R u118 Z1121 118),Z4426,Z7388,(R u118 Z1121 118)⟩,⟨Z2040,(R Z5195 u84 84),Z2040,Z2040⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z5771 u36 36) u100 100),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z3746,Z6644,(R u76 (R u74 Z489 74) 76)⟩,⟨Z1343,Z4634,Z7697,Z1343⟩,⟨(R u74 Z2182 74),(R Z5305 u84 84),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2981,Z5954,Z2981,Z2981⟩⟩,⟨⟨Z717,(R (R Z4010 u36 36) u100 100),Z6877,Z717⟩,⟨Z1513,(R Z4779 u84 84),Z1513,Z1513⟩,⟨(R Z2369 u38 38),Z5402,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3138 63),Z6084,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3299 127),Z6336,(R u65 Z67 65)⟩,⟨Z979,(R (R Z4274 u36 36) u100 100),Z7242,Z979⟩,⟨(R u102 Z1900 102),Z5076,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5643,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3613,Z6540,(R u15 Z318 15)⟩,⟨(R u24 Z1184 24),Z4482,Z7478,(R u24 Z1184 24)⟩,⟨Z2084,(R Z5218 u84 84),Z2084,Z2084⟩,⟨(R u118 Z2797 118),(R (R Z5787 u36 36) u100 100),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u79 Z555 79),Z3797,Z6680,(R u79 Z555 79)⟩,⟨Z1393,Z4664,Z7726,Z1393⟩,⟨Z2238,Z5326,Z2238,Z2238⟩,⟨(R Z3014 u90 90),Z5990,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z748 79),Z4048,Z6929,(R u79 Z748 79)⟩,⟨Z1541,Z4798,Z1541,Z1541⟩,⟨Z2390,(R Z5430 u90 90),Z2390,Z2390⟩,⟨Z3196,Z6190,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,Z6426,(R u65 Z128 65)⟩,⟨Z1046,Z4320,Z7266,Z1046⟩,⟨(R u102 Z1963 102),Z5131,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2608 49),Z5701,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z366,Z3647,Z6568,Z366⟩,⟨(R u24 Z1200 24),(R (R Z4516 u36 36) u100 100),Z7607,(R u24 Z1200 24)⟩,⟨Z2130,(R Z5243 u84 84),Z2130,Z2130⟩,⟨(R u127 Z2850 127),Z5838,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z609 76),Z3861,Z6752,(R u76 Z609 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z4698,Z7755,(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2275 76),Z5349,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3063 127),Z6018,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4166,Z6984,(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z4849 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2466,(R (R Z5467 u36 36) u100 100),Z2466,Z2466⟩,⟨Z3222,Z6214,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3254 127),Z6256,(R u1 Z15 1)⟩,⟨Z886,(R Z4210 u84 84),Z7183,Z886⟩,⟨Z1712,Z4888,Z1712,Z1712⟩,⟨(R u49 Z2516 49),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3493,Z6476,(R u65 Z226 65)⟩,⟨(R u24 Z1087 24),(R Z4392 u90 90),Z7338,(R u24 Z1087 24)⟩,⟨Z2015,Z5176,Z2015,Z2015⟩,⟨(R Z2695 u84 84),Z5744,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z426 1),Z3713,Z6615,(R u1 Z426 1)⟩,⟨Z1290,(R (R Z4576 u36 36) u100 100),Z7666,Z1290⟩,⟨Z2168,(R Z5289 u84 84),Z2168,Z2168⟩,⟨(R u113 Z2946 113),Z5869,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z686,(R Z3984 u84 84),Z6834,Z686⟩,⟨Z1501,Z4756,Z7822,Z1501⟩,⟨Z2347,(R (R Z5378 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3114,Z6066,Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3270 63),Z6308,Z35⟩,⟨(R Z965 u84 84),(R Z4250 u84 84),Z7222,(R Z965 u84 84)⟩,⟨(R Z1813 u100 100),(R Z5061 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2536 113),(R (R Z5598 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z285,Z3566,Z6514,Z285⟩,⟨(R u24 Z1130 24),Z4440,Z7425,(R u24 Z1130 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5201 u84 84),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z5775 u36 36) u100 100),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z3760,Z6655,(R u76 (R u74 Z500 74) 76)⟩,⟨Z1364,Z4644,Z7704,Z1364⟩,⟨Z2192,(R Z5310 u84 84),Z2192,Z2192⟩,⟨Z2987,Z5964,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z728 15),Z4022,Z6902,(R u15 Z728 15)⟩,⟨Z1517,(R Z4783 u84 84),Z1517,Z1517⟩,⟨(R u102 Z2376 102),Z5408,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3153 127),Z6091,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z88,Z3318,Z6348,Z88⟩,⟨(R u24 Z983 24),Z4292,Z7247,(R u24 Z983 24)⟩,⟨Z1923,Z5085,Z1923,Z1923⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5658,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3618,Z6546,(R u79 Z334 79)⟩,⟨(R u24 Z1188 24),Z4490,Z7567,(R u24 Z1188 24)⟩,⟨Z2095,(R (R Z5222 u84 84) u90 90),Z2095,Z2095⟩,⟨Z2806,Z5819,Z2806,Z2806⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z3823,Z6691,(R u76 (R u74 Z594 74) 76)⟩,⟨Z1398,Z4672,Z7733,Z1398⟩,⟨Z2243,(R (R (R Z5330 u36 36) u90 90) u100 100),Z2243,Z2243⟩,⟨Z3018,Z5996,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z752 79),(R Z4134 u90 90),Z6940,(R u79 Z752 79)⟩,⟨(R Z1548 u90 90),Z4807,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2397,Z5436,Z2397,Z2397⟩,⟨(R Z3201 u54 54),Z6196,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨Z141,Z3380,Z6434,Z141⟩,⟨Z1053,(R (R Z4330 u36 36) u100 100),Z7274,Z1053⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5143,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2623 113),(R (R Z5711 u36 36) u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z375,Z3665,Z6580,Z375⟩,⟨Z1236,Z4534,Z7623,Z1236⟩,⟨Z2135,(R Z5253 u84 84),Z2135,Z2135⟩,⟨(R u24 Z2866 24),Z5844,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u15 Z621 15),Z3868,Z6761,(R u15 Z621 15)⟩,⟨Z1469,Z4708,Z7763,Z1469⟩,⟨(R u76 Z2284 76),(R (R Z5353 u36 36) u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3083,Z6027,Z3083,Z3083⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4174,Z6988,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1644,(R (R Z4861 u36 36) u100 100),Z1644,Z1644⟩,⟨Z2475,Z5485,Z2475,Z2475⟩,⟨(R u63 Z3233 63),Z6219,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3258 127),Z6272,(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4228 u84 84),Z7192,(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1736 u36 36),Z4892,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2524 49),(R Z5561 u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,Z6490,(R u65 Z237 65)⟩,⟨Z1107,(R Z4404 u90 90),Z7345,Z1107⟩,⟨Z2024,Z5182,Z2024,Z2024⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z5762 u36 36) u100 100),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3726,Z6620,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1297,(R (R Z4584 u36 36) u100 100),Z7678,Z1297⟩,⟨(R u74 Z2172 74),(R Z5295 u84 84),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2955 113),Z5902,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u74 Z702 74),(R Z3994 u90 90),Z6843,(R u74 Z702 74)⟩,⟨Z1505,Z4767,Z7836,Z1505⟩,⟨Z2352,Z5391,Z2352,Z2352⟩,⟨Z3119,Z6071,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3291 127),Z6314,(R u1 Z41 1)⟩,⟨(R u24 Z971 24),(R Z4258 u90 90),Z7232,(R u24 Z971 24)⟩,⟨Z1871,(R Z5067 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2540 113),(R (R Z5614 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3578,Z6522,(R u102 Z289 102)⟩,⟨Z1168,Z4456,Z7434,Z1168⟩,⟨(R u102 Z2060 102),(R Z5205 u84 84),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u118 Z2788 118),(R (R Z5779 u36 36) u100 100),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u15 Z524 15),Z3764,Z6664,(R u15 Z524 15)⟩,⟨Z1371,Z4650,Z7711,Z1371⟩,⟨Z2204,Z5314,Z2204,Z2204⟩,⟨Z2992,Z5972,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z735 15),Z4030,Z6908,(R u15 Z735 15)⟩,⟨Z1525,Z4787,Z1525,Z1525⟩,⟨(R u102 Z2382 102),Z5413,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3164 127),Z6170,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,Z6407,(R u1 Z92 1)⟩,⟨(R u24 Z987 24),Z4300,Z7252,(R u24 Z987 24)⟩,⟨(R u102 Z1955 102),(R Z5103 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2576 113),(R (R Z5669 u36 36) u100 100),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3633,Z6552,(R u79 Z343 79)⟩,⟨(R u24 Z1192 24),Z4498,Z7573,(R u24 Z1192 24)⟩,⟨Z2108,(R (R Z5228 u84 84) u90 90),Z2108,Z2108⟩,⟨(R u63 Z2826 63),Z5826,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z601 76),Z3843,Z6706,(R u76 Z601 76)⟩,⟨Z1405,Z4680,Z7740,Z1405⟩,⟨(R Z2263 u36 36),(R Z5336 u90 90),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3045 127),Z6002,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4142,Z6959,(R u79 Z757 79)⟩,⟨(R Z1552 u90 90),(R Z4820 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5447,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3212 118),Z6202,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3452,Z6446,(R (R Z165 u12 12) u36 36)⟩,⟨Z1070,Z4348,Z7282,Z1070⟩,⟨(R u102 Z1972 102),(R (R Z5151 u36 36) u100 100),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2634 113),(R (R Z5715 u36 36) u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z390,Z3686,Z6591,Z390⟩,⟨Z1259,Z4546,Z7638,Z1259⟩,⟨Z2139,(R Z5260 u84 84),Z2139,Z2139⟩,⟨(R u118 Z2888 118),Z5848,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z646 79),Z3876,Z6768,(R u79 Z646 79)⟩,⟨Z1479,Z4718,Z7782,Z1479⟩,⟨Z2300,Z5362,Z2300,Z2300⟩,⟨Z3091,Z6036,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z794 79),Z4184,Z6994,(R u79 Z794 79)⟩,⟨Z1655,(R (R Z4865 u36 36) u100 100),Z1655,Z1655⟩,⟨Z2479,(R Z5521 u90 90),Z2479,Z2479⟩,⟨(R u63 Z3239 63),Z6224,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3247 63),Z6242,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4194 u84 84),Z7021,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4880,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2504,(R Z5535 u90 90),Z2504,Z2504⟩⟩,⟨⟨Z194,Z3462,Z6454,Z194⟩,⟨Z1076,Z4368,Z7291,Z1076⟩,⟨Z1989,(R (R Z5156 u36 36) u100 100),Z1989,Z1989⟩,⟨Z2665,Z5735,Z2665,Z2665⟩⟩,⟨⟨(R Z402 u88 88),Z3694,Z6600,(R Z402 u88 88)⟩,⟨Z1280,(R (R Z4562 u36 36) u100 100),Z7647,Z1280⟩,⟨Z2148,(R (R (R Z5270 u36 36) u84 84) u100 100),Z2148,Z2148⟩,⟨(R Z2910 u88 88),Z5856,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z658 79),Z3882,Z6782,(R u79 Z658 79)⟩,⟨Z1492,Z4728,Z7802,Z1492⟩,⟨Z2318,Z5370,Z2318,Z2318⟩,⟨Z3099,Z6056,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3263 127),Z6282,(R u65 Z27 65)⟩,⟨Z922,(R Z4238 u84 84),Z7197,Z922⟩,⟨Z1783,Z4899,Z1783,Z1783⟩,⟨(R u113 Z2529 113),(R Z5571 u90 90),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z261,Z3525,Z6497,Z261⟩,⟨(R u118 Z1112 118),(R Z4420 u90 90),Z7352,(R u118 Z1112 118)⟩,⟨Z2030,Z5189,Z2030,Z2030⟩,⟨(R Z2724 u54 54),(R (R Z5768 u36 36) u100 100),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3739,Z6636,(R u65 Z450 65)⟩,⟨(R Z1309 u10 10),Z4628,Z7691,(R Z1309 u10 10)⟩,⟨(R u74 Z2178 74),(R Z5302 u84 84),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2977,Z5930,Z2977,Z2977⟩⟩,⟨⟨(R u74 Z714 74),Z4004,Z6870,(R u74 Z714 74)⟩,⟨Z1510,(R Z4773 u84 84),Z7847,Z1510⟩,⟨Z2361,Z5399,Z2361,Z2361⟩,⟨Z3124,Z6080,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3296 127),Z6328,(R u65 Z64 65)⟩,⟨(R u24 Z976 24),Z4268,Z7239,(R u24 Z976 24)⟩,⟨(R Z1896 u38 38),Z5073,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2549 49),Z5637,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3595,Z6536,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z4470,Z7440,(R Z1180 u88 88)⟩,⟨Z2076,(R Z5211 u84 84),Z2076,Z2076⟩,⟨(R u118 Z2794 118),(R (R Z5784 u36 36) u100 100),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3774,Z6675,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1389,Z4658,Z7722,Z1389⟩,⟨Z2229,Z5323,Z2229,Z2229⟩,⟨Z3005,Z5986,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z745 79),Z4040,Z6914,(R u79 Z745 79)⟩,⟨Z1535,Z4795,Z1535,Z1535⟩,⟨Z2387,(R Z5420 u90 90),Z2387,Z2387⟩,⟨Z3183,Z6184,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,Z6416,(R u65 Z118 65)⟩,⟨Z1025,Z4310,Z7259,Z1025⟩,⟨(R u118 (R u102 Z1960 102) 118),(R (R Z5117 u36 36) u100 100),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u49 Z2597 49),Z5694,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z354,Z3642,Z6560,Z354⟩,⟨(R u24 Z1197 24),Z4510,Z7588,(R u24 Z1197 24)⟩,⟨Z2115,(R Z5236 u84 84),Z2115,Z2115⟩,⟨(R u127 Z2846 127),Z5835,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z3858,Z6726,(R u76 (R u74 Z606 74) 76)⟩,⟨Z1427,Z4692,Z7750,Z1427⟩,⟨Z2271,(R (R Z5342 u36 36) u100 100),Z2271,Z2271⟩,⟨(R u127 Z3057 127),Z6012,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4160,Z6981,(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4839 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5461,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3219,Z6210,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3251 127),Z6250,(R u1 Z8 1)⟩,⟨Z864,(R Z4204 u84 84),Z7176,Z864⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4885,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3488,Z6470,(R u1 Z213 1)⟩,⟨Z1081,(R Z4378 u90 90),Z7323,Z1081⟩,⟨Z2002,Z5173,Z2002,Z2002⟩,⟨Z2678,Z5739,Z2678,Z2678⟩⟩,⟨⟨Z406,Z3701,Z6610,Z406⟩,⟨(R Z1286 u90 90),(R (R Z4570 u36 36) u100 100),Z7659,(R Z1286 u90 90)⟩,⟨Z2163,(R (R (R Z5275 u36 36) u84 84) u100 100),Z2163,Z2163⟩,⟨(R u49 Z2932 49),Z5863,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z671,Z3978,Z6826,Z671⟩,⟨Z1497,Z4753,Z7811,Z1497⟩,⟨Z2343,(R (R Z5375 u36 36) u100 100),Z2343,Z2343⟩,⟨Z3111,Z6062,Z3111,Z3111⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3267 63),Z6298,(R u65 Z31 65)⟩,⟨Z941,(R Z4246 u84 84),Z7216,Z941⟩,⟨(R Z1789 u36 36),(R Z5057 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2533 113),(R Z5578 u90 90),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3559,Z6508,(R Z272 u38 38)⟩,⟨(R u118 Z1122 118),(R (R Z4430 u36 36) u100 100),Z7389,(R u118 Z1122 118)⟩,⟨Z2050,(R Z5196 u84 84),Z2050,Z2050⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z5772 u36 36) u100 100),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u74 Z492 74),Z3756,Z6649,(R u74 Z492 74)⟩,⟨Z1356,Z4636,Z7698,Z1356⟩,⟨Z2183,(R Z5306 u84 84),Z2183,Z2183⟩,⟨Z2983,Z5955,Z2983,Z2983⟩⟩,⟨⟨Z721,(R (R Z4012 u36 36) u100 100),Z6880,Z721⟩,⟨Z1514,(R Z4780 u84 84),Z1514,Z1514⟩,⟨(R Z2370 u38 38),Z5403,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3140 63),Z6087,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u127 Z3300 127),Z6338,(R u74 (R u65 Z69 65) 74)⟩,⟨Z980,(R (R Z4276 u36 36) u100 100),Z7243,Z980⟩,⟨(R u102 Z1905 102),(R (R Z5078 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2569 113),Z5645,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3614,Z6542,(R u15 Z320 15)⟩,⟨(R u24 Z1185 24),Z4484,Z7479,(R u24 Z1185 24)⟩,⟨Z2087,(R Z5219 u84 84),Z2087,Z2087⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R Z5788 u36 36) u100 100),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u79 Z556 79),Z3799,Z6685,(R u79 Z556 79)⟩,⟨Z1394,Z4668,Z7727,Z1394⟩,⟨Z2240,(R Z5327 u90 90),Z2240,Z2240⟩,⟨(R Z3015 u90 90),Z5991,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4122 u84 84),Z6935,(R u79 Z749 79)⟩,⟨Z1542,(R Z4799 u90 90),Z1542,Z1542⟩,⟨(R u102 Z2391 102),Z5431,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3198 u54 54),Z6192,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3372,Z6428,(R u65 Z129 65)⟩,⟨Z1048,Z4324,Z7267,Z1048⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5133,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u49 Z2610 49),Z5704,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3651,Z6571,(R u24 Z369 24)⟩,⟨(R u24 Z1201 24),Z4522,Z7613,(R u24 Z1201 24)⟩,⟨Z2131,(R Z5244 u84 84),Z2131,Z2131⟩,⟨(R u127 Z2852 127),Z5839,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z611 76),Z3863,Z6753,(R u76 Z611 76)⟩,⟨Z1447,Z4700,Z7758,Z1447⟩,⟨(R u76 Z2278 76),Z5350,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3071,Z6019,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z787 79),Z4168,Z6985,(R u79 Z787 79)⟩,⟨Z1606,Z4852,Z1606,Z1606⟩,⟨Z2467,(R (R Z5469 u36 36) u100 100),Z2467,Z2467⟩,⟨(R u118 Z3223 118),Z6215,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3255 127),Z6260,(R u1 Z18 1)⟩,⟨Z887,(R Z4212 u84 84),Z7185,Z887⟩,⟨(R (R Z1733 u36 36) u38 38),Z4889,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2517 49),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3495,Z6480,(R u65 Z227 65)⟩,⟨(R u24 Z1088 24),(R Z4396 u90 90),Z7340,(R u24 Z1088 24)⟩,⟨Z2016,Z5177,Z2016,Z2016⟩,⟨(R (R Z2696 u84 84) u100 100),Z5746,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R Z429 u10 10),Z3718,Z6616,(R Z429 u10 10)⟩,⟨Z1292,(R (R Z4578 u36 36) u100 100),Z7667,Z1292⟩,⟨(R u74 Z2169 74),(R Z5292 u84 84),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2947 113),Z5870,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z691,Z3986,Z6835,Z691⟩,⟨Z1502,(R (R Z4758 u36 36) u100 100),Z7824,Z1502⟩,⟨Z2348,(R (R Z5379 u36 36) u100 100),Z2348,Z2348⟩,⟨Z3115,Z6067,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3271 63),Z6310,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z4252 u84 84),Z7226,(R Z966 u84 84)⟩,⟨(R Z1814 u100 100),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2537 113),Z5601,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3572,Z6516,(R u102 Z286 102)⟩,⟨Z1142,Z4444,Z7428,Z1142⟩,⟨(R Z2055 u36 36),(R Z5202 u84 84),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u118 Z2781 118),(R (R Z5776 u36 36) u100 100),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u74 Z503 74),Z3761,Z6656,(R u74 Z503 74)⟩,⟨Z1366,Z4646,Z7706,Z1366⟩,⟨Z2193,(R Z5311 u84 84),Z2193,Z2193⟩,⟨Z2989,Z5966,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z730 15),Z4024,Z6904,(R u15 Z730 15)⟩,⟨Z1518,Z4784,Z1518,Z1518⟩,⟨(R u102 Z2379 102),Z5409,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3154 127),Z6092,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,Z6402,(R u1 Z89 1)⟩,⟨Z984,Z4294,Z7248,Z984⟩,⟨(R u102 Z1951 102),Z5087,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5660,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3619,Z6547,(R u79 Z335 79)⟩,⟨(R u24 Z1189 24),Z4492,Z7568,(R u24 Z1189 24)⟩,⟨Z2096,(R (R Z5223 u84 84) u90 90),Z2096,Z2096⟩,⟨(R u63 Z2814 63),Z5821,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z3829,Z6692,(R u76 (R u74 Z595 74) 76)⟩,⟨Z1399,Z4674,Z7735,Z1399⟩,⟨Z2245,(R Z5332 u90 90),Z2245,Z2245⟩,⟨(R u63 Z3024 63),Z5998,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4136 u90 90),Z6941,(R u79 Z753 79)⟩,⟨(R Z1549 u90 90),Z4810,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2401,Z5441,Z2401,Z2401⟩,⟨(R Z3202 u54 54),Z6198,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3397,Z6436,(R Z162 u12 12)⟩,⟨Z1057,(R (R Z4332 u36 36) u100 100),Z7275,Z1057⟩,⟨(R u102 Z1968 102),Z5147,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2624 113),(R (R Z5712 u36 36) u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z380,Z3666,Z6584,Z380⟩,⟨Z1238,Z4538,Z7626,Z1238⟩,⟨Z2136,(R Z5254 u84 84),Z2136,Z2136⟩,⟨(R u24 Z2878 24),Z5845,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z622 15),Z3873,Z6763,(R u15 Z622 15)⟩,⟨Z1470,Z4710,Z7765,Z1470⟩,⟨(R u76 Z2287 76),Z5356,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3085,Z6028,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4176,Z6989,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1645,(R (R Z4862 u36 36) u100 100),Z1645,Z1645⟩,⟨Z2476,Z5491,Z2476,Z2476⟩,⟨(R u63 Z3235 63),Z6220,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3259 127),Z6274,(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4230 u84 84),Z7193,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1737 u38 38),Z4895,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2525 113),(R Z5562 u90 90),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3506,Z6492,(R u65 Z238 65)⟩,⟨Z1108,(R Z4408 u90 90),Z7346,Z1108⟩,⟨Z2025,Z5183,Z2025,Z2025⟩,⟨Z2700,(R (R Z5763 u36 36) u100 100),Z2700,Z2700⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3727,Z6627,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1299,(R (R Z4588 u36 36) u100 100),Z7679,Z1299⟩,⟨Z2174,(R Z5296 u84 84),Z2174,Z2174⟩,⟨(R u113 Z2956 113),Z5910,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u74 Z703 74),(R Z3996 u90 90),Z6844,(R u74 Z703 74)⟩,⟨Z1506,(R Z4768 u84 84),Z7837,Z1506⟩,⟨Z2354,Z5393,Z2354,Z2354⟩,⟨Z3120,Z6072,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3292 127),Z6316,(R u1 Z42 1)⟩,⟨Z972,(R Z4260 u90 90),Z7233,Z972⟩,⟨Z1885,(R Z5068 u84 84),Z1885,Z1885⟩,⟨Z2541,(R (R Z5615 u36 36) u100 100),Z2541,Z2541⟩⟩,⟨⟨(R u102 Z291 102),Z3579,Z6524,(R u102 Z291 102)⟩,⟨Z1174,Z4458,Z7435,Z1174⟩,⟨Z2066,(R Z5206 u84 84),Z2066,Z2066⟩,⟨(R u118 (R u102 Z2789 102) 118),(R (R Z5780 u36 36) u100 100),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u15 Z525 15),Z3765,Z6669,(R u15 Z525 15)⟩,⟨Z1375,Z4652,Z7712,Z1375⟩,⟨Z2209,Z5315,Z2209,Z2209⟩,⟨Z2994,Z5978,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z741 15),Z4032,Z6910,(R u15 Z741 15)⟩,⟨Z1528,Z4788,Z1528,Z1528⟩,⟨(R u102 Z2383 102),Z5414,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3165 127),Z6172,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3326,Z6408,(R u1 Z104 1)⟩,⟨(R u24 Z988 24),Z4302,Z7253,(R u24 Z988 24)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5104 u90 90),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u113 Z2577 113),(R (R Z5671 u36 36) u100 100),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3635,Z6555,(R u79 Z344 79)⟩,⟨(R u24 Z1193 24),Z4500,Z7577,(R u24 Z1193 24)⟩,⟨Z2109,(R (R Z5230 u84 84) u90 90),Z2109,Z2109⟩,⟨(R u127 Z2834 127),Z5827,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z3847,Z6707,(R u76 (R u74 Z602 74) 76)⟩,⟨Z1407,Z4682,Z7742,Z1407⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5337 u90 90),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3049 127),Z6004,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4144,Z6960,(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4822 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5451,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3213,Z6203,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3454,Z6447,(R (R Z167 u12 12) u36 36)⟩,⟨Z1071,Z4352,Z7283,Z1071⟩,⟨Z1977,(R (R Z5152 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2635 113),(R (R Z5716 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z392,Z3688,Z6592,Z392⟩,⟨Z1260,Z4548,Z7640,Z1260⟩,⟨Z2141,(R Z5261 u84 84),Z2141,Z2141⟩,⟨Z2891,Z5849,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z647 79),Z3878,Z6772,(R u79 Z647 79)⟩,⟨Z1481,Z4720,Z7783,Z1481⟩,⟨Z2302,(R (R Z5363 u36 36) u100 100),Z2302,Z2302⟩,⟨Z3094,Z6040,Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4186,Z6995,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1656 u88 88),(R (R Z4866 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2491,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2491,Z2491⟩,⟨(R u63 Z3240 63),Z6230,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3248 127),Z6244,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4198 u84 84) u90 90),Z7026,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4881,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2505,(R Z5541 u90 90),Z2505,Z2505⟩⟩,⟨⟨(R u1 Z199 1),Z3463,Z6456,(R u1 Z199 1)⟩,⟨(R u24 Z1077 24),(R Z4372 u90 90),Z7296,(R u24 Z1077 24)⟩,⟨Z1990,Z5167,Z1990,Z1990⟩,⟨(R Z2668 u36 36),Z5736,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z403 u88 88),Z3696,Z6604,(R Z403 u88 88)⟩,⟨(R Z1282 u90 90),(R (R Z4564 u36 36) u100 100),Z7649,(R Z1282 u90 90)⟩,⟨Z2150,(R (R (R Z5271 u36 36) u84 84) u100 100),Z2150,Z2150⟩,⟨Z2912,Z5857,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z659 79),Z3883,Z6792,(R u79 Z659 79)⟩,⟨Z1494,Z4732,Z7804,Z1494⟩,⟨Z2319,Z5371,Z2319,Z2319⟩,⟨Z3105,Z6058,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3264,Z6284,(R u65 Z28 65)⟩,⟨Z938,(R Z4240 u84 84),Z7199,Z938⟩,⟨(R Z1786 u36 36),Z4901,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2530 113),(R Z5573 u90 90),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z268,Z3536,Z6498,Z268⟩,⟨Z1119,Z4422,Z7378,Z1119⟩,⟨Z2038,(R Z5193 u84 84),Z2038,Z2038⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z5769 u36 36) u100 100),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3741,Z6640,(R u65 Z452 65)⟩,⟨(R Z1311 u10 10),Z4630,Z7692,(R Z1311 u10 10)⟩,⟨(R u74 Z2180 74),(R Z5303 u84 84),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2978,Z5942,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z715 74),Z4006,Z6873,(R u74 Z715 74)⟩,⟨Z1511,(R (R (R Z4774 u36 36) u84 84) u100 100),Z7850,Z1511⟩,⟨Z2364,Z5400,Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z6082,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3297 127),Z6330,(R u65 Z65 65)⟩,⟨(R u24 Z977 24),Z4270,Z7240,(R u24 Z977 24)⟩,⟨Z1897,(R Z5074 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2550 49),Z5638,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3596,Z6538,(R u15 Z309 15)⟩,⟨Z1181,(R (R Z4474 u36 36) u100 100),Z7441,Z1181⟩,⟨(R Z2081 u100 100),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u118 (R u102 Z2795 102) 118),(R (R Z5785 u36 36) u100 100),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3793,Z6676,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1390,Z4660,Z7723,Z1390⟩,⟨Z2236,Z5324,Z2236,Z2236⟩,⟨Z3012,Z5987,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z746 79),Z4044,Z6916,(R u79 Z746 79)⟩,⟨Z1536,Z4796,Z1536,Z1536⟩,⟨(R u102 Z2388 102),(R Z5423 u90 90),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3184,Z6186,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3353,Z6420,(R u65 Z126 65)⟩,⟨Z1027,Z4312,Z7260,Z1027⟩,⟨(R u102 Z1961 102),Z5127,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2598 49),Z5698,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z364,Z3644,Z6566,Z364⟩,⟨(R u24 Z1198 24),Z4512,Z7591,(R u24 Z1198 24)⟩,⟨Z2121,(R (R (R Z5237 u36 36) u84 84) u100 100),Z2121,Z2121⟩,⟨(R u127 Z2847 127),Z5836,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z3859,Z6748,(R u76 (R u74 Z607 74) 76)⟩,⟨(R u76 Z1430 76),Z4694,Z7753,(R u76 Z1430 76)⟩,⟨(R u76 Z2272 76),Z5345,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3061 127),Z6015,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4162,Z6982,(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4842,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R (R Z5465 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u118 Z3220 118),Z6211,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3252 127),Z6252,(R u1 Z9 1)⟩,⟨Z875,(R Z4206 u84 84),Z7177,Z875⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4886,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3489,Z6472,(R u65 Z221 65)⟩,⟨Z1082,(R Z4380 u90 90),Z7331,Z1082⟩,⟨Z2003,Z5174,Z2003,Z2003⟩,⟨Z2684,Z5740,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z421 1),Z3703,Z6611,(R u1 Z421 1)⟩,⟨Z1287,(R (R Z4572 u36 36) u100 100),Z7661,Z1287⟩,⟨Z2164,(R (R (R Z5276 u36 36) u84 84) u100 100),Z2164,Z2164⟩,⟨(R u113 Z2940 113),Z5864,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z679,Z3980,Z6829,Z679⟩,⟨Z1499,(R Z4754 u90 90),Z7814,Z1499⟩,⟨Z2344,(R (R Z5376 u36 36) u100 100),Z2344,Z2344⟩,⟨Z3112,Z6063,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3268 63),Z6300,(R u65 Z32 65)⟩,⟨Z960,(R Z4247 u84 84),Z7218,Z960⟩,⟨Z1808,(R (R Z5059 u84 84) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2534 113),(R Z5580 u90 90),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z276,Z3560,Z6510,Z276⟩,⟨(R Z1123 u88 88),(R (R Z4432 u36 36) u100 100),Z7391,(R Z1123 u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5197 u84 84),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z5773 u36 36) u100 100),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z3758,Z6652,(R u76 (R u74 Z496 74) 76)⟩,⟨Z1362,Z4638,Z7699,Z1362⟩,⟨Z2189,(R Z5308 u84 84),Z2189,Z2189⟩,⟨Z2984,Z5956,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z726 15),Z4018,Z6882,(R u15 Z726 15)⟩,⟨Z1515,(R Z4781 u84 84),Z1515,Z1515⟩,⟨(R Z2373 u38 38),Z5404,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3151 127),Z6088,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3316,Z6340,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u24 Z981 24),Z4288,Z7244,(R u24 Z981 24)⟩,⟨(R u102 Z1906 102),Z5081,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2570 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3615,Z6544,(R u79 Z328 79)⟩,⟨(R u24 Z1186 24),Z4486,Z7482,(R u24 Z1186 24)⟩,⟨Z2089,(R Z5220 u84 84),Z2089,Z2089⟩,⟨(R u118 (R u102 Z2799 102) 118),Z5817,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u79 Z557 79),Z3800,Z6686,(R u79 Z557 79)⟩,⟨Z1395,Z4669,Z7729,Z1395⟩,⟨Z2241,(R Z5328 u90 90),Z2241,Z2241⟩,⟨(R Z3016 u90 90),Z5992,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4124 u84 84),Z6937,(R u79 Z750 79)⟩,⟨Z1546,Z4802,Z1546,Z1546⟩,⟨(R u102 Z2392 102),Z5432,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R Z3199 u54 54),Z6194,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,Z6430,(R u65 Z130 65)⟩,⟨Z1051,Z4326,Z7272,Z1051⟩,⟨(R u102 Z1965 102),Z5137,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2621 113),(R (R Z5709 u36 36) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3661,Z6572,(R u24 Z372 24)⟩,⟨(R u24 Z1202 24),Z4526,Z7618,(R u24 Z1202 24)⟩,⟨Z2133,(R (R (R Z5248 u36 36) u84 84) u100 100),Z2133,Z2133⟩,⟨Z2855,Z5842,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z616 76),Z3864,Z6757,(R u76 Z616 76)⟩,⟨Z1452,Z4704,Z7759,Z1452⟩,⟨Z2280,Z5351,Z2280,Z2280⟩,⟨Z3073,Z6020,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z788 79),Z4170,Z6986,(R u79 Z788 79)⟩,⟨(R u24 Z1617 24),Z4856,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2468,(R (R Z5470 u36 36) u100 100),Z2468,Z2468⟩,⟨Z3226,Z6216,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3256 127),Z6264,(R u65 Z19 65)⟩,⟨Z888,(R (R (R Z4214 u36 36) u84 84) u100 100),Z7187,Z888⟩,⟨(R (R Z1734 u36 36) u38 38),Z4890,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2518 49),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,Z6482,(R u65 Z232 65)⟩,⟨(R u24 Z1090 24),(R Z4398 u90 90),Z7343,(R u24 Z1090 24)⟩,⟨Z2019,Z5178,Z2019,Z2019⟩,⟨(R (R Z2697 u84 84) u100 100),Z5749,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3719,Z6618,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1293,(R (R Z4580 u36 36) u100 100),Z7670,Z1293⟩,⟨Z2170,(R Z5293 u84 84),Z2170,Z2170⟩,⟨(R u113 Z2952 113),Z5871,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z694 u10 10),Z3988,Z6836,(R Z694 u10 10)⟩,⟨Z1503,Z4765,Z7826,Z1503⟩,⟨Z2349,(R (R Z5380 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3117,Z6068,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3272 63),Z6311,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4254,Z7227,(R Z967 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5065 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2538 113),(R (R Z5611 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z287,Z3574,Z6518,Z287⟩,⟨Z1155,Z4448,Z7429,Z1155⟩,⟨(R u102 Z2058 102),(R Z5203 u84 84),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R (R Z5777 u36 36) u100 100),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R (R u74 Z510 74) u90 90),Z3762,Z6660,(R (R u74 Z510 74) u90 90)⟩,⟨Z1369,Z4648,Z7707,Z1369⟩,⟨Z2197,(R Z5312 u84 84),Z2197,Z2197⟩,⟨Z2990,Z5968,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z731 15),Z4026,Z6906,(R u15 Z731 15)⟩,⟨Z1519,(R Z4785 u90 90),Z1519,Z1519⟩,⟨Z2380,Z5411,Z2380,Z2380⟩,⟨(R u127 Z3162 127),Z6099,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3321,Z6404,(R u1 Z90 1)⟩,⟨Z985,Z4296,Z7250,Z985⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5090,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z5662,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3620,Z6548,(R u79 Z340 79)⟩,⟨(R u24 Z1190 24),Z4494,Z7569,(R u24 Z1190 24)⟩,⟨Z2104,(R (R Z5224 u84 84) u90 90),Z2104,Z2104⟩,⟨(R u63 Z2815 63),Z5822,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z599 76),Z3830,Z6697,(R u76 Z599 76)⟩,⟨Z1401,Z4676,Z7736,Z1401⟩,⟨Z2248,(R Z5333 u90 90),Z2248,Z2248⟩,⟨(R u63 Z3025 63),Z5999,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4138,Z6943,(R u79 Z754 79)⟩,⟨Z1550,Z4811,Z1550,Z1550⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5443,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3203 u54 54),Z6199,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3403,Z6438,(R (R Z163 u12 12) u36 36)⟩,⟨Z1063,Z4340,Z7278,Z1063⟩,⟨(R u118 (R u102 Z1969 102) 118),(R (R Z5149 u36 36) u100 100),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u113 Z2632 113),(R (R Z5713 u36 36) u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z383,Z3668,Z6588,Z383⟩,⟨Z1247,Z4542,Z7629,Z1247⟩,⟨Z2137,(R Z5255 u84 84),Z2137,Z2137⟩,⟨(R Z2880 u54 54),Z5846,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z634 15),Z3874,Z6766,(R u15 Z634 15)⟩,⟨Z1471,Z4712,Z7775,Z1471⟩,⟨(R Z2289 u100 100),Z5359,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3086,Z6034,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z792 79),Z4178,Z6991,(R u79 Z792 79)⟩,⟨(R Z1653 u88 88),(R (R Z4863 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2477,(R Z5510 u90 90),Z2477,Z2477⟩,⟨(R u63 Z3237 63),Z6222,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3260 127),Z6276,(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4232 u84 84),Z7194,(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1755 102),Z4896,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2526 113),(R Z5563 u90 90),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,Z6494,(R u65 Z239 65)⟩,⟨(R u118 Z1109 118),(R Z4410 u90 90),Z7347,(R u118 Z1109 118)⟩,⟨Z2027,Z5185,Z2027,Z2027⟩,⟨(R u49 Z2712 49),(R (R Z5764 u36 36) u100 100),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3729,Z6628,(R u65 Z446 65)⟩,⟨Z1301,Z4622,Z7681,Z1301⟩,⟨(R u74 Z2175 74),(R Z5297 u84 84),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u113 Z2958 113),Z5911,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u74 Z704 74),Z3998,Z6847,(R u74 Z704 74)⟩,⟨Z1507,(R Z4769 u84 84),Z7839,Z1507⟩,⟨Z2355,Z5394,Z2355,Z2355⟩,⟨Z3121,Z6074,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3293 127),Z6320,(R u1 Z45 1)⟩,⟨Z973,Z4262,Z7235,Z973⟩,⟨(R Z1892 u38 38),(R Z5069 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2543 49),Z5632,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3589,Z6532,(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),Z4460,Z7436,(R Z1176 u88 88)⟩,⟨(R u102 Z2070 102),(R Z5207 u84 84),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u118 Z2790 118),(R (R Z5781 u36 36) u100 100),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u15 Z531 15),Z3767,Z6671,(R u15 Z531 15)⟩,⟨Z1376,Z4653,Z7714,Z1376⟩,⟨Z2212,Z5316,Z2212,Z2212⟩,⟨Z2997,Z5980,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z742 79),Z4034,Z6911,(R u79 Z742 79)⟩,⟨Z1529,(R (R Z4789 u36 36) u100 100),Z1529,Z1529⟩,⟨Z2384,Z5415,Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z6174,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,Z6410,(R u65 Z115 65)⟩,⟨(R u24 Z989 24),Z4304,Z7256,(R u24 Z989 24)⟩,⟨(R u102 Z1957 102),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2594,Z5689,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z346 79),Z3637,Z6556,(R u79 Z346 79)⟩,⟨(R u24 Z1194 24),Z4502,Z7583,(R u24 Z1194 24)⟩,⟨Z2110,(R (R Z5231 u84 84) u90 90),Z2110,Z2110⟩,⟨(R u127 Z2837 127),Z5831,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z3848,Z6708,(R u76 (R u74 Z603 74) 76)⟩,⟨Z1409,Z4684,Z7743,Z1409⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5339 u90 90),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3050 127),Z6008,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4146,Z6973,(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4823 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5453,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3214 118),Z6204,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3456,Z6448,(R u76 Z172 76)⟩,⟨Z1072,Z4356,Z7284,Z1072⟩,⟨Z1978,(R (R Z5153 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2636 113),Z5729,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z397,Z3689,Z6597,Z397⟩,⟨Z1273,Z4550,Z7642,Z1273⟩,⟨Z2142,(R Z5262 u84 84),Z2142,Z2142⟩,⟨(R u118 Z2896 118),Z5852,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z648 79),Z3879,Z6774,(R u79 Z648 79)⟩,⟨Z1482,Z4722,Z7786,Z1482⟩,⟨Z2303,Z5366,Z2303,Z2303⟩,⟨Z3095,Z6042,Z3095,Z3095⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4188,Z7008,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1657 u88 88),(R (R Z4867 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2501,(R Z5525 u90 90),Z2501,Z2501⟩,⟨(R u63 Z3241 63),Z6231,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3249 127),Z6246,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4200 u84 84) u90 90),Z7030,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4883,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3465,Z6460,(R u1 Z200 1)⟩,⟨(R u24 Z1078 24),(R Z4374 u90 90),Z7320,(R u24 Z1078 24)⟩,⟨Z1999,Z5168,Z1999,Z1999⟩,⟨(R Z2670 u36 36),Z5737,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z404 u88 88),Z3697,Z6607,(R Z404 u88 88)⟩,⟨(R Z1283 u90 90),(R (R Z4566 u36 36) u100 100),Z7652,(R Z1283 u90 90)⟩,⟨Z2153,(R (R (R Z5273 u36 36) u84 84) u100 100),Z2153,Z2153⟩,⟨(R u49 Z2920 49),Z5858,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z660 79),Z3885,Z6813,(R u79 Z660 79)⟩,⟨Z1495,(R Z4751 u84 84),Z7807,Z1495⟩,⟨Z2326,Z5372,Z2326,Z2326⟩,⟨Z3106,Z6059,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3265 63),Z6290,(R u65 Z29 65)⟩,⟨Z939,(R Z4242 u84 84),Z7201,Z939⟩,⟨(R Z1787 u36 36),Z4902,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2531 113),(R Z5574 u90 90),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3553,Z6500,(R Z269 u38 38)⟩,⟨(R u118 Z1120 118),Z4424,Z7380,(R u118 Z1120 118)⟩,⟨Z2039,(R (R Z5194 u84 84) u90 90),Z2039,Z2039⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z5770 u36 36) u100 100),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z3745,Z6642,(R u76 (R u74 Z486 74) 76)⟩,⟨Z1341,Z4632,Z7694,Z1341⟩,⟨(R u74 Z2181 74),(R Z5304 u84 84),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2980,Z5943,Z2980,Z2980⟩⟩,⟨⟨(R u74 Z716 74),Z4008,Z6875,(R u74 Z716 74)⟩,⟨Z1512,(R Z4776 u84 84),Z1512,Z1512⟩,⟨Z2367,Z5401,Z2367,Z2367⟩,⟨(R u63 Z3128 63),Z6083,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u127 Z3298 127),Z6332,(R u74 (R u65 Z66 65) 74)⟩,⟨Z978,Z4272,Z7241,Z978⟩,⟨(R u102 Z1899 102),Z5075,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2551 49),Z5639,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3602,Z6539,(R u15 Z315 15)⟩,⟨(R u24 Z1183 24),(R (R Z4476 u36 36) u100 100),Z7460,(R u24 Z1183 24)⟩,⟨Z2083,(R Z5215 u84 84),Z2083,Z2083⟩,⟨(R u118 (R u102 Z2796 102) 118),(R (R Z5786 u36 36) u100 100),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u79 Z550 79),Z3794,Z6678,(R u79 Z550 79)⟩,⟨Z1392,Z4662,Z7724,Z1392⟩,⟨Z2237,Z5325,Z2237,Z2237⟩,⟨(R Z3013 u90 90),Z5988,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z747 79),Z4046,Z6921,(R u79 Z747 79)⟩,⟨Z1540,Z4797,Z1540,Z1540⟩,⟨(R u102 Z2389 102),(R Z5427 u90 90),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3189,Z6188,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,Z6424,(R u65 Z127 65)⟩,⟨Z1044,(R Z4316 u90 90),Z7264,Z1044⟩,⟨(R u118 (R u102 Z1962 102) 118),(R (R Z5128 u36 36) u100 100),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u49 Z2606 49),Z5700,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3645,Z6567,(R u24 Z365 24)⟩,⟨(R u24 Z1199 24),(R (R Z4514 u36 36) u100 100),Z7604,(R u24 Z1199 24)⟩,⟨Z2122,(R Z5240 u84 84),Z2122,Z2122⟩,⟨(R u127 Z2849 127),Z5837,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z608 76),Z3860,Z6749,(R u76 Z608 76)⟩,⟨(R u76 Z1439 76),Z4696,Z7754,(R u76 Z1439 76)⟩,⟨Z2274,Z5348,Z2274,Z2274⟩,⟨(R u127 Z3062 127),Z6016,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4164,Z6983,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4843,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2465,(R (R Z5466 u36 36) u100 100),Z2465,Z2465⟩,⟨(R u118 Z3221 118),Z6212,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3253 127),Z6254,(R u1 Z12 1)⟩,⟨Z885,(R Z4208 u84 84),Z7181,Z885⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4887,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3491,Z6474,(R u65 Z225 65)⟩,⟨Z1084,(R (R (R Z4384 u36 36) u90 90) u100 100),Z7332,Z1084⟩,⟨Z2004,Z5175,Z2004,Z2004⟩,⟨(R Z2694 u100 100),Z5743,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z424 1),Z3706,Z6612,(R u1 Z424 1)⟩,⟨Z1289,(R (R Z4574 u36 36) u100 100),Z7662,Z1289⟩,⟨(R u74 Z2166 74),(R Z5286 u84 84),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2943 113),Z5865,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z680,(R Z3982 u84 84),Z6830,Z680⟩,⟨Z1500,Z4755,Z7816,Z1500⟩,⟨Z2345,(R (R Z5377 u36 36) u100 100),Z2345,Z2345⟩,⟨Z3113,Z6064,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3269 63),Z6304,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z4248 u84 84),Z7221,(R Z964 u84 84)⟩,⟨(R Z1812 u100 100),(R Z5060 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2535 113),(R Z5583 u90 90),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3564,Z6512,(R u102 Z277 102)⟩,⟨Z1129,Z4438,Z7394,Z1129⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5198 u36 36) u84 84) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z3759,Z6654,(R u76 (R u74 Z498 74) 76)⟩,⟨Z1363,Z4640,Z7702,Z1363⟩,⟨Z2191,(R Z5309 u84 84),Z2191,Z2191⟩,⟨Z2986,Z5962,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z727 15),Z4020,Z6901,(R u15 Z727 15)⟩,⟨Z1516,(R Z4782 u84 84),Z1516,Z1516⟩,⟨Z2375,Z5405,Z2375,Z2375⟩,⟨(R u127 Z3152 127),Z6090,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,Z6347,(R u65 Z71 65)⟩,⟨(R u24 Z982 24),Z4290,Z7245,(R u24 Z982 24)⟩,⟨Z1911,Z5084,Z1911,Z1911⟩,⟨(R u113 Z2571 113),Z5656,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3616,Z6545,(R u79 Z331 79)⟩,⟨(R u24 Z1187 24),Z4488,Z7485,(R u24 Z1187 24)⟩,⟨Z2090,(R Z5221 u84 84),Z2090,Z2090⟩,⟨(R u118 Z2801 118),Z5818,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z3808,Z6688,(R u76 (R u74 Z593 74) 76)⟩,⟨Z1396,Z4670,Z7731,Z1396⟩,⟨Z2242,(R Z5329 u90 90),Z2242,Z2242⟩,⟨(R Z3017 u90 90),Z5994,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z751 79),Z4128,Z6939,(R u79 Z751 79)⟩,⟨(R Z1547 u90 90),(R (R Z4803 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u102 Z2394 102),(R (R Z5433 u36 36) u100 100),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3200,Z6195,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z139,Z3378,Z6432,Z139⟩,⟨Z1052,Z4328,Z7273,Z1052⟩,⟨(R u118 (R u102 Z1966 102) 118),(R (R Z5138 u36 36) u100 100),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u113 Z2622 113),(R (R Z5710 u36 36) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u24 Z373 24),Z3663,Z6576,(R u24 Z373 24)⟩,⟨Z1235,Z4528,Z7622,Z1235⟩,⟨Z2134,(R Z5252 u84 84),Z2134,Z2134⟩,⟨Z2859,Z5843,Z2859,Z2859⟩⟩,⟨⟨Z618,Z3866,Z6759,Z618⟩,⟨Z1465,Z4706,Z7762,Z1465⟩,⟨(R u76 Z2281 76),Z5352,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3082,Z6026,Z3082,Z3082⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4172,Z6987,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1629,(R (R Z4860 u36 36) u100 100),Z1629,Z1629⟩,⟨Z2469,(R (R Z5471 u36 36) u100 100),Z2469,Z2469⟩,⟨(R u63 Z3232 63),Z6218,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3257 127),Z6268,(R u65 Z20 65)⟩,⟨Z889,(R (R (R Z4216 u36 36) u84 84) u100 100),Z7191,Z889⟩,⟨(R (R Z1735 u36 36) u38 38),Z4891,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2520 49),(R Z5560 u90 90),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,Z6484,(R u65 Z233 65)⟩,⟨Z1093,(R Z4400 u90 90),Z7344,Z1093⟩,⟨Z2022,Z5179,Z2022,Z2022⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z5761 u36 36) u100 100),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3722,Z6619,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1295,(R (R Z4582 u36 36) u100 100),Z7673,Z1295⟩,⟨(R u74 Z2171 74),(R Z5294 u84 84),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u113 Z2953 113),Z5886,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z695,Z3992,Z6842,Z695⟩,⟨Z1504,Z4766,Z7833,Z1504⟩,⟨Z2351,(R (R Z5381 u36 36) u100 100),Z2351,Z2351⟩,⟨Z3118,Z6070,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3274 63),Z6312,(R u1 Z39 1)⟩,⟨Z969,Z4256,Z7231,Z969⟩,⟨Z1817,(R Z5066 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2539 113),(R (R Z5613 u36 36) u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3575,Z6520,(R u102 Z288 102)⟩,⟨Z1167,Z4452,Z7433,Z1167⟩,⟨(R u102 Z2059 102),(R Z5204 u84 84),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R Z5778 u36 36) u100 100),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨Z512,Z3763,Z6663,Z512⟩,⟨Z1370,Z4649,Z7709,Z1370⟩,⟨Z2198,(R Z5313 u90 90),Z2198,Z2198⟩,⟨Z2991,Z5970,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z734 15),Z4028,Z6907,(R u15 Z734 15)⟩,⟨Z1520,Z4786,Z1520,Z1520⟩,⟨Z2381,Z5412,Z2381,Z2381⟩,⟨(R u127 Z3163 127),Z6100,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3324,Z6406,(R u1 Z91 1)⟩,⟨Z986,Z4298,Z7251,Z986⟩,⟨(R u102 Z1954 102),(R (R Z5092 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2575 113),(R (R Z5667 u36 36) u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3632,Z6551,(R u79 Z341 79)⟩,⟨(R u24 Z1191 24),Z4496,Z7572,(R u24 Z1191 24)⟩,⟨Z2107,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z2107,Z2107⟩,⟨(R u63 Z2820 63),Z5824,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u76 Z600 76),Z3842,Z6700,(R u76 Z600 76)⟩,⟨Z1403,Z4678,Z7737,Z1403⟩,⟨Z2254,(R Z5335 u90 90),Z2254,Z2254⟩,⟨(R u63 Z3037 63),Z6000,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4140,Z6945,(R u79 Z755 79)⟩,⟨(R Z1551 u90 90),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5444 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u118 Z3208 118),Z6200,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3451,Z6440,(R Z164 u36 36)⟩,⟨Z1064,Z4344,Z7279,Z1064⟩,⟨(R u118 (R u102 Z1970 102) 118),(R (R Z5150 u36 36) u100 100),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u113 Z2633 113),(R (R Z5714 u36 36) u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z386,Z3670,Z6590,Z386⟩,⟨Z1257,Z4544,Z7633,Z1257⟩,⟨Z2138,(R (R (R Z5258 u36 36) u84 84) u100 100),Z2138,Z2138⟩,⟨(R u118 Z2886 118),Z5847,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z645 79),Z3875,Z6767,(R u79 Z645 79)⟩,⟨Z1478,Z4716,Z7781,Z1478⟩,⟨Z2295,Z5360,Z2295,Z2295⟩,⟨Z3087,Z6035,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z793 79),Z4180,Z6992,(R u79 Z793 79)⟩,⟨(R Z1654 u88 88),(R (R Z4864 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2478,(R Z5520 u90 90),Z2478,Z2478⟩,⟨(R u63 Z3238 63),Z6223,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3261 127),Z6278,(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z4234 u84 84),Z7195,(R Z915 u90 90)⟩,⟨(R Z1762 u100 100),Z4897,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2527 113),(R Z5567 u90 90),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z244,Z3519,Z6495,Z244⟩,⟨Z1110,(R Z4412 u90 90),Z7349,Z1110⟩,⟨Z2028,Z5186,Z2028,Z2028⟩,⟨(R u49 Z2717 49),(R (R Z5765 u36 36) u100 100),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,Z6632,(R u65 Z447 65)⟩,⟨Z1303,Z4624,Z7688,Z1303⟩,⟨Z2176,(R Z5299 u84 84),Z2176,Z2176⟩,⟨Z2961,Z5914,Z2961,Z2961⟩⟩,⟨⟨Z705,Z4000,Z6864,Z705⟩,⟨Z1508,(R (R Z4770 u84 84) u90 90),Z7841,Z1508⟩,⟨Z2358,Z5397,Z2358,Z2358⟩,⟨Z3122,Z6076,Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3294 127),Z6322,(R u65 Z62 65)⟩,⟨Z974,Z4264,Z7237,Z974⟩,⟨(R Z1893 u38 38),(R Z5071 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2544 49),Z5634,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z294,Z3591,Z6534,Z294⟩,⟨(R Z1177 u88 88),Z4464,Z7437,(R Z1177 u88 88)⟩,⟨(R u102 Z2071 102),(R (R Z5208 u84 84) u90 90),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u118 (R u102 Z2791 102) 118),(R (R Z5782 u36 36) u100 100),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3771,Z6672,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1377,Z4654,Z7715,Z1377⟩,⟨Z2214,(R (R Z5317 u36 36) u100 100),Z2214,Z2214⟩,⟨Z3002,Z5982,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z743 79),Z4036,Z6912,(R u79 Z743 79)⟩,⟨Z1530,Z4791,Z1530,Z1530⟩,⟨(R u102 Z2385 102),(R Z5418 u90 90),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3175,Z6176,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,Z6412,(R u65 Z116 65)⟩,⟨Z990,Z4306,Z7257,Z990⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5110 u90 90),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u49 Z2595 49),Z5692,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z349,Z3639,Z6558,Z349⟩,⟨(R u24 Z1195 24),Z4504,Z7584,(R u24 Z1195 24)⟩,⟨Z2112,(R (R Z5232 u84 84) u90 90),Z2112,Z2112⟩,⟨(R u127 Z2840 127),Z5833,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z3849,Z6714,(R u76 (R u74 Z604 74) 76)⟩,⟨Z1412,Z4688,Z7744,Z1412⟩,⟨(R (R Z2267 u12 12) u36 36),Z5340,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3051 127),Z6010,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4150 u36 36) u100 100),Z6976,(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4828 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5454 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,Z6206,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3458,Z6450,(R u76 Z178 76)⟩,⟨Z1074,Z4360,Z7286,Z1074⟩,⟨Z1980,(R (R Z5154 u36 36) u100 100),Z1980,Z1980⟩,⟨Z2647,Z5733,Z2647,Z2647⟩⟩,⟨⟨(R Z400 u88 88),Z3690,Z6598,(R Z400 u88 88)⟩,⟨Z1274,(R (R Z4558 u36 36) u100 100),Z7643,Z1274⟩,⟨Z2144,(R Z5265 u84 84),Z2144,Z2144⟩,⟨(R u118 Z2897 118),Z5853,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u79 Z656 79),Z3880,Z6776,(R u79 Z656 79)⟩,⟨Z1483,Z4724,Z7790,Z1483⟩,⟨Z2304,Z5368,Z2304,Z2304⟩,⟨Z3096,Z6044,Z3096,Z3096⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4190 u84 84),Z7016,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1659,Z4876,Z1659,Z1659⟩,⟨Z2502,(R Z5531 u90 90),Z2502,Z2502⟩,⟨(R u63 Z3242 63),Z6232,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36144 ok36144)
