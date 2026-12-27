import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s33877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 7453250299084138692628) (lf 57349)) (node (lf 999887088542466190) (lf 10939662382) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12249052438445024641036) (lf 9150485866255372320796) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 11006631972) (lf 1941613) (lf 1941613))) (node (node (lf 40133852209157) (lf 3440993) (lf 1044925280483213348) (lf 40133852209157)) (node (lf 33538124849165) (lf 1117015865977405536) (lf 33538124849165) (lf 33538124849165)) (node (lf 12617996332616565440534) (lf 1135026961187029036) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549875) (lf 13556768842) (lf 16980549875) (lf 16980549875))) (node (node (lf 1812111379) (lf 13086588944) (lf 8707746001783609655338) (lf 1812111379)) (node (lf 135252212596902) (lf 927843783054671888) (lf 135252212596902) (lf 135252212596902)) (node (lf 16980353243) (lf 9150485882748046737466) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558109) (lf 846751500763332616) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3959644179) (lf 918841536836894748) (lf 7305793462074738245692) (lf 3959644179)) (node (lf 112713432342661) (lf 8043600154838469885976) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 9298167939321234718810) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 7305676342096147333132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3178809) (lf 1062930883168108564) (lf 1204363)) (node (lf 319523) (lf 100066497790006) (lf 319523) (lf 319523)) (node (lf 1062970472097415308) (lf 9150566931048665137180) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307833233612) (lf 1004406082405629994) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5033517067) (lf 3260781) (lf 8707755005684329529380) (lf 5033517067)) (node (lf 63225878437907) (lf 963853888912556048) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101255833) (lf 1008908577555300398) (lf 15101255833) (lf 15101255833)) (node (lf 16712130775) (lf 1004423677276291154) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946361877) (lf 123156241842192) (lf 1062947375842525234) (lf 1946361877)) (node (lf 138001394393267) (lf 112157702848528) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 8043699260418551283784) (lf 794719) (lf 794719)) (node (lf 141304224719037) (lf 8707745983091911983112) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537050976269) (lf 10939121708) (lf 8707908141265799938108) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 918817894384107544) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927719) (lf 1004400582565707784) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 1044912086343680012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 127553281785876) (lf 4630814725)) (node (lf 12282290311) (lf 927851487487967304) (lf 12282290311) (lf 12282290311)) (node (lf 12470404365078690807826) (lf 7516569644) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13577380161132323242088) (lf 1004423675128807474) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42334217707533) (lf 3408249) (lf 6936777503711955402790) (lf 42334217707533)) (node (lf 3422855189) (lf 85769423388688) (lf 3422855189) (lf 3422855189)) (node (lf 67626206978123) (lf 1135019264605519918) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872496543863466164280) (lf 6272559592575707807752) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838921751) (lf 107212584615960) (lf 8707908135768241799218) (lf 5838921751)) (node (lf 68723570860061) (lf 1135043453861691408) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 1117002666804641864) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 6272559594774731063308) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638221) (lf 113260637044780) (lf 8707854102468317904964) (lf 103914654638221)) (node (lf 1044945627757707400) (lf 9298275989428408090648) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129454243913) (lf 1004406080392364044) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424537) (lf 9002893890470824935436) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3539279) (lf 8117333094534983532580) (lf 2617434119)) (node (lf 58827831894059) (lf 1135020366734786638) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443482323) (lf 1008916274136809516) (lf 16443482323) (lf 16443482323)) (node (lf 16443662515) (lf 1099000917242314812) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 3383707) (lf 8707664936990316838954) (lf 3154255887)) (node (lf 11363716799950965997588) (lf 102258474074128) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 68725718605901) (lf 1135043453861691438) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255332411) (lf 8707601867903835865096) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330320810210796666888) (lf 107212585173016) (lf 1098986069003108408) (lf 10330320810210796666888)) (node (lf 565315) (lf 927825091356885016) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9298167931624653324364) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 7453223273088327909388) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 136352529055788) (lf 127558113624156) (lf 221207)) (node (lf 8634058124478226456770) (lf 981870486713909276) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742763) (lf 1004411578487455764) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 6272631656766815633428) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548869) (lf 3408175) (lf 8707628896098669903892) (lf 548869)) (node (lf 6509830173) (lf 138546786975779) (lf 6509830173) (lf 6509830173)) (node (lf 130306960629963) (lf 8043699236229295472668) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 1062972118612672548) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9740205143286557491204) (lf 3539297) (lf 103365099356196) (lf 9740205143286557491204)) (node (lf 11068316684945203691532) (lf 136352529055856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16577650899) (lf 136347495825452) (lf 16577650899) (lf 16577650899)) (node (lf 16980549861) (lf 1099000918181838922) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 107214597963792) (lf 120957688315946) (lf 5570453523)) (node (lf 3825655833) (lf 1116994970222805008) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766813) (lf 918836586081779770) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 1044909887320424456) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 8707746011679214305340) (lf 10537361547)) (node (lf 8412634141899923931268) (lf 8043618169236979400728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1117015860944175200) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 8707628891700623392780) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3473723) (lf 8707709960891962720276) (lf 1597587)) (node (lf 1400995) (lf 1135014320695902262) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 9298167905236374257692) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 11409285162) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3408241) (lf 120957285662756) (lf 13624254603)) (node (lf 837769598262853778) (lf 1116976278524854288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843353) (lf 918844280247222318) (lf 1843353) (lf 1843353)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312403) (lf 136347495194640) (lf 8560136024794692288562) (lf 10537312403)) (node (lf 138001260109995) (lf 1135020364117164048) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 9298077857433082495048) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 8707754990291166740488) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85835946946058649289785356) (lf 107214597963820) (lf 8707755023276515573828) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 927825093638864920) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 1004411577682149384) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 7453331359479384997900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 8707908119275567382548) (lf 13221568645)) (node (lf 11208532105) (lf 109964249923656) (lf 11208532105) (lf 11208532105)) (node (lf 16309215443) (lf 918834384642424876) (lf 16309215443) (lf 16309215443)) (node (lf 1657395039200706664) (lf 122608834625592) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 11140530214) (lf 81000834017453136196747268)) (node (lf 4094107669) (lf 100059182366736) (lf 4094107669) (lf 4094107669)) (node (lf 104576584825608357357961242) (lf 1008923970718318638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130805) (lf 7305577260705321746440) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429659287) (lf 837753097467224088) (lf 12616958008) (lf 14429659287)) (node (lf 68723570745373) (lf 7379400274593406222360) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 8265069198701746569292) (lf 942187) (lf 942187)) (node (lf 974959) (lf 7453151215494289850380) (lf 974959) (lf 974959))) (node (node (lf 121508719730829) (lf 117660831105068) (lf 127556637229126) (lf 121508719730829)) (node (lf 50033081278475) (lf 918820090991181852) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282160193960349040712) (lf 14966423564) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244315) (lf 111060070252556) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 801730897383931940) (lf 13355786375)) (node (lf 90068884532267569981440010) (lf 117660831318102) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1810629) (lf 963882476215304236) (lf 1810629) (lf 1810629)) (node (lf 16846315699) (lf 14966882372) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 3506559) (lf 11408965674) (lf 13892706443)) (node (lf 65424767508519) (lf 123151745138704) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555702301) (lf 7896125297933001785398) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599003) (lf 7231889363602151653384) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893333) (lf 85764860043292) (lf 1062960569982206008) (lf 10268893333)) (node (lf 1614019) (lf 83570400264216) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8265123242996786741326) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 8707601870102859120652) (lf 8658067577) (lf 8658067577))) (node (node (lf 516111) (lf 107214597963822) (lf 134155988795496) (lf 516111)) (node (lf 8634058124478159274122) (lf 1134992876326207516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266859) (lf 1004418175557320724) (lf 8255266859) (lf 8255266859)) (node (lf 3309861) (lf 7453223277486374420500) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 97866467393556) (lf 1138821)) (node (lf 10805813401) (lf 837769597188259894) (lf 10805813401) (lf 10805813401)) (node (lf 121509793800333) (lf 9298077833243826683932) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 1004411579695415334) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268778629) (lf 3309923) (lf 9002857874867945439268) (lf 10268778629)) (node (lf 11142112669538808283150) (lf 702645106632753168) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116066455) (lf 981884780365135918) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 14967079004) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 109964249595920) (lf 8707854088174666743850) (lf 14161191059)) (node (lf 1405189058262908952) (lf 981894675969933328) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 139103322218701) (lf 8265123232001670463546) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658288700) (lf 7305757404690416893960) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 107212853608476) (lf 111063291478076) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 9297996766251510611992) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547813) (lf 122604942254092) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 8707664920497642422284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 8117450179329202356244) (lf 1409359877)) (node (lf 6778363941) (lf 927843788759089210) (lf 6778363941) (lf 6778363941)) (node (lf 1071978770998051014) (lf 100059182383148) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210991) (lf 1062972119015325738) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3506545) (lf 8707809048879858073636) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 819740897712504848) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950537) (lf 1008916274136809518) (lf 16711950537) (lf 16711950537)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 702645114753925252) (lf 138549404860432) (lf 8560172053591711318066) (lf 702645114753925252)) (node (lf 1126003273486385306) (lf 119854284357648) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1843297) (lf 9298122893429356281928) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 127552476479496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663780156267462668) (lf 109955994976291) (lf 8117477227315245695044) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 981868289167409176) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1004418174752014344) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 8707709956493916209164) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 8707610890496253411364) (lf 11074183301)) (node (lf 1351817) (lf 1008918479804039244) (lf 1351817) (lf 1351817)) (node (lf 133605361377491) (lf 1135007169977434156) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 122609640030264) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095354028164) (lf 3375485) (lf 8707709970787567370278) (lf 918820095354028164)) (node (lf 7852204053) (lf 113254932512784) (lf 7852204053) (lf 7852204053)) (node (lf 8191345281055680184474) (lf 119854284357678) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114409) (lf 8707529810309797806088) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429642887) (lf 900827138058944536) (lf 1062952873400696888) (lf 14429642887)) (node (lf 16980091037) (lf 702645112269930520) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 963882477960216652) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 8707529812508821061644) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 123156241842220) (lf 8707908146763358076998) (lf 8117414157133615939724)) (node (lf 99740291233316286277107722) (lf 85769423519772) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257865) (lf 1099000914021089292) (lf 15638257865) (lf 15638257865)) (node (lf 3473693) (lf 127552744914956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 8117369123332002562084) (lf 13355901063)) (node (lf 1053944578863022218) (lf 119859854573658) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1613973) (lf 1117004865827602476) (lf 1613973) (lf 1613973)) (node (lf 68727597867123) (lf 1099000917779185732) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035172900632860393480) (lf 10939662403) (lf 7231970447087142141994) (lf 10035172900632860393480)) (node (lf 65424633159703) (lf 900819985864507408) (lf 65424633159703) (lf 65424633159703)) (node (lf 12839366271999406604316) (lf 9298140897932261146678) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16846250203) (lf 8560054936911655288840) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876937) (lf 89620667023388) (lf 15838576696) (lf 10268876937)) (node (lf 1613893) (lf 837753097467314200) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 9298140915524447191126) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 7231871351402665394188) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 112163272884270) (lf 9003074085033454960744) (lf 1319063)) (node (lf 42336231399437) (lf 7527109337371195686940) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 1004393987374891044) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 8707601874500905631764) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 846758097833099284) (lf 1138823)) (node (lf 15100813465) (lf 918841538581725238) (lf 15100813465) (lf 15100813465)) (node (lf 990904631520952460) (lf 8265105201110486532124) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127639757) (lf 1004423674323501094) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885787659) (lf 3309929) (lf 8560172045895129923620) (lf 2885787659)) (node (lf 1466419) (lf 837753097467133968) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 900822184887795758) (lf 2040023) (lf 2040023)) (node (lf 7986667575) (lf 15839518828) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 113262784528400) (lf 882803388063350834) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 1135017065582231568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832738461) (lf 9298167921729048674362) (lf 14832738461) (lf 14832738461)) (node (lf 139105067245757) (lf 8707709954294892953608) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8043618171440365453450) (lf 1116999920441557020) (lf 129754989428796) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 900803495874592792) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449944167) (lf 1004384089891045384) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 891789696731381772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 8560181044298291658772) (lf 2483134469)) (node (lf 56628540203047) (lf 102265521045562) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 113254932529196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407344877774) (lf 1004410480989077554) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 15944059559947) (lf 3309941) (lf 9003056033251550101540) (lf 15944059559947)) (node (lf 7852204083) (lf 927827290380009488) (lf 7852204083) (lf 7852204083)) (node (lf 1117015867253129368) (lf 981896874993221678) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 66528306077753) (lf 8559919828922833928200) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 878287699444989976) (lf 127555295051826) (lf 3691192343)) (node (lf 4094124061) (lf 1117015860944044048) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695200) (lf 9298140907827865796680) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872510601273245884) (lf 8707854069482969071624) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386186381) (lf 112155286667299) (lf 127556503011396) (lf 103914386186381)) (node (lf 13490512009) (lf 9150593950447406153752) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 1004392886252634124) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 107761535320076) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 7231889378995314442276) (lf 1006706695)) (node (lf 127554490237064) (lf 1117004870861127756) (lf 127554490237064) (lf 127554490237064)) (node (lf 1728709) (lf 918844280247222316) (lf 1728709) (lf 1728709)) (node (lf 7718199347) (lf 1004413780195098684) (lf 7718199347) (lf 7718199347))) (node (node (lf 112160656171140) (lf 3473789) (lf 129753513033766) (lf 112160656171140)) (node (lf 7852040213) (lf 7516553232) (lf 7852040213) (lf 7852040213)) (node (lf 1810525) (lf 1117015860944044078) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 7231862342004387381256) (lf 8389615731) (lf 8389615731))) (node (node (lf 13745439023113) (lf 1008913529116033048) (lf 13153894456) (lf 13745439023113)) (node (lf 516143) (lf 819738698689380376) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 9150566957436944203852) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 738667308461096972) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 7516741676) (lf 129755928952906) (lf 270359)) (node (lf 113813212455051) (lf 837755296490569756) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712016073) (lf 1004400583371014164) (lf 16712016073) (lf 16712016073)) (node (lf 3408159) (lf 8707854071681992327180) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271623) (lf 3277149) (lf 882795691481956388) (lf 13745036271623)) (node (lf 59926403964965) (lf 1135026965952036954) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443285653) (lf 117655261069356) (lf 16443285653) (lf 16443285653)) (node (lf 8389566565) (lf 1004418178912763974) (lf 8389566565) (lf 8389566565))) (node (node (lf 1224996691971784712) (lf 107212852920336) (lf 9002857878166480322602) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 1116992771199516688) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977997) (lf 9298276005921082507318) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072701) (lf 7231925392399170682888) (lf 2072701) (lf 2072701))) (node (node (lf 1946378259) (lf 837759151358033948) (lf 1098999263142838328) (lf 1946378259)) (node (lf 11953940559313576148996) (lf 1008889885857529880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 1117010363386036310) (lf 7315693605) (lf 7315693605)) (node (lf 2105597) (lf 6567806579146423091212) (lf 2105597) (lf 2105597))) (node (node (lf 1269903) (lf 119857706909742) (lf 1269903) (lf 1269903)) (node (lf 59929625468997) (lf 7600959364060951412764) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250187) (lf 1004410480049553444) (lf 16846250187) (lf 16846250187)) (node (lf 3195179) (lf 8707610881700160389140) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90117) (lf 3440941) (lf 93468420816916) (lf 90117)) (node (lf 1318945) (lf 13087146030) (lf 1318945) (lf 1318945)) (node (lf 12249124496039062568972) (lf 9298059818845317169180) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930667) (lf 14966620196) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 40133852274697) (lf 3473761) (lf 1062939679261130788) (lf 40133852274697)) (node (lf 59927477723173) (lf 1135030262339436640) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248672278) (lf 123152819290156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 14966931530) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 10939121680) (lf 8560181056392919564330) (lf 3422724115)) (node (lf 135252212596886) (lf 981886979388424208) (lf 135252212596886) (lf 135252212596886)) (node (lf 14832853149) (lf 9298059835337991585850) (lf 14832853149) (lf 14832853149)) (node (lf 70926889492573) (lf 882780298319167496) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107389979) (lf 927831143905607708) (lf 7453367414664683094076) (lf 6107389979)) (node (lf 15369576645) (lf 8264961083723387158552) (lf 15369576645) (lf 15369576645)) (node (lf 16443580645) (lf 1117012562409291866) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 93467883945996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3359035) (lf 1098959680723943444) (lf 1335435)) (node (lf 352291) (lf 107214598438966) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 9298140883638609985564) (lf 1695823) (lf 1695823)) (node (lf 138554371817676) (lf 1004410480452206634) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 9597722763) (lf 3342701) (lf 9002902910864219226148) (lf 9597722763)) (node (lf 102816619585683) (lf 981868287690473488) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711868617) (lf 102262098051118) (lf 16711868617) (lf 16711868617)) (node (lf 16712130743) (lf 1099000918718709842) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893637) (lf 123158389325840) (lf 1098976173398360114) (lf 1677893637)) (node (lf 103916399583387) (lf 1117004865827602448) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 8265060189303468556360) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 9002893888271801679880) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 4496670764) (lf 9003074060844199149628) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 9150503878454858579992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798663) (lf 122604673761288) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 1062926485121597452) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 129752305074196) (lf 9463472261)) (node (lf 15503646887) (lf 963880284506996808) (lf 15503646887) (lf 15503646887)) (node (lf 12470512451469747699730) (lf 136347495284780) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1657386792662171752) (lf 1099000916571226162) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42334217805837) (lf 3424633) (lf 8707664934791293583398) (lf 42334217805837)) (node (lf 7852154917) (lf 1116978477548142608) (lf 7852154917) (lf 7852154917)) (node (lf 51133398212635) (lf 1008919572671741998) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710259417144) (lf 6567707497755597504520) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893331) (lf 89620398587928) (lf 9003056040948131495986) (lf 10268893331)) (node (lf 4094009373) (lf 702645107706527768) (lf 4094009373) (lf 4094009373)) (node (lf 876645) (lf 1135017065582559304) (lf 876645) (lf 876645)) (node (lf 1056831) (lf 6567707499954620760076) (lf 1056831) (lf 1056831))) (node (node (lf 103914386137229) (lf 113254932701228) (lf 8707908145663846449220) (lf 103914386137229)) (node (lf 1663051) (lf 85764994334748) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1004410478438940684) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473689) (lf 108861046964236) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 8560054952304818077732) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 981902379597906006) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16443400389) (lf 109958679560236) (lf 16443400389) (lf 16443400389)) (node (lf 16577880275) (lf 1004411581708681284) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 3408255) (lf 9002812842170206535722) (lf 5301739535)) (node (lf 1499191) (lf 109955994992656) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 7527172402059630149686) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 9002749773083725561864) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 1116999920173121560) (lf 13288128568) (lf 10330428900450345598996)) (node (lf 581699) (lf 963853888912719896) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1117004865827897420) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 90169349013516) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 138549404860460) (lf 129757136912476) (lf 221199)) (node (lf 8043708269824413548682) (lf 1008892084880785436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960523) (lf 1004413777510744084) (lf 7449960523) (lf 7449960523)) (node (lf 3178789) (lf 6567779561946705330196) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3440943) (lf 801722101290909716) (lf 155655)) (node (lf 2214797329) (lf 138549404860462) (lf 2214797329) (lf 2214797329)) (node (lf 121509793849485) (lf 8265060165114212745244) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 1099000915631702052) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9740205143287027277828) (lf 3162467) (lf 8117414159328276348964) (lf 9740205143287027277828)) (node (lf 11068532865973856059428) (lf 138549404860528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430134423) (lf 138546787516460) (lf 14430134423) (lf 14430134423)) (node (lf 1135043461982863588) (lf 14093639762) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 102265520603152) (lf 127554758180906) (lf 10134659219)) (node (lf 8120639543) (lf 1135009369000722448) (lf 8120639543) (lf 8120639543)) (node (lf 15101305037) (lf 9298077849736501100602) (lf 15101305037) (lf 15101305037)) (node (lf 68726792364093) (lf 1062924286098341896) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 1008895937198424092) (lf 9002893916859104002108) (lf 12550643867)) (node (lf 1630279) (lf 8264979098121896673304) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1135030259722092640) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 9002776796880513089548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7305793440084505690132) (lf 7158066364012550996100)) (node (lf 1466531) (lf 900822190994817082) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 1116978477548830748) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 14966669354) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476787339) (lf 3441009) (lf 127554355527716) (lf 11476787339)) (node (lf 1089973376620322978) (lf 1134990677302771728) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2040009) (lf 927851479636181038) (lf 2040009) (lf 2040009)) (node (lf 16577781943) (lf 6051162634893771505672) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537345173) (lf 136350381572112) (lf 9002857882564526833714) (lf 10537345173)) (node (lf 846779546229620890) (lf 1008923970718318608) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827035) (lf 927851481917931592) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 9002902895471056437256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127537679366701088780) (lf 102265520603180) (lf 9002902928456405270596) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 9298086838244058185752) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1004413776705437704) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 103363488743436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 9003074038853966594068) (lf 10000375941)) (node (lf 15637733541) (lf 1135017070347386952) (lf 15637733541) (lf 15637733541)) (node (lf 14430134419) (lf 1008906378532012076) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 122609103093816) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093899) (lf 3539321) (lf 1062940778772758566) (lf 112710479093899)) (node (lf 7852236857) (lf 102258474057744) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825608357357895706) (lf 117655261069358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130793) (lf 81372987424776) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159251) (lf 837759151089598488) (lf 945859281344233528) (lf 12282159251)) (node (lf 12685107357) (lf 7526974227183351070744) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 9298086866831360507980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974943) (lf 81373255860236) (lf 974943) (lf 974943))) (node (node (lf 6936696433977169445004) (lf 119857706909740) (lf 129755660517446) (lf 6936696433977169445004)) (node (lf 99740291233317385855918146) (lf 963856087935975452) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196222757368004680) (lf 1004418175020449804) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375389) (lf 8117477196528920117260) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 6936777502612443775012) (lf 11208351879)) (node (lf 102266058326154) (lf 1135024766928781398) (lf 102266058326154) (lf 102266058326154)) (node (lf 2007261) (lf 981896874993221676) (lf 2007261) (lf 2007261)) (node (lf 16309182643) (lf 1004418178778546244) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 3539327) (lf 990885382684344362) (lf 13892706439)) (node (lf 30239992635415) (lf 7516569616) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 8265060179407863906358) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 7305676339897124077576) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 89620667007004) (lf 14093533240) (lf 10268893321)) (node (lf 1630403) (lf 1116976278525018136) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9298140911126400680014) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 9002749775282748817420) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 102265520603182) (lf 134156257230956) (lf 778255)) (node (lf 1679437) (lf 7527091322972686172188) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 1004423673115541524) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 90169885884436) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 8560090972305744085012) (lf 1204357)) (node (lf 1319069) (lf 878304194132918326) (lf 1319069) (lf 1319069)) (node (lf 130305886822541) (lf 8265069172313467502620) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630988) (lf 1004413778718703654) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13490004101) (lf 3342691) (lf 7305793448880598712356) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 83565836697616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 1008906378532012078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 15570108511) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 112161125400592) (lf 8707908131370195288106) (lf 12013723795)) (node (lf 1531963) (lf 1008916274136809488) (lf 1531963) (lf 1531963)) (node (lf 123709890863261) (lf 981886980865081402) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792889672121417788) (lf 103363220307976) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 1116978477548199964) (lf 8707773033276978577468) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 7527172385566955733016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 122606552866852) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 9002812825677532119052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 8560172037099036901396) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 963872585778118714) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 999912930287337614) (lf 102258474074156) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 1099000916034355242) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 3539313) (lf 8707854084876131860516) (lf 13624500363)) (node (lf 4094107699) (lf 837755296490422288) (lf 4094107699) (lf 4094107699)) (node (lf 15101141145) (lf 109958679560238) (lf 15101141145) (lf 15101141145)) (node (lf 66528440393833) (lf 7305541231908302716936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 138551552344080) (lf 8707746006181656166450) (lf 1237015)) (node (lf 1126002723126591642) (lf 1117012562409111568) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585337444088922204) (lf 8265123239698251857992) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445872513900345000124) (lf 129751499767816) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 109962102112300) (lf 8560199085085080240196) (lf 85837127663781805736230924)) (node (lf 57729259970569) (lf 9150566928849641881624) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1004423672310235144) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 9002857861673805905932) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 6567806592340562624548) (lf 13221666949)) (node (lf 1908901) (lf 112161125695564) (lf 1908901) (lf 1908901)) (node (lf 133605092909203) (lf 900822184887795756) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896979) (lf 122610311200824) (lf 7986896979) (lf 7986896979))) (node (node (lf 112159649513604) (lf 3391869) (lf 107763280150566) (lf 112159649513604)) (node (lf 4093943829) (lf 117653515894800) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029675162) (lf 1117012562409111598) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018089) (lf 6272631650169745866760) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429905047) (lf 918823944382414872) (lf 1098981670956531768) (lf 14429905047)) (node (lf 138551150198940) (lf 9150287705672744402968) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 9298122895628379537484) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 6125057699778824273932) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 123158389325868) (lf 9003056051943247773766) (lf 8117414155484147122316)) (node (lf 99740291233317385788735498) (lf 1116978477548273692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899593) (lf 1004392886789505044) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490077) (lf 129751768203276) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8707664933691781955620) (lf 13356032135)) (node (lf 1053944578863022218) (lf 1117012565295038554) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2007189) (lf 1135019264605519916) (lf 2007189) (lf 2007189)) (node (lf 8389566579) (lf 1004413780866187334) (lf 8389566579) (lf 8389566579))) (node (node (lf 10035172900632860393480) (lf 89620398407696) (lf 103365502009386) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 927841584031383568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861148) (lf 1008906379606097974) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 8707628889501600137224) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805780617) (lf 107212853067804) (lf 16375513144) (lf 10805780617)) (node (lf 11953940561512800755778) (lf 918817891967942680) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258149) (lf 1008923971792142422) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 91268860657676) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 113260637044782) (lf 1319055) (lf 1319055)) (node (lf 59929625469003) (lf 8264979100320919928860) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726059) (lf 1004400584444756004) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 9002749779680795328532) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 9932570644) (lf 1204359)) (node (lf 1843361) (lf 963877534855512118) (lf 1843361) (lf 1843361)) (node (lf 1062962225558880396) (lf 963856089681149980) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590605) (lf 1062972118746890278) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033271307) (lf 3342697) (lf 8707745998485074772004) (lf 5033271307)) (node (lf 3959873587) (lf 900803493189845008) (lf 3959873587) (lf 3959873587)) (node (lf 1761433) (lf 918836583665713198) (lf 1761433) (lf 1761433)) (node (lf 113038991888536552793096246) (lf 16375513151) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161436819) (lf 117660831105040) (lf 11945836594) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 963882476215304208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 1116994970223247418) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 7305793433487435923464) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 134153036005436) (lf 1286173)) (node (lf 113812943986823) (lf 9298059816646293913624) (lf 113812943986823) (lf 113812943986823)) (node (lf 7986815079) (lf 1004392885984198664) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 909804095509299212) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 111060607123476) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 1116994973108994106) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 117653515911212) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1004411580500721714) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559941) (lf 3252619) (lf 9003074047650059616292) (lf 15944059559941)) (node (lf 4094058533) (lf 963856087935844368) (lf 4094058533) (lf 4094058533)) (node (lf 1794139) (lf 1008918473160097838) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 8707493781512778776584) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838675991) (lf 83565836787736) (lf 129754318340146) (lf 5838675991)) (node (lf 8389107771) (lf 1135030259721961488) (lf 8389107771) (lf 8389107771)) (node (lf 1585337444088922144) (lf 1008916275210747976) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 8707908112678497615880) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730843) (lf 112161125400620) (lf 129755526299716) (lf 121508719730843)) (node (lf 15638012101) (lf 9298167903037351002136) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 1004393985764278284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 8117450174931155845132) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1543577607) (lf 3440975) (lf 7305676355290286866468) (lf 1543577607)) (node (lf 1400875) (lf 1135019264605519907) (lf 1400875) (lf 1400875)) (node (lf 2007251) (lf 927851479636181036) (lf 2007251) (lf 2007251)) (node (lf 16577896691) (lf 12617244732) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3506557) (lf 801734195918815274) (lf 1171471)) (node (lf 11363716799950966112276) (lf 136347495268368) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53332555817037) (lf 1135030259721961518) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615707) (lf 7305649318299359805448) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759301641) (lf 83570400190488) (lf 990899676335603768) (lf 31337759301641)) (node (lf 1548449) (lf 837753097467297816) (lf 1548449) (lf 1548449)) (node (lf 1892547) (lf 9298140910026889052236) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 6936714439023520940044) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 13087146028) (lf 134153975529546) (lf 270351)) (node (lf 129207314784459) (lf 900805692213280796) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117020816129425608) (lf 122605479067668) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440927) (lf 9003001976861882023948) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 891802890870915108) (lf 40133852209159)) (node (lf 33538124898317) (lf 123156241973344) (lf 33538124898317) (lf 33538124898317)) (node (lf 1098999269451923604) (lf 1008926169741606956) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936103172250681444) (lf 1004423676470984774) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971768328) (lf 2953076752) (lf 7305793452179133595690) (lf 1224996691971768328)) (node (lf 135801968418967) (lf 1135007169977434128) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218715) (lf 7527172404258653405242) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084845) (lf 7305712368694143107080) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378251) (lf 900809546141335580) (lf 1062977062656868408) (lf 1946378251)) (node (lf 11953940561512599404548) (lf 83570400280600) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 1135024762163953750) (lf 7852564549) (lf 7852564549)) (node (lf 2105593) (lf 765688906225369100) (lf 2105593) (lf 2105593))) (node (node (lf 1826971) (lf 119859854393390) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 8043681221830785957916) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 1004411579561197604) (lf 16846250155) (lf 16846250155)) (node (lf 3244331) (lf 6567806583544469602324) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 8117333085738890510356) (lf 155653)) (node (lf 2214830105) (lf 136350381572142) (lf 2214830105) (lf 2214830105)) (node (lf 130305886871749) (lf 7600977378459460927516) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722712109) (lf 1004418176631062564) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9739988966106397196292) (lf 3490145) (lf 1098968476816965668) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 1135030264486920288) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248573974) (lf 1117015860944044076) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 1004418179181199434) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570207763) (lf 13086605328) (lf 8707755008982864412714) (lf 5570207763)) (node (lf 135252212498582) (lf 1008908577555300368) (lf 135252212498582) (lf 135252212498582)) (node (lf 139103053766861) (lf 8043699252721969889338) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727329366109) (lf 891787497708126216) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85232590957988797898440714) (lf 963859940924637212) (lf 107764756545596) (lf 85232590957988797898440714)) (node (lf 15369609413) (lf 819738702581776408) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 1135026961187209306) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8117333081340843999244) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3391803) (lf 7231970434992514236436) (lf 1597579)) (node (lf 1351843) (lf 1116992774085738550) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339945998) (lf 1008892085954936860) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135037413930598604) (lf 1004411579963850794) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10403029131) (lf 3285391) (lf 111061680865316) (lf 10403029131)) (node (lf 133603213631667) (lf 1008889885857349648) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843401) (lf 1116994970222805038) (lf 1843401) (lf 1843401)) (node (lf 16577880279) (lf 1099000919389798492) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 10939662352) (lf 7231970451485188653106) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 1135019264605519888) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 918844282663174216) (lf 778327) (lf 778327)) (node (lf 141304224653501) (lf 108860778528776) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569877) (lf 13086605356) (lf 108864805060676) (lf 51131384569877)) (node (lf 8486430125394151096454) (lf 9298077831044803428376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 1004406080123928584) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 1098955282677432332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 134150351650836) (lf 10000343173)) (node (lf 1035927981061849222) (lf 981894683016511560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668770955282) (lf 138546786975788) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1657395039200723052) (lf 122608163455032) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 846767993437749286) (lf 81000833945388945089052676)) (node (lf 7852154901) (lf 1134992876326060048) (lf 7852154901) (lf 7852154901)) (node (lf 67626072694859) (lf 1117005965339246638) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710125199416) (lf 6936642379230459625480) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268893319) (lf 107212584632344) (lf 9003074055346641010738) (lf 10268893319)) (node (lf 8389107757) (lf 702645107840745496) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 9298276015816687157320) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 666609714423037964) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 117658683621420) (lf 9003056050843736145988) (lf 121506572181645)) (node (lf 50033081294923) (lf 819740897712635932) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454227529) (lf 1004411577950584844) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490073) (lf 8560181039900245147660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 8707628904894762926116) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 1008923977362178134) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14161584277) (lf 1117002666804314156) (lf 14161584277) (lf 14161584277)) (node (lf 16577880243) (lf 1004413780731969604) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239495) (lf 3441023) (lf 846770192461004842) (lf 3154239495)) (node (lf 31339772796967) (lf 112155286683664) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 8265042165009354391606) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 765686707202113544) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 1134996726496591896) (lf 1044943972181000248) (lf 10330428900450345598984)) (node (lf 614467) (lf 981868287690637336) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1135019264605814860) (lf 1990851) (lf 1990851)) (node (lf 1153058960071049438) (lf 7748371178268217606156) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 188431) (lf 138551552344108) (lf 134155183489116) (lf 188431)) (node (lf 8634004080183119200394) (lf 85769423536156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 9932890132) (lf 7449960491) (lf 7449960491)) (node (lf 3195173) (lf 738671706507608084) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 7231925398996240449556) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 138546787147822) (lf 6509830169) (lf 6509830169)) (node (lf 130305886871693) (lf 918820093407363100) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 122606687027238) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268778631) (lf 3195235) (lf 8560136017098110894116) (lf 10268778631)) (node (lf 11068532865973856059404) (lf 138551552344176) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16577650887) (lf 1135043453861691436) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 14966997074) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 107214866432016) (lf 129753781469226) (lf 10403094675)) (node (lf 66524279136281) (lf 918844280247222288) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 8265105217603160948794) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 1098953083654176776) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 108864268189756) (lf 14698127515)) (node (lf 47834058006599) (lf 837753101091291160) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 9298276029010826690656) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 801717703244398604) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3522875) (lf 7453367392674450538516) (lf 1089541)) (node (lf 1351717) (lf 900827140340645946) (lf 1351717) (lf 1351717)) (node (lf 131405532717199) (lf 1134992876326748188) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211047) (lf 1004418177033715754) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 3457393) (lf 129753378816036) (lf 13624270987)) (node (lf 1089971177395601554) (lf 85764859985936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1646745) (lf 963880277192015918) (lf 1646745) (lf 1646745)) (node (lf 16577650871) (lf 6272523563778688778248) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876933) (lf 136347495456784) (lf 7305793456577180106802) (lf 10268876933)) (node (lf 1126003273486450858) (lf 1135024762163740688) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827031) (lf 9150512912042392404040) (lf 1827031) (lf 1827031)) (node (lf 139104127525053) (lf 111059801817096) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280084) (lf 102259078152236) (lf 111063828348996) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 8265105198911463276568) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 9127583752) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 8117414146134136815628) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 6272640672762163413028) (lf 11074117765)) (node (lf 1368201) (lf 981896879892283468) (lf 1368201) (lf 1368201)) (node (lf 16309248211) (lf 100063074762796) (lf 16309248211) (lf 16309248211)) (node (lf 8255348851) (lf 778296) (lf 8255348851) (lf 8255348851))) (node (node (lf 112710479093893) (lf 3187075) (lf 1098969576328593446) (lf 112710479093893)) (node (lf 3825508373) (lf 109955994976272) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825607806998102042) (lf 1135024762163740718) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956283625) (lf 8117233999950018412552) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 837753098071392280) (lf 990895278289027128) (lf 14429642899)) (node (lf 16980091067) (lf 8043483061248158040088) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 8043744298613848326220) (lf 1892581) (lf 1892581)) (node (lf 909407) (lf 8117234002149041668108) (lf 909407) (lf 909407))) (node (node (lf 8117288054694580748428) (lf 119859854393388) (lf 134153707094086) (lf 8117288054694580748428)) (node (lf 99739700883462732043010058) (lf 981870486713892892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 1004423672578670604) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391773) (lf 8707773006888699510796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 97867541135396) (lf 13355835527)) (node (lf 128655344099490) (lf 1008926176385433690) (lf 128655344099490) (lf 128655344099490)) (node (lf 1810581) (lf 1008918473160097836) (lf 1810581) (lf 1810581)) (node (lf 9224480056519836713138) (lf 1004423676336767044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113259295359110) (lf 10939293712) (lf 1062942977796014122) (lf 113259295359110)) (node (lf 65424633258023) (lf 136347495284752) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718491165) (lf 8265069186607118663734) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315739) (lf 93467615510536) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 85766403620892) (lf 14764703800) (lf 88520954912905)) (node (lf 1663171) (lf 1134990677302935576) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1135020364117442638) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 6272640659568023879692) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 107214866432046) (lf 8707908158857985982556) (lf 86441664369572614215221262)) (node (lf 51132458688581) (lf 819740901605031964) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 1062972117538930708) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 8117306064141126238228) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 8707664924895688933396) (lf 1335429)) (node (lf 15100813469) (lf 900819991971561526) (lf 15100813469) (lf 15100813469)) (node (lf 130306960629901) (lf 927827292662120476) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016382146554406048989228) (lf 14966636582) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490135177) (lf 3178857) (lf 7453367401470543560740) (lf 13490135177)) (node (lf 11142328850567594852366) (lf 83565970915344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843415) (lf 100063074762798) (lf 1843415) (lf 1843415)) (node (lf 7986896983) (lf 15571083368) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161207443) (lf 112163272884240) (lf 9003074050948594499626) (lf 14161207443)) (node (lf 67623924949035) (lf 109958679560208) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 1008908578629353530) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792886373586534460) (lf 8117414143935113560072) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 1116982328255512604) (lf 120958896275516) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 8043681219631762702360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 129757338239039) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3416479) (lf 846753699786588172) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 8707745989688981749780) (lf 4630585349)) (node (lf 125355399856260) (lf 1008908582051905594) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071978770998050958) (lf 109955994992684) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 122607492333618) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 9003001990056021557284) (lf 7453250302387237781643)) (node (lf 3825623077) (lf 900805692213133328) (lf 3825623077) (lf 3825623077)) (node (lf 16711950489) (lf 1117002666804314158) (lf 16711950489) (lf 16711950489)) (node (lf 66528440295481) (lf 76974940848136) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1677910035) (lf 702645107102547992) (lf 8560181060790966075442) (lf 1677910035)) (node (lf 1548349) (lf 1135026961187029008) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348640) (lf 981894677446475848) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445872513899808129212) (lf 134149546344456) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86322065875085) (lf 109955995164716) (lf 8707773037675025088580) (lf 86322065875085)) (node (lf 13490512069) (lf 9298140881439586730008) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 1062972116733624328) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 7305793435686459179020) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 765702100364902436) (lf 13221798021)) (node (lf 15637717129) (lf 112163273179212) (lf 15637717129) (lf 15637717129)) (node (lf 8929206034056095482002) (lf 1008908577555300396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 129757338239032) (lf 7986896947) (lf 7986896947))) (node (node (lf 112160656171146) (lf 3416479) (lf 108862791794726) (lf 112160656171146)) (node (lf 7852236837) (lf 119852807585808) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956933029609626) (lf 1135026961187029038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284712) (lf 738665109437841416) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7896026202252887867526) (lf 918841536568459288) (lf 891820483057057848) (lf 7896026202252887867526)) (node (lf 516155) (lf 9297861658262689251352) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 8265123241897275113548) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 6272631652368769122316) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 7516553251) (lf 120959835799626) (lf 8117414157133615890572)) (node (lf 120410416455883) (lf 1134992876326191132) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016101) (lf 1004393986301149204) (lf 16712016101) (lf 16712016101)) (node (lf 3522845) (lf 134149814779916) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 9002812838871671652388) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 1117012567442522202) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832672917) (lf 1117005965339246636) (lf 14832672917) (lf 14832672917)) (node (lf 8389599349) (lf 13288333382) (lf 8389599349) (lf 8389599349))) (node (node (lf 1224988445433233416) (lf 107212584452112) (lf 8560136020396645777450) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 1008906378532012048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788972978204) (lf 9150593966940080570422) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846119099) (lf 9002776794681489833992) (lf 16846119099) (lf 16846119099))) (node (node (lf 720660063086346376) (lf 819744752848519196) (lf 1044956066809086008) (lf 720660063086346376)) (node (lf 11953832472922519257092) (lf 927825091356901400) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852630117) (lf 9150593984532266614870) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 8117315066942334484492) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 117658683621422) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 837755300114546716) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 122606552809508) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 6272640663966070390804) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 990873288056438804) (lf 1335431)) (node (lf 1335331) (lf 981891933365026870) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 8265123215508996046876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135037413930598604) (lf 1099000915765919782) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2885902347) (lf 3178861) (lf 108862657576996) (lf 2885902347)) (node (lf 7717969971) (lf 918817891967762448) (lf 7717969971) (lf 7717969971)) (node (lf 15101255881) (lf 927843783054671918) (lf 15101255881) (lf 15101255881)) (node (lf 16712130803) (lf 16375513183) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 119857706909712) (lf 990889780730855474) (lf 1220629)) (node (lf 103916399648939) (lf 981896874993221648) (lf 103916399648939) (lf 103916399648939)) (node (lf 9298167940976811278492) (lf 1135009369001164858) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067180221) (lf 107761266884616) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237069845) (lf 1135014318951071772) (lf 8707854098070271393852) (lf 51129237069845)) (node (lf 127008023109831) (lf 8043699234030272217112) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 1004393985495842824) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 9395699724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 8707773011286746021908) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1135009371618508858) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63227757748243) (lf 119852807602220) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926084186217) (lf 11946156082) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 24740957921293) (lf 3309943) (lf 8707628905994274553894) (lf 24740957921293)) (node (lf 4094058517) (lf 981870486713761808) (lf 4094058517) (lf 4094058517)) (node (lf 51133398278219) (lf 112157702848558) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 9002641686692668473352) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175955) (lf 89620398571544) (lf 134152364916786) (lf 3691175955)) (node (lf 33539064438813) (lf 136347495825424) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821469) (lf 9150593976835685220424) (lf 17248821469) (lf 17248821469)) (node (lf 1056887) (lf 9003056017858387312648) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 112155286855724) (lf 134153572876356) (lf 88521223348365)) (node (lf 13490495625) (lf 1116976278525575192) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 1004400582834143244) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 8560172032700990390284) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 93469494558756) (lf 2617319431)) (node (lf 32438747504683) (lf 1135019269370642508) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728661) (lf 963880277192015916) (lf 1728661) (lf 1728661)) (node (lf 16846332147) (lf 1004418178241675324) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 3539325) (lf 6936777505910978658346) (lf 1140973579)) (node (lf 11363716797751540088852) (lf 138546786959376) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 68725987057755) (lf 136347495825454) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 90169080578056) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 89620399128600) (lf 1044942872669356088) (lf 31337759285257)) (node (lf 2105533) (lf 900803493190008856) (lf 2105533) (lf 2105533)) (node (lf 1892515) (lf 1008918474234003532) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 7231862344203410636812) (lf 2056415) (lf 2056415))) (node (node (lf 516129) (lf 136350381572140) (lf 8707854105766852788298) (lf 516129)) (node (lf 120410282221707) (lf 918820090991198236) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 1004406080929234964) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 8707908114877520871436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 11006312484) (lf 13745036271621)) (node (lf 59927477723179) (lf 123158389456992) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 119854284357676) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 1062972120894373958) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 10939105296) (lf 107763548586026) (lf 1204243)) (node (lf 135801968320663) (lf 900822184887795728) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 8265042167208377647162) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019293) (lf 97865662087176) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959660571) (lf 900827138327379996) (lf 1099005860212703288) (lf 3959660571)) (node (lf 13758963909) (lf 1116976278525034520) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 1008926170815397978) (lf 7852564517) (lf 7852564517)) (node (lf 2105569) (lf 6936741460621285212172) (lf 2105569) (lf 2105569))) (node (node (lf 1237135) (lf 123156241842222) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 8265042150715703230492) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1004413778584485924) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 765693304271880212) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 8560054943508725055508) (lf 286725)) (node (lf 2214830097) (lf 136352529055790) (lf 2214830097) (lf 2214830097)) (node (lf 112713566560397) (lf 7896125283639350624284) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930661) (lf 1004423674189283364) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9740205138888510980100) (lf 3514795) (lf 7231970443788607258660) (lf 9740205138888510980100)) (node (lf 59927477723149) (lf 136350381572208) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134471) (lf 1135030259721961516) (lf 14430134471) (lf 14430134471)) (node (lf 16712114405) (lf 1062972121162809418) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 100066497314832) (lf 111062083518506) (lf 5570256915)) (node (lf 1107986125593821334) (lf 102262098051088) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733389981) (lf 8265060181606887161914) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727329366077) (lf 9127264264) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 981874339434151964) (lf 8560172059089269456956) (lf 10537361555)) (node (lf 13758931077) (lf 7527109335172172431384) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 9298276025712291807322) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 8560054939110678544396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3440955) (lf 103364025614356) (lf 1335443)) (node (lf 1368227) (lf 1135007172595253302) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 9150593952646429409308) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554371768524) (lf 1004413778987139114) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 11476770955) (lf 3375473) (lf 115459727441956) (lf 11476770955)) (node (lf 133602945163411) (lf 83570400100368) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040033) (lf 1135009369000722478) (lf 2040033) (lf 2040033)) (node (lf 16577880247) (lf 1099008066416705644) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876947) (lf 13087146000) (lf 103366038880306) (lf 10268876947)) (node (lf 138001394393243) (lf 1117005965339246608) (lf 138001394393243) (lf 138001394393243)) (node (lf 778319) (lf 9150503904843137646664) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 8117459179931387346952) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 100066497314860) (lf 8117459212916736180292) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 8265069170114444247064) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1004410478170505224) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 7231970430594467725324) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 8707854076080038838292) (lf 11074084997)) (node (lf 1368229) (lf 1008916280780783688) (lf 1368229) (lf 1368229)) (node (lf 14698602707) (lf 900819985864507436) (lf 14698602707) (lf 14698602707)) (node (lf 1657395039200723048) (lf 122608700391480) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 891803990382542886) (lf 81000834017446539126980612)) (node (lf 4094107685) (lf 3087368208) (lf 4094107685) (lf 4094107685)) (node (lf 67626072629275) (lf 1135020364117164078) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554793) (lf 7231790284410349322248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282175639) (lf 819744752580083736) (lf 882808885621522488) (lf 12282175639)) (node (lf 8389107741) (lf 6862891440528599253016) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 8043708269816829296716) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 7231790286609372577804) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 117653516083244) (lf 9003074065242245660740) (lf 121508719730837)) (node (lf 58829979639883) (lf 900805692213264412) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 9396019212) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 8707754992490189996044) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 9002776810074652622884) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 117658683834454) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443400341) (lf 1135017065582231596) (lf 16443400341) (lf 16443400341)) (node (lf 16846315731) (lf 13154115652) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 3473791) (lf 882798990016839722) (lf 5301985295)) (node (lf 31339772698647) (lf 117653515911184) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057741) (lf 900819988549009462) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599019) (lf 6936741458422261956616) (lf 16980599019) (lf 16980599019))) (node (node (lf 84122774184073) (lf 1135014318682636312) (lf 13556596792) (lf 84122774184073)) (node (lf 680003) (lf 1008889885857513496) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 9298276018015710412876) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 8117306059743079727116) (lf 2105473) (lf 2105473))) (node (node (lf 778263) (lf 100066497314862) (lf 129757942218856) (lf 778263)) (node (lf 8634058123378647646346) (lf 1116978477548290076) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266891) (lf 14966489108) (lf 8255266891) (lf 8255266891)) (node (lf 3227941) (lf 7231862348601457147924) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 7305712375291212873748) (lf 1106053)) (node (lf 6509830161) (lf 138551552344110) (lf 6509830161) (lf 6509830161)) (node (lf 130306960629957) (lf 9150503880653881835548) (lf 130306960629957) (lf 130306960629957)) (node (lf 59930162339885) (lf 1004410480183771174) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13490004103) (lf 3228003) (lf 8707709969688055742500) (lf 13490004103)) (node (lf 11068532865973856010252) (lf 1135043458626453624) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430036119) (lf 900819985864507438) (lf 14430036119) (lf 14430036119)) (node (lf 8121147507) (lf 14764728412) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 109962102112272) (lf 134151828045866) (lf 12013707411)) (node (lf 8120639513) (lf 927851479636181008) (lf 8120639513) (lf 8120639513)) (node (lf 15101304989) (lf 963872582355566650) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419772) (lf 7231970428395444469768) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 89620667564060) (lf 8560181066288524214332) (lf 12550627475)) (node (lf 56630687899719) (lf 9150422813661565763608) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547845) (lf 1135043453861691504) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 6936777489418304241676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3350935) (lf 107762072190996) (lf 872488965)) (node (lf 3020201989) (lf 918836589504331834) (lf 3020201989) (lf 3020201989)) (node (lf 131405532684431) (lf 9298275991627431346204) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 1004423674591936554) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3482023) (lf 134151425392676) (lf 11476885643)) (node (lf 1089973376418857106) (lf 85764994203664) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2039961) (lf 981894675969933358) (lf 2039961) (lf 2039961)) (node (lf 9150697582724241866934) (lf 6936606350433440595976) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312389) (lf 136352529055760) (lf 107764085456946) (lf 10537312389)) (node (lf 1126003273486450842) (lf 1008926169741606928) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827023) (lf 963880278936961096) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 120955406614536) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280076) (lf 107214866432044) (lf 7748542345840383574084) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 8265123213309972791320) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 14966390792) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 8560136003903971360780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 91270471270436) (lf 13221601413)) (node (lf 1908903) (lf 1008918477656555596) (lf 1908903) (lf 1908903)) (node (lf 14698569875) (lf 1116992771199516716) (lf 14698569875) (lf 14698569875)) (node (lf 7852679251) (lf 1826872) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771370446980) (lf 3219847) (lf 103365233573926) (lf 85771370446980)) (node (lf 7852204069) (lf 112155286667280) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029675210) (lf 1008926169741606958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018101) (lf 8559955857719852957704) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159239) (lf 878304192119652376) (lf 1044938474622779448) (lf 12282159239)) (node (lf 139100906021021) (lf 8264843990133075312664) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 8265105227498765598796) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 8559955859918876213260) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 123151745122339) (lf 8560280150977884684358) (lf 8117414157133615939732)) (node (lf 99740291179273090748661770) (lf 1008892084880769052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 1062972117002059788) (lf 16712016103) (lf 16712016103)) (node (lf 3440925) (lf 120955675049996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 7748434241857140441124) (lf 11208417415)) (node (lf 128654337392778) (lf 119857707090010) (lf 128654337392778) (lf 128654337392778)) (node (lf 2007237) (lf 112157702848556) (lf 2007237) (lf 2007237)) (node (lf 2007157) (lf 1062972120760156228) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 10939293740) (lf 1098971775351849002) (lf 9346855575561)) (node (lf 65424633258007) (lf 138546786975760) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839492374438441861196) (lf 8265105215404137693238) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846315707) (lf 8117333079141820743688) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805780629) (lf 107212853051420) (lf 15570108472) (lf 10805780629)) (node (lf 1728707) (lf 819738698689396760) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 981902374027870294) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 6936723446222775697420) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 109964249595950) (lf 9003074078436385194076) (lf 1319067)) (node (lf 59928551710789) (lf 7379535384781250838556) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 1099000914557960212) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 8560027921910960783380) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 9002812830075578630164) (lf 1597573)) (node (lf 1319065) (lf 900827140072210486) (lf 1319065) (lf 1319065)) (node (lf 1062970472097464516) (lf 8043744272225569259548) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824868412175078228012) (lf 1004418176765280294) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 900803497552822404) (lf 3211625) (lf 107763145932836) (lf 900803497552822404)) (node (lf 11142328850567594819598) (lf 819738698689216528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761481) (lf 1116992771199516718) (lf 1761481) (lf 1761481)) (node (lf 7986896951) (lf 15838576735) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 113260637044752) (lf 846774590507515954) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 1117002666804314128) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353229) (lf 9150593969139103825978) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245805) (lf 8560136001704948105224) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 1116978477548462108) (lf 127555966140476) (lf 14698373275)) (node (lf 118211393167559) (lf 8265042148516679974936) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 1004379691844468744) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 882782497342423052) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 108861583835156) (lf 1409392645)) (node (lf 1368103) (lf 1008913531397734458) (lf 1368103) (lf 1368103)) (node (lf 1071978770998018190) (lf 112155286683692) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 1004406082942500914) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3277173) (lf 8707908128071660404772) (lf 1155085)) (node (lf 3825623061) (lf 918820090991050768) (lf 3825623061) (lf 3825623061)) (node (lf 16711753881) (lf 1135017065582231598) (lf 16711753881) (lf 16711753881)) (node (lf 70926621122665) (lf 8117197971152999383048) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910023) (lf 702645109250031640) (lf 120958225186866) (lf 1677910023)) (node (lf 4094124077) (lf 123152819290128) (lf 4094124077) (lf 4094124077)) (node (lf 12987084341976450695200) (lf 9150566955237920948296) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9335178535360133824700) (lf 8560280116893024223240) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386186389) (lf 109964249595948) (lf 120959433146436) (lf 103914386186389)) (node (lf 15638012103) (lf 1008889886931681304) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 1099000913752653832) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 7453367388276404027404) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7231862348606289805445) (lf 3359055) (lf 6936741473815424745508) (lf 7231862348606289805445)) (node (lf 1908873) (lf 1117004868713644108) (lf 1908873) (lf 1908873)) (node (lf 1810643) (lf 102262098051116) (lf 1810643) (lf 1810643)) (node (lf 8255332403) (lf 134155384815672) (lf 8255332403) (lf 8255332403))) (node (node (lf 918820095354028164) (lf 3441021) (lf 127554489745446) (lf 918820095354028164)) (node (lf 7852236821) (lf 123151745122320) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956382669815962) (lf 123152819290158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 6936714436824497684488) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 981891931351760920) (lf 909834881834975288) (lf 1253401)) (node (lf 516151) (lf 83565971079192) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 981896876469731404) (lf 1925351) (lf 1925351)) (node (lf 2105567) (lf 6567779557548658819084) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 10939662380) (lf 127556905664586) (lf 270363)) (node (lf 129206509478091) (lf 819740897712652316) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638241481) (lf 1004396185324437524) (lf 15638241481) (lf 15638241481)) (node (lf 3359007) (lf 8560280119092047478796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3244381) (lf 846766893926121508) (lf 1122313)) (node (lf 24741897609229) (lf 1135026963804553306) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443482261) (lf 1008923970718318636) (lf 16443482261) (lf 16443482261)) (node (lf 8121131109) (lf 14966898758) (lf 8121131109) (lf 8121131109))) (node (node (lf 1224996691971784716) (lf 89620666875920) (lf 8707709972986590625834) (lf 1224996691971784716)) (node (lf 100617327796375) (lf 100063074762768) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 1116992771199991862) (lf 15101305051) (lf 15101305051)) (node (lf 9298289549712696230074) (lf 801715504221143048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 878301993364799516) (lf 1062970465587003448) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 981868287690653720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 9298167937122211463254) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 8707610877302113878028) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269911) (lf 117660831105070) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 7527172387765978988572) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 1004406082002976804) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 6567788569145960087572) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1044916484390191124) (lf 1597575)) (node (lf 303139) (lf 1008913531129298998) (lf 303139) (lf 303139)) (node (lf 8707854107422429315212) (lf 981870488190664732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554371817700) (lf 122606955462698) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033385995) (lf 3244397) (lf 8560181053094384680996) (lf 5033385995)) (node (lf 7718002739) (lf 927825091356721168) (lf 7718002739) (lf 7718002739)) (node (lf 16711950551) (lf 981886979388424238) (lf 16711950551) (lf 16711950551)) (node (lf 16712130791) (lf 16376389748) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946329107) (lf 119859854393360) (lf 1044932977064607794) (lf 1946329107)) (node (lf 103916399648923) (lf 1008918473160097808) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 9298276008120105762874) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 8117450172732132589576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129505521685) (lf 3087368227) (lf 9003002003250161090620) (lf 51129505521685)) (node (lf 118211393151111) (lf 8265060162915189489688) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 1004396184519131144) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 990868890009927692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 120956211920916) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 918844288233209928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512453668972421186) (lf 123151745138732) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13577380161132323242088) (lf 1004418177570586674) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42333143965709) (lf 3375481) (lf 801731996895559718) (lf 42333143965709)) (node (lf 7852236851) (lf 1008892084880637968) (lf 7852236851) (lf 7852236851)) (node (lf 67626206978131) (lf 1117004865827602478) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710259515448) (lf 6051198663690790535176) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838659603) (lf 83567380365336) (lf 8707854092572713254962) (lf 5838659603)) (node (lf 68723570860077) (lf 138546787516432) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 9298167929425630068808) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056879) (lf 6051198665889813790732) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638229) (lf 112163272884268) (lf 8560280149878373056580) (lf 103914654638229)) (node (lf 15638012041) (lf 1134990677303492632) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642343) (lf 122604942196748) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 8707745985290935238668) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 7748398213060121411620) (lf 4764803079)) (node (lf 25841543503883) (lf 113260637323342) (lf 25841543503883) (lf 25841543503883)) (node (lf 14832787653) (lf 981894675969933356) (lf 14832787653) (lf 14832787653)) (node (lf 16443662547) (lf 1062972120223285308) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 3359103) (lf 97867943788586) (lf 1140973575)) (node (lf 11363716799950563344404) (lf 100059182383120) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 53332555816989) (lf 138546787516462) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255332443) (lf 8560027915313891016712) (lf 8255332443) (lf 8255332443))) (node (node (lf 31338296188937) (lf 83570400452632) (lf 1062957271447273528) (lf 31338296188937)) (node (lf 17181409440) (lf 918817891967926296) (lf 17181409440) (lf 17181409440)) (node (lf 1990891) (lf 9150593979034708475980) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 7305649320498383061004) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 136347495456812) (lf 127557442535506) (lf 778273)) (node (lf 129207314800843) (lf 963856087935991836) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 1004410478975811604) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 9003074034455920082956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338245) (lf 3408225) (lf 990882084149461028) (lf 40133315338245)) (node (lf 59926403964941) (lf 1117015863829921888) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426781003799) (lf 1117012562409111596) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712114419) (lf 1099000917913403462) (lf 16712114419) (lf 16712114419))) (node (node (lf 1543675923) (lf 4496654352) (lf 8560172049193664806954) (lf 1543675923)) (node (lf 100617260679318) (lf 918836583665713168) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832853197) (lf 900822187572265018) (lf 14832853197) (lf 14832853197)) (node (lf 70926889558125) (lf 8560090965708674318344) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 918823944650850332) (lf 1099008059235991608) (lf 6107144219)) (node (lf 125907840344261) (lf 1134990677302951960) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 9150593986731289870426) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 7231889365801174908940) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 123158389325870) (lf 1826967) (lf 1826967)) (node (lf 59929625468941) (lf 900805694897848348) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224444023324234301610) (lf 11006369828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 7231889370199221420052) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p33877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f40d487cb0f36237c0f485988c9b23343fb41e98d661adc2b681eb03d20024003863b0b7e1d3c326854a912f08ec37fc0350066425a2f4c19b0b3600b406c459b8476485a2ccc56d03d607a444a85e90b961bfc37d85990b361d3a11dc23b10a621a2446c007000617841324869806a091c86945e9912a22d42f4478b8f1621a2432c009000216741c94853805a1e523fcc785112d1e661238f708bd3172c2a3867a880708ec201803321561686127904e8807094c12390d68477066c070807f01c600cc016823b0b42066c201859f0002001c11e87ef0f0a212401a8799005a002400180d9019e0fac05380a921fa104c88685e9220d1e6601685e50f2b164c3cb45e98bbe0f3a2f2c001000e167c11e87ed0f02225401a802f005a3e5c3cb856b0b22172c35c8fc0880700cc01684030b43485c266c0cf014e4172201c02d04c6033c05382532215098e0178035005a483a11dc0e100fe07ac0f481e303b600d40178031000e000c000823b0b42167c11e87ed0fde1e043c28875112a1fe4432826504c6150c2a485e10bca17a42f585c90b961dbc32288a7115222b43cd87950f3221c446f87cd10a6220c3a781a90356100c34883410999168611d819b01c2038c9059217006600b400480070006168406c85eb07d609941e792110ff9213e42388cd1139183e25e84448b43033c05490a484d311e4857423b81c201fc0f581e903c6076c01a802f0062001c000823b0b42167c11e87ed0fde1e043c28875112a1fe4432888d04d2150c2a485e10bca17a42f585c90b961dbc32288a7115222b43cd87950f3221c446f87cd10a6220c3a781a90356100c3488349099b484c29d84cd09dd09a607081e903c6076c019802f00620024003800304d20cf40d487cb0fa21e6c3cc8823100a0c6414786e10ada152a2d0c23b033603840718033005a002400380030002168411e87ef0f0a1fe4424888d0c1e485c06c80cf07d602a485285eb079d183e0cd80e1006a00bc01680070006213c19e827d04d217ac90780d9019e02a4307484f81c207a40f181db006600bc018802d0012001c00181a90f961f443cd87991046201414785e104d20c64370854b0ad61e5a2d0c19b01c2038c019802f005a002400380030a8a168419e82690ffa1e3c427920b1ec6036406783eb01520f3c852520b806a00b4905460f8c1e104c8ec45a18b4215142a0823b0336038407181e903c6076c01a8033005e00c40168009000e000c0d487cb0f9a1f443cd87950f32208c4548805051e482c90b80d9019e0fac054920ca42f00cc90ac02f1ec548463c7884ea41b42941e78847109e1e043c7889d0ffa09a418c873b0dba191c309520b8f2e161c2c991b8a3671fbc46787f8a35f23343f648218fda2334410460f84a646ca200c8bb0ff508ee07081e303b600cc0178031000e000c000834303521f443cc8805051e1784200823b0fde1e143fc8269062a0a7c3074797844a08d2307c00101c2001c11d87f30f1e21143f78785111a219442487ed0f02227444a8033005e0d0c01881e303b606a43e88799100a0a3c03f860f0f2e15b442ac59f0b951e5e00080e1000e08ec3f68781113a1fbc3c2884910ca22343f9878f108a183c4108033005e0d0c01881e303b606a43e88799100a0a3c3e78797102a01f400488550a9615d418882e090ab038c0cd8855005e0d0c01881e303b606a43e5879b10d607ac0f28009000a16942d3920a90ab00d4019802f006200b400480032422036406783eb01520f3c9068385205a11748d7460f806600bc1a1803103c6076c0d487d10f32201414787cb0f36237c435819b00fe038c0f581e5006a00b400480070006000442a854b072615ac2b6860f079e483490892130d221212909c009000a110a906c0cf004602a411a90a490ab066c0f581e903ca00d4019802f006200b400480050a82167c2d085a50b4e1d3c24287690ede184c1f580d908864842200c033005e0d0c01881e303b606a43e88799100a0a3c2f088550f9e1e5c40a87cd0f2a230445487cb0f36237c438886b01c2001c001800105da0b9414e829b05c209a42ba87f70ff21fec3fe87810f0a1e243c7889d116a1fbc433884f047a167c2d085a7241a100490986130c8e1dbc33d521383d607a437f86fb0e9d10060cd8035006600bc018802d001200141f5840101b2138c2229211a422483e112920ea4233cfc22e8f64a41f08d42c385931f7948362ba80e303d6078c0048003079e0f4c30883f3241a132439d86c30cf548360f581e500120014905c485088548264419207915e1ed2313c14d02a200aa311c6270a9e188a902c14f029600aa901c145028600aa900c0e101f147fe0f481e30dba0c6c389882311c223428fec6310ee6148c070820f0a7221f4441879b0f3221c43da88ad099603dc1fb864481e302f407851fb844e09aa8fcc10f0cc20ab28fbc1f103ee07428b4c189031a0f9a8abd1f722d20ff48ab51f787ee0fc48af518387fa460a8fac56f0d7219ea895d12b23ea446c15f9172a3eb0b2c159913ca257449c8a482b92335424610f8232854b089c2ac82a5048941ae8fb91f520d6424415a912aa3ef47dc16582b3058e41d2835c2b9059e41aa8fad1f523ef47dc15f82d520d147de84282bb224547d683b91170586454a8f9c06b00de08021bac36106e9) (ReplayFast.packedGroup 6 0x135629584d4a2d30db48b4453f8a5214fa94ec36b253909c6114827083ab08ac0ea52ab8b061a2a954c163254f22043e0c8c50f811f663ec81eca54b00fc1bc52a38ab21a2a437c88710dd206e462881aa54301ac10048b9907622e294fc0ab04dd4a7603985b907514a6e11586eb0dca0ac21bcc36106f14a661048889035a1f5641887d4a52f06b414381aaa52b1bac196453b8a4214ea949c14705fd3c5635d8ecd9102230e46288c29d8b3b1476681a5034e3aa2766cecd03423ada762cec51d5e068c78a52918ea61d64397528f86da17f42b4528d83de07dc0ba47ff905e1ffa945c1f503fe05d2944d285042207dc0e752878eaa17b439a45b78b6e16cc3b25285842205d2941c6eb065d4a063bc835e900f22643d1c87b0f451ace3598806a4ff038414b46558b4a1954176854b047e1e4c449527d8dd60cc293dc18b03a109c62fe80b304e149e63b486750e2149de2b885caa4eb088c04c8266a4e72c345fb80bd18b11e0613f8780a4e32ce405e8c269f972d4c55480bd16d53ede7db8fcb1f760fbc7ec4fcb9f6e3f2c1f68fbe9f9b0ecc2b883789f970fcc7dbcfcd1f960fe47db526f80a204c2936cd571aca13746ae526b8ed61c42934c65d0cc20cca933c3f507e24702932c03b06f5498e11180a104cd08d6112823486f715dc1bd478187fa15dc2f083610446026401d8780907721ec41d52618b221a2a11ac04d0469497e2c487290d15497641e87bb905e1eea92dc3f907f63aea92cc5570ab21bda92bc54f0aa21bda92ac77d04360d7a447c77d0a7d1fee3bc87348f6b083c3b985210c620d64070831310fa220c47088af0fae201c46f87b5115a494c14b80f701f21914323825b0b3e017404c802f0bc215b413387fd0ff621ec45d878d111e1fc4006854b047e04f434b81ed0e9e05dc36b8330a4a718c41ac80e1052949463b586db0c1213843898645249f234c46a88a8a49b18c43058644a49714843b98538a49319343f15247a45a1dd43b2524586d614bc29683a8a487490c305860d1ac1490e6368609190d490692091bb0af647aa920c5750aee46f291fc11b08a90bce1ab82f2a47b1e7c41a523b806a0dda153c02b240a0a9c18143e381520f8a91cc18d03120f8a91bc8e1100d48d62908539035648ce43f923191aa1f32917c6470d66215a916c6e70dca15a2915c4df18d503662fa863881ab035400880d8a45302a41f25223a45246ec91191aca45348a41f883ef1fa548a68ec83fd1f91489e0f180f6a44b1ba42848734899705fc265522387ee0fbc7dc52218c62191a90fc0a907cd4876376844d09a5486e78e8f3307fa3ad290cd21923760fec7e9521987f20ffc7dc52179f9e478c1fe91b6a4271604907c5f10c4122164438884a41b1b8c0c18318a41714ac37a8764a3f3014c1c451078d0a1cca0eac66b02360ab20e9c1d303de0752432c54b10ca185a86bc5a700c60e52467c7e50f3f233c3cf50a790660de27e0c1c901ad3dc641f87e6913f1c141ff8616912f1334419437386c20dca432c89d119a222a429c04301a521261b0837a908f0ddc30b8841906e20fe45d889e8fef0704067478f90761e3c3fac7e921211e0613387f70f0220cc1bd47ef8d5a054c18147ed908e23344194233908e23343f1416d8076088c13b857f0465059e0b6816704011e262bd803f06f51e1633486f5055d1ce610481ed0a6e1f5c470887c8dff0d9c32781050889184e0648847119a1e9a307c6c70d9a1d922d0c04f0711166e09d869102ca100e36182698f8a221c46442638dd2134a11dc0a7019d07a636586d30ec901fe1b6807e8217177c1f9861680ff17f405983e48013029c1374005821a042c100400180fa01fc0708001000a07a4019800904d200c40168feb01a602a405280d9038a11940958e03214a42a485384d1097a2dda0f4c6ff0013214c01a8225005a46ec2c68234800f172c11d87ec800b485c3098262800307a4070807f00fa038c06d80330062166c3fa8feb0fea000437f8369006600b40048003000a0fac20390a51c06177c1e788490f0a1fbc420840310ca413c84e822700e6001c0da81bd019620fa003c37d17b5001601684790c02036406981c50386029c0548737215242bc82e90890e724292000c7f5006600c47f588970fea00cc0168f710066002400183eb080e104485290ab2152177c1e7884910961e143c487ef10ce16840048007000a000411e854708ca183c8534f7181b2034c0e281c3014e02a485290a92112417409583f304fa2d7a39cc70704fa0fcc63947378e6e1d4439c48b580e200aa44bc7f50dfd21a611591f88feb482c42987f4908b051c0ba483f8402042c01547f5805a1e5c2c88035237a00d4434856d0b3e100c3f68781112a172c35c9158886b14bc21a47938f261fd23cdc7f30f3321ec422459ba42e0384309859a8d6f1d3c32388df0d6723844534613805e00c42388f4a8bd3091c7b945e5919a211a2cdc07f04c700d401782630bca1e622ccc5910f2d13363c0883e8807001c000859f047908ee466889483d300cc016819b0476166c44b81e901b209a620990ac83d3225c11d803300623fac13485e907d600cc11d859b112e101c85285df0006002407183cf10961e2444788470f02227420890a90062100c2b6819b00fe078c0ed802f005a1c1430b8613099a)) (q (ReplayFast.packedGroup 6 0x73a9b8c63101c2218442b87b91022229c9b8537f8ee6083c29d937d8c62038443e8883246e481c4569371a4a64dc407b48d383061b8c469537b8f5a228a9bcc6a50ec90f161e293778c6610929bac6650ec94dce3198294a4f7084c93d537184fe19129b7c0510f2d1f963fc87e4a6db48443ed46f38de60cc29b5c3491f614da60708631214d4d9e903936581c203da9b1c76d0a6d4d8612d9252a6bf05f49aec6dd06354d6e2f992aca6b3097418d5357905e222a9aac86d090914563bb8514a6a7020c07c53518dd24d3e0c692f6a69b083c041934b8a764a9c0b25349819a04bc0e653478ee64acc925534588b61cba9a1c0bd266d4d060fc8262a67f1f043d9533d8fd620f299dc08301f64ce6904853aa66f038412e80f7266b494c999d2370f5d4cc60fe8174a65f4814182532d889e098a995c0e7084d4ca630590a6a64f13ac97253258dea135a991c17903594b9610480bd24964b9444181e3240e03da990c07702e94c7e34c814109094c760a38302a5c318bc970531b8aa20ab2068c04b01a14c660ea8332a62f1f3c3e08162a62b065c26a5313a4621f62988c71311bb1f5446e530f850a3e0a986c1830dc60c6a95fc1af257e03da985d21d243d4c2615182fea60f051c1825305873215a2981c3d509a1489e91381aea60304ec0b252ff8b5a10c297ec18d09a94bee3178424a5f316e41d352f787aa13527b8cf710c2d4b9610492e4a5eb084409581cca59b4b3432252ed8ed64bb492552c98dba2314318825d114e48dc41192c9052947fe36e871323fe234491b8294a5e70854289853ea5e322c432352ef8a1614fa39fc3d50c93065c37a84d48c87192439f8642a5db21fc44188b7115a4bae38987470c894ba61be8420a597221429d45158a2a4b2a973c61b0d121cba972d24b246606ba971c885101d4b860718424a5bf481c07c52dd88de108296dc17d035d4b6605480d6a5af06bc9198536a5ab1ba426a52d38c5e0e3421352d18186183414752cfa4621efa966d2c50a754b2e10a853ea593078c18d52c78a1e0732962c88511613f367e680f8a58706bc960c0fb257f481c3e852bd8f1620e295dc6db09914ae61f89096a56f493c38952b58a6e4ace389927f916e21fa933d24b24cb482407c524d90761f6a3ffc7ff0fb948ee3ef887ca46b1e4443e521780ca019c10051fd8f1a1f6a883c1ed1115429e07b86451f9b1ee445948eb88560ea2474c0e301f1239e3b684eb0a6d2396456864491c720b4444411b823619ac15748e190020a2a46fc7110aea1c4a46ac57b214d1ce62908738908f0d8442348d389b647f232ac2210ca923361049234918b1dac926489f8aea227a45ed219242d03c610380f091770fdc93348af87fa4992447c0351f9909b6113826c910f0d6493f487b8a52223a1bdc36106f5217e1b0923a8997148c26547f780861fda418c775220d00261148008852b0d6414a42678446099a132c22304c90f4e1b283d287230d8c1c8439586c60e5217ac35705e908fe110823e847b088411e429786b20a5a148c35905210f3e1b283ce85270d64149437786c20dda221c36708850e4e1b18392887f0d9c21f444186ce1102212c52708491f3641887cc905b20c4416481f9062207a408c83110211f1e41887c68f7320c43dc41ed910e07b23e9c8870fa520be443885e8f6f221c3db47c5910e1f12006c82f00191fae41787ea8f5b20bc3d647a5905e1e923c6c87b0f191eae43d87aa915b22bc456485d915e2172406c8af101920164578804902b231440a486d918a21b245bc8d511a521ce46a8872904b2354412481391aa204a400c8d510011f7e47087de8f2323843c8487191c221c2435c8e110d5215e470885690472384411481791c2205a452c8a5116d21e64528878830b22ec0c24877917621da425c8bb10951ea645d87a88a9723342a5477f919a1dfa431c8cd10c51d3e473874e912723ac3a7489191c61d3a445c8e90e9d1f86472874e8fbf237c3a7469b917a1a6a2a5c88b0a951f76449854a8fb722442a541ed8fbe07b23ebc7dd03d91f363f081ec8f931f6c0f647918fae07b20c2c7c9030900363c8800c8f1b1e3400647878f0e00323c1c78300191dfe3bf800c8a730824290853910fe23543e6817d035a234c36e871110fa238441192b1858a0c62957c42107cd0c5e1aa831686330d5418c431b86aa0c6a264c5230991120e29284828903149424044858a4a1212213c527084d0f361b283cc87a30d941e843cb86ca0f2a222c367088914de29085368a67148429945358a4214d294fc229253d098e2958262a50f1d6c943528f84524a3a925c20f2495498e2f59262a4730db491c43e386da0f8a91fc66b247d487e1b6921e8f130d843c4478584561e12906c355241948a61b69228a1af0d8c86b51f986d247e22d0c3690b414876295921c887314bc21c426b845209aa137c22904dd4ab6114826c87130da41c444cf8a56133a1f4c36d07d10f861b683e0886714bc21944318a5e10c221bc52f086d09161138244a3f702ac8fd42a984560aa2156c22b055911561b78454874f0dac1d344938a5a124a158c22b05610aae11582aa855f08ac1574273845209ca1d4c36b07510e961b583a487430dac1d043a386d60e8a1f2c36d07c90f9e1b683e689af14ac26b44d38a56134a268c52b09a1) (ReplayFast.packedGroup 6 0x14ac29785f107c153ee296852f07560ecc1d68d971b8a53e603483a2a9ef188c30f85f1083153d63b68714a9e71bd40cb8330a5f301cc97c54f19d9a1afaa17cb4d285e2d3aa77d3b50b9108f6031823ca96f026c1fa94b6a9db09dc77954eba9aa19343f19090a9d3152422247f5850a1eac3fa54e7863a09c2a47d48f087d539637484cea9c717cc31054e18be20f92a6fc5fd07cd1f963f29090a9bb167c02e823ca9b70c7415754d98b3a0ec402f8392a9af177c1e754d58bc209fc93a54d38dd61cc2a68c59f28091e4e3c987dca99f0ff41bb54cd8d5a50c2a65d2bd1091532608494c88f1f1e3c42454c98cb21112a63c8a5114153163c9883ca987066c06b54c185520aac00985510f2d52fe009802101a552f600c80d2a977004c01080d6a43f103490f54b9850a424244fc5e1113d52de25e83d0a96b0ec4a4d410b819213940854807810e201c2e454b381360f3aa58c59d0b9152be064937b021552b63fe87ab28f152ae36885daa95300d41bc923d010d498e22b84d48fff17ac3ff9262a94f00d441e88350f4a1fe4044830d24ed522e956948b04d51f2640d87c8a94b155c30e54a38a9a155c31054a1827646c4a4fc26902c55276a3686b3110d526e02f8088a933157c345549780be0574044549585560aa42ac801b0489031e04c80c6a9271f74a48c7eb21214cf699e9090a59717842a5481d8bd60f3a17ac2f525962072221c1050c9e110aa47c78b1085233e4679090a91b16e40398244a917155c00c8244a43f17c490f548981361fa43d580c8872316741c85487890e521603483a6a90702842f583d0a90317c430e404980920e22a3fc58507761682a3ec661055551ee2c68234a8f302640645477814e09aaa3ac3b10b3a017c1ca5473875a167493b54718b5a0e9aa37d209288d51b63188644a8d70d5436e87dea8d301043c78372a8cf15641d2946588a6124a9bac66926e9518e36e8712a8c3406c8b982d920f9517e34886baa8bb171c321545b81ce4ddaa2cc69102761212a2bc8db110a14ca9f2c4dd0db61db410488e7068e4f92a2ac05d006a022491e8374916b080408a88b4a8a71a4409d8771041a058c3de87c510d6232424286c3071616f41e05451832e1bd426945118eee1442a27c17d289b1b7418c487b843621eaa25c76d09ba14da9ccc20f273151261be847aa88f083c29d535f869209749af544582761a4424154439036209a988c4ed262122464128890a8831fac3ee543f8afe0de2a1dd27f0e294c461a09310a48750ec9218c82a87b08240bf84df25ad4f1e10493c685eb0c3409c869305e950ee9218d8b0c223572230c46109ad50e634891b111922214437853b03b2120aa1bd4351902137c5ea543589ba13ac5e654338c161c52a18c153092550be26e8b54a3bb1b6c95a51b18d221afa0c3c187039504667db88bb23620ff48ee411582320454100542d8c1a18246464c2389ce13a426d8c2299d304e409d8ce8a8571dc49a5c20d269550a627e853ea84f062c1985425831a0f6c26a538d8a3203341c38420a713020c9c642a5854a4e22a11c51926924fb401554218ee6182c36d84dd0e25507e45c867aa7b705049ed541d84ba4c32a0dc5db04b150660539416a76f4edc1bb54178be609ba9a8c50526a150560c59282a8274f640cb931506614f1637193c4a78f05f437184df06364f1c0d7530586fa145c37483d525ee4b9c267841703f2113430c93050865239627686090ed6082447388e525694e0e3ef9382a44f081c3db87d3244d503e05f940ea823038ca07c207281b239c9cad20901ed04b63b9820f2729049e093812d0055502e9c380f6a813083c99cd33901f1501e02180cea5834b040d452358a4204ec91a853aa7ef4fdc0c882a8a80b017411f5403810605929fbc1d527ee0aaaa00c5fb04e54ffe090820503594ff636d8712a62f4c5c0d953fba7f6309c2768d5ea7f713ac2738c0ea7f30abc3c2866b09a54fde33484d2a7eb011404b53f381c23f3446253f190ba220a9f7c2ff0d4e0aba9f6c187025207329f5c29b24194fa614d8318a7cf043c15453e5a4fe1c429f1c0e301c233129f0c45508f547fe12e91fea56b1db495a53df86de0db426853c584ba494c9e2831aa7bb097492953db8d320bca9ecc3dd27af065426a53d5812e4f4e00d8130a79f0f549e752cfa59e06a29e8c76b040e182c9aac0bd214d216e9aa885aa79f1d443aa93cd89aa07e421a53cb91ba06ba9e4c4ff0e7d4f1e3e9882aa78b2094404531182fa1b7498881aea7871f043e452ed8c164bb2472c8830e8e23929e0c04b019d14e62758538a77f0a64181536d884e10942ce936d07a14ef60c08318a7771eb441e532384ce01743c687fc823f047c99153b986124d329dbc5cb276b1fe441a53b3a4fe14da9d8c5b5074d4bde37492f6a75f0e6c21953ada46206ba9d5c21b0efa4bba98ac26f04d617f498a53a9808e4e9e2c68796a56f4adc4624481827614ec24093a590da22029d1c6eb2743096c19845118a2214fa9cfc46704c54e7620a853ea73748249b2539981c603da9cbc51708414cf699e8378a72b18bc07190a6a72718249b4535d82fa4d729c8c6b30c894e3e0c3818900554d761a0935ca71b04e40b2538b831a07429c4c2f705594e1e90387d6a70b21cc42c5383914e19129c0c1870252))) (q (q (ReplayFast.packedGroup 6 0x2641fe803b0ada14a428f852b0a5e211c71583770e061bf43478833107a20dc32687ad107e53541329479018e18541aa84e509d6038431d8d6926ae4dda6eac6b11d4a37547184e6f84fe0ff401d845d0d6221047508dd50c9e38aa420c361113e21044574e318bc21ac42b688471c561be432592609c571784111856d06c20ddc41988370a9620fc2df86148feb3a546f687f50ae215bc7398e6e8feb00b46f687ab1c1214ac29787f507c2153c9b747f58f5638243fa802f04a236d23fac3eb1d2a00b46f687ab1c121fd471583771cde164c9b74e2b9bda1fd441a87f91c6238ac2e58e550d7239ce23c8ea69c6337b405b8d9588da10823d5cd950f563a62715c52d0a5e167c2ce8e729b27008409847f58756545c73e83ad08e239ba3d5cde71c5600b46ca87f52a4638c474a87ab07fe0ff474884751cd11eae2f080390ae614a42958e890fd21f9c3d5883b107e51e46c98617033639a437c851d270d1fd6715802d2a46365471880391d2a15cc1f5942b03361fd2a15c3eb1c5600b4a918d951c6200e474a857328561fd63fa9478a85700b46ca942b1c5536166c284df1b154e1e01c85731d224e1c44f84791d3d50ae74a846d07d61784a918e310ae650d430b942b1d2150d601c8573270d50ae294852b09ca50d463d4e2b9c5600b29c3c8a30fd652e2715d5231c553a2601c8573297138c614282771c61365601695231b2a09dc7154d95805a53f420283eb00723a542b98e89107a3652744c0391d2a15cca484e87821e04c2742c3b310bd39ee20d851c9ce739f494e8e1a9c270ecca53402d805a11b46f34da58be609ca6cace691b270ddc52dc3b3075a39dc0838dae8e03167c2ce8df1253a37ea2a4d38701f100b60168de6827f303c26f8d5e818b300426f8d3c805b11c4748802d016e3a543ae875708ba39a41b0857100760fec062813f1d0a3a243278849106615242a5821f1bfa53fc397841f1d0e1c1452d45498a5a14bc2cf859d1c264a74739413f9d2a15c409f83fb007652dc3f68848818b11740628e8c827f117474640c5818a3a0a083c52d0a5e5432062c02d1d3e15240168e911cd20fec01d8e950ae221244198863097a111421f813f01fa002c2f2809b079a54f42f588350ff220e443c88a5107a1eb42ee8545016e041c3808d930cf61c241678d951c1e36846d28d9f018a0c7400882729c1f15c41d985ca9b2b3a543ab87610a5612b436a8da3076634da6c9c571109220f43d286b91b26055c6d183b30111364e35c86b10a5214b425c84190a5214ac6aa945317391c0604d80b70a5214ac03b804502e2031435c84191aaa50ac5ce40c58cf61c04098819b018a13c40719408820f15247488e6907f600ec74a8571109220cc43184bd088a041c21f813f01fa179404d83cd0bbe20e443c88a5107a1eb428f8e7b008a05c4707867b0e0204c40cd80c509e2038c107853b10fa1e446c994ff1b29383e0b88e0f1c0539ee7488e6907f600ec74a8571109212f42ef88350ff202dc29594c92a760ecc690841f2a7e1ae473d553f8a8a172aa9dcdb529fe366aa64ce911cd20fec01d8e950ae2212441a87f90a8a0eac2e585df1d2a1ae472a8e7ba9fe37d2707d26f033619d427a4deb8a5a14bc2cf859d1c1e4a747314de387160f026efc52d0a5e387494e8e7e9bab14a429683ab076612e40b88db2990314b4297859f0b3a386494e8e7a979b042c29a45438be6187a231c7732599042e9628644805b02dc74a81f503f611cc6f58de3039a0fd404d810b1bda00b42a184631bbe15c401d9511106620f43d680c9034e54ec6ee45439bd602dc0fa81fb039a37a425e85290a562f3463d81a7286a37743948c80805b11cc6f58de3021637b474a8dd5106637ac05b81f503f607340858ded1d2a0d94a9f87290b120d4c22d8de9005a376418e8dd704ee374c3cb805529ed00b625e94c910ce212ca5b8543005a374c15a8dda805b1e5c01680552a22377aa9fc5891bba0a046e9879704a201546cc888f1bbd37562c48deb1bc60fd48d7953f1bba0a046e9879704a2091c01680551bb636646ea8ddf076601742cf823f0ae2529c424553f816e07d40fd81cd1bc654ec6f5553d897a5322a9dc72910c617941a9845b1bd212f4a5b94c90bd6376418e8dd68217026c1fa8e950a5a14ac2b685df2a7637a4231865f1bbe115401d8849002620cc41e88370bca1eb441f83d102160a142cc8dd2aa77177c1b294b70bca20cc457846f1bbd54e63309537821e0aba085c09b021554d62c88047808e1e5a9ddd47927760deaa99c8c30fc10e4e03185a7072554c676686c2aa5f0834a96c1630f8254ae440853a80070fbc2ef88670f16212c41c83d100060dea922c0692489184e30983d0aa530fc442455278ab20ab2a92c1050249227e13f889eaa4714ac29780b30bfa0fa2a90c661055d547e00c80ceaa3b53fca3d81ccaa37164411a55198a5a14ac91f55178a5a14ac29783a10746155c00c83e88f1f01043c75515a9fe544ea87872eaa230fec424542fa85e54445d784eb1769544626f84e517754dce0739372aa1f01442cc550d877253e2a85c2092a0e14da92ed25d024947f6082864f23f954263b9924b2a0f4b1432355058dc622449f55503821e49ba91fc36f247d5406296852f293651546e2929d1b7553fe2c6936ea9fb) (ReplayFast.packedGroup 6 0xcfc9644539867614e28d2c5a923494dde10493769d4b083c7524e5389be394aa5cc0392971165e2c48596aa2300eca944dfd8ae237f2a86c03b2a210f1607383c4a69314649a452e78a2e4b9aa80c349264d53ee2bf94fa9e37053c78d53878d5a4e1aa32c6a528c9513e1a0944ea8530854a1454258a0e5092473c20911cd4bde28292f6a69f141c9a748af86c222ba447c361111d031e08e80c6a9f701041bb4e858ae23a12a7cc04f080e4b62a74c3d901d210caa64c5a90b561d92a54c503295152de34982f2a953111ca53c18d09a5525e2ad85530bb5524603883a2a8cf07dc0f881cca86b006c0a69466a34b17b42c085689e4b01b41004f1b84820c12467cf1b119e3c941d891b8919f233c78e4f1ba34a233c78d51a59e4a4692a18c3ad213950ae8e683ad23d13cc679882c105b244f2798d04505864042792c3b3075e4722467cf31075a3c92042c8cf01094ed69ba82aea70f116ca18537789be14da9abc3ed097a54f427a931b90ee219a965ccd901c22ce2952c29b05b549de31a8568a48b13e41ea93cf0a7e07bc0f984d50eb610d2752c0e1272a492a750c60b0ed61912744c0e30c5e109a73ec0a704e539de3aa875b0e5d39ce0be83390ee2082426f8537110221f443f88c3104648c4362920d058a06b2737c21306bd39b631795089ca705fc7154e41841206b271bc20f289538ae10481ae9c4b1dc48d84e0785b20b146f94dfd875a4a926a6c52d0a5613a426f8d4c982f14a4296852b180e305c26d8c189b9713745d24db9897a3a0a6cec52d0a56197c22a4cf9849a38521cac6610d1505b60b6846f1cd105b66b48d9d02da372c67c8703075a15c4222803f020a0de441e88350f761fe416685cb072a36e26cec16d1b9633e438183ad0ae2385422285bd0f5a092401f810506f220f441a87bb0f4a1fe4a4b85cb1b2e11ac6ce81a31b730c3c092439588d636e40d18e0682db33e438183ad0ae216f41ca80411b7e00b41bc82d3107a39143f594b902da395470f8dd58b1217cc2cb439599f236fc6e587031c2a37d41ca82491b450e561d684450ae216f4016803706f220d43fc85cb0b921dbc41e87a51066218c2f284cd020a19bc03b805f29b20e54a54862f2362038c23588c91b3a20bc6ea84249b9733e422d8dcb1bfa3942708d1b110d622fa6fec5bd005a00dc38183ad0ae20de441e87a51c2a00dca4b8db1059a09247024cf988b6385467c8d691bfa091c1668e049bfb33e422d8e5099f335a467c8e11007e1c0c1d6857106f220d43fc883910f2111429585cb0d6238ac90f85891c623894330868b0df21c9c6fe8e33859a0b4c7224e2b9c120b3472a4dfd9bfa381c71584bd07da13d2718c58924be1ca42af861e99f3384438183ad0ae238542de87ad007e0de441e87a5049251ec6da94971ca917762a585dd19f138be3b8943c9c57381c0d28df69c4b38946f982d31c6d389616082bd1bed384670a82470e060eb42b884731bce00fc1bc883d0fd6380c84882d3059a0b0413c8e351c3e3914706c31d28ed37ae18e83529bab12f4a7494b69b67008400980ce9b3b394c6d98c818062525a381c52d0a5e385494e8e768e0314640e645978e52187a2a3c1c3278111162cb859f0b3a11146ce92450a8e379c6e68e0d0e05151e2cf859d088a3674708854704921c022a3c2cd1b99150600d82ac888b16742cf8dcd1c1a377c6b4859d0b3e37347068ddf1c4a37ac1d980350a82151c166815d0e021644235845b06f232046ea8833107a041443187bb0f4a111409284e3034608d4a804e258b3a167c6e68e251c1b16f416782d11c1938962378dde9c3311c46f34e0d8f5a1c026eac52d0a5e385c94e8e789b3b14b42978da9253a36726e6c52d0a5e392494e8e0c9b7746bc3ce47018a5a14bc3804d858a5a14bca7c4d6988e6379a67cc52b0a5e02a41f447f58a5614bc20383e28f5b031c6f3478184ca0dca063c46d018d192e111856d2595031e3ae87570c96379ca898de70c9600b406387811b9a373c382950f1ba11e060ff8761048e0c143ab81f526de15441af80510f01031e6f380510c9600b474a87570ec2166436a80c71d4a394c35c82471ca607fc3b083051c3233e41728e410f57043c98d936e818f1d5c3b080510b321b5474a81ff018e4dbc2b585510b26091c12883050f02373c6e88dc31b76365c1fc94fb0b3e017442f8dbf0d72529c67c47818eba07ec0e18353278208ec01082ad066519ee6c28c2c8c9753fc6f340c78eae07d41af402d8f5600b46f394ff1c0500b66f387ab1c061fd4016846d018d09969da9276818f11c474a856d2a46031c1328e2f1c460d8422e8e2d115e20e441a88a50ff2192c32786148c97548c74a87ad24ee51cc1d595171c491856382867a84cb11c474a845d04ca18542398e708c2b3a54238845d04ca1eb42b686150c9611cc75186590f02390c18995368f5b3a542cf859d0e0711cc6ef461586c21784111861484cb1784111856d04ca0d844208c811d42193c30ad24d115d09962f0827f044615b47358deb04ca39b2063c4711d2a15b4a91845d08e6031c7118e6b1bd639b4738822304fe1784132c36707fe1c143278864818f1ac4a9183c304ca031c71986b91c3d031e1fe803b04fe39bc0638dd484cb14a429683ab075a0ecca8b84b902e236a2063c5e104fe)) (q (ReplayFast.packedGroup 6 0xe6c03a563b8cbe4982b1cc1d108da072ab1bd17320360b5c8a453b389d64eca8abc7630226455ab1ac55d0ac618e2aabc3552aad56460909590a4c716c41d444d7a4c6135ab19c3f1206958c630492b4ac5f1984156561380de584ab16c30f2bd558ae2c295e8ac53008415756278b620e8281dd03b20860fbc81742a79e360a9aac7c2092b1d58962c095e8ac4713b42728d54ac271d6c3b187552c25473e8e783af237d58863309260ac3f02940518200ac3b013c067561b80da0e92ad3c691071a569c24256198bee09bab0bc29b27b558560578200ac2716dc122414182825832b08c7692c1f139c29b55578a42555c9bb48dd8db613940bf88dca47748ec29d55db8cea1dc4aed560d89be05fc39c5319a8a24c5498c560baa8a1b02b04c5f72559527e348813b293e1b0ab03c20902fa56b44718316ac0b013411d5603877a105aaf3c5032bcd55de09c86932aed58064db89b30ad14cae1c6853b27e24caa228c4510cd957fe2ac855f0c7123760d688dd24f157f609c86932b9157ee3b6812109d65642af5c7692bd5231e3b786750c12231c35e55eb841257aaafcc1f7066557de22683d5099d57d60258130abe717b430f55f18a32074aaf7c22704560c02af6c5f7001157ae1a395eaab23081429b888110fe1f04918959102c557ae27586752bb7576c29b55e98b52176aaa0c5ed0c4149de31b9276898f131c21252a7a54e05828c9d1932a824622af3c44d294d558e09c820d0612558aaf2c36f06d62724a6689a88cd708ac1b7866b0ad1578e49e89410ad1427e4ee89e10ad1274e4e889d30ad11cf684f83af21311b1607184268d831b1439e86c0abbb1db4aee55e181da0802aefc6932aa20a6ca9888bf03b2205ca5b55dd89ce14caaedc88110fe230c45b86bf0e8a49e2715ce2b0a695766061943cabaf083409c92a8884f050421355d58db605fc38895d391ba06b2ae8c8250fb1378e03b8de2a7674ecca3155a38186568a213c38d0d32109aae6d5cd0971573e8b79163075a4562ae6c4472999572e28492fcab93527c35f55c581860484ae255058a465412ae3c0c1017a2f72ae2c61109da06c446e8714ab871dc429d55c1817e2f1aadfc021003603b2954d2a90a69442e88583b321f90c1e0a983068a23086c28855bd82420d1c47384eb110221fc3e0923102c2078472054f5a76653d2a1dc7710cea13ac4738347287556ee396887aaa0b0d5ca825299a53214da798cf31215e3fac162906c9c5748cc71555b99fa21ae47ea55b79d6a3f441d98fb8ab6b04840b155b38eaa1d7c36a485b869a0aba213c85b084d50c6a1890aaa85750ac8de5431a862425a3cfc139296d1e0e3cf8782ab63082496dc33d25b50bd63b882f4ab5f048496748c1916e230217ac20d05e956b63b9853aab571dcc29952cf840a4b3c0b155a9a53a0f02ad3c1e5084d424e1d983b12125569676e9097076642aaad1c121036156860208848ab3f00140aa559d8d260c3436155438ee6550c29d559ba786058a8abc117040109a613481649f37455c7d18f9707de3e6aaccc70b0e0e45e237dc6fb0fbd565e0a98304ab2b006c04b51d18ee2565279dc3af2205228e79d91c3075e4742446c89d114619343f5888d21215656107853b01e74824079423d8b4e08f2ac9d1591e0e0ebc8b1557b822e55ea119c51925e9075e0bf93cb27f906ce11983d0836306c40eb81b2ab2307840d6558f89d6239c91981b28a731db429c558d8a32107aac5c6d50971562625c845709252a5eac4830f06162a5aac4caf906122aa267bccf7061e0c2c5c24cf799ee0c245de5587a16e3b841d9909a9e1745ec78583b322bd55ae052956aab0b072420b558380ce124aac0c7712a6155a6305860d1a5153c6282872ea47b065c199408ba47a022a201c69308064e2279ec05d2a9d3cae76e9569212d3c8e33a8fde830b19d40c24787887651220c2d4f10a75048e33a91b082033cac79e83ad1e45027e33a876901c6149c10586bf119222fc3e2882f03da51ac3ef816302ca1094080809f0db604840918079030a1e1aabfc197031a0d4aabec071091e0e9aabdc31f055d55e61069578a77304e49dc55798d2604e43b8853b110255de3e0881b118652dc0b182c50d7d55d63b486750d7d55ce3b89571841a14eaa8fc00f2a3d55be85782b920d941ee83c907b1da955b63d187fcaad706e406755558096555286bc7f30f32435aa9dc0112a7555a61d7909ca0f70ebc83d556780623b62ab2c32304e5558e090952caac3043c156555f83920352aaec0050261231e84a88c6aab7145c28d80d4a3530ec41d991a8aab319d48bf55578dc648eaaaac1c30262008406753178242081498b5553822a1152a98d5310a751fc63d487f0aaa31a4c361554f806a021caa6d23d10bd552e766853aaa93102c91455478c7e1b0caa2c8c31155550e4419095915a18fa7d4c83b1d093e9e7d483ef1f4d3d867b0909507ee3d727b0c3fd07de3d82aa0c3f11f6154fe05380d2aa77006404b4dbb806a0ecc02e94dd1b76021aa94c0690749545ea778376aa2722fc35f48d586c22352042c03301091ffe1b287fea46b083491a533b84164cea957c5f5255d0a9e2b282a6908f15dc42346158aea18528eec4dd23b95276318949c854b01bc15254338ed650ca9c4c20b2711504e37a9412a593) (q (ReplayFast.packedGroup 6 0x4292b77d1bd07fa47aab76d1b907fa479ab75cfdd0d723f7ab74c5f107cd5b9e2e785d50ad1567eacf8200ac9f3e74b279158adcb3da413a8f88adc71064b4c8420adc30a1c7ac51f18aee15c42bd91f0adbf0ff4856542da85a32243088d8e8c3b158c2aa861cadbb171c8f356db8aae153c2ed56d98d460c0ab6bd38f0395015602a859307115b562cf85c8ada7178430b537ba6f651e2b26c22301321dfaabac5810c3d53d63b694f4917f0c2c14d86930dba593445f9574ac9b205c411964cada31c3c3a38640ad9f0384a055283869a4a0a343c6870cfe15a296bc20925ad5b362d683a0ad9714149ec56c3832a5b0ab64c6ed290e13529e5d3cb0e214c9699284368cbf0f5420b465d8cba197ca5356c7842e0d7ab62c637073a10daa43c36d0b12521ab61c19100554d8691b936088070c3420156c1873218dc21b56bf886210cc3af932583fa124a378c19726491bb637686f10ad154362bd950cad6315ecb5856bd8b5a10dab5dc04d019d521e2f885688fdb00ec1e687ed06ed17ae1dc948687a7149c29180a10bd60f4a1e5c3cb10ea5abab5cc0a910a5586e215961aad6f0ee4b5ac04502e2025ab59c0a90096034a46ac391099a23521e6c5270a460f32b58c379257a10fe32785230a4a10fa98dc5230a4a193cb57931b087d5abe29185212d610dee29185250c9e5abc1bd56b18e0a13bab57d2bd087d0f2e29385230bbe0f2a1c8c5270a4a0e421e6c09b07995ab60d184f08883148c2928105088121d62f28874ad57104c06a4f7f822200aa0c0c1c51efd0276326809d04ce06043bf4e138b3e01744198e132b8346bca02479580aa1e529d2d5ad274a1212a2dc0e728b5537e27d887aa3e71a8c3b250ff8166537a76dc0731db543ee35086d4a127005401180d29e7747cc1224ee987663cea76fd0fb21fe0ec47744ed98182570239eced921261cf276dc5b907493b6676f8ed9075a3b6ab54cc670cea3192a00c3252801199e9ba82aa8cc7199c3318764ad4f08141038a9c8cb7197432d8764ad4b081c1a480bd035d57de37695f6a6ab081c9aa56a3910a511a361c7490d855a862c085daa8071a7c34e85688ba7082ca0145cd8b9a174ab4fc773288d174e2e9922cad3b1dd4397569b9e7e0b147ab53bb87fa4eeab4cc5f107d1589e1d096272d2f16d43b25695a992176ab05c5c72c16594ab49c6312ca555162e386312a8a517ab48c631052e1accb29c76f2ca559e612e967ca8b718cca2d9679052d5a3e317876f0b8e191c45588b110da5a3aae5c5c72b952306460870ea06f40dc820541b844e15742aa822528355a3e41795a6ad0b5a14218568d8b8e1b0a4dbc9b3136e00aab45c54d0aae187aae5d5cb0c8d5a2613e908caa8b551432346c58c5e1b12b43c3a12d0b0e9c036843483af081c1a480bd03ad5a0e2f7861ead031a1436a56558ede5952b3fc24d02e959f69b9945b2cf320bc407416d82da3a52a85c7732a1540de81783ad206d59ae1b59678abcf35f46c584e51849572eaa286ba854b044c15255978bee59aa85bc57f216d1e7e186879ea86b1a94a1a54b98af252e2a32c6ed2bcd509637495caa82b1ab4acb414d829a51927d0c6f128490d3e1a79414916b0dac45a4f999f423e641d68f96ab0701a4ac1565dacba56b2b3dcd3b1a6a137c5ff56798b6215a2b3bd1711f3a0ff48ac5675850a4152b2dc7710a6d4a9e10692a6ab573e74874827720f94c3e1fd8f9c827f04fc6ac52d99eaa596a82bd30f2b563f4c13b90ac9eff102c96c4f5b9eb60a1413f90589eb73dfc13c8f5c9eab3d6c143827d05063d527add0571eb609e47be5057850a415ab39c5b1085254a2b38c4ef10ee20da7e4c3ed1f9159be13b90f2acdb00fc0208feaacd359a4b3055aba61e4432085c773021656aa677c139027633ba5e6c773179959ae2d98638acd3415413f8f58a61f59a413c930eacd33d8c13f905cacc3420c7d1827721d9415e13f828720ad211e1fe8846a553598413f82851da53ae610692a89d673acc1d68eb8a3a70ecc1d791d2903b028440e56678b16550285bc5770ae242dab32c5730af215fc8e14e2b841238aa042c05d010945be8ac8f07076645ba885d10b1dd9598e789919707664612b30cead04f23aaaa76cebb29da3b8206cc42901b1440684d910104ea4622045c85f006a022a950c22b2541597e1428f709dcb00f47634ed59dca09e476a50e7a1ce09e483c50d580be017486a565d8ee6541aafec30d2bf94b363b992ccacb73ec487b8277211d59667e9919904f64432966c60d2599595e12e9372acab56b42e39506aca7171c3234e4182fe137c7204a6f931e137c53754698afe51a2962d2c50c853f161d78fc4aba70834231444b889612e29aed5d30e25238e47388e326b959462c48394ac9f0fc48b341858ee2061291dc6912475552e3b8954b1c495936a5b81e106314bd6280872ea36b063497a4fb7841e593245dc4ed163d04667db811911760ffc1fd91b4a4ff49fc93c564d817e13a496b409f861e1a4409d809eac97046ca66564980c608fa134c13b04d246c2b23c30f2bf559161a388dcac870b4c8225613a032445c1609076a543455c01547638ec6584c950824481e703cc29b55318ee21a44a9851cd9e560b3c8de91cd075e3cd2b20d01b057a446ab1fc043012d01d61cf8074ac7b) (ReplayFast.packedGroup 6 0x24cc2528a4b292e025c2e380831daa45ea4ccc0d713ca26642548a849333035c4b1ca8d141e4dfc49940d7935e035c2b285530d1600a42b083690ab6005c1b78a59026211ec4b18941213e25bcb1682050242274c46e84f71399258e1b485650aa61a2c1b7801701ae00a452c813108f613642b089af0f2e0db473d83530de2187c52a899912c619d48bf904b059a42ea4ccc5650aa61a2c53a899894ab0da42b285530d160dbc00b80d7005204c423d860b0c222954285964694eb0c3caac4999ae92266453a8a89040a048436d817f0c164d72814c6752ee939ee92a85650aa61a2c00b80d7005229640988561135e1e5cb23861f0c1640a252cc0250ac209bc2a980170f2e15943458029042629641af8751284e0abc8354a598aa6005c3cb80250ac209bc0cd80d70aca1a2cb9a8e7b27765634ba6975d2ea62962baec36906da488aba9c029003e009400b830f12a55d361b4836d1f365dd433a8a58ab1b0da41b6958ca77715942a9856106d2156c4a0909f061e19d48b090ef22fe4eec7d24e7b8aca154c3458e7b2e6b0da41b781c92e6958461069610a77700ec9dd4e7b8ac20da41b697530c4926be012856104de0cd41a38345067625bc4d78a19a84e1d4473740d7ae9a5e0c2b0855309520da41b68e7b01ae5dac30f841a81af154c012856106d2005c1b6862501ae488c5288a5913025d7450c4e7baf0615942a9868b09520dbc1b680292e9a5dcc15786f1004a158400b8369019e187c0b88e7b08f55d36bc18553002e1e5c012856106d20dac1b684ad292e5e1c236861f019e107c08c974caf07154c00b8797025612b4a4b97832f0f007c2ad97032f0b091412c57838aca154c345812b0ac20da41b7847b0a321894bc18519042e159401480252ee60abc429834b031658e2bc1c0250ac209bc1b4836d10a6488c4df8a59143219d418596f2af0318c4b2a532b8c664caaba4c76b0ed22a22531c5250a46298a201c5c7080557961ac89ee93ff03844ff49a586d60dbcba44739841214dc4448521134a0d6407087392df604ecaf2577fa9b25162bbeca1701062422535c36b06de04ec09c8a6aa46b038c91a577b86d60dbc4f494cd13ed0cb6195832d03de1d441af5475861251d2bbcc35913fd297631889fe933b267428c851b14b926764c0851713395dde05f8ea4aeeb421487782771f495dce1269292a99701042bf83ed299654f2bb8c6a3060154462f288332a215dbe0c5832aaedb5cccb4f478f8afe1e3abb5c025280d5da63c284ceaecf1db4b06491581062452bb2ce131d095d8e0e180ce88ef11dc20f554daa9a0222a83c7732d3e18bca8356498b4e5922bb0c6d52ebf1d643984a6b94525334535574789b213ac26e9746aebb0c2caf5575b86ae0d644f452cd8c624b32bacc5012e755d5e0709755841e03daba9c51908315d461079395a72a14da8ffc33f23fd5cf61078bcc8e271364389498993125cf44ce5647951a276c53e8a8912c226441a49646ae9f145c20b53df8a064f7aba6c8cf147d5be653e8a8514da1dacb7c574b86d60dbc09c813b143e533453257499212533448d51c9ae82033a48cc9271222171c48c801f06d2005c1b591c9119e0e3404b849b12355d1e47c93df123d5d16ba28a810ee62a22ba2c76f0ee229f2ba1c30f28a55d06109835125015cfe1f791d4ae7b2a1426f8a78a0e342d483882b920fd5cee1b6836f29c95ce631784629313262427284eb14d926264c684dd13114e1697d938509955cde012801701a55cd60e1847aae67220c9039398ae63033c20c572f81c65cb610780f92e57481c441969eae5307dc0f881ceae4f097499953df831a4f7a8d3c3b1234d4cce9cc933326e55c96a90811b022e098a0d6c17d04121dc49bb888110fa21fc4618823246248340d682b72e470b148d8513fa08e44fc16291eeae4318245e651a3a2e642bc163919aa11f16243105029a052423c16c91a2ae3f1c8c38d8764ae3b05f4274833d01864b5ab8dcc85190e5c6662a88bf18955c5e10484df25315c56275820925695c4e3ba9680accb16d43509484abc317b42f78764a933587caf0533d8afe4cf285bc54f2931426e1f791668a0b14141315099acca42dc84d856d21315c4633e86830ad14cf6020933c992f0c2464b54d38ef2534ab87c26f04d617ec197570d838657d2b76d6ed1fa1545e2b8859f2a2d5c2e9f8969eae1318342748bccab87083cae15707a49e1902183c6ad060d5c161d982651d0952b6a5694d4ae07085c42255df8b8e577ab79d17f2de63e92a3ac33b05364faca2193da887b017c1b384cd0efe10f4a3a548fa91e51d2b80c5b90fde091276cced9159902ce05985fd04dd5bfe2ac85510bb55a36348968c8f9304e43e4879e8e2b0d1c33a8714ad8f1decb63564bac961fba9bcc6850e5d1a6e296937885634dd4158444f8f1a1a6a18bc17d062d06460c8844f09a15bf618f82b09eff16243cb40fb808a3dfa07ac0f503b603eaaefc7732bbd5bee1ab81390f995be630581d682831dc40a056f78dd61feab7ac34525d94b16962924aade709fc87750f9a34609fc87c48bf867622fab59c77b1cdd48960c694250a1248940e781d1081a5acab0ac26b01565852b78c6310ee6541cb4f5343840e4d0ab77d6ef1fa92556287887a92a725544a9802aa5730934a0a50a5a572))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc486895104ba24024b7c75b0e652546127836906d63ba476f42918766440a0afc91f046e056c0af836b06de2424a66836d10c628b44888a4301c2149449181ed101e00a400f8025002e0a4412e89b69247060c0be8a4527be25f248fc0d7121224561b6856500520abcbb8490986da0c2400f80250ac209cc00b8157012e284cbbe890913d224544bb80cf1352097405e8eac922b154c2b09741145226a430f8a2304ba182c779486b8956035a40bc4a701ad1ef611b82968e73145c418436d86de0db4378831301ae1dec48d892f10d649541af89890406247c3de89510e7224cc40b892326c621fc4808927116e0d24a10473983c6495407089ff141e1db439c950114051ef606b877b06be07c449781570052154c012856106d2005c1b686a312ae04c4127824d0daa033c30f846b09561ef420f8ec5122a28fa4a8c91b01ae1dec497886b06de0db437892551312247c2b285530ac2156cbad8951027225bc49196f913a525be1b7836d0de20c4c4b7897314f258343b98a8c92e75d9c4e6950114e125be4999767102d25464a88a1e92af1a8c182495181ae28a450e9767093204ec50d491f91f249544c6895712dd21ae06b877b125e21ac4b780d711f2129c4ab898c90d70dbc1b686f106d6246c06b877b125e2544a668a630aa6005c3cb802502ae00a40988335040a0484067891f02fe21ac5358a0f13ca24cc1ac80e1017a1e443e581a8923f00942b0826f0aa6247c4e680bd1e7e3d0413c861f1ea121ae10280d702fe13949ff87cb246221fc9b1886b094e5d2a435c0d7094e21aa4acc0e126265a924a8c33512a20c24102975b01ae28a450e89e909ca1264291817f14364ffc09d87cb0f2203844844951861225da497c34b1cdd246e06b877b004a1584375834d06be07bc1378330923300d4aa6481786da0dbc48f86f112191f162e396f08f7b0fac2a980250ac20da400b836d0c4a034c08c47838eb21cca35bc7830111100e3b784028a1b04e418693c32711131610795c301824e6a16ec631120908be78f8f27075a3cda06bc0d7045e0b74540834f8a1a21ea16ec22f140e0b7449742e18242390216eca8926fe2782117c34f095a08bc17082dd069e126c52189f714d2171c26244c78a2e11ea1a7c36b06de0d3ca6682e105ba035cbac836d0d6e525cb5f87710a42007c1b4801706d6025c3de8919119e21f4107895114922914af28a171482215c09c86930c5e038c3c884c70fbd1ef6ab995c311e91ade24b834e898b5bc448d434f845e29a417082dd139227dc9bf891a85c308bc2548495094a1f1452142dd845e035c532849b12b20dac1b794cd143e0c3409c975914da248c10582dd0f7a4e2424b8a4685bb248c4ff85232ef2205c3c8886b296e060c14c834f146d08be06b822f09520b7453e8a5d2e8a5de4bac8a6d0d2214941b6836f095a291ca4b85c723ae477c26286b685bb035c0128369002e0db416e851705c25cc24abc99126fe25ca16ec771135e511c441920712ae08bc06b9759004a005c069899d05ba2604095835103a50b7610780bd26ca27c416e89fa93031dc44d794471106481c107895713b626024cec771135e511c4419207041e255c06b97590df2146c4df899d13b703049b28972937f083c05e834326ca38bc4fd49af81ae5d6448f822f05c223e40d6890d12c7085c4a949579202255c4b1846b08da0eac1b4836b292e50ac81b82d12b9d258e4b185530ac218841b4836d2e6e04644df49638ee2255ca238883115a035c1b4836d0a2e26bc4b1841e935f1804a2e89da92c7009400b82e1019d255e014801f004a005c4ab8911136e27bc9bf8a4892af12b411741ad8672137c0d64953869a4a02435c98d2ef2248c0bf89ff0f21218e1aa835913d90b86ba080d6845f08bc17086c192b2251447a894126fe2582170c2e10a2a035a170c22f01ae0b840148369002e0dbc098893908f619bc3608959094a25443e2c01f06d2005c1b58097292e233a360d73b12ae15942a985610ab61dc49bb88811186389447a86c1017a578a360c77126ee21fc918820909be05fc71782c903550b8611780d70aca00a400f8553004a15842ad80170a36143428b8501127225644a989570ee2578c16ec3432bb10b6e04b88ce845f035cba0822e84631dbcaa2422f82760c3c34880d70052154c00b81310f2e26bc525822f040a258c4c6422f8d220c3c09d8017005204c452580250ac209bc2a987970df215941b4855b06de058c3de87bf0f8a21ac918881311925114a2c8a5108f65cec33794a10d821dbc52a822f12de274c4e684e30a2226fa117c36906da0b74118822f05b63ffc80083ed075a0de425e967085bb0da41b682dd05c23fa47f3834326ad0b6e2de836906d608c4117827505b640dc1b4836d2962225444c8863107654f41bc902c94ab16742a980170f2e0da48188fed075a15c402094ef06f129462b285530ac2156c26c850d0a2e274c4c68a510686568a525c36906de1dc410695c902c619bc3e0847b11021364b2d49af8aa6005c3cb812112c62634090897312de23e49bf899092c712944be896f004a1584137801f0aa6005c06788f9012e020c95494ed2756188206bc0d712c627924ccc34b2edd258e06b899912c62a124ccc0250ac209bc2a980170f2e035c547899912ce0c3c00f8a8d0c3e) (ReplayFast.packedGroup 6 0x18c40708521045608a494a89ab06b20bac4d082e7222d26863b985210f2207b443e88a71056492c322831909b2180436b8734933b264401180151272267413b80cf1f55267649c8225211124e6115822906564a5449c499193220cac3ea88fd12d627444eb92530c621dcc4079237110a229c92593770c8a13644e586010dd21fea4c8c22b04520cac94a8991146a08ac114832b252a1f541128023002a033c4858f55133228e24c8c2290faa08940118015019e3d544c8898b11ee263c4ccc6310ee64e449294991845608a419e90dd1efa02f44b9829b120d26361be865e931313949ff49819422259c51d497d85e207b24a1c31912860c6a4b0c76b12c125de26e84951315259e11582272ee124ce4ee88bf13550cae3ea822b0aaa158c114897312ce0cac51089331332284430f89a70c160cfc12e90f69267259c195897312ea08942aa80230ac608a400a861f019e269c1a492d88657159c1158027044a1554011856304520054835868b0ef65b1c737835f026207bc195861f019e24cc96c9613061224f24b3c9670ace08ac11285550d1641aa4b9c22b044e25c618082ff0ea607c41af49678456009c1138229002a1decb638e6f06be5dc44b2899b026207bc513812106560c24499901892c35c1c9fe495184264e2a4a7c22b044e4a4a4a2c979017a242a4a1c2610ca9250610b9280927324e44d5834312f124e619b833912d524ce499833b068a26aa499c9e3066e28f2493cff1056e41ca491c8ad240e0894113862f11d2191c48fc077062b16f412c42ed85fe269a175c31505d60bb48834915a3c642a413c9108922341b483e82b71fd524165378a7a92071074234841a91bb488c468c4a50711109e4e285670aaa158c2ae89c1134e109cb004819844a08a482b4813acde3eaa3eac9a1122a23444f389111286240c502830d120a23743ea89eb053622fc3cf8a0b10320d44409897102424a9248ac8d113ce24444a18903140a0c3448287d513d608ac14d9116920723444f389050456008c11380150ef6240c48a8e6f12e2033c05e8f6f1f2a0b947c7491591a224544f348d19222250c1158227060e27d409d89050faa27ac013822504520054bb8830105fe2814346875f03fa2344505974112e204c44d0817d02420c3c7f295af04ee3ff2468ca05120a23743ea89eb0dba1da450088d112362682468c911128614943ea89eb06aa235c468886d0fbe5164317838b086e27ca488c22b044e244494989e692371dac305870e92232444b6389158faa27ac14d88dd045608940118563045200544d08a01122a41d4829859720e6182c13f8a0b23923d5a48aca011342237411585550046158c1148015122a0b3448f891b0c3e165cba090e3019e09dc7c9491f934208ac011822904f2182c1428ffb14163de4ba093c0923708ac0118229202a438413b85471f21245611585630452448c86d859704f24482488c90511ba1f544f58567045608941148a0505360c2c891911721b641a492f912104f22682482c7d513d60cdc4d048dd91ba282c33a8a050faa27ac11582250aaa158c113977113ce0a6c4d08a010c3e182c89082cf20e5237646e974112e12376482894311ba28140cd8027002a0c3c486c12102622426115822520160b0c7f2490591ba28140cd87d513d608ac1128023044e08a400a929313ce2684185829b20d2436c13b80cf1f19237625787d513d6066c0138015128604c411582272ee2279c184829b0242402a3eac22b04520cb41158229133225c416e89f902fe0cd41a68a0b09ca24244a1820527fe048446e87d5140a129c48289fc9213242425489fc92130d3450589090cea12bc5024909869a282c1158229133225c416e93e513f1241616e89f90eda137c10488890a6d0b760cb82dc91f30f549e648f5842a4b1a435c34b29e5218e1518332902f1dc4aa847bd86a21fea146c1830dc60c6c146880510511b06197832b0d5b17ec00445618d921b3c3b240d1838a02a4068455b9a7e2ff42728d328a93167c2b985ca86d700fc92e837886d33eac8ca81a3204d0b7611582290dea0cca0afc1530d5a562206bc0d71e1e0ec48c340d7875e0eb478b40258af60de200bc0d7095e005a00fc25d0536436a00bc8170d82007c2b080170ee6009409c813b2ef64dfc4d240258ac20834ad6801f02be035ca96934b024212ac01282dd11f25d044994025803e1584041937d13dd005e40b80d70956005c523401f8a92009400bc1570756007c00b855b02be0da41b583af22b100a61079368804b035c014801f004a005c25589b68acb0ec48aa45618aca15843de8083124d1ef62b2815710d6007c00b855b812e156a2b2c0d7095e25822b0c86b1491156e0af8f0686d7057c1b591628aa73c141d68f0886df0ebc1d9916485bb0b74ba3860b0215057e1b7815f0aca154c2b0855b2bc6057c4b088f5128a1ef44a79343259224e4ba089668f7b057c4b080d711ea251407086310ef6246c497896727a224e22a4c0d7095e25021b7c4af01ad057e435815e86db18c43de42db81c64ce20afc36d06d60dbc4318909299a057c16d8a2d122227bc521892304160384292813b0a910b6e48480d705b6093c48a42db86d60da400f801702ae0b6a480d2a929d9057e0af8905010627ba0afc91f003e005c0ab809702be020c012836d0ac2)) (q (ReplayFast.packedGroup 6 0x83c04f87d505da0bbe318846285db182c4e082ed041e1dcc473892311050bb630587d50c62083c52580e10ee6270417692f10faa0384318820f14960bb4407829724a6180c303860b0ee6148422788610f7203e407b805d11de0bba227c7d501c218c41078a4b05da203c14b92530c06181c30587730a420d6410e92e11d120d9405080632e5e0ec417793991d4a1ebc26e86fd0fbe4db434b869514890bbe41582e7066a1f541ac821d005e52b4a3c86dd0f4e222c04e894285db180c305820f110a1edc417944b01f203dc01792e10136184a030c2ef00c2027c17387d5084e0bb45308983069627049648a30884f0b9c3ea8a8313160d2c54689d085db0bbc04f82ed00c2008c11285550ac608a4213861f15020f9484988d120ae1872213c99b0ed60b9c19a87d50ace08ac01382250aaa008c2b18229002a033c4b5861f2592182c46289792cc222c445482dd105e22dc4c392e10db64ff44bb891b097a115415c82cf20dd0bbe3ea82ed01c2027c030963505ce0cd41a8834d0ef2262c4c1896b12f214a4195825d130e59f492986e909f60f0c4078765099e20bc2448985094a4b4c4bd42ed80c2027c17388f7035e0d4449841af85ce1f541a58a8f11f9018604f8061035e245c490890b11fa05f43ea863105ce0cd4964825d126259f49b987770786202491b8825114e0c6c39d86d70dc6191448e860109f64d1426741af80c2027c10381af05da02f454242ed835e027c03089c113c61dac29389ab0dba05f410387d501c218c41ac822b044e248c41487d70e9e513c09982ef05d906be04f80610046066c00a80cf040e1f540708631035e0eac22789c113a211fc07c8083127a253c250842688ff1f5431885670aaa158c2ae87af0f6e215c45892d32ca6271424f909e889f081c3ea80e1017a4d0c9b28a3514621ebc42b92d3099506be10387d501c2113c07b87af0f6248dc4009253004e00742aa80230ac600540d783eb0c4211fc4e884a5136d11fe173833504560894114860d25a23e4415a9660835f1f540d7825d146a1294515444f817a02fc0d7c9d10a2226ea030c06105ce06bc178c34d13c506be03081af040e1f5416e82e7066a02f49b287b124620bc45418a7702fe06a409084a912c90bc61a682e6835f0b9c1a6893080c3027c3b582dd06261f5431882e7066a0bc4070820727a227044e888ef11e2149c0bf86db09ca4afc9c280b900c212a4744893d035e4ffa178c76b05ce0cd43ea891d11fa1b6c272860b256d06be3b587d50c620b9c19a83590f961f4c91b88710fbe236c92992bb0b46237c32987fe80c305fc3ea80e105ce0cd41ac821d10b2218442e923110e622dc40887cd0e9e047c0d792bb24f20a5c03085a505e202ec329847f089d24ce91896a491e326ac16e89ca8d33159c2aa85630aba1a4434c909f12ce269a40cc9e31266269a04fc09f124a20644c787d514be29ec17388f115161db41a589d7147209749b996a3101d23c61a882e69033249404f8a7b14be206454582e70faa0d344eb8a39017a5c9a40cd4110c6702f44eb409f94be20644928a8b0faa18cc4788359043a129c2548495150e257404f8a669033249440c898f040e297c17387d513ae02f49b287af246e4dcc46ec25d069a28e230ec61d244626ea468c555002a234240cca810ac6008c1f2909305ce155400a83510c3a206446e89ba9c5f097451c4e2585ce1f541a58351151224c4547d2c912152a26173835106961f54542820f04162a242548a83151b4b2451a4a898faa2594964894a950b1f549b293370f6e28f445888c495031df49794a7d80e23c920ebc4e503ad29e605f922694eb437c82e82b521d129c651481cc94df084494681ca94db084c3bc8351244929ae075802a94d34f3c5094a65841e499a531d7410c452976054804f080e034a52cc2790af220dc41f96d30df242da52ad4512a921bc2528c2092e11292e27397209493082c0418a479f9a594a522d0d72c91290e2d8969694831e6c11e4017802e5c4207dc01701f528fe00b96e68d0f005c3434a37802e5b22376c0170dd928ce00b96c2945b005cb6b4a29802e4e3a2e6c0170b99289e00b94029447005c9974a1f802e4a8250ec01724ed286e00b91a4824f005c0934a17802e508a509c0172609283e00b92469417005c9164a07802e4812502c0172405189e00b86268057005c0154569802e15a2501c5c728bd280631f87490d750cee19d93ea93ff5a6c7b549fd913e531c30a49fb84f20a147b649f99ea609fc82649f7a17a09dc7bb49f5844a08a4b3449f38a324ba24e9c20913a527c63b5939293df01ccb8049ed8ede5a323f6c3f10fd927ae37492f4854f159c153488d84f22232431c18f10c527a608b96fc93cf1054aaf49e589fe57da4f0c0a72801276e104929881e7083c07949d38eda4eca4e6c4e52ba927261859576937f0824ade49af868a5712153c6a7054d26a61a395fa911b15e444647ff84461ffa4d2c77128711d8e2d9876293430c349c4499d81d658f24c8c30f2af10cae0c193c485cf0b9cba0832a92e7030430690a680531dcc0144939804e005425481308997125451942e7a4aa24e417342eb89be132a173c99d12d6264447e89d1041208ac114832b252a26ac0be822713ae25cc4d382e705364302173c973134e0cac3bc87730faa) (q (ReplayFast.packedGroup 6 0x11fc3008809059e2382227c44f078b06bc1e289dc889f0b9c2aa856306ba113c49783511472187c17480b71c49113e3ea81af003a0b9c2aa80230ac6005406782e90c02187c1a68a3b1472252c4a28979096a081c51a877326d10ba6115822504520ba416782b91eae0f1e829827f20e50ba6050822508fe0ba413b82f184fe42ea174c0a1045612247c941af803a0b9c3ea822b044a08a40d7830b061e0d741e382f10cea0b3c15c82d120a63f8c12e8307093e0ba47ab80bd12e90bc60d7830b061e0f1c05087d508fe097424f8a21089e0c2c1878947044a089c12c82f1012a171c50a449f8456089c114830125260bfc3ac95f91295113e05081af08fe0c3c18582e70faa08ac2b18227078e09742279575069a2844949894a889f06bc185830f078e028423f822b044a113c244907504f24512244c0a1044a0adc15a8ff3060e3daa23fc22b044a08a487182b520cd113e1128229084f02dc82b43c78456089c4d3929312790bc6115822522860ad485c41af845606bc17882c322350c1e1738023002a5d8a178c22520f906be05083c7003a08ac1129123210a0b04811822b004e089c00a81af02624a4c173833513ae269c4b5876f0536081c4d588f1139a0bc20d7c6b105ce08ac1138351035e278c183929305fe24f44e286990ed204cc10595c8878f0284173822b044a008c1148015078e448c84297750582033c0e19022878f1f5405082e7010a09741ae82250aaa008c2b180150cea0b7417480cf1eb227d44a2834d0c3d0ba6173892f06a228f216ec0a1010a0b9c1158023002a09dc16182d91f1a5d8c48440858456089411490db20aa0b0c877401d85ce0cd43ea83590456089c11489250c620074495876f010a247429182dd120e0c0417f868d0eb207dc199890b0dc6060c47e889126b10b76042891d124a0074495876f0faa18c405082e7066a08940118229002a0c2c3499505121623f41a5834d019e40a44984085803a24ac05087d504560894113822905ba242c17481572526241c185829b2246436c85f90690cee0b6412e8085121205c477b42e9803a24ac16e890b124a01841158225044e08a447982e9061e241c1e383010eb24d3c48988fd14c6424c3069660803b259c483801d05ba242c25782e985361f54115822911e60c2486d825d11f9007625784ab11e624741748967120e23b405082e7066a00741128227002a243c04b82590da624bc48593eb288604e418487d50456089410e822704520a6c8918ef721b642fc83482f30102097413082390afa424434b944085d30ba425783c791ee0284013801511e604c4090890920450ba64b38907061212bc47942db82fe26220d7c2e706a20d2c40c40a185ce159c2aa81af0d160d4417385550ace06bc345872b0ac6165c3ea82e901420f1c318844f05b6244c47b892114a223f216dc2db132a29fc52b84e9084d113e011801506fa033c21042db8ede0b6c3ea80e10c62113c4bf897312d5113e3b782db0faa0384318844f149e25cc4e8444f8faa109c27484df149a0b7451793431375109e3ea80e10c6208941138a65123e542a1e3c061124a2a1c4c782070faa038453d8771078e14dc44192070c665d521e3ca7b131e2414274898d14a50ba62aa8567035e1a2c3ea82e7003a00541a6941b00ee025c4a784a905d22494543898f13ae29ec07080bd23a10ba63ea82e9121e26cc515934312f50ba6174892b1216241c49082ed8616577a174c7d50c62159c2aa85630aba038416d8a471476427c9a1899485b7083c103898a835f1a1425582db12ce158c17385970faa08ac1128023045200543bd8a75078e02dc06781c3033624bc1768427035e0ba421ece2f13ad0ba63ea80e12eaa1ebc91b85210c621dcc5448887134e278c4d582e928d5109e2138a7a87931dcc32343c7804e007411280230452005482b89b7134e275c47e89d10ee64ee41e2c4af127906be49281af12610d960708a6485db08ac112911b20fa0b0480d42db803a08941138015096212d4368809704b10286395887a813f08ac1128ff3202e0ad48114061813e0184227970b013e0bb4227848900c2083c3ea863125c23a2405083c508fe118c3ea849f078e0f241b280e1043a0b6c9258a651d4a39b443e802f00be15b42ce88710c2e219444e86df013a10f426442db8faa127c10784df0982130c16d9399240e220cad642db86ca083c3ea80e10ee6148431882e7066a0d64b7895ad05b615b443e802f00be48dc41187df295a250c14b449f8792083c07087730c62494c999880f246e22143db88a70a6e4ddc07c946d0c8e00bc2b694ae88ff0184227809f26fe1f52050c44f013e0bb424492e100c2083c3ea87730c6211fc40788b124a651b4323856d0142127ca4184a1109a4df443c84f50a6d127e1f983f71d4902863ea80e10c62203c14b8e8900c6494c97080a10ee622c4a3686470ada0d9424f84a1099713a4bbb44a1ada6213ca41449f83361f5431887731162191c2b685e1101e0a5c290835904560894011821d002a294413f8279019e4db47ab86570caa222a244c2e70faa29841a8834d1382260c9a18a3088ff2214b4f444f85da027c03082e70faa245c4988351069a23dc47e890b041209749b9880f110a56b2176c09f00c20bb40d7c7d5035e23dc4738883115a231447e42ed80c2) (ReplayFast.packedGroup 6 0x37ca30bc02108a9184eb71842100223dfa2d2cac5157a137455f45a38b2219842bec2ad00261e5a28fc571007e2122288cda11d0a38e2261ce952eca05b2250d23f1ca10f2602d86b6878b038c317932885e757449ac423980ba1c0a112c2390a560bcc1e4819b078a130c2508511044a137c6ab862f041214ac2578d592b5a220443e886d10ae569c2568d208a23066c08e85290a5a353c6368d5d068618bc2578d5f0d221dbc288802d0a3d144629484af1abe16f4288451f81aa14a42958d5503fe147c3b08dc11b220d3468386e32a0a224c675882d277e4832288c5291aba1dbc317852d1a9e191c45588a7095a21b442b95a71a45128611c852909420f240cd8c6d09860bcc08e8529173e14441a1852d0a52353c09d852b1aaa05fc96780bd163d14460ff87570a521d8418783091abe33ac3428305049e1b52250c3c90336130c1e282f3023a08e426c875d0eae14ac11284df0412355c5ce862f0ee613ec18784631ab218049bc43c9879214a411c84a118da0bcc08e857d0c46490c6b083451cbe070c6e7802d0a22395416782531c1114462398ea6894308e4295852f0a2212846a384dd2e82352a288c2390a5214ac2be926c8943144411c87570a5618bc3b9857d094212fc106853b08c621f4305892f1cde208c6ad8d0b066a5074660457d85e613643ae875706a211cc399451182560bca27dc13b2a5d12fe6e58b9c87930bcc08e8239078a305c60683c9169612bc6078c0d2d1e12b45fb43c9847214a46058773182e04eca9782390a52302c3b9820d0a76220c45683c50c5e130c3ab8761061e0f2460785bd2d010bce11c84d90eba1d5c0fa81fb05e607341e284c30a2213ec606862f0ee612fc39786010afa574c5a5457d8eba130c3ab84d9078a18bc3b984bf0e6614ac11c8c09044a147c2be834d17e20d5437184af2476303a2bec239041e2ada25fc52b0472302411284c30a3e19bc3428c0f0d22149c5a5857d134a552c8d884bf03ba54ca2bec1ff03ea1d841858beb2cfe0c12293c20d061e552a27dc2f309f6379a288cde709b207ec0fa82f3039a08e42948c0b09f7068c6e444c3847214a429583071ac235542728c0a860f0f8c60884dd18110bce6f382f308b614aca8c852d060e08d42a894bf08a90f8e26f84eb1ab50bce179852b0a5e0f8c74142f385e63a3411c852b097a355c63584c31ab6182c74c44c389b21d74260c7bd01a9128663584dd18e5127e75182d91c0912261838def1ba60b0c6ec43079c0e390c1608e0a85e70c1c179443d8abe154431042f385e6379a183c6230a5614bc1f1823909b21d7429681f503f616243948621039e157c2f994bb066211546f383071cb2389c0d28488860f10f43ae81fb066208e418384bd09be38b4244cbf1179209745ee443d8eba07ec19882390a5630246358d051972069412e8e20878b08e4294852b0a5e351c6a484df18090c1e11c85290a56355460584bd034a397211cc2391d060fb4734846f1c320bce74f82d11c9d08e6a7e823885bb003ca5e42618ade15cc70542398a5614bc1f18e9907fe3722112cd4d182d08763b6934c83cf1db4a2b926a835f186430d8a26824f03a407581268143043cb86409f832e1bd4a79832f016607543784085852a1d1c9ac4061817a5032013c3a7119d008e3db80f6803b3d647d282c31f19005603080a105ce1f5400a801d010a275c46e8026803b005403080a105ce1f541ae892f087a021200ac1af00c20284173822b044a0d7400a892f06a200748919085078a0b04183809e803b01841158225003a0c1c48482c505b241a200ec5550ac6187c0508061010a06bc3ea822b044a0874113849f134e26ac47789e305360984339867920d23e3485f912104725104a5c401585ce1f5431881af00c200740508225004600540678489004e0d341e281e71356251416e8f5883cf02143ea822b044a0874113825d04c20bcc4d388ef12d6083c14d817d20d23e3485f81e7007215f411c86e129250f1611582250452448cbba89a7053626aa013c023002a033c0508061010a0b9c11285550ac6187c1a98313004e42148bf8fa529aa4924a5c40278aaa158c30f8023002a033c0308027093e0f144b58157121912260118015019e06bc03080a10aaa158c11487730ed60bcc244861f13c65bcc24fc2dd13e912260118015019e0284173822b044a08a41a689ab146a2514bba82dd127227fa179c0850faa08ac112825d134e274414d8939224641a416c900a83cf1f5407082e7066a0d6418c8827105620a4416881b101a221c24481e70e960bca244c97d112511fe37494f0889f1dac304946c85d31e9ca3c41af85c601840d780a10faa159c11585550ac6089c2ae822912ce427c042830105fe09743ac81f706662602030c1af003a018417383350faa159c11585550046158c113855d0452005417482e32ee20c0417f8a870eb207dc1998981213e0cac2448a7321264d3c06742e9835e0b9c2aa80230ac600542278309134e11fc4c0834b069a033c30f82e888ff113c18489a71442055c05082e70faa08ac114825d091211fcaaa82b905a23fea227c1af0142113c25084af0faa08ac1128229127a127c4a344a18faa159c11582250aaa158c2ae8229144a427c24fc29b04ba11fc16790528913007405082e7066a1f5412e82e924a6)))) (q (q (ReplayFast.packedGroup 6 0xfac1258e95020615cc2978e472b4220f43dd84a1005914be72784711bce07d6166810383f6092c11281ff0eae14a429681f50ec2040c70180c70c2a369c0ba84c386fa11bcac544a18a5a14ac0d18037024a168c08284a11c69040e0fd824b1d2a08941f58571020600fc3d68d9b1ad2130c6c28dfb075a0dcc45c861c8987092c3d68e950ae208941f583ab09860dca081c24b1d2a15c40fd822507d6212441c88a50c66040c6cd8d851bf60eb430e852f02d918766fa824b1d2a1d5c29487610a561b5470586b90c3a34dc69e84dd23e9040e125837103f6136406387ad020638540b6847b0b4654641248da08207092c3d680c71d2a15c411283eb10920dc426c87570a5214b43b0823702061b5423d84b92a324a2c6c285a31c6a38ec1d686788b470adc1628e5682071d840ff830504961eb474a8571044a0fac424883d0f76040c0d185a30e9619ca34acd851c9119cea8d8dbc8b471d840ff83050b45040e09280fd020604146ce962f1c7d18ce1258e950ae208941f58849106a1fe441e87bb06e207ec22283ab0c66031c3d686550e6a16442e586b108b61a5402386728d2b092c3d681a5095a1a523a5c24b0f5a3a542b8822507d6212441e87bb0206049415b81a32a3636fa39ac3ab04963a542b881fb044a1364a2495190cae041c33c8e570d2f0b1471a4679906a1fe441991af088a172c35c8e430cf239fa32bcda31b6e0ae46d0465584961eb4063822509b205b4a2486550e96368a32ac2491c2918ce1d581fb1b3633e4297cdf503f6366c1258e950ae208941f58849106a1fe441991af088a172c0838dfb0a230c2cb2444c39bea0eac41a87f904963a542b884451bce172c35c84731c1512f61678e7083f7092c0fd8de71d2a08941f58471097a391c1d9888f006a515441e838d1b9912f612581fb1bce11c43d68e95088a08941f584bd0d720b3cb828df8897b092c0fd8de708e211cc74a822507d639c41d9888f006a515441e8ddf071b1e94a4d437584961d5c3b084730da907ee12587570ec204740fd8375097a0e3422d86d4897b04740fd83752a32092c74a822507560df425e8e471c6a15c4081836b03460b141608dbf1cae546c6fa44bd844a0df41d5811d03f60dd4a8c807704963a541f582390f4a20f415b8510847300c40448c8104710e3608e852e86eb07d40ff807702ea092c11283eb04aa3944261846f1cd507ee0fa81ff00ee04740ba824b1d2a111411283eb09b214a40fd87610a5610ec12a83750a5e1ac4b89970508de50bc72381cd059a546c6fc4375849604740fa81ff00ee05d421d825502da08941f583ab06fa0dd4a2a8e4686eb092c08e81f503fe01dc0ba843b04aa05b402e8031075602243ce8221020a0d9c3bf822506fa0dd425e838d2a460fac16684c31bf2388c04c951b1b8514be0fa81ff00ee05d4294852d09710e36125822507d6392c261846f1cc90dd63b081ff049605b411b830503ea04740ba84d90a5207ec2958b8104b2546c0e6942f169a1a140d18bb3061636fa12ac24b044a13643ab85290a5a1d8436a94490971092e11284d903fe07d40fd852b049611c412b81750a5e0dd42098405039a09541c686971d06372425e8656871b095c6d7437584ae092c238863306ea19546da43758a5e092c237847104ae18cc3468375071a1cd434b8de68e6b14bc3278529044a092c1be852d03ea07fc238825702ea12e43588dab2a461fd46cf89fd1b2d1a5e0ae8e4e8d1b395c39a8dee8cab37b40ae8e548c67092c23787570eba1364397863306eb0dd43828e988c67092c11284d903f611c40fa852903fe095c0ba852b285e0734203852f1b722ed2297c24b08b23a321c6c24b08de1d5c3ae84d90c021cbc238822506fa18cc296852b0a5e12f46b58d391ae20e3472486971cfd18561288e0286eb092c2378e9e84ab3864125ce690e9e380c12a874f06ea092c1298d9a8497393c2bd874f0caa1174346822507d60ebc01a885f106620f441c91af0f4a2294a4d8309061e592430a824b1c05185670b8df10c9e53fc30a8e1a86eb1d3c727865508e61a3411283eb1c1636dc1d7803504960dd470e88330b4e51548d7830928091d3e727865508e60b3c74f465589b2195423d95190e9e376c6f782b91bb11d3e727874baa320b4415b8e428e6b05746db46fd85a239c232ace690c261a6470186d10b0608941f584d90afe568441b883f0dfa0b341608e35072a1be43948e550dbe195470f46fd8da2160c11283eb09b2376c15a8dd9072a1be43948ded0dbe19546eb46df84f25b4a34cc6991c66376c1638ddc8d3337d46e982c91bed184e11284d90a5614bca8d86128d2b089426c875d0eae14a4295819b034650bc34086950e6a51ec6e04695aa36497c210468d8c663924731868d1bf61a54239845b0da2378473c803f020a1a6436f883d0f7604940d1951b1b891b7e3198de1007e08941f585290a5a0dd41d584b904aa4a2a34cc6330a5214b40ab815d09720efc6d446958c661a346fd8e491cfe1a5434bc2d11bc11a562c3936e8d1b18cc72482cd1bc20b3c2398e7e8cf30b94b244677808a04c2339cd992a4a36c232bc1a316991956a918416818b031469b46538ae21e02328c5d10ad1127e2f89574891314ac2968489247e127c6f446338a5a14bc1db96cc8c3b193c3288e052a32) (ReplayFast.packedGroup 6 0x1bd491e490d838224324c4c59f0b3a431a4c3c589216e187a4c2c61b0c321aaa4c1c1212c890c9619292ac93030f6421a497f841a576a49eccfd127a33924bec26b255a00442a7879692f712f493046558ef619524bcc37d078125de01683a68a8315043cb800f0026549c1d245418a9a15442a083a492eb0984244494f8e5a253a4b5c6ab0495259e3ac8321060525764ae8eb307663f12484d083121240824b2d4bb2be925767da8fbd07623ac24a7c1f303f254724a5c5ef0dde15a24a3c69b0d5215a24a2c20f030b1a4c185818492870134a9f493d917e34f249cc4c308f524c600b95b2925747ac35c91e688a31bb42284925a09240d41d98ed0924758cc81e49219e8e3d441f78f48923f072411d491d923a40cc76783af2071247648e83b3075a3b2248ecec7076240aa355c6ab0d4e15a248bc6ed122728cc26a490f892e1aba486d4bf01a6055428f45f98bf2092a485d2a72ae124261609120920f1dbc3b88d3a920b17cc2b448fd88da106247bcb41167226a4561432386460802479c71d0e4a092a37bc6690ded1246038849091e302ac07648efa82a12e2476d185232e0eb48c648a3914646a479083ad1e510a4676f88ed05223baa476c3ad075e3bc2470c6250dca15a246fca270da9237606180c1156921660b4816f0401035e06b885923012346adc8f9c917310d476d88ce916b49f415782fe914b02c4a70489d814a033a44cc58d0a851ffe3ff8fae91230dd417c85b70ad121ce24c92f890d307e40f981ce90cb1d643a886d490bb125c9f045fd8f4e3faa138c0a70bfa09c452a83e890b3463c1d98f108ecb1d948cd4855a31a3c4c1d79184909f289c12f482d8e3e12f2414cab506922c62403c05d0b3e201a40cd5ff1435203e0b5817304011ffe35c8fb28feb147c06947eb945208023eac10f00551ef60bf86db27951eb637684ce8f4f0b3416890ae8e171c2c38491ea8367177c0d94781a43a0fa23b2c2d9204d1d861ba82ac8e971d2c3b08fc704ee44123b0c279050a3e023aec11b0c9248fa3abc757059a0ad48084757a0360b0488d474f87ba13423a5cf5f214209fc82d4735a0c23d9c13f90b2832713ac26e8bfa831f064c0c7802a892312449d8470381620f9a37ec1f326611a660a382008d2f0824b2d817f10fe48c49ff469589fe5142346c31d023519e62bf95a080df01bc03582008ce707e491c91690c6a10da333c56f10a9198e0ae80310111177602285dc8cb71bac1a687328cb3189c09794668caf02bc10046558d461b52319c21303160d2c0e5461d8c2a318c62c860918cd1856ab48d250c22350a016c02d14f9184e0168a428ac300b42b0460f805a199a2eec02d2ab9172601694988b6f00b4af045a3805a5c7a297c02d2b3d07a601681e88a5b00b4b0a42b1805a0ac2295c02d276914a601696948a3f00b4b0f44c3805a198a25ec02d0cb512860169626891300b479d4445805a47ca0b3c02d02cd0e3601694c886eb00b49ba4307805a22d208ac02d02290996016921684c300b42db425f805a283a12ac02d0c1d00160168004849700b43b24201805a0802124c02d0cc6554a0dac02d036a557211ec02d044e1c5c38f86190b6e15a211ccc23060d08960598648843f1984a6d41ff8392501a0fdc5a70a9507d60bf971682db00242a78234820f50fc1c6883c820b0a141fe9468818f0084139402d805a393a050c00f27a500b60168253005a3a5406387ad05a202840b68e150e061e5473883ad1bfa20f43d282490d1a08e46db40a1805a1eb41688e9501421e5473882511b6e018e709888e805b00b474880a108da018a081c045012a3a1a050c02d08d63a42031c0631c160b446e94063859a0b3c6f7402d814211cc12580a1023a00b4063806302ae040c6fa8dbf1cae0b0c16a85a31c69040e03181570a5202841ba852d09720eac238824b018e3a541308445044a0fac18785cb113220ec1b984bd1bf102860318157020609540508de708b21bf403181570a52092c3b0875702061b5429684b90756041412a95191bce02840ae8e95044a0fac2b8851f0caa195c0838678820b018c0ab810304aa10ec2444103820a11bc050824b1d2a379c0318445044a0fac166830f1bf2147c52d82648143379c03181570142095472b95190d2d028603181570a5214b411283eb0496379c74a80a11c8e147c41a87f9020612e41d584450ae2172441b883f03fe1d840b68237060a04146fa94690d320b0471a86610556497c18e8e551c3e182c36f41058142184a081c6b109560284723824b1d2a11147078da328e61a52050c06302ae092c11287570a5214b43b084c280c7028423781f50206092c74a80a102da12841608e35023a08b42b9852b0a5a48fc72881050d321d840ff8237060a1984155831d1c3e0d9c01e81fb1b46087c11283eb1c8e56840838833107a39248d787eb00c608f4848825f001912860fa876103fe092c050816d046e0c1474a81030ae6087c222822507d6379c016847908ce21a46df8e471ca238d41b095a12996196441985dd1c9507d605081f51ad1028608184a1059a128408181fb0496379c01682cf058e0ad46db8dd11c8639840b880a08943040c0fd8da31cae12846df852f1bce18541618e348c2b395c0b882d50b470284722452f8a5e136408e85a308f6546471a44a1844a)) (q (ReplayFast.packedGroup 6 0x5ba421a4e27803603b46d746a18d3e1a82486c0d501a600644864e25886a372c07583a694eb020c10792652ae11c26acc917f0e1245da52ac0b30831054653a8a5480eb054403a43efa30a46441f791989c47126449c93e09c430ff478f4b5996b20c2c5b5407581d601d2520ca41072515968ae85651e05387e16291189c3b0a0ca344e1b886a07f417f40b583fa02d270cc0ad040138267048e1907f60ff48bb4e199f460fe47cf4e17ae6614ea70ac2071549383e10782091521302630886dd181129de2728d7e94af439c8af4a35946a295c53b4e0b8d021a242b44e09a2be456c1ff8f969a9335248ac4ded803637b2703c7270c4537ce76d8df29c0b36bc1564e03882a03526eecddd223511de23c84769bfb51bc9cc4dfb86ba0c941254df98b5a25da6fbd05f1eca09fc8584df581c249926f9d415074252442da83049b7753746dd87f301823ea2350c6a1074d37c62c694e29bdf092c30986ae9bdb00640cc806e968f2d1c9648b449b9b1aac18042f19ed60bc48334a5784fa0a0c82a4a4d8c162f02451c8a314ae3e8a51aca4d210528c65188dcd146a420a6f4c35d06b60c94a45960923f6092c17e83229463373451896e09bcf182c3b581d691f313fc47c4de185aa45224b2c1c312c9377e874917104f241f26eed173058641f26edc4e5165d375e1a28dd71d41376630586429baf1d1c48d4dd3868a182c48d924f0c85374605e8e52822f045c1984dcf9b5e0aba6e6cf9520ee0a148a84a7f94fe45626e5ca1d086135762af8d5c9b87370c1d34dc9a24e0b048134dbf867e4ad26cec2d52c851d963b2908899cb33946df8d9c9b8b42ac7e8828523cd297e5e7817d18a9296e52f8a5b050a0a1c8444a619eaa29826e1d2590c25370638f871712d536fe1fd8fc887330e641eb85689a9f07dc6a74dbd838206e410045ff8ebe17fa6dcc54d254536de15795ff0a5535566aa86229247407c84082c1223d2486490892307ee0ff48164db58b1216dc38b861e9b63192408d4daf822e044c1004dab8bf20f9a6d4d0972dbe3d8a6d3c2ad13f9368e3ba86d49b43351c3308756912f225ca7d4a8f8ef22a3a6cfd5ff097917e62fa85f8822304443364d9d9f720fd48d64d9ba37a51a485747e58d0e56ca2a4c5490ae61f9212fc25f11e60b9a088c1110ced366635185b69b2f1534a524d71808235c246fc77511bd36463ba87329b0b46547e781a1207d1aa601d86a89ae300e401e8f469ad71d7c3ad866d1439225e44b8392889b11343d64d698c62574a6aec5510c3d356ea4384189aaf287421b4d558b121c7c2db86209a9f07c40e5467b8a6219ea11ec61b047928b61738a2c8dbf15e436f43e389d20f8a501c76f14052d363348b4c93671dbc4d9474f832a1d3a0a5c14b2611196e3bc865a84e70c742a8854f2c5209ca6a6c093011e352e00a802a92b3081c4ac47c986ae1f2204ec223013928661a58a1882830d5c0a047158ed21c526a4d09b22e1351e2fe94609a0b13fc2104983840a260a67cc17d27fd33ae18195ef140d27464e8822705fd33968ea8fcf07e246da225c4b908965332671c2ff060a08ac3554a23abde288a65cd17122b20fe48b647a797722e2c3d38bba865f19841974c979a4e33ec69488bf19c531ce15494350555308e3b486750d7924f649e8d3e982f130c3d64c0989ce1db495995dc980b3cbc8db83b323c11a5e26f8696928f251c12549d38682274a5d9d15705512e765ae8c65188e26446304b8189d214d25a6c32105551e063c08568957b12e422e94cc951f1ba41254a8da82a312a545c6992af64a4a544c61312ed156eb1091288327156c0c98c0309be34e205ac1f7016a281a543c6f509ad28ce5198702950b138c26f8d228d5300fc79f45bb8d5216ea541d0a51ec529fe987916c8093162c0244a7d9faa09dc8874a7b8d0a5a72539ca73050629cc13c90f494ab3b8452a8ef2949f293c13c828321e529de872907704f245424fbc9f720a1057e0af84b894eb29d4769827d1dad29d613c82831dcd29ceb44906294cf11bc1e04a61a5b25b9413d828120c9297e7e990ad0502466252dcf6305063eaa52bcf7b04fa3e5252ac2751e31294e88682752331293e82e827d21110a7614e9648949b43b413a9150948b3bb413c8edc948717ec9564a3d947a0a1c13e8f82947b3eac13f90f2947743a47ce827f22e128e67cf828520fd28d61408fa294630a0c1428f94945f3e9c1fb91829457462478c83b323412576143827d1f0d228e451828704f643b2451d15104fe4392148c95d052209fc4514a25a2a23e541fe914681af2574451828701ad2886b308a2104fe59d2510cf5904f23dea50ac1490d5d284635081548f4f22fc5c145fd8bfa1e9c507c2cf208927fe1058abe93fb27f415c82d1202127f682289f5856e44f24f1c51f0a8d27762f8843493af123421849d18d560c0a4e6c1c70831272e0579564938b0c2467a49c18ee23c54a234939897a24e24c7c98f061e325a4c7c98f16f926ee2c08994936f160431049b38ee21da46c549ab8b061c6429449a78b025a84b4587250e3a14a233dc67b09d6137460f45ff8eb217fa191c3230a5926968ac86b92379266e407953a8887406c8b5917322b21e2495e8442932b16dc30f498f86162dba192c5fb064917fe2ff86aa931b2edc0908c249317) (q (ReplayFast.packedGroup 6 0xe9a7ffd137056645b27f9c6311fe53ff631895569fe70824b2a4fe980e60edc12c4fe5a1d641fc13c91769fc746148cb8f13219e5d948a44f1585ce3c5212fc63904bd05060a08c6c9d071c947414fcda266471c15c915e9daf0a1c76b40b181620f927e4c845251a1222741c5b71d053f162c686209d071c9438e8e829f7b0b9c5058d909f6b37842494a8ba5264c1c3a9866515160d7a2b7d1f10ade47142ba91c28adf15b42b791c68e731bac39c4faf84b24be44674fa987f21e3a325c64b106524463408d568eaf1d5c4884fa7a1d609fc8bb4f9786de1cf41678100945f28bc8c94f179e2e3ef47ee83f91fad3c5e78b91c307f647b278bc3ff07fa46fa6dac7590ea236d2759c5590aa2176cbc244e398f6138c6364c518c46528c73446fba86e314215dc2bb20da3acc844413f8a623c5c09f463b8c761bea6f1c7c110da4c046f194589c2b081470a4f93866e0d145854f8f84f23e2a7c6c0b320ad3e1e12495bf08a93e062da83a89eff462c89282c520493df63b6853a9ef709e48784a3d947a5962730d6a71c1e302a5e4c20b1cc105060a08bc89ef35c646424f6f872e372a30bc61707cd3db62db8d9c98d706dc0984c498a2e22d20a0cc4918d631c40a08c689ecb028c0764f5f817a30ba6dfc6dd1b7d3d662f785650b6d37be2618dee9eab1d5c7f582b720d904466a382cf057254dc8364103812a040c0884f45a7f63d146b34f5389d613a45924f49957e2adc2738ac49e8f0984122470d8ed21c321f1c3e30472302c61484e118393d169fd8c2f09d2363272cce5905960b1c85a4f359e6a0dd48354d61815a355a1e2c76b078925fe187897e87c70f8c6b04f3b81d64eba79bc34b24f516ee31b85ba9d4f14c47534905869a534a2fbc5f7253d1f5611587d4845308a448248b9875622e2776c207257d25661ac895893571c844d547bd89ca1ef2448c22b112106d60f781b4946f162451b4c51990e31ec2728bce818f586406349819dda2602610cc5116d924e649c8c27185e13746104f358eca55848354eed87363bb2797ce0f0a753c9622e9450834f25bcaf941a59e52069c0d28f449c33094470c47ff8ffe3e52628cc8d18a226446434d938022364a764d619049536160978129005529de6d995f4927329dc27584df1b0d226679288b506fa226208bc2ad022e0aaa2bec58d0af9226644c8497116a24e4a24436986d2361249cc7650b1a1e5c11a80131272357430f845507b6106249cc96f1d921de449c4899892e22d428b88989e5b17cc94f48999aba5a2c45a84090eca16343cb93a91132187caf9800f00261d9412983c1075210d40fc86f3055e3b62794d019229a068c7ca4f278186030455f44e389c62f3a063c0c704953a46391871b0aca168a45ac8b529fe10f4311846d0cb63a42792d4ff1339233646681e32ea1383e1068e0e916b188c3bc94a3087a1d942c687970c42538c00985b7121e4a040f781f1048e22d270cc2530781204e7928f2710251c0e3818e192dd13c9e14082751f053c967b1905d04f64222790c24d049e56a2333c6b90ccd3c7e26d8bb49cb3422c167919e9bc31d4c72c499d933a468c16582cf211126768d18de120f9053e0478241029e267278bc4e909b6308278ac94b06611f2607087c8934b26948dc4f11849e5052787c3c1291a0962784cdaf05513586b118d608a7f10c421987550a7d393e0f98e4e982f156460b4f05886a10cc31b83a69e0729ac77dca1d08693bd6abd81cc9c231a4409d8e1109093b7e76f8037007a3d8a76fcfeb00723d2a1b4cedf06d1049e09384369de706fc0db8264927324e422a4ef180265652776ca6b086d26060158a6b13013bae1d68efa9dd340bc82083b31d9514fe0f9853e9ac335842718d809cf31a4473c4ee780da03b276fc1a5034e3d2a6e4c7170e3e14a215dcdc905a60aec80848f791ee2aa276ccec7204e466c162912694ef29dc6c64ed5841214ea769c11b08f53b3e3b886be9d932a3c28087829d7f00d401f8ebe9d8f0afc80882d722790afe15e82bf20891fc63f894789d8b5314a6841cb83f207cc0e54eb3857a3faa758d02f267a3faa445c63111153ab621483c09d4f26cc3b687731b1d3a0e741824a94d703a45354ea380d610da74fc4490cd93a668f491bd07663cd274ac7651d2354dc835496f8eaa25ba639cdaf05611e0e3a987828b770e742dd4bb38c1e31cc2178bb29d1b00942bd941e9d07098431c4e7fa5c6221a73dc5ab0b4539e63b795469ce3193ca474e6ba3ae0ecc7964e6994161cca3c2c785294d39960c684d09cc7106421496e29cc30d64b674e5f817e03d23cdc79b2c91397601d8f629cb31d643af89468e0717c43814d9d8c2615a23b2c7651b3a42bc16b8fea9caf04ac9424b5996b20c241878c4e9cab496c79083ff1d613946638830f16bd0ca616881018202474c8d583b12389031e2fd8329018e0ac2727c1f915112a1e05984d6832f065c5434e4b95ae02fc5e74e49963e02f46054061841e01821efc3df0d551aee3b886ba843308644224e4794161cc2722c6ab260d390e09386fc940b281494246578156195a71fc279200538ee75e827f1de905a60b48e398a3e4f0271ac10f0a551bc64c580b30de138ce46e92729c5f0c7c17f4565891a37ba2a9c25d05190dbe2b2836f0aa5237646e8ed89c5b) (ReplayFast.packedGroup 6 0x38fe8218e3f1fd53b2e7658feb00623b72770d6091bf53b5e7558ed71dc140763188296a033182c68c500b8e76402a535c0ad14d60f92794c0a71f8106ce2bc81b2864707e41914a8b842e2a2a226c559089911462b384509c4b40b498a4e15869a5bda354c3710d5137061048e149b4301ac4784d2f943a3892543ca43150d11362a8844c88a315642284c09867e30223cdc22d1b411c062c48dc087271e6c1c94481831a140c00a9351269e0f549228d430eb639940c88d3b0eda10ec2238d61162a34bc21c820f07161c04108848117311c0600a9349060e032c22e87009ac307cc9a48a6a9a53078c7db46518cae09ba1f0c3e71ac20f822ebc5d70ca1348e3b7876b1a8906960d28f291f3e068480e4cfba74e0962513cde1144e12e2586d5bb24a92a1667d90190c461de46928b0d24aa39bc6918e33150a3a946544d2184ba0cf49e34a8589b24954691904d150a2fdcba089511a5213746904a8589b2495469184eb150a34a4690877925021ba40f7939f0e65418e234887aa09b074c1b48bf699f7188c62c8b0d066a18041a8834d1c6633ec6548d2500520cac69194df1a41406605b86230c02349406a8b0d0a2a348c0148ca897a71dac5e950038bda18e2765c033007a3b2a2b9c573215615c484b45738ae615fc8dc4fb5a8de5d5273dc5890c3d06ce1fb809b297206cc2ef83f7050a1fc427290029b2f0ad489e4a7d8b0258942ed8e7b1b2d1a9653e90ae88a31a942284f938a1612e2271c13d09c640649154f1f83f207cc0e64f0191e60d4a6edcf9d0346406a5dac7ef11225052039c58900e616e41d3848d044e1b3c2db85690cc227ba098cbb5009636cc0b481309b0f189c7da4cf189562262610c46d10f52ed623981c3038a267233dc67b2bcd0cde19b832a8dc313ac6ed46d38da6173c7348fda8c974a7418043678dc22ed20e2c1c526de153c00441c599e20944095845d19e2070c123950f28f6071439b936f0aa2094c3ca92552d6639bc3a98751284e54dc1808c21138a452c8a9914f228e45448728f01218a0d9c327888f0b3e192a4e2ca9719ee263c5ac937f0f4e0c3c4e24c218e6e3084384834516b130866108f9315b930866108337194e0cdc68c937f1a3933c66d9816924dd12fe25f84e71e3d1c263849153229a1c148a846e19b0e0c346784007800e5342150c6e105424ef2722c2431c8937262c48dc89fb71604b4589bb0bb53d9e21885f708653bd6ac2841a93771b4c36589ba98d71e5412c432383ee0c8a086c10d18d51ea62f887a89bd737ac3b24e47aa421d925eac8a71d412f4e318860b23fd23862f788e097a327bc97c4bcf8b0652aa5e5c1c510f52f1e0cd94068f53162c202862082d305bc0b444018d46368a0deca9306122b220dac0a100ca003c0da81bd04c9032604c84010f5220fca6a80c906825b4a4a3c94720012f1697192528bab0b9c3ba85cf0baa391a5e1c6312cb92d0e3a9975e955b0054009801b297e29c2508c991297e0aba4c8cef503a525b62468a8892d31cbc44686e70dca28fa446c8650e5d1fc601c948920991b7e44686de8a131424374877906a21cca3cccc2b185e5bd461346bf9f3e3f6c1678f668c77081c05e92c0884b36349e88c2683ab0754a2893f686af1114508413d827a2d0c2548bcf17a20d5c5e9813d0f310d5e4c8813da0c62f3c1068bd1155a56b444188ad240e21f491b888906ae2f1c5ea876d12da25a45e18631027a5bc21abd063179e2f445e38bd50eda1484ab9888110fa220c46188ad084a2f141ab830d0d26567435f863b28da2f0a212d063179e2f445569573084a220c903887d246e08341718bc3179618c4929888701c25bc403e94d10fe203da10ec76d20de0872839c88303ca4b7a5e3cbc720ea2f4a5e3d063179e08345568bd109565a7c5e38883010641ca83ac6f920c62f3c10684252ae621f44419237240e2f445e18aad2de2494c17780e11796170cb69975500fa4dea839d207179541be0f29408a0cf11ac43d50658276174a831c4a5178e418c2538bd2a0c72f0c5568bd120c303843188a48979748045e14991895e2d0a09ec13d28d91dfebaa92071106570a09ec56d041a14841ac80e1110e494cbaa80f900ba167c2f0802f0132020c2e58895235e1dfc04e9405027a1f32212cbd1084a1e665a18aad041e2f0c3189655095a2f1a212c99117862ab4ab98883240e083407080f900f25d545e288ad10fa215c91b888110da1dc4a3686312de20fdc21282970b7e08dc11f94150fe62f2c3cc977ea0bf17c4847505d88e21062297c00518d614ba7a8c28520f93d06af783010cc215a2764d4011d91099e2f082669e7f3d047a882791e7d1aa66b886a8a0b746ec8d683f3236d41561fc973e85e70d5407082f2a0a7482407a484f8b02213cb5045878b0e08d2826c0392121412e58b80bd18011156261894708a9410628b865a9d4752347518244a07f0194076503996862f3c5e282f517a5031e063970ea0531dc481450338c62582a816c5fb04dd40ae24e83c09dfb3bf489c83b3225d40a63b98c88a04b1d24ac05023850256da810c469078112761d2849d075116c67c6841c81b316c406c4225844a262a80fd42d1ace182c6b1501989d2138a3aec47b090e1d721efc3df0bfd405e14290d8a0171d1435e50038af2597ca5c50018c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe423a6c20f1bea570a390d6090a560084135471994ce12e2341c859101e015a115c661045616443cb801310b508ae394846f0e561d3445e84212e821e2c330834d2a720abcb92802110f61e2411582172e0636bc06d826b00ee415c5678c6d09c62994637422b8e561ca433082af004211bc3a688bd084209ac11590571ca108ae39087190cc208ac3418445143a0d6c6db47898e561ca4ba0834d0cc20abca9c874d004209ac510878902791e2e1a6947c8f13376c8b6474d869a1984ba08db3055d1d0671f8eb08dff42b48b882cd20851a36944972910d21b32001c00311151436001850c810f000c043467980062f22179c00305e5189600193828b43000c4ac45938006566a2bdc0032df51496001940a8a47000c3f0452180061f6228ac0030fad07b600181ec8a13000c3c844f380061f32278c003112513be00187de88bf1c8438c824a888308440e6946703f21b34946443f8eea25a2208c7ab13390fd630c85ad109d0fce4328d9087a7528c2c096a111c207a21e6c0130a550b0e8bc907f058644721e5c77115260834a958771041a27221d6c583097a15a2068cc6715ba020c5b6404f8b0616b4a5540039c9a000c700804f059a3792001c0032a3603421c8c37b01a509566e4871704a90dee05180a513350b562c4871f0c3236720f5ce4b18d90346068804f1bc9034600180d108b63a2a068c00308d60344220886710ee0dc46e385230a420eb4b568e8e83bf030409e418189fa063410a81cc81a3000c2378e66809f11cc001c2d503d6371c74e80031cce013c20880d11d1610fc433884b08ea379416b8e5b1e52072471483d329f23a02068c2d50006117c733400385aa3a740ef8e9703d6371c0c08e010f120104291843f06f6000c1f582d91d0203446f2418185aa07ac6e381df1d2e3a74291804d08ae3a2c21f8391000637940c08e80872300fc0268523087e0dec00183eb1d020b5c0548fc11cb50b5674e81df1d2e07ac6e38e8f05aa399c1fc96af10f220e428a42d59d1e077c74b8e9d03d6371c1c88de505aa0f2c2c982d91c010b561f5840705a90f2e2d0947f077a3a4c2d085230a4a36b422c83b51d1639c473a439183d6371c0278e8f03be3a5c74e87050a4614842328e8b263610fc1f583f310ce3a0443b80a9298613ca16ac3cb1d0107ae74e81df1d2e0f3474781eb1c021c1433c87951ccd07ae1c88e8b03d621e445082d5113e0b0c72d8e290d1a38f21e6ce9d03be3a5c3c483918722399c1fa83ff26350e4601d83fd06f507ae1ff96ae83bf3a740ef81eb0722399c6e383ab00765ac4745857b0fda3a0427886f908ae19e4747439183d60eac74e852307760ed47498e750722210c3c584711bca1bfc22c8e8a83d70f340f581df1d3a371c7408e670af613ba1e6c1eb03be3a746e38e81079a0fd62348e8e879b148c29083f50a120f320f5c1df1d3a371c0f587a91ccd07ae3a08e9309e21be433c8e8f0e361c8c39682e71cb600ec2f881eb1cea213441c82d5111e38046d6858d2ce601a44a344f18be213c474784090c4a16343a6484d8f1610fc3c4c4571d1513c629185212a1a0fec41c887909e2068c6f294ff0e9b38041678e4c8e8317c4aba85f10df219e47478409136d19e629185212a1a0fecb384509909a1e2c43c843f09e23a2c0d184651bc913be1f8951107990eb66e38e8f07f6399a0f5c3ad11a9077ea0c80b70c023a7429185210a1207ac33c86f903be035470183eb1c523a3c74083d310ea13ba33cc62307d638a474083d30bca20cc28ac6790f1238040e28de483d702dc30081eb03be188c2098e6683d75aac73341df8e9a148c0ef81eb0e82148428a94251afa429c5974509a43e1034311850901a9429601d8577299d41be0418ceb267e0582770d06f21a528569568ee10a5a155c2af81471429427e3118d551b45369652d8da51025426e0c5834b039d1b3600a8091011a1b323dec2070f79424e26c887a82cb020c105888111061f04903816503ca33aa2fdc5fb0ac1423e3b5931099f30ce467c4bcd8c162f327b8c5791ee242427f0cf3f04fe0a147f0508782fa0c6283bc34320eb04848134049877a0122837cf7307fa436282cd51f0489316e62d945b1869415609d92cea04b31946008d011a822c5c9a18cb4a01f2dac2e38b68a0170ad41669013201a0eb48074e2798ca0c3c5ae4db79b6e00847134f6798c602f45ff4f0195c602f45ed4efb835e3c02587cb0f15fa59e45714bf997b62fbcb3c8bf899d7082c9a9498b81d236124a5d6550b8e40923f5c29913151b3610887ea8d8f3b6c12788ce8a1b082c28642a380260a8c675465387323bea1b5c19b06d5005e2c086cd0d8e173c2db80171329009e1d5802687db41548ec83ed23c50cbe0598f6684db17cc17394170b7209b4057856912960cba029c0531d0d09ee329911504f63f7a7c5c08d02e93dee805870e82470c3c0914e2f83ee38ba767ca1b2b65222e1ac888a800f167c00348af8d263b3a015c08d012200aa41dc571276d1fa6142857f008242443f4883b115d3a167bd91008f9311ac70a465384fa0a1c7c540879d0a20f43d28833235e0ecc2cf805d29ba534432994550f92021a826c3b32a2d07ee1b181fa900f017401a83b3100e1834aa74f7ba09a0a0c7bd504da0b209f4843502d8a2e3852529ca532159) (ReplayFast.packedGroup 6 0x19d42f988c70c7e1d142da45f38cea1d243a388c11845179e36e85b5a49e1c3a2aac17d27d11496b7f92aa89c70f5c6e544799a8a34f460095011a810fd60c8976887e7179c31243e58b5a2faa1d6cec5111d016602c805b0a490e3628a880d05290e26394861b002a4a040f9891084ab0e2412a928103de4954ba08779002a094c2ec85d1103222641d6882d0e4e17cc30c86f3146e0354409813d09c60da48ca95391ffd0e2612a928103e61de400a85d90ba222641c485ed1c150e2621a85f10759095612a928103e61de400a838d0712005c6e443898b020054628896f07ea10da12ac01504a6206412a899c85eb158c2aa8620844f089c120c5b32005089e127824d048e0904a4682270a9a153c2c4861b0b16091400c83e51e1e5d0406a88cf150a38ccb278a83047b0b3c7ea422784825d04127824d048e08dc113877908f216d492a89412502168c0f781f307e6267438b84bd047a09847a38229290e035478a800f003236941c488b905e908f625e823c8b6b11e4120948d2e82093c12682270ef21ca41a6872d0e3a0d6c13089751e8e07e40078ded2a3e16d477d88a5071222e46728a848b6b16d41c487828b6b5d0411b82270ef218642b48c1707861ea4467902518b6234458780bd17f111e6120948d2e82093c12682270ef211e41a6872d0e3a23cc1ad82611e8e37b425585b50c3215a460b87a9078116d621e890e88f30904ba0824f049a091c3bc925512824a040f784790a2e12ac44944798956523411b88990e2e12f41308f470452416478a80191b4a40e41e0847906d10906126824f0ef2090412183cd0b6a153c2f786190b6e36645da82fd075221a44b58a670e6525ae126824f079a090c12085b50a9e18643bc8d990b6e0bf41d488690e5209341278247078211c46a34869ae82035458687010e520d341ad878323f205d425c4701928212e22dad0032e82089c38086550cb616d438e8a0b0c36162c44c80d51db61e0a2dac2270e02196c32a97410ef2092c4b582f9130a162c2da80d507821e0eba088cf1c662344812455b8e2e21a215ec783057a453c16682b70ab6423215ec2bd05920b4c88f962121011e0e80d9027058e0acc7f796212025168e236838d0b465d0470185170e5a1c8c38d87272502528c0f987832b6643ec2348501180e25c446780270942006471649718e4e1cb412887648f071cb428b85a32e82380c39389710f06301e719868f1f5525c602a899c8f070e342d183cd0e4e1e0c77482d11d31077e05f81de8f07168cba08e030e5a0944a9d941710262d621e6c5170e5a1c9c391928103de26742c682471be21e5caa0897124fa0f322edd48d0781168e28b851b0b461cb4393846d203603547d282d71f29168e2d185db180e1cb43c145a3980e168c2558e32980f168c39687270a3622d471945db871a302c396872718910e3628b87230e360e342c085db2a8207a22d1c7230e360eac60385a30b0214a22d1c3ab0e461c6c23495cf22de184ca94851707561cb439385a30b1a275e23687648b4710f4a51872d05ce550431085a30be2275c6974c078756302c6034c0d84ae564a605c5170e361cb4173872703d210f47674c078e4e368c234916f2cca573a5fbc8a120e12fc63da969e8d1f0b2c164904487e71a141f946718d1e1b64338876909de544a5f5c3b72af906de0db81bf040100fe0208ebe807b00fc01e956697bb08343b8853b110221b4a2c87c10d224c041d8958097872b1c56b8bc315b12f265b48a9316ae5bc45b34bc1a8ce4a125c7c1e90a512d2e3ba89ea956f3f8479f8ff104ee4022532c1a30965283e3d49667086127ee10981ce93db070c6a349c984960c84295496983821fd24acc471076a015446ac46f1a8d22ee7f582d120f922861678d96913f188cb458d5d1ab5224e3118e070e5a22d22ffc5ff060116168cc870523290c6e2c2962b25fe176a0f6c17d03da20ac18d488b97822df49648b8e90ef0d4cabf86f527b24c6243ac9fb13ed20467a5902f07fa410a3f8c579050a1fc2278c81109e121a638f824a8aaf00542a685571c8919ae33589d090cf084c84d464b876e2f3a0d2c1a5096516d63f783a90b6a192a383d1e30e0e47923c1c6851b46146c3c1484f802a10fa042c17d04ba0212426c205061e56d2290d3ad0a4112ce42684b316962adc4278c0d17ba41842528bf6909f213c605484d956e219c606884d0279219e60584a7181d12ce42784b31815213e09e8c0d156e21369bf8bdc8d7b1dac42688c31ef61af446c8749212921363b588ab11ae5b42425cea1068a493ca1944b3894e303c259884b17ee30342e3876f156e2f7407096932d2222ac11b88c313da301ca0a955117d5212e6068bf7156e2f7407096932d2222ac4538237118648dc929884b17e2097409e484b909649542e3876f069a3044185867517d6517ca0a8c069097302c55b8771288e220c4568c0d0b8e48845ee48439bb204f20b3c0452aaa151cab580a302cd1fde3aa875f0b6e26da3f6d0532b851f86098847a8fbf01ac7b247d99d763aac1418eae87970f2c56447d795b62b241e58ad68f9b0fe485446e180663b922d2c5a50dc22cd426f8b3a8f233d247a988bb16750996a9d80432c7e55ac3fb82648f170b3450743ed87da416a3c4c2fd04010bd65ae8c65188e0bd463043918086)) (q (ReplayFast.packedGroup 6 0x4c479b47d581062b6229fc4ed14f112862548c830e9231e42578c892052128456c820f288e2204441881b1186481c3ea8c4d2e0601dc29f47d58616406cb9193da8ca7194c6ab44a1825604f42508335068e250464544a1842e04ac09e811d19062b643a484af095a1174238817108e611b48148c6303ea31f4a288c5702fa14e47db8c8b18de1ba4a72877925020f544f59515134e12847cb47bfa50e59aa3a4c74909362da23a4c49715b212546418499205208346318083288e220c903853f81f203846204433ae82322a218c4ab18c5069e1a38a1a81f737743a4956e81e303a42f8832f141e0054aba861f0c460f042c694e9081a0f54204808f0126353407880fb0faa12ac1e08095113204a4161887b127226fca178141861e56aa078c0e90be2188c20483d50c3e1634a248497247e3cc2074ca0f08621d7c3aa81a701d2188c5c380f108da351a078c43303fa07cc20c89e31a8d03a62188635034e10cc07481fd03e607e406d8f3b141e1cb429f8497129e12b400a84ab0e5a4b5419a875f1a8e04744f18d8519ca10644db84b3097e39841e0807701260934511814119d205843df87c32462481c0788b1d05c22c7a4a7c72d0b1a253cb5d84192a81283e1be8a0e834f00540d38ecf1131069e2a88d5d087a145c0d34b878b1a2652526cbbd149a2daa488d42d12212dce35789948b4305fc2d0452182fe14824a8c207017e21a20e7c213031a254409881ce8cbf13fc32f4b5f910e4c8c14a4a1b8eda34a4a07445f8da22f3c6dc85ab0b52117a0f4ca1b03d12d2e0f781f71c724a3239ec36f20161cf2291c8c30a452c3ea3b88a495a311ac220c12b08812b2672a8ac88b0b16148cd4ac99d6e388479c4a9da64a25d239ad1b11d9a596a1e3c8a1003a0bc415c83c684ef1cd413b8279050a3e12541d3ef260d1a9e353830494d34734ac94a538b3247aa4b6cc6f159e316461b906118e11fc635c90ae8aab0ce42aa42db868e0b6a1fbc3f70fe105160a28f8a844300d482641fb844207ea354c75912d900de35480368dc31a145a5464b84560e522b3c5ad0c95010602086e085470084151432383de0c8a226c567089911462a884508da71604369435789863e1a13ec3570495032613e80c8949f157c7ac496d8ea625b2446c775111928460348fe8937f0d4ca2886fa93331d8417c89c88a570d741a8892f0a560abc2a895f2930b0bec100447988f22c5a15ec5c7057925d637e84b891f30f540c889e5143a3c0c47c83870dda5a2c20b4971886a1d6c97e478390de000a00ec01d11421e0c7b5496b817a2c843058b2492b3077c56d80c3158524ce56d830b1591244680f8c7080c3018447381e3126621fa487c51714d124060bf8fb691ff139cb1848d18eda583a3ecc76d288d12fe5b98b5f0fb22e7c4688ba517422a74a8084b30c1618c44cc92c92e7a096c5c3886b097d23ee1a4820909d6182c5e687472e29235627b8fd88fb31f6454e8ba111a22e943b588d509665a9c5af860b017a4da45b948d58efa23445d28ba1094e24bc5af8ba3170e171c36e86751ba523465d08a9d2e8212ccb538b5f01aa02f45b9863126864d945c387af069a48dc92a8fab11a2494c5cf84d904fa5cf2468cb5f17422a74b53925516e602f45cf8029266e180470a8b86918f0d0c97248c1aa6e28423ecc4a517251c16382917c818f3b2406347a9920228840ae8ab680ab12ac02a858b88e2235214bc36903a6204c09e422783a60a5a024c6230f52162c00a8959087a372caa080490fb201541e982268fb300542c587a912b210f46e580490fb122e66aa88f311311f661dd8795044f089c12c42818fb23b5c14282811e3122965278a5290d31824847482da0360b4c8a84819859a0b1c813464785a20b3c7f8436d81c25bc4b4f85bd10fa48dc1b68258862b18c43d787b7246e22c480e8647046e0c52353d2930d4e54da3fec8bd2902339213bcfd904ee44423c1c2b91ead1d264508ddc80731d2402080391f711d2672e90968c7f1d2490a87490c7e3b723a4c63f006600e475a46cf8eea06bc125463f89563b7c23996b500d2019421b854584ae56ca251c775035e11fa01bcd711eba00dc7f343cb8b3a20ea042d23710460212161cbf705850e9636486cf13290a5e1b484b2837b0e9425183a882cb387c8b040818b1a36d471887292be6158203dc76d041a14c403d89a902ca04f40de8ac717862b6431885bd0b8e55c45258adb10fe2b3c3bd96b30caa22dc4978335010106f603d876d02ca055c1e58ac915b61db403d81650ef626a409e95711102206c49784991596585c569407b8eda055c184807b037a511c441920719d60384618407b80f604f43b6957110fe22dc187863f041a14c456d8ac715b22f0c3bd96b30c62292c2de892f066a2b3c32a8081959619bc36e87110a32126422d84dd15a62b549958e6507aa2b4203dc76d2ae221fc918887d246e0c3c31f8309041a0d1c09082db2b1e13ac4df853913b6047c040807b03c605ec56d88fb11fe2b1c56a8acb0ef61a8c3c6920b0fe61ff43148297052a08fc2a292748c7f1db40419447267626fc43e8883016e04f4411920719d6078c0f280e11216047415b82c90c665134619416582ca511a312cadb190a313c5b59029277117ce342843f8a2e10fa10ac2150a26073a2dac6090ed6) (q (ReplayFast.packedGroup 6 0x2f3cb6d842101520fa42ab81fb2b26130428683e1061633ca260c0e301ce2ba20fdc1fb120e130469d8b1301c60f82260c45f19ce2c5434989c088bf18bc1f081db2cb907ee6a08b172a0e34f2058c5830da2159c22d8bcf0b5611cc12b8253016257a4237801708be07ec69686ff1e5621541418c7483f72a7421b40b183f602dc05841fb979e16ac368846b0b0657a4b6d846f002e013c0fd80db0982157421080a907d22a3c292455d8b061b44af48567086d14365e785ab0ace1b4423585832bd2005c3a189b3120e1dbc3b889ab1c2a2a3c59b8d151afa25040c184b9176e4e1c2868cf283f707ec260c46b08de005c20b804e83f72f3c2d5845b0ace1b4423980150b0607ecaf496ff1aae4c9412b897483f72f3c2b386d10b5e11acb6d846f002e013c1f5842104a6095c05483e903f6155c18584c08aaf155cae641fbab2607ea260caf30efe33b21f0c62f245e4bea01ec03d1fcd09c61978270834b11ac20b40b188d6005c96e804e80bf38240d2404f80be117c027805f179e1b44ba08db8809f013c239858308d611bc06a87fd044d013e02f8bcf0aba1b44b6d855908d6013c23785831b9211cc22d80b11b96355c9a083e081635b6c26080b104c60f82260c3ed01aa089a02fc46b0776017c26085830ffa188c36883b707da035433992ab216e4c2a260c05f077600542c180170ba222f450584c094b33c740ae902e8e5721ec3959254906f12b425f405f84a611cc02f45a78846093c0fd88370b4e472c856889721b1169e2bb85a728d20ad413c832f21bd017e02f84230da2005c1df83b707760eac2c1824f03f6296484b8b81859a40ba52cca59215a3b747f5857721aa057448c4a599eaa192c40c41fba2b2458c83e88972191017e1df83b70756017c0fd8a5904a62e042bb84731d960ddc41e87a510322e4e76e909d19023faa5c0c25300be0eec84b82cd08e640ba52cc1fb00be005c8cc82c704a642b22d3cedd213a413c836885f0b4e0b94ae0883283f7094c368858303f520de84b829d856a44ba0fdc64b00ff11cc3ab405f8da2005c1df83b707760eac2c191711e0e45648b180350aee017c1bb807f1066459c2ef88372292192c88d824f235e432414e81fa906f094c8ac8e1d20f901fe1dd9159006a0d8403f90e907561b442c1857710be20cc41b845b22d62e047ce82532452296483e4b81ac9a032408491490c96446a08fc11f16bd242e107957120e6242a5b4c76d09ce4e5256cc20d2cb9262e20680d481d703ac4c58f1e94fb188c53cd74101a929beb3190232b4928fe0c78330945b103c43d49ff8b3e20ea4ecc069200127561a39074936f370470789fe8dcf1b9c3728a3f10c926a60958211028a29bc0488a2c8bab1dd42ea976092db3c1c128907c929f12a428e43af875e09ec7d948f19bce35fa1d7c27b21f10b9e1738eeb1dfd0b9e1d783b32269005e47880170da2149200bcdc90e520b9c00b48f18bb238c412a898687a71604aa083d291db224c53e48cf85a64522464ca77204d209e1be865e80c313ac03047e18a323cda3eacc6726fe32da07cc0f9240e14523e7c54f0abe17c46e5408d802a05ac0b98091011a14b40c788f1101d1ceeae788cf0f9e05c439d47cfab9e233c3e7825128611f3e46783ab058e0b3447685ad206d1e1e2c8864a8aa702f42a9473b84a21cea3a4d6b502e2028239dd431059a40da39cc2f123d51cd64b684be85e30bc41428f8e8b5b3bc49fa8ef30ced15563bd90fa850f3e94143915289430b9c7344433836e02821d1c269074510c63f08418867316b4b504269801e33ea0bdc4a116d20ce40bd830f191105ee134817b15b212845b4820518de12ac63180831cbe481c44184a71702320a19cc33904d205ec63784a116d21d2463c8ad9094a318c04190650f86481c72f4339990609a40bd8c6f09d21d2463c84a116d204ec0908eb884d304f421982691912129c4a78c8284d304f41348955190509a6219877109422da43a48c7902f631bcb0888811186048a0bdc33919164eac641817b09422da413485192c5a04f2134c4310672322c9d58c8302f61dc43a48c790d6212845b4820d097258b433a8123027a528439a8e1104d2232408e84dd071601dc4378c7d12f25114a3292ab0f0d10c60bd84a1061e2da219cc17b09422da4187833918fa05ec2508b692756320c3a48c79086216f42aa8bdd18c515561be8771041a378c440937709475d0409e4431a756320c0bd874918f212845b4820d2a610ce69d58c8302f61dc43a48c7909422da4536813d02420c3c27d417b991205ec645833918ae0d3439c4339991226dc09e93ab19060ce43e087d508610ce664489b7027a0ce42508b69024226a439d817b19164eac64180150f9e209c7208555210e31f462682990d0a128c180824f080126a664489b7027a12845b493ab190612ac63187d50f822204ab847d589422da4090874918f2083409d87d502c106c61068537246633e20bdcc89136e04f42508b692756320c47384eb10fe48c467c8c570e9231e42508b6911ce21fc918887d246e22043e084eb0ef6083409d89d913aa048416d834700f626a49ff8161036231f408f8c630612078c0bd802f0dea313422285d90c5256cc56c8c41052a19bc5af85e129e926de9d58c832e82322c4a7c4a116d201ec218481b90ce) (ReplayFast.packedGroup 6 0x2340bd8fd301e618241ee8371243201cc0128f9d020e2d5c5498b6d1d4a1cac5b3410780c63d8c0b8845881e702340bd807304ae3f4c7e8863d00ee041c7c185e107ba0dc403180391ec6009461b84bf159e0384a348fa91ee203cc2e386f918da12d4488410787ba0dc412d80b32446106c61b8acf266a03d2046c07307ba0dc40318025020e415c52d80b3064a0c8c911841b097e02341ae880f065e17dc2d5410780c60f741b88589020e204c2a194e30e4e1572083c3dd06e2165c394856308d6227a039c063002e111c08380731b6a096411488131c62165c2f68560845316246ea826c80e7111c1ee837100e6018c01290570166488c20d883680e7005c0838447002e018c24f858904b216e45e880730cc2192c1148812893f111c1ee8371002e56dc75a80631ec615fc0128fd320ae296c05992230836246430a805d04562f447b9444787ba0dc400b95b700c64cf47b1410787ba0dc439d8fc300c63d8c01c8025020e3ad2031cf9d04a63f441ee8251048e3ad40318f72804b00941288f9d088e3d8c2398459859a3d2a223c0251f3a08f41288f62804b3ad40128f631f3a05747a582cf08e63f52012c44704a63e747ea8eb507ba0dc47e895b70bd20f7401a8e130049111e75a8f9d02ba11cc7a543dd9f7211c47dc8f4b08de3f541688f9c83031634a7b4129831a3e8428391b508b20f7436882630252529c3a887590302127c22391f703a6124c238847309721084aba86d4888f063428386d104c63e8422c83dd0252529c3a887590ce610842cb95750daa111a339c4710ce5127e0c68fa10a0e11641ee86d104c604a436294a70ea21d6438384710842127c37f4707abe20d6c0e646ff9db62e1cb45952904b104a61be89f3095639ec44c8015093e512409481bf1b0a00b432c46d18a0e063422e86728cb335341e044598a0e399422c8418888f141c0c091b50972084c28384470e9e52a43ac818d002a285c32c802d09250606a1481810ea21174a5346c58a0e0f5473289710832119478f467384260732334cb1502f613940bf819b040e5a947b387d1240e4d94659438d86b20e3228ac35901ce595c4068514842350540a9812b042259fa2efc4ed11a9175e0958bc0845f08bc8e783b3234d17466a380fb133a043c4cc45cf972641f22d5c3b9049612344ec45a9803612641d3458b84a2162a0d7c9ef253904de0d79712826b04d409b878c87ff3d8c85683ff21510f2e1b8873b1b3651a4855907d213a1ae41e5457186e249042bb8571002e479a12fc5810b9e1b2c12f4401a82a100425c45798d023572226c9d311ce21fc91884eb2b6209fc47143f7a5922e2a1e8c68b089a0f8a188c4bf024212ca13ec019004209f2163c9f710ea27e2160c65909710a76041890a84e71c2c38341b388e200ce13c91bb04e6425c14e8fb900720a14a5c87e30bca00cc8d6841b2446177c0d9809b07ee0f447b891b7033612ec37c851d129e12942538734806700cc05990fc853b00cc87e8273212e0b1c8c28e0d225e0b0414e42c784e6425c169829d826240ba13cd15904f200cc87e8273212e0b1c15a9185063a44ba13cc03326b643f20b3c5ab0b5223ccb454033a2b209cc84b8279006646ec0b391850e5216241d2803323764564139909702ce461418885890c960a7213cc2cf2379059e1398167212d00ce1399097006646140b3c2c722b100ce2e88273212e09e42bc80331f7200e4a75403380663c740b385d68067175c01981311f7100ce13990970066174413c857929d5175e1399097205e0b348ac45d18ba20c4618891bc8ba3456413990970ba20c4ca9c8b808ba344bc1399097056a4562188c273212e0b3c8ac42738bae3ee42e89159062240bc12982512a1e4dbca7f91b91e3a091c8de85512376434c15c912f0f5609cca9b82e321fa0c4ca6891b329a90c468ac811d04a609441238f1d14b2434c18882b7225d0c468dc91590cd219cc2cc866100260ab417194d110420c42339c2d1237919a62e886b10f0e26922ebd1592a3646f40e282d1205d17468ac918505960b248de950f205d16be97093f12495169e12783008acf1464220455da83229522abc927210514a611682851212149616682b520291436292850c857f3dfc15f913d05ae4032292c253002e41ac3bd835f03e2149429493e68a4b1dec1af81f103de5b1cb598d930a4a14a612789568a4b043cab087610cd25864198450d84a6005c3b244c18c62290222fcea517750fa6452800914b50e5637496ca816335240549676809f157c1eb8f6e802f094c1ca85670162013c2c1801507d219841df83ab08de005c1f585a687d3138c2eb43958b061b44027801708de02c42e88395002a282c2358473272e1fec11a864b0ead0f86090830f20350e5600a839508d642dc2398421082e08d405483e90f0255fc15d41fb81525aea058d067179e159c368846b2db611bc00b804f0b0619bc2de80b10846108420b80b7078602a41f4855703f60f8422f8d89167233d497080e30d8a21846ba87b9093633ac5dc445f8b7a117c3b38ea70dd214a222fcdfd08be2cf21f0c46f0da202c421182570ace16f4337801708d6013c20b83c3179e5b6c21080a907d2155c0fd9593016e0f843b8845f1bfa0c2c57b43e188de1b44058842304ae159c2de866f002e11ac02784170786)))) (q (q (ReplayFast.packedGroup 6 0xf0421a848d001e1664508404981e612ac07988930092188c0d182f5087a07ac2c68fc5241e196c9d3800f00260abc12387531c32293c70d848c83d70964079862303460bd43a981a30ba102fe300813d03d605ec10482ef158e02fc61b42f5a13e22e20d1c0f30fee599c3af8d55294617b431187e3116a3f1412c8e831126196c1ad843d078210bc6e780fa81e7188c53c80490c4603cc17a94ff03433f142f8802504f20f340d097411c6612cc77481a31809068639697411c6612cc77481a12cc50f361f88e6b2e8238ca079c02501e60bd40248623079a2a142fb916e879b0964024827907f60fc4498873b180a39ac76d92f908d61c6c39183cd08521a6c87d8e9092635d0446e40f3804a012413c862312620bd4ba083fb01e638ca498c2f5009224c44a78a6f1509253e02486230e522a144a3d16f2b4a0b3c74c493184b208dc300817b159e31b43b9949d186d1f3e4ac84b318e202f45914455808e1e5c4bc801308521152078c0f10f9e39ea493c0c31c91245e63f91dd1919244e5b691dd16c9243e30f95f313b902be057899a8aa718046be8c2519ae2cdc2a98d14903f2ba45978b05283a2b5a38bcb13196234cc67e832b18c119f633e871705aa0e22291d04b18c9127e059849e87eb36c41fa41238ed21a4429181228f3f1e7c855481784a2351a3cfc7f120f913ce1ac80e109e51c1e6de951e836f06dc73741398c0254d409c835d20ae09cc3ab4139808a071c779821308e61eb2020c7070272232c4448afb00822d0459d881f1556205c3cf85c7167d207e59d820d2b5a2cfa09cc70716762bec0208b4102722aac1ae879f167e252c1768209161624bc562479f895a2c6209ccb410f8e207c57d81390f3e243c4268ac48e0f2bec0208b410e0e2bba487c34b05362c2a383cb3f0c622b74252849516322cb42e38e790c1a4eac592404186162d0201fc03f008241fc164908a80830b4c166914c807f3fb440c901a807b00fc020803c866f2de45d783371715005600a8706887f005421f40eb802a03aa485c0151c8504de00a813685830054160404f802a013a3e7c0150f9d00ae00a802a8dcf0054373489f802a227a0f4c01503d123e600a88f88f7f00543df46cf802a1b3a2f9c0150be5138e00a84e29213005448745ff802a17fa16ac01505a9241e00a8a048ca7005432948e3802a3582470c01514d5237e00a8a26831f00540c748d5802a361a369c0150da5234600a8946919300544704875802a237a22ac01508a921ce00a8d6a87bf00541ef4861802a3db242ac015122520de00a8980906300546e64127802a049a410c0151e05204e00a8de0873300541cc480f802a382a406c0151a5d1ff600a8dca8fcb00546ab47e3802a24c23e8c015146502d600a80b48f9b005448b47ad802a29c2355c0150d551e6e00a87ac8d0f0054343478d802a28da376c0150dd91e1e00a94868f03005451445cd802a17323b3c01514390c1e00a83068e9f005450b4743802a284a395c01514151c9e00a8a068c4f00543134569802a15a2385cbd31a2d017e210805e8aaf0484aaa901a8a4b41e416c916089ab2424292855688c3118426a47078c6a18dc3f2470586f6033a37fc0132c5d1b161b0924d21490b9e1739131225a0ec477c461d83061452240d27f26c50f4e0608b688253187436286ff162a3d9c4a08b9918c604a41e9967b17fe12041a1812111923eb237fcc630c3a2ffc6a1834907a634ec3b681291a6a50f47b38b148d8b1b140948d350c3a2ffc19a83d31a7602dc729923110fe0824b3d85348d8b2c54094861d07a659ec2408f671f9d1a367a68f9f02ba3ada30ec61d2e82350a30ecc630902187440d8cfe8cd304c4433461d87a634ec0948d35068a2c5436d81830c3a4d64659461d9056221471b44818902350c1e98d3b162a083c30e8d25196603845b480c102f5187628c8bff162a12046a183d30da234ea240cb150a362ffc28b8d25017e119e06a802487a725540948d3517fe19a41a78d42832b0c3cad741298d1a04a469d81951a861db437f8b15041e349446884e7143621fc5ff88b70d8a0d2c67f861d28c504a669d81951a862c541e98d2b0da22ffc362834b18c633fc09493990f5e48dcb2b8cb282532c5469d81951a861b445ff80b702510f4e27f81951a8634ec240873f17fe14e467f4195962a29b42338f670e0a06540fb81ef004a5aec4f183d320fa1e6cabd87568e0b140413192d5162a29b47b387790dd24d144c5802488cf29b45ff87790dd2140441887331a824a044a081ef1732098c090830f08ce406a37fc6ff1a8629b45ff834302f51bfe19a8b151a761b145ff86d180c205ea362c503039d1a3627b887a8ce7005c12c4649895621ca31ec64b12ae58ba246c48d1f0117f679e90ca8bef56942f4c2cd1dd116e647d8b4687a717f4115875685eb0bd41e945ab8e0a45ea2cbc3930e95163e95c84b88b0b01fc07d457f948a3cca2b1c12b0d19127e3248e2514864f5a11dc015008608ec51f44599c8e0aea223d0071e9e09fc82443dd842e2852139c31d0e4109b61398584847b0deca03422988d61f32083c58f0c9503ce2368c04811b405c8274073849a413a031cf5122e100967ce80631ec608f41ee8371004a01cc1f5862320be1c9c6724025804a0fac039c08d07ba018c3c78f62804b) (ReplayFast.packedGroup 6 0x163402387951d3106de6a384710e923a62040c1a31a8e11c43a48081059e56920d1c58d29fe011c3ca916f05a23ba204dc09b1aba5a2c311807f036e068c2c6947b29fe091c30f95f3121e1ff4406941503960d7452741a39a8e068c4ce41b78c462a040488d5d00fe17c41ec840d0812187c79b85d70b1a3a541608d4706ba03ac0db409b813604a46918d5d0c4601fc300887b028218c432288b1110a086412091e503261cfc1a98e950b1a23e2120d6a90cea11e210ccd3f1daa300a04dc1291a46188c1f58fdb00fe108c26c840f082a102401980250a46026c33a96a9275634fc58c88c71805026e01d860122e63a6c8f491db0b861ad404d8377106617941e785e307e5075643d850b0c4504462c483a5130d03ce38f87250eea226203fc1d500fe03cc088872512a636da0eac35b01e504460ea807f01e606840888d470aa255840878581043201140b8852b1d0d086603f80f3034204446a3810f04b20be41ae82411391075603f80f30342044430f86230be2351c238813111f9068e23881c31399068639481d481e704444ce811100fe19846da846b03aa0864079846f08e6157414b81a3034103ceba0858929c6035407942198e3e162416a87bf0c26218417a856107422ed42b241d59b6a1624af985612ca1068e53e84131b6a005c1e084ab011e261cba08db3047654820d0c111002e29f4209857300660fac03f81a10e7611cc1b9883d0f4a495404885cf1032233c80d41a19b6a19842c48df305aa150c08b41118b1a01fc9d380110026091c08885f129c25a6430f840903aa338c0fb81f112a64fe2088c07f29fe163402393a704a6003c3ca947b02220abc0d18623294640ac0d041a3a74e004c008800f0b1a011ca7f879528f6106428b95f32d165a0c0d1849d176a086422286591f250abe03f94ff0b1a011c9d380130222094ca3d8011001e1e5402484190a2e57ccb459683170e068c2468bb5088a1964b8184b88223091c9d380130f2a51ec2c687530566012420c87231aba068c157811106090ace3bb853d0832188a0decdf30a8101fe2c282530b0a1e540de858504a201fc24a82b30d8e0e8c39d42b3856606f42c2825128f60ce41f581a10c450ce60de807f27562a12159d4ff0b09020604083391819020639d916f00d25ad203fc3cb00fe0f2c00b804907d606f4048846f0102091c7f194ff2c820b241599010879703eca7f835793fa45cc88d82c5203506f60de84a5092e01241be8f2085f70c3c55341bd837a0bd4237801705f654d41e083570956261a1abcdb50e3e367c16a42fb837a12ac2398e3105750bd62528048837b06f49d480fa84f33adc7ba8fd71f765d947cf41bd837a094c07d41bd84f20f0412c858d28f64e9c0078011091a0bd45c3968b037a0d7444c42f5891a368c44c872d0e3a1c9447988612a82498c2288e6284f30eec1de8c6a844f1dbc32041b597a209a480041a39aba15f2088c5432d1607dc17d8f1506ba265205fcd5d0ef20dd2029c0531a8d02460d1846b022235740d1846d017e0244778825704a2195411341a3817e0244778811104ae162c02481a30a8a06d413285ad06b60d7432a8e2310ee55fc0e641b5817e0244a9d8ef104a25acca0b8677280e0a5a0d1c0bf022216241d240bf822202fc4c38278817f09442c58091017e068c25c953b00925ad422e874900ca01a40da95830eb21d7ca5484372dc509e6128858b012202fc0d1824d09725054778827908f5068e23589d6817f093404884b9282a3bc408882511aba02fc0d1846d044d068e05f81111aba024412684b9282a3bc412881a308ba089a0d1c0bf0122162c2d6847a817f044404882650b1611ac44f40918222093405f85892d163574257849b0122192c1ae929316e5024608880bf08d602442c585630e0a227a0a0ccb7196230d4571950117b5044602486190c36093412b858b04a2044477888df028221d420084b90346117413cc449044f0ab479841a3898e560cb5a41418092186c30c811111be54ec778851704a25d04394855b280e19dcb0c82968223012428b858b04a205c404880bf2e821ca4382841901660a5a05fc171102d012602480bf0722009431181110b16095ca518a631c661ceca4285eb00d2126c9fa85a308f50446128858908d629f4a7180f38e5211cc14b40bf8092162c31180bf08d629f4394905f19ca11cc11340bf8092024c04783b90b16095c1288623095622d4449871d017e215413c8d47066a04740988ce5004a00e41e597410f9e12cc72480bd0ee207d458e40bf81e602fc2a78623009212ac45a8893092e10f404a858b0222185c23d835b2e821772088c049012602fc2a7808f0fa212ac44982510c46098c22e8d4681e702fc2a780490956224c049862303f207cc0fe80f30e064cb447040f383e6012404981fd0fea3cb431184ab112610f41dc858b04ae0944672827900720f2c35295ab0cb6044205fc623009212ac45a87251126125ca51843d0126025404783b9049a162c310920f0ffa1f342db86af03465504392835b06ae5d042ee847a8093188c079843d294629f402485810776484ca7188c903d223b40128ce504a612b425f9741017e05043e741a383f207f496a82ff247e11ec087885a80930124237862300921ca40d181eb83e64a020d1c0f30c4601240d1905f05ea)) (q (ReplayFast.packedGroup 6 0x51c5414045808a4f520b4c96901a9059e27e81ce80ff153c03f4163961a00120a6c12b02d104de03496b6822b055c4db411189620012081c4d9137d03ce9bf8bf0810f082c8374035806a021a078cdeb1e6103a61aa81ec810b0cf404240cf818625aa066c577100d02fe041821c81231aac7a0407f8abe138a02bc12b120d014e0fc88e2809f5bb401983b32435012676382bf232e0ecc789401b8412081c56b40058092001400d86190c3601fc027839d0ad215e40248005003601fc30c84970c36013c1ce872b073e1de446884870a2e10a4a72842f2e8215a4247881320821ccc336835b1b5e2ecc10094150332091c05284190936014a027c049000a006c30d851700fe0e243bc804f094207acb62404f800a012400d807f07124104b2586190c36204c38e88f30ece05341548e9e803701fc023839701e10016002804700fe044407883b90036243c37e8005008e12ac002804e803700142c4858d03450066b959754800b033402b94ff0e52012428b865b000a54dc07d400580fe012400d80cd0e52024428b80572e8204c420c83d90cb60d6c38e8019017e1d7c314842d1cc6040c00283c1033216f410088590266006c0248619019a1ca430d816700ae5d0409885170cb653fc08e807f01220cd400c8601019e03a42a980f31a2e35fc66c832b167103ce2a98601044e22ac45387c11046207c19b89b7061e058a074ce0f01d2118c6158b512e86306a074c46301d202f435f84df1ade360cba18bb081d32cf458382fb1ce62cc2067c01b0092186406687290c36059c02b811d0c0205ec09e8bc91b82118c6428c77061e1dbca4f40bf819a1ca402b94ff017e03ea02bc07f0036015c048c3b5141d015e00d807f0092186c0488653019a1ca428b80cf076e0efc12980e929d20d6c206865b00ae0a9c7848f30819f006c03f80490c36033438e87250e52186428b8019289248fc798823508aa1062048c07f0092006c066871d0e4a1ca430d86190a2e00640fe816706fa512491f89d1012237bc70c80fa812310b421780e88037033438e872900fe012430d86190a2e006c04884b910ea1b3c129842d1a8e555482e409180fe006c048890a80370244066872900fe012430d861900320fac079863700360e9c08a824704a653fc3ca88750972033c0ab813703030604822901b057240347fb94551d8506060c0913d056e059486694551e19060616282d102ca3bdca2a90be826f040417382c51239045600c80490a2e0334394807f01e6196c08a80112e82004c0cc863700360e9c30d862901220cd430c8f05080a103434184b910ea16f4534860102521c5c7079542822b01fc079863700360e9c066804906b61ca430d94e91a96287c08a88728037012403f80f30a2e0334394865b0c361d7c007801b1e364e9c154887308ba3cc2079c091019a1c74392807f0092186c30c8b8f086e234497c8268819b01fc066804903d6186c30c85170cfa21d47de896f2d7903360668700819f48fc9b784c6819b012403f81eb0c322264b60880e80e305fc26f8e2a80db137c9724019826e006467881b7026e0124036968b1aba16243c3845b0f3501b603f80f30e85006609b81b7009206d41be81cb07720edc00c83d50e7e10641a9968b1aba012406681b9274e1e340d14019ad164a741d48259001e0064038806d030236f406741cb826e06d4078807e836b04dc39280490e8601fa0b3c5d910e904de02481370b0206d40b386ed134e26ec30c81e913ca097a0dac137002e06dc36985812db6095430f4137836a01240238941026e12e20dac091036e01241ae80470e521ba430c861b10ea01fc25c83d513ca0fd448581b50fc906de27f8048809f012430089870222011c03f81a3113208b4a3d858d066a1e540c08d5d0c3e386448796830732136402781f909ae14640e58dc1036e09041f0891316cd090648b8c84836f370430081b704323a9c29b887f246220041478fcb017a0b8459942199b1a36244788b38836f370430089b3036e086433a8715208a23640908805154a02f414742199b022eec59d8d7702fe0c3c09080bd20a906de29b81b710fe48c4400828f017a2cd41708aaa839704f40e58a91157e2b0c4bf8ac483971e644d981cb184a2d3c5f18c1d185230641ac86310db6048a0e5c6011c1e14dc44188ad036e30b4a368be8836f19d4a7a41a3808e068c44c807f01e20ed41dc83b71aba09642ed835b036e10bc0e582f72af608020e5c1111e6106de0888047034622640db807f01e20ee41db8259076a176c0e5835d04960be479841cb808e01fc31180f1076a1d643ad85ef086a07f418189670eba13fc37b41b7808e01fc31180f107720edc0d18899076a04446ae8ead073210341ea8057106e06dc3ac925705463c3a0dbc04700fe188c07883b9076a0edc7568111081a015c41b80b308120e6c787835b10c61eb41a941a38956011a088c047095601fc023862301e2357422e94ff076a0ee41db898711320d6c23684311d5a10ac04d898701f5026e0029561010255ec4c240478222011c253807f1fb6011cb45809b012256cc32a8ea304b1026e7ed80472b665a2c03f858d0c3e17c42aa968481030d744e440479fb6026c04080470346351c4ce8471025616b44a34047808e351c4ce8471025616b474c408181363f6c04081b7008f) (q (ReplayFast.packedGroup 6 0x1b6ca2b870c83b3255455297411556063425f84e7154e1824554867502d60eac00294650a0647bc3459261070642cc8e0933d0506212a0c6d741155625545528aa902d62a9c3b980050a32076c550869103ce2a8c0c6882715262a7c0ce862f2e723a840ec81dd1156229c277886d0dae120c21d84d283cf2aa44aa9741155619d45528aa70db61374549834503cd076e24b816b82d65d04555416b86c2255454d8aa5154e22ac461816b155219d42e386bb0e8a0b220b5c8b1105e22141b581db0426255454d8aa7154a1dcc00295dd0a6612fc26c84dd1546063424c8aa125a62a7c02983d5019605aa1b5c955154a3df444188ad06c32a9c54988c515290b266e98a9285270d2c0b342838c622a52138c0f3168908fe18588ae839b182430181cd0ee61f743ed87a5242208fca08975101ba535a11fd24b1106481c43e8857041e02eca598e6d1d1252d447442298d0a213a0ffc11106a204f2072c2950526039411f41cd8b7e18b4a8541cb8072163a0c8c0050a32478a029d34f0eb6141c0c6930307aa4d240c8805282d705ac0e6405380a60c1c21c416b89a2119420f4105867e513204ed2370dd6072a04cc88700ba0264017809c8163489c458409786fa1de4ba793970a2e02a439786e5278236cc42e409398ba30d45668c5f16ba04ec1ac80e104161482047d293260e08ac94840738c46478a032c07705460dc48a480b1197207fcb3b40639312172a021cc2b017a2cf201cc25100860ef4032803904d2106a01cc0650072010c1f583bd0756018c134842100e651a4518846d103101ce1de803280cf28841668ab680c700e403283bd0756010c1f58033004a51a4034842100c6415c23694e71ea9019601c808f0126010c1f583bd0756019420680a9280e1e040988067006651a404b94e70ead019e0549407081627ea032c1310072024c02183eb077a0eac0328415006651a404b891f103220b4141914880cb010c13496028073010c1f583b9077a0efc1d581050066019484e907d007215cc2ce883b0f3e019c0394163800a102443d4105877e42aa021c04301fb058c3114043812a0ef40198043004a00ec1dc83bf075615c470c824d01fa12fc1bb88350ff205ac08290ab213a41f482780670fe251ca0b5d1e7239645c4187947281fb09341de83b91c3200cc012803b077e0eac07e88bd07fa59dc0b5846b125505aeb768da90a923b82021c043077a29f442996b901620fb4236955f20760b241f7404382d60ef4019836114fa010c1dc953f02e638641818131012d05ae021816a82e74954aaf887a82d705ac0b987f4812f377c04b806481fb0fac07e9057114a5ae4aaf83ec81fb0fac0599223014e214a046c033004a00e46e289ff0119025e1668e3e805b5d0452e81b9038236e424b8097078200b4475409794ba116c1f583b904e2070ca8d826907560194019874128d20b346ef4069800a058c0ea406580ca0ee484e83cf002e0f2c2b9803307560fc4126907d209e019c1f58a7d045242b2033c0172156167441d8377106646bc2884065879e11cc03280692c7e055c1fa966d1fd60dc41e780170ae6010c1bd8d4b01fa019c424883d0f760f82033c3eb10a501967f5837b07ea0dc41e7804307e60dac04b806700ca1c1c83e82c921110dae7f583f506e20f3c00b857302ae00ac07e836b280d0fd61e5803287e7005c39d43f1879e11ccb3643e1978e04921e7c131079d0f660988d46879f22ec85743cd839200921e5c46f08e21e546a343b59582182c56243a5833a02f40cf43a38956022a1d0c0cf0965067e5aa860b16a10676555860b154d022e189860b0251016642f883d0f4a04840cf819d01160164044431386262e6c06484a91a7d0c4e18980c91a7e0c3c1d04313819234fc58c8129196e0c4c69c83a31a06495419a832b18cd0e8e1898d39196e032469f877d163203841ac820b125e300c090817f092a164c09d8d308627032469f877d0626340c4978c03024213dc792901a86270c4c0648d3f0efa4954a1483528743129c6a24135866a06a2064cb190faa04a202dc77326ee220c456920710fa208c91b888902fe137c10783590c62132c07084f3203a494cbab836528da542402d859f013202ec2b6813501910e7e28c874f07b2107a1cec0171e610e6e31784c0871349a49304339991a3d7c5a0430382f631b461b8acf137201e425f42fb8e4e0bfa17ac78b0c8e42ea037cda100de1e247a342e99d7a47ac1428ee285ab182c43d917109b2212c168846d20850b063118a2d00090afe0568ee6855f0dc4b3b42a7947245da151c0330543162c783429785b2406a134c4a50009099e97c8217260e4a4c3a986a90cca55ec1af425f8db61e0a12ac31519d505e605e802480f318c40708359041e56b4b96937f05de5bc400c887d111201e403e923724a6221c2f08099026a027604e817905d104d62bd850929a204d43f9417981c205f40bc8b5e8193178404c802f01121adc3ce87a10c9a152c06482a104cd092e2df86c484830f0cba7421d8b8e1dbc10e88b311961b0cb29421d8f721f1c67581e50ba507b606d972c83d71a449d281e5003107a606a81df004901c605e8070839f1a143ba872f0b9a2232088c6850eea1754373800502221ccc25a85a283974a0492981ef274106de05e8773119906d63da85368347) (ReplayFast.packedGroup 6 0xd2c6d980d503f60134b5d879706b6147c2a685512afa0fac9d584170972115c0af847d1b4e110a040c0090696547c6d980d51c62546c138831f020e192cb1785830506096417b82f906b602042e48201085a0692141c009069609c414182eb8072099210ac60b04290a0e6d9962f042e12b411e884484e3546c3ab423b83b20ed210cc00d061e363a10ac19f061e24e4617821919c23a945a0419f833e00fea178214801300240c5892f0ea20cc401f8943038a1464433403f801204c4433846b0ec900260988db300125814026832d113a0cc43ac87510dde0d7c12381f1060a0ab2004cdb30eca00243bd835f03de07c4360962f12ae090c01f95ed0d5a158201fc7650de61a1a004c76500121d441af82170d5a1bd40b3925508d600fa10ac18d06864b945dd8de7175d07a60c68935126e09c45a741d997d20646614937f1859002692a81670012547c11d80d508d6504c0b3832d066258840f781f7169638e401fc005007e1beca178939061e28d2004d0b70011059e1a78005069a1bacaad87fa82132b5456e898315b5041605b817b031a01cc5ab84bf020a2d9c0b3834f0ede2db4084813d03220cd433a87bd03b22d920c8cb57020a49545b3410983160d2c5e58214820b0634070817b0c6214c410797571d4a00143d7920709b2385491b888316da0a54a2588e704b62d94435813c805300340c68105021202dc0c881e916c22dd4014860b2e822eaa0f4c191021202dc006976d0319064603984bf0a324eac0828005001a2d9c5bc8ba70322105c1b881b310ce2e2cba092c9177506460068b790c622d9c0c683c325c25d0442b8bd517750416082810980e612fc9d580050a32084c79b93ed08420dc40d987951a8e54843ab410580e612fc9d5800d031a02dc0828b6716ae038400c4105842601cc25f80cb00a64eac28c800d020a19a405b818d0212083cba08b7f266e2e42084c337031904161098073097e032c02980b72756001428c800d0c1604140f48b79175e04240c884172d660df418d8bb92dba2e5a0f4c18d005213745bb410980e612fc1eb821300a64eac002800d16f22ebc0c896b302122ee45cb85c707d2094c8f34191831a0cd41a5832b171504269d58005271a14641099381106e1d547374105801a182c03984bf27560642006c073097e05ec0f381e9176200345a88519031a2edc1078109177e1db426e944b10fa21fc41188b7020a46541a28bbe820b1b6c19a834b0e222e3433786750306041419d8bbd05322e1435185a70ca904260bd81e700e607a45d8800d2e822d42006cbb7031a02f40bf84df001a2ea407183431dd900365db80050846063405e84df02fe083c4ad895f097e01845df8517068638547298eed244e4b0c5c687cb01ba037c000882b0dc64834986887105d620742648851021200320f4c1e7000a01cc25f81e9050636cc1a889e50cbe0f541c2838710410d4603984bf03ce07a41418b51016e13fc5db8005031a2ea4a088bbf072a1de470a8a772d7611fcb928756850702dc0c68bb7041e032c5368213177e014c3b68e17175107a603984bf09fe079c002817b08421e542d841e780e64eac25f407380e60a0c5df81e7176e07a427484db16a229b45d841e980e60a0c5df974100e60a0c5df818d03ce2edc0bd80c107d62d4406a834303d204447d68bbd0a021dc44808bb083d301cc0bd818d05062efc060834d171a05f40f48eec8507063403981e7176e083c0bd80c116d207a60708b7a83cf0634039817b01820fac1a78623177e18442538bbd0ed225545a880d509da075c7ec84f7176107763b584ed0692067629f88b111b64baa0b3c1e716cd01ce0c6819d03d21dbc0ee860d031a01cc0b3834f05062e445bf946d05271acc9ee428382ce143c40d416780e6076cba08bba80e707a40ee860d031a03040ed807302ce2de40c692c9118a2e2c453936110d5059e1f586f90c46084c358816709fa0a4c33a946511820a0c7ef917f227a259415b90448507498423984d480e707740ed8073175e1df45bb92c9125e2e22039c3eb0df2188c0ee860d031a03040ed84e105060b2403983cd23310b2619a925485072de4318834524a107a60ee81db03d20d441a5888b094e2eec1fb8b7883d3076cb599255177107760ed8b6703ba079e2538b6a83bb076c5b3925503b62d9c1a78b6d0cea0cd40ed8b67069e2db4304876b06962d5c5ad85e7089d076e0c681dd018224ec49f81db041e1dcc5ab863114962db41a88a6d16ca136c46981b516b507760c681dd0c1a00a40ed81e72e822dfa0f3c18d09ce5bd20eec18d041e07745b689f116ad0776ba081db831a06761f581e8831b05ac548818d097e2a4c06a80c300490636549816b15220634551817f154e4eac0028aa50ee64ddc47d887d1556208c28b8e1515321b8c19e9359152906360c6819d03b313e443d419d952606341a7819d155605ac54884bf01aa188c06185de831b2a9c552877302d62a446e0800515260634555850103b22a7c29d887d246e385454c9657152907660c68aab0a02076400286e1155205ac5488dc1154a2a9c4848a9b050659520eccaa5000a2a4c0b58a91154e12fc06a80c30c1a13a47ec418d952605ac5488aa511f62a9a0b5c18d095605aa0c6caa712aa2a943b98aa92e822aac33a818d097e182427381d91546))))) (q (q (q (ReplayFast.packedGroup 6 0xaec02b834f0952028c3d48de908d60d2c20f83a08147015c1a7804b001601cc1d28513083d01be3d4807280b341dc01f800c80af002c0258057000a240a02bc00500b2028c0378247064a0c8ca468de906960d3418e80a50ebe586498e80731b263cc426a864900ad029602c80a300de37a418e81af291a0d341ae8325048e002c21a8445253e42dc2e840a38096091c0028a5a80b300140258059048e296a02cc05900df0014035c04b048e415a02cc32f064a0c8c1ad959706ba01bc6fd4057800a012c005891108c20c3c1f1851d054d012e123805700120d741ad8de900b2012c06a80638042377a025c04b0796002c235802c80b300149ce8a7c80af012c098824705760024a9080931b6501360a88e85076629cc8cb911304ea561a025c247009604c43b2404b849e091c005813100123cc402581fd0fbe028c02b824300b218d402680d52c3a00b44f385950cd6131c1a94059809a091c0988f3106ba36cc4cc405780125252025c24702623cc41ad835d0012012c10082f70ec631ca025c24702623cc41ad8daf001202940dc819901aa13fc0dc80d5014a5874005802d882e21ec002400b848e00b40b1824d005a3e34203800b006500f6256800c8017012c0598e3f005a3e34203824f21320fac025803d00ae102c05b80b3059a56941668849107a1eec2bf89151bfe057448c800b00b2049202bc0b31bbd012e01680b302c6415c45280a90a8d00b612380fd016600b406a9056805b0934016804b0bea16cc31c80d9042645a4244842d0402054c34c80170d0e299c25c8c2102e623d2025c057049a00b400b8063014e07cc0fe806b02aa395c1ae834b097a230443d804b0eb23d1c35187ef0e31012e03180a7015a01ac076804b01d5029e02b80a71b7a0b741ae804b0eb20bf47a3404b80ae0d7405480630bf236ac91484bb0846015c01694bf0012548412381c301fa1354ba081c114ba0b740cd824d002e19bc059804b004236e44888f0714ae3f944918fc9048a0fe41d9888f00e61fbc30a88331072129426688791366536427a8e110c163542053c063048e093401680fd0166110403984730f51018e235802c80af091c05980fd14c228d401080d480971a1400b80fd2d7252fc06a8a5d02620024a90802109aa3c1c52b892307660e8a016c247005a02a4069804b1a8d00b605980fd20ad008602680930392084c098800900c65484a3e8aad022600843bd89570c9236dc121807f0d0d008602697411b72018c1098093001254846d780db026207245568021002651f40d0845b002e06e419a83cb016e2a0477a802d2c361cec22583130252015c81f93030e2e00645718acd25922bf2031c04100c501ce03984be80c704c47aa404d808227b40494041812607240dc974104260f2c098800904a251ec026951b0f2e161c2b5855106ba091c02086b10caa1b5415580a720363c1c0b28031095e11ec25581050d520fac1b78849062620d43fc80630b5645d2053c009009a1e5c2a885872a36010432a82ab026227f2020c093048e0d7402687970a9a161ca8d800928f609440e4974104260f2c0988ed3014e11ec078810515020102084c32912390106026810501960fac12387970ad6161ca8d947b04a206e41e580b7021236f406d89c520363c1c0188165109220d43fc816902da010400c815b0f4d05b63eb80192e3505a60b682c5223e05a485f416da2fa43340b4c3b32da9010678380410c163c2c2fe415b81b6020c00c893d1dea38640aac42b057d045e31893372032429a084c04d079607f431383071c3212e2082c90d091605a2078c3cb00ae12b472b80cb2afa27f439d8cb9192d029e10983cb02621fbc17d8301014602a43ac875f25fa092423d4093842604c40048e6f0ea61d44049804d0f2e546c12385511db205b46e781170146288a049c76508b211ac9c040279926335c2018cb0802b00e411e400980120d2c6d980812bea009c3bd951f05d600540fb8327031e0c7cb6c804d1e8e0e7412c401580120d2c6d98027069a0204afa80a705d6005404985871a8d024e3bd865510ca56cc3b08332802b005c004951b07960d2c6d980812bea009c2538005069a0cd405b8673002a1bd419084d509561264324873d0326022c049813c802b0024a8d801706b619cc1a5834d004e36cc04095f5014e547c1998561054a00542e440a793c2581405380f12c321582040c4af004f04c408281090dfa085c004834b2e060204a8f80270b0e3cc470284ad1d65009e082821702121bf4b81808100120d2ca8f8155009a091c3cb854d0aa238141e581750292055c06a83eb2a3e009c0c041559e620964190835d1e8d042608280090696025411e410580120bac08280811a8d041e10a800d02b60422082c3cb020e0eac0408009069603541f5951f1b660d3419a80b703f651ec2c39605009a5aec123879706b6147c2a685510266129424b819702aa217417184d920420ea42118105033e003408a81092036155c4c68c2d2bb630aa084c00d061e08646158b3d19ba16846c14105869a0d2c19a80b7027a04140849317061e31fc621817f0cf1067e2b781a520363c1c138819f0c16048411d4271a2f6432c1d6915e834b08540af8373106617940d282d123d50696804881d2079057e81a82d1238d041e0408d47079600241a680470102) (ReplayFast.packedGroup 6 0x1b5434e86130b5202841568048813b01a4165827a80af01a451e404d803a015c02696b30029013602b801d009a011a045c0ab015d01361e580690a1a04c4004804d1cfa58242fd8764810f01a482b405780d2296a029c0430c160ce200ec0470016007402b8053010e2ce4576892d12522b0c47d8b410116036c0f180e7164e02749408335069a2c2412e80a5031a2a2c57c829b2c0d029612e82090c621dccab88ad910fa0bbcab196070b82171491b860501ca0a7c3c9409d8c62294459188fb168208243b981ef042e4bdc0c68b332ae2137c43f82ef2462048494b408b91f62d043188773011607bc10b835b031a55c443e9237010a0a549d18b08811723ec5a0820925020d34584808510fa56b2043c053008e007402b80870c620384045937f0849022e023801d00a6021c02b808b24e2309c103934326ca345c3d7834d0139022e023801d00a6021c9bf8056810f015c0348cd917ce1dcc47d80bd267633845be877912820cd497284d909d2137c65f8cd30dd227ac22d8fb5099e0f549f14053808e007402b9741010e022c02980a519c233645be876b2675014e02b97410116084c09580a7017e32946708cd9067e1b74305820f025a4bb447f91dd198a136465f8cd30882032c02940bf81c200646c692c91a2d022e5768b4101164b240958b09014f00243194087816e5d04023801d00ae021c04580a519c233645be876b0c16083c3ec829d017e29d443e8463023a078c41187470c66329419f82b706310296023808b01c200a4041820b27e636343b98a7481172ce45768b4102d6182c6b44087816e5d04023801d00ae04ac220863309b2021c5768b4117a62c22043c0b7135204ac319844109b20cd4ba08047003a015c0438ce125da3362043d37f0e16363202bcd89167a337410780e100ae5d046c78ea707a629d46b1800d1f6a02dc2b34057967a03841078069008630acbaa80610f5e481c6c780851106346c70a84d90a6900760238955003a30ac59e9255066a015c254800c803b011c4aa801d0c1612a404580a516fa2f9c043820503ba02f465f83c5248a331202bc0bd0106048431d81e300ad029631888c501c222c49e887b719d62d4a045c955003a01a4576863105a9021e5768be71bce334a00ec34f1b1e0ce400e806b8012009202bc20701ee1ec491881210352078404340478252011c1a78313094e1df402b892f1a0232d48498bd280af011c2538b17069e0c4c04581291802148c0ee82071bce0f146938d37248a34b2023c057008e5d04035808d84a600c2035c77b125e5acc1099741011601a400584af00aa19cc05181c300d602a4b048a4304d609f4296406bad6601a4ba0808b00161dec49784af00aa19cc05181c70386084c9f3810f04e6046c3c28db705c650543518f1b058e370c211859680ab16b477880a32a421352023c057014a1a14189866f00d6095c1288077014e04a403480d30282011c46280091152015445b943309b216c202ac05700d2002c02a808c81a70c4c094834910522ff45ed820f27e50296035805704ae005412880a500d2022c05640c5895e3bc2056c2510e92028a052c77b0caa56cc0348905018a183c054406b80ae01ac129803100d217cc719846680d7015c034806b00de005c3bd850d06b602940458905018a556c05640c580d2241439080fa815b04a43058069015228841788db702360b44167863f156e37dc23a864f1d1a3d6a054c3c71441029e1f588dd08cd0296034846d01470bd4841829722fd01ae02b800b04b201a42de8017109e1434189812900d20cd40a0863100d6127c023800920ad01ae189808b0252064c4b08d3317f65404588405780ae5d0402b806b09b201a470a902480af04a458b8d3d041e0c4c04584790146015c03b93f31969028e58b81290b7a4b1426c84dd1a6e32d424f92c910d6340202bc05700df002c12c405784a600c469e8b17041e04a43b980572e8234f46008523018a13a469383952d760092035cd3d162e083c094877300af492c9be8cb480630944045806900163ccc8f390d922e2017402b94d105c60b9489d87ab2086057401880890f4a226c33391eb0dfe294a02bc25100d23ccc00590d900ba1fcc8d787a3112a199c8f5950f0cc6410a025c06900163ccc01991e721b25d948b8404782524b2467e88fb17dd00766708c2f1a3e4d0c5a0400b80ae0d3c0ea800b0cde091c035806f014e3cc2005c057069e002c05480468017012c051801d048e1ce42398ab71442019c15b800b1ead00761238057069e012c03784a70efa086c92a824f049a0c94130801d1baa11cc85b8fc909aa19449d5807312220c3c252846f2afa3e6404540a3848e012c05180ad014a028c2398057049a093c03780a917a202b4123834f00960ba40698285011642e41d890a281a742ec450917e815b02a402b834f008d02a62528056814f308402b40a588e61ce2051c247014601bc21382690152028c005c06f014e002a037c057014a4952005c66100ae0d3c025800b08d6129c24a84a9049a01bc2c4968b056657cc4ca88910d5d01be123804b0016107c03740a98146091c02b834f00961d9405280470e71029e1238057069e012c237876505821ce4052c31d1bd1028e1238057069e3cc4052846f014502961348046814709340258247001614a426a8f611e62)) (q (ReplayFast.packedGroup 6 0xcf406d804100d2097407680eb03ca038459b80f101aa249c58f860d1f123ec41468323150e2cba078c51706fa108405b819481db06349a1800c81d7097419e80eb0e8e18c4074813b1ae503ae12e817d067a002c14a838d101204cc677882505fe0a6418b40e799b24b2c6c48d75177218c412e813b0719039606d80d900fe125c68a8d19160a345c65082070ede18c407089731a0e12b468a8d170ede2c1410380bd0ef234340348b8b02760d0c090830f2b5e52840bf866f08fe344206dc0d900fe125c03484ad01b6370466d8d77167636345dd813b017a21349b387c281b301fc0208069185203645f980db8f92241206cc041157e2f8c0708c250c62125c60c807f18524f7412e880b10da12b42558b4f184e045409d94450ede25cc1c6843b096605dc0c185051839035e31883590ed61b7427893dc80ff01fc02084a5157e2f8c0708c250c62182c3b58497183201a401c84ad09562d3c613811512e612cc00186dd0db62fcc60e800909fe209c20e8c1307864dc497d40038d2218c41ac800309de21bc45380da80ff129403f40b5840e08140c6407f80fe12b46e0407f80fe12ac6c484971ae61a443b480410cea00f4006898d02760c3cae4403d82ae00f203fc60b00fe02d4020806907d63c9c27680d51fb211ac79140b581ae182c034800b00722c7c06c822d04b219cc1dd80b50262365206cc07f092e035c574834901b202dc59586910c620d64305876b007212b40c680e50516097458280e71156229c43684ef288a1b6c21d8695165d039e595818d02760df4318860b0ed601a432085bd12f234141c58b2f04be1212072c6310c161dac401880110da22a406dd4590c820e2c2de897881b3035c574860b06920a3c40088a91189035e03f860b06921be4034800b00720eac05e81dd078a035c1478801115203642de83b704a6089c828839b2141036602080690016096406c80db1eee3aec7d18fdd2eca1e547df40db80120d4a06cc06900163c4c8689151232e0f2cbb2918881af002c01c822d04b201a400583ab076e0eec00b80b502623ddc7e388971f7d02d611680a280ff182c3b584ab0082336459c927126d101d61cb94e900fe01d42dd83c106fe0e042b488d508a6352a031cb51031a4dfc5a74055850e45fa020c04b008226a4025804104265d04b598e6f24aa1d4cb1c8069001607dc0c4818b060a09ac4e288a28097002c1a5804b12fa015400e86b1255a09ac1ee96db2a76096202ac34b009625f41ae8721001600e433980fa809701541a5835d0082084c034800b0096288416380a90e7236dc1688423156e04ac71a93e72a6e0b8c2a88063075600e41c98259076e1d2a031c00b003a16b435895e904b1012e020974104a61e54031808d04a2012a031c0550082018c0e380b5009202be03480af208a0ae47a18ffb04fe4052069c0cb012102d603181c703761e54128834b06ba01041098069298236dcb81814f016a0e7c03940b58082015412882530f2a018c0e3834b29820b8c0249703001612ac1d580690ade5d0418780b5285a47ac16884471ff2001c76840b589b20cd4ba080b512aa1d1c28c80cb1ace358c59193471abd02d626c974112aa14640658d5f0216358a031c79504a6094402a834b06ba0104109800b00c6034c6db80d70ebe3ab418280b500a2519a06bc7951c6a3b4a069c041088212ac1d5805500d21e541299741009202444f980cb80e60c3c80f409180d215bc7e6809100760de441a87f923d601a400582b92186199c8a040919f220ae47ef406380821104255834b2e82032a02ac34b06ba0104ba080550b320044009952100c612ac2568591001642dc6dc8091019712944e2804880c716443ca950f04a2005cba0806900160074358846b216e36e4930897b012219749578119083e013c64b4055802e0d2c02080690016096401c813915a20152020c041001251dc0348062818f00e43398d46818b0034972818c810f0a64949404980d228ea023c517011d00ae1b7810105720b9a00ec049003a011c3bd802b018a021ca8782530daa21942aa873b0d42124472784af0865021e0158131010e00ac239801d018e1dec03486d50d3a1a7c0628595251e011cad985552d0e1cea063c0c500920d6c00e877b008e095c3658ec90cae0f9453440c588e200aa05fc00b0ce500ae1e5802b019602fc024801d0ef61b240458ec88057032c063801d018a0124034905704ca0dec01540cb817e005c03780c7817e005c024801d0ef6011c034800b04a2546c2c885990026031c10f95210c7a0a4419086132af9031e05f8251002e011c027cee91dfa0adc8b7404b80d2442c027804b04fe009205fc0bf04a6351a05fc04906b600743bd804710ca155436a86550d3a02fc79889e915121cea05fc01d00921dec36a869d0aaa21941ad804704a2013435486a11c9e1244191957b0e0e45bc03480af208a249415c8f4304fe3fea057c2d113e90136084836e809301343ca8048815707a40064049801600743bd835f03e2255cb59850d009a01240e280091b6602acad982b11db102ae026951b0091015e802815d1ddd0126005801d0ef60d7c0f8895703de013402b80490b221b2406380110f2d0296006818d0c16117c5bf4049808e013400e850d04a201a406b877b0aaa219480096c72d66002c1af81f112ae) (q (ReplayFast.packedGroup 6 0x13ac8ce8fad0842033a029c531031a0034a1781b6808714c4055830f00a500ee03f8003005a00442988041007200ec26c80430d1e3c4c813815d0155014e5f38ac3132e264c0798c2a80870d0c789902702ba031201dc011000601a4482807f0a620024020826d06d2039a016c01100fe14c40018009008201a4016847108de11a41368369120a039a016c01100060024020802d08e611ac034805e805b004424b807f0956000c0048069120a3a9c016811d08da29fc38484211aa613ec039402d80fe000c0088039001200b401d806900a900ee00480b300d2002c7838a3120363e6c12982d722a2465c7ca90c5228e0334110937f1b7500b603488a2802301fc25580030012010401c83ab066a0d34008802d063a010c02980491d4e383c26c853710fe200403480610f2a094c2b7822d0a6200ec06584ff00ae0b4471d810702ba0e9202bc069208a111c35c80571d8209fc7544057949a0c240058107000e09fc7fa403b80d215bc005815f051e00ec1bc805705a2111c7fc8e131da1015e03491ea80a701843ca825300d2014c0388057208e0b448f740578016032c1f5827904fe015c1d2407180d23e9c7cf405380c2094c0348053203629fc210831080a714c40348053208a111c35c84211e89014e298806905a2014c187812123d6039c3058c2a80c301a439c8ab705a22882021c003005a0c741a6807f00120104034847108da1174a819451008609da016c01100060d3419a807f095600240208069075600b4238846d08ba514402182c304a6108403980d300c1010e034804280a701a42108072805b000c0088f310f2a094c11684ab00fe0d3475383350a6201047078009001600e41d5802d09b2115c29b86f110fe147440083eb0302018418780af04b60244029828880c33a9c298959101ce25fc3cc88f6805b3cc43ca853100d208940168043884208e2016cf310f2a01a489f802d0d1a0292016c0690842032c0678a7f09650046001834d06ba125c03f8531095600240208069001600e400b846f08d6116ca2880bf12f616442cc8011255e10841e8811900e612cc13c80bd00e1000e255804300061de4020806913d600b41e581311b66556c23d885d1cee130a016c06900fe000c01684ad00861de400580a9012e018423692911cee38d41804061808601a4020807f000600b425680a900c202743b98f2f10fe2004918877913d6002c063878b015e1e5408d84c700e60c3c3e7828f0c1a12cc1708d5880c312b4020800b00c102a6256804100160124030c26b12fa364c0634043895a00b4001807f00161a1434480432a3625f43cb80132a4201841808049012f2a5c9bf898e80c3010c00184ad092e01fc342897d2a361a24237846b08e600b40208069007201842108073012e4dfcae38049131e1a3418783df027d025e0398e0f00e24b3453f830f15d901c61888b1b2e862c8a030c0030d12010c3cb800f08de005c01c848d0781010e00580390ce500b6256802c807b01a47988131015100b624b807f0956000c3bc804100d200b401e87370e62556c5218a3c807b0034337847320ee306c2938c2a805b12ac01680030ef201a4005803906b636dc01e8501093e27ac22d86890ce6098c11a81f700920bfc67b403d866a12ac006807f0082383c0168497007a010c5fa8c1b182a2f9460f813b0c39010e187877100720484ac8901b09be11c4a298d6e807b30ac0218d1b19ba34846c1402d895600f4006807f005a0824001849700c201c46bc8b3d1a3604ec070833d02fa097404b407186b21dc40388d0f160e04ec07084c52c1a34244848d1280e31dc41048069067a05f4b8e825d00e22c846a880e10276025e0748747071901c60be890901e204ec34b8d6e80c301a466e8ca319961dc419e817d2e3a04ec0788cbc805b000c0208be509560104560807f00d200e461584c50966242428b837d012e00b400b86810d120e64533400380fe125c0208069095a12ac7078ea700e2000c006806101b62fd46158ac118362f9436e833f0276131417984b30306209c60f40db80d20d2447384eb10fa21fc411923101b602f450d8dd125b634244138d1281b72c1c9af8aea80c3036c030844d160d036e5fa8ac1182a511c43e92372cae2f92001c07100fe000cb4f8883115a37642de888110da54049bf84ab095a125c02080390b722f9c5ec8bdf28b230241c589790965000e03f8041095a383c038860b2e7212ac7538531092e00e40c680db01d62acc5618abb155e1b746df80030f2103ae30580690692274c47291dd15fe209c58140db9602274c55c407180fe12ac7538041095a383c24b80ed01d601c45a08b2d031a2c2c348813b02fa036c594851515dd036e2558ea716165c745928069104e2bbc7fe8b3480e301fc2558041092e12b475380ed01d65a7c9bf80bd10fa006491b80e3198e329c7538069067a5c7403880db104e3352076c53100d230b459f8d7b001a347405e8355067a05f4b8e92d71aca19ec41392351ad903ae298804101cf076456240e595664dfc5ec407f894a01fa06dcd0b19822c949ee8d6480ff12ac03f40d9869a044203fc0d900fe039406d8cdb16764d0c6c540db81b203940be8497095a370407380db16f2125c664813b01b22ba405e817d067a010403480f108cd036e24b80e501b205f42568dc101ce) (ReplayFast.packedGroup 6 0x26c0008ca1194e328c57085c718660b2405e80b11bb102860478ca5013600046508ca719462b8427284ed193e326c9228c9d0c5e038c9e88c328137023c652834f0002328204ac4b7003902460f280ef02c1023e35880471865021e0388ce08103310c023c0030039010e0239741000233745be8be718861dcc090801d068602f40db81f509d2334c65f801912124f8a01ac121061e01b2000c04700e200d43b88c4500862fa405e800116fe4cec0018312800300d40388c45008e010c5f480bd19be2824506820f2d3e00643f6888110fe220c0f181e501ba037c03b800110da230c91888ad0936333434881eb090612b406485c72caa280c02c838f0c8618ac2ba91fd0269010e03880350082311201ac047006a0c3cba08043024201b6015901a80870c3c09e8be5043a000c5ed4035808e00d402180291689010e3bc97411282258c09e8be5066a2f64005969f110221f4461882300862f8429880050a0227ac047866f047e2f5a021c1830dc64fac18c808717ad00d6023803512c6010c0368c33187a06b424d8c3a80db250419a8771017a01b4a1e8cd080db258c4a0833500da002c298800525ca136426f808f19220bb42568cae80db328c0368c9e80871de40cd80470a62001428089eb008611bc0cd80d5000a009445e80bd186d010e1ca802b08b611bc2828043280e4a3201ac19b0ef2011c1078531000a2dec03981db16ae145c00583431c2a4b945b884df02fa2ddc374849f13d65c941ca92e7002e02044c78b6f00920a6ca03961d223e446477b8035217d020641883db0bfd011e563800b15da01c45778531000a5d045578081110622b41048aeb00062b8c2e3894b0c860c3c185860d031a2b7c572804712810206575876f1da901c60388ac700822bac47d8aae80e301c404080411885020603880910102055c107876d012a026cb4f84632e72220443f88830e8e21b445b9207115a190c2e380a1016e5d5407a80df00ee00040448e570f3a052402084cd186230eca6c931e814326a422083350e25027603b972c8137025409580a70c1630cc45f8c30812b04ac0a3970300ee07b4366409180e2083c0408675005255cc187852710fe220c4a588b7115a375c61d849718690206020817a80e301c45f38be501022f6c001813c81031db42e39447110622b44214071834e1b44a808c432a0258b45ab85392a0230cca80820f09d60d1c24087472caa30d404a86d92876181c33a93e52c5a14c40028081186e268c4cf8c3d039a16bc0c28c3918620f54b81847723b50156015970280a31dbc3b48cde8097083c106818c808b2b1c107820b187e00f62548b568063094c1b8801700a900ae0158007029a11c423684a900a500ae0158007029a05c40b7812b08e203f401280331c6611b423984af09361f3c02c803104a64dbc8b7873b180a3a642a6854f125621044bb89cb221500c607d8a6900e237e4b7f957a805712b4003c02b000611c4236813109561294239803d000a15bc01c83ab006210845ac82e3000a05ec0398e51061e2b2478b8adb18863214003969f0c6239fa018c4a5000a12ac24b813108da11c40018039023a29fc210807318e231a4a298c6c805711c4018803d08ba11b423984a7093221940028a7b008a07e426981f30d620074432811d0ef6195436a835f1c9e1a742d695610056319c6308b5d188e317c18484dd2bad011601884a7000a11b401e847310ca29ec24c845d0d62007402580a10ef6195436a869d008a0d6cab081030a5e014416140458062012c050849908e61dec048803d0caa0114358801d094e0014ad9813108da11c40bd8f350f5600ac45e8c61159a2d744d889b500f230d2025c0312d66012c9b7854d025e094422e846d007a00c42398865294e129c0028a7b093211c40df810d12ee06fcad986b1003a1dec32a892f013600ac6338b5d188e314c62f947518b9012e01e803108e656cc02581bf013603ea025c473133900c6610846d097211c422e847300962af401880a9173a403c5e44031800a00f40208d93008a01bc02887ab0c4e00ac24992910061012e610847108da0014098803d026e014c45e80730e6a009400e8041061e45bc719403d9842094c00b899d0262094c00b847108da029404e801d00961ac46c996db2dfe12e41378f112ac200f204ec471026211b404e40a982f62af45ce8b590c4a08743eb409b86ba0dd404d409d800a0272052c0050006027621088bd012f26f41814091a8e22194800407187563eba02fc17b191a321c56e87c51889016610b835f0eaa0eac4a08059093605d4422814300be01c4abe85591b720ab476c40718dfa10da02fc3ab2922017c00b846f0e75017e3b2963704a61e540844059875611cc02c84712256267412981bd0e75016602c821706be1d540934059875611cc24d8267082244aa02bc675046101560d98d4680a700142104043800a341201dc76b0c1213b40ce402d81de14240ac80ff079100465e2969e800712b4001807f0a62010403484ab002200b401d847308d6116c70a945100b2010a01dc02d002201fc29884ab000600240208069120a00ec238846d08ba5144021805500a6169433d84df26fe3352029c069120a047402180531d4e383c005853710fe48c402b836702fe06ac05e8339061a2bea02bc14b24de396202ac0690692)))) (q (q (ReplayFast.packedGroup 6 0x1a440882cd05a60192022c077005d010e1f58069084201dc235878f0f160a8a01ec20b007900fe3b786312b9500f61ac80e101f100be3c782a2801b000c05e8005040e007400086b101c200bc9b287b30f5e1f0491b803d007e010c4a0804514c2096c9298129001a1dfc4d0808319e6072c140404582ce2c3a021c22b004a04c43ab403f807a546c0bc403d817a00bc3bc801d001600140cd89050076094c01e8b430e624a0452181f1060a00fc1d788a30ffe1ae44ae96ea807f04c46d9929b1db100f60cd80bd005e00ec00289050002038410393650f5e02143bc8359003a0d6c01280d52d7611fc28f81330a1205fc3bf8d1080770f64012402f803a26cc00080e1017a081c9b2803b0f5e0214035802e807702f400080e10efe0072017c0e1022e3452016c4ad005212940008003031a00345b3970b127e24ec039800507565d0409e805b16ca24241be8b6104824b82014c4a507560004256818d001a12ac01d8b6716da24ec49f804b005a00a409e402d89d600b41a0802e807700340c6800126fe002c0068631031a03840398bbb17721dac305803d282a2e0c34980d7171600243f0803a807b00345dd860b0c6206340708073000a2eb434880d71716002401e803f0fc22d3a01fc0bd26d500f65dd860b0ed606341a5803ba6aa2d3a016c77301c20d6427588e7005e0d94ba8887d02fa02ec05c802d13b500be31880e12e7a0d94752924b0c0600bc43e9237203a0a5402e92752ada0222018c4eb0369009e0c6863101c2180c47384eb0a7221f443f8ea506ca25244a69237246202e405d811e8003009c2528000804f0004013803d004e0004020804500020d3c03f4027806200041a7830f004e19d401d40318002129c00e8c42804f00041a7830f0062009c01d4031a7560002013c1570086009c004803f1e6e011c188803115c9011e0008043068a0c3c1a78051135e2f945ed85c70b69010e187817b158e087461a403f82ae000401380690012143c831846d08d65bbc18890448077337c189821d15dd00c61058001069e002c00e80512bfa0c3ca508031195a50546474031861e002c10e8c95282a332a000c03f004e00c41a686b1007600c42578043007e009c1a5833500022d5c5a28b7b264e0632021c0310102000201fc001008601c4023803f0ef65acc1af81f10056255c0058b5713aa04f201fc0470002010c37c802700e25acc04f8087011e2dec01f8b56811f01c4040c4ab0101021e5f2813d17c21374b7a8aae810301c4358801d00f630d2023c00100865b1c0384043804e00c435880d90077011c6224031810200060138ae919ae30fc000833506960d345f18cdb040e02f46f383c50076333c66193c9197500060008027001230fc574800500622f8c05e83431f61000661f802719ae0014305860d013600048168cba8063009c0048c3f000a084c053818b03a2146428d84750a06286465d90ff19b60d1451740018002336a013c02700622d5c257808f004e00c45ab8043000212a461f40018002021a021cb57069e0014ba08941027a0cd461f817b158e05f404087731f6e08a428b8c368063009c04780912e82010c10b8941012a0f740308003006101860059293028e068c353822b02ea36cc1288060806302441a7808f004e010c04a808119ae32c466c85c72e8225041ee86f900d2324c185829b009203546d9951f07d60aa424d90db2242447c36f803104a6095ca38907a8103000404040958d620252021d741069e01a40c68b7b16f22d14021833d25ca136411440918082024401380a5031a2dec5bc8b7f2a022d12052c091014a007425b808719b10296048808f0d62000466d8ae919ae2f8c19f8207017a182c0be84ad1962126c2e38cc91bb222ac45888a911861f4c4008a0303520b6414740918082009c022807f89522dfa022c4a9031a2dec0398b45016a379c05e8b77078a49145ba4027804e01140488cdb188a49540208352804f02441a78c3f0122026c1a78cd915d2055c005807f11de009a03fc09100fd026e35884a7013630fa048c15700860244358804702f502460ab80430d6214c40028045011e1dcc048801d014a08a40ff84d9036102960ab80430d62007462240438002010c04340918ee614c4002808f0122073c26c8003036207fa048c04500063112022c0ab014a02ac02286b1013501160228ae90416023c055833f0152182c3b580050dba33640578be3017a00ec0eb83c51976333c661882719620244050891a815f0104055c045187e01c403d84ab186902a666b817b014b01c43588046808b023c253804515d63374105876902f64eac65e80c10c224c440208be4808b129c0228c430a62026e03f801c808b0114304860b275630da022c76b011e0b240ab84a5092a011404d80a50416024461a8bdb1e02379c4a883c5195e32a49228caa8123082c36e85c70106190c45588b1114e1f043db882319d603d40f192b1012102965578ac7016a4eac57280c310d1026e24a84a50ed60b2436e870f0136235c46180a515ce280c57140a58ed60b2436e870f014225449d58ca8808b01045638045186a30ec2e38083061e166a050c8d9115a235c46185c71401026e298813d0592246c03f88d917b622b42e38dd8811f023c5ec80411865023e04d8c99011e3294000807f1865026e050808f194a) (ReplayFast.packedGroup 6 0x5ec56684a9031a00041879032800f00142528001000a12a403c80e1000a129c0bd800716d62d7433a9691206608c411b8b59282a2d8a003c0e102f618c41ac802b000a001c0368121027a029c0078a4918a6125436e812318b9003e00284a718ca020c010400781c205ec00284a71c4e33ac3db88b1089e4eac39a40058002001c56b817b000a2b6c0078add2e8204f400d80352f0200b4566400f800e001456d802b02f600043188359001e00b401a813d014e2b2c24b86dd02462b4a007c007000a2b6c33a800115ae05ec566807b2f0240cc118818d003624cc5698211027900160bd800715ae1dcc002800f15ba08a40ff80d909b22b2c0d88074801f12ac0038ad7159a01ec03a4007802e003c000802d041603840bd83ab000e009c009801105de5cb400c87950bc201f44238032804f321464380350945005e255800f800e003c0138017128200ba00bc00f00020384003817b00e200bc814969f2e5a5d04441813d115a019400b8c64804f009c1ad800f000203840bd863106b2001c0158029041e004cb4f972d00220064231825110fa088c2f08175246e04cc284802f2e820d3409e81df02fa26b404c402f80be0c4a014c0e102f618c41ac8c85190e3184b299741069a22c4453813d14be1edc00d8509240204cc9904027801e0004070800702f601c4b4f972d2052220c06888ad2e820d34032813d204a005e01a8b5c801f0004070800702f6003c08896c7004d003e0008007001e094c25780e102f6005c3428027990e0344b9640178ef60384002817b0caa43ec00b972d00320344ba0843f03be025a00bcc8718c22d9c6779741069a020c01e400f8002001c0bd8013190e1a140424007800e003c37c80290056275409e82131cde029c04987531a9e074c0c3846b08b23b6412383052981001e0008007001e005c013825100b2015402d402780560004003800f0df205ec009899d006e321415e8c60802f00bc0bd4007801e005cb59813d2d8e1be4014800713a9005e00b879504a2000400780050a1a5acc09e83470ef60d7c10196c702f61dac015804713aa28ac5b3893f127600c401340178002003cb59813d2d8e05ec015801313aa2d9a007c17b000218c41ac8017048e012c37c802904a60944007835d008a321401c8035282a04f44978f78808b082c0bd8631149601aa01ccc8518ee00d4091813d0dba24bc62a401780961be4000802904160eac007817b0ed600e40098c850cea0c3c022801708de014a025c00f06b6013c128804b00aa016c00082530f2a1be40bd802b028a4a3424d8057009a083c17797812a3636e4b1d846b122208cc1d38103045d016e6308c65128a311a026c02b04a2094c3ca835d009a40045a6835680af05ec642805718ed013e00080e1001e05ec0098c8518c219d4b488231007e08dc63b86931519004e07080128097003c0bd8001005f01c402396f100ce403a009c09d06d9003e25584af005e091c00082530f2a09441ae835b0df200ac023804b2a361664007801300b658bc027405b80565dc4a0a846b08b619fca90831f064240044c8822f09a61bea023c17b0c62011a025c35d005e094c36a869f0d3a43ec015879504a20d6c02689772af6013a017c4ab095e05ec0008631005e011e63089b1136a2d74025805c805f0214364866f000203841ae833502f61dac01780772a765cb45b38ceb008e3b243d987b106962054918813d05b6048463d87eb00b5011e5b38ef1010e54846258c5506120a6c023402f81c205ec12a802e810f093477895212ee102160158d46810318c45628b5501c2292203fd3ab096501960bd8065244101e60bd84a7069e2b746468b6d20c20c4a03ac4af031901c60bd8c6116ce4184642406f81c2003400e806f26fe1dc453a812880df2ff48308c2480d705ecb4f887d10ae220443680110446055c04b807906c6277c7449459138601d44e340678416020c0bd863100ce2b5cb2a8ada80cf05ec31880e12e5a291c6424063831a00340314053800a01440bd863106b20db407089cf190e321418a86030ce2014c07b403d95ae297c01e402f805e05ea032c083201d0176525807880a70194028909904960172012c05300490086010896c80cb008483c405d8042420202dc02105bd01460109082808f0084834404580424212021c0211ed1009601090a9004a3fac1ff8a6480774224010c3cb004100de00b899c805f06341b68b66804300ac0178017004208b40378033267a00bc00b80210bd245ba017c02f016e08b401d402f845a1e2c034901b01460b640288524804300e401b8077072200541f58021008200ba01bc02b006e01dc150846f0f1500de1168069006e2064518901b05a62894022403780ba016c021822d006e01a42358047088201ac033808b00c901ae034822d04ae426403b90910fce20fc01784a900d208b412b9099056a0b3403586f912c608ac1ee84d52da63fea035c46b08b61e3c081903080bb01a411680432a76016c032806700b901961ae827304de09ac1919283216d0176021805b08d6095c1ad835d049a54ec778806900ba389c1668b59282a072c22d834f1b7242dca42900b2a425144977873507ce248202ec077054601a4b3b878e80b701a403b822d0f16028c80d82a305b201463f48fa4808712bc25380470d6200740218096808f)) (q (ReplayFast.packedGroup 4 0x34007801d022a00d455a894b157d003e002801d0d620004003830f0616063410b894112c60f740308af515e23fcc558400d800a010400e800106262cec7f980e68013001400e80690df20d1433a860b00121af402885c701190026002860b00820074003830f06160634004805515ea23ec5584009800a0104015806904a20054056846f08d60092003c0050006001c2548009000e0d3c0028041003a00346168035177d003618980050002038400e9693010222c405a80bd0045002600384a9000e0d3c002804124aa0d4c004801d00d2003409481e7061e020c03682a327560abc188400d800a007433a8007069e010492a8353001201a4305800d00e6003c5a48de7017a2e540218fdf002213e443b4011800a01041a9801d0d62002ca0a8e2f1f26127c1c4400f800a007433a80010b8e00fc3a28dd2801b00140008631003a1da4003804101c2082c01a897300fd001e0028041003a1ac400080e1001a01bc0318217000e06444a0896307ba01840078c2517da1dfc18580b70091003e0068041003a00049bf8bfd17e60a4cb494007800a0104000806f00c6003400e8007184a083c3a6818500ee01545f64007800a007433a8769068a0034020800126fe182c5fe80a1007e1d1448d4005800a1294002834f000e2b742538adb0cea) (q (ReplayFast.packedGroup 3 0x240008b37008212a4560803503190006002801d00121ac40008007005601045608035031a085c00595eb167e25044b183dd160e005c03086fd15ee3c2400d400b800a0024003804115820d0c00e806900160c2c57b805525264c1c12880150ea600ec13990568013001400e8007008200241a79255066a12a40c6830f006a2b141da8ab50cea171c35e4009800a0104015801d0d6200040038009001a003c008818d042e25044b183dd00c2004c00b86fd1e12006400d8afd1fe62c1200dc01f0009006657a8ff315e1005e020806904a200545104013800a010400e8ab5157e03941768ab08023001402080070012) (ReplayFast.packedGroup 0 0xa000c0038005003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33877 : (runProg 6 (evenMask 217) (s33877,get4 s33877 0) p33877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h84 h86 h88 h92 h96 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,Z7074,(R u1 Z3 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4358 u87 87) u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1946 u40 40),Z5155,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2753,(R (R Z6207 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z156,Z3760,(R Z7235 u92 92),Z156⟩,⟨Z1093,Z4716,Z1093,Z1093⟩,⟨(R Z2211 u44 44),(R Z5411 u86 86),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u106 Z2997 106),(R (R Z6603 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3988 u72 72) u86 86),Z7451,(R u1 Z411 1)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4841 u72 72),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u106 Z2380 106),Z5670,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3189,(R Z6818 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z630 15),Z4156,Z7688,(R u15 Z630 15)⟩,⟨Z1751,Z4986,Z1751,Z1751⟩,⟨(R u113 Z2568 113),Z5865,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z6937,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R Z7116 u92 92),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4458 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1976 u104 104),Z5185,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2802 u86 86) u120 120),Z6308,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3814,Z7263,(R u1 Z213 1)⟩,⟨Z1254,(R Z4745 u72 72),Z1254,Z1254⟩,⟨(R u108 Z2275 108),(R Z5450 u87 87),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3050 127),Z6660,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4034 u72 72),(R Z7576 u92 92),(R u26 Z471 26)⟩,⟨Z1480,(R (R Z4873 u72 72) u120 120),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5756,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3216,Z6846,Z3216,Z3216⟩⟩,⟨⟨Z688,(R (R Z4254 u86 86) u87 87),Z7730,Z688⟩,⟨Z1812,(R Z5026 u120 120),Z1812,Z1812⟩,⟨(R u49 Z2607 49),Z5980,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3353,(R Z6979 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R (R Z7155 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z951 84),Z4560,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2105 u42 42),(R (R (R Z5324 u86 86) u87 87) u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2881 u24 24),Z6436,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z263,Z3859,Z7321,Z263⟩,⟨(R u26 Z1296 26),(R (R Z4765 u72 72) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2303,(R Z5480 u87 87),Z2303,Z2303⟩,⟨(R Z3095 u44 44),Z6733,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4060 u86 86),Z7630,(R u15 Z531 15)⟩,⟨Z1510,(R Z4903 u72 72),Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R Z5786 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z6886,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z711,(R Z4282 u86 86),Z7764,Z711⟩,⟨(R Z1867 u104 104),Z5056,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2653,Z6060,Z2653,Z2653⟩,⟨Z3434,Z7000,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,Z7198,(R u1 Z102 1)⟩,⟨Z1038,Z4646,Z1038,Z1038⟩,⟨(R u106 Z2168 106),(R Z5378 u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2947 113),Z6532,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,Z7421,(R u15 Z308 15)⟩,⟨(R u26 Z1314 26),(R (R Z4801 u72 72) u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2356,(R Z5508 u87 87),Z2356,Z2356⟩,⟨(R u63 Z3137 63),Z6762,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4112 u120 120),(R Z7651 u92 92),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4944 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z5813,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),Z6909,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4308 u86 86),(R (R Z7827 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1918,(R Z5097 u87 87),Z1918,Z1918⟩,⟨(R u49 Z2707 49),Z6136,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,Z7038,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3538,Z7080,(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R Z4365 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1958,Z5160,Z1958,Z1958⟩,⟨Z2767,Z6228,Z2767,Z2767⟩⟩,⟨⟨(R Z165 u20 20),Z3764,(R (R Z7241 u40 40) u104 104),(R Z165 u20 20)⟩,⟨(R Z1097 u24 24),(R Z4724 u120 120),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u108 Z2218 108),(R (R Z5415 u86 86) u120 120),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z3008 106),Z6628,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4000 u72 72),(R (R Z7470 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R u26 Z1397 26),(R Z4847 u72 72),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2384,(R Z5677 u120 120),Z2384,Z2384⟩,⟨Z3196,(R Z6826 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),Z4172,Z7695,(R u79 Z646 79)⟩,⟨Z1761,Z4997,Z1761,Z1761⟩,⟨(R u113 Z2572 113),(R Z5869 u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,Z6944,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,Z7126,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4468,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,Z5189,Z2015,Z2015⟩,⟨Z2806,(R (R Z6323 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R (R Z7274 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),(R Z4749 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5464 u87 87),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3061 127),Z6713,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4041 u72 72),Z7585,(R u106 Z492 106)⟩,⟨Z1491,(R Z4882 u72 72),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5760,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,Z6854,Z3221,Z3221⟩⟩,⟨⟨Z692,(R Z4264 u86 86),Z7739,Z692⟩,⟨Z1817,(R Z5033 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z5996,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,Z6984,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,Z7170,(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R Z4580 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u106 Z2112 106),(R Z5343 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6460 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z272,Z3863,(R (R (R Z7336 u40 40) u92 92) u104 104),Z272⟩,⟨(R u26 Z1300 26),(R (R Z4786 u72 72) u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2318,(R Z5495 u87 87),Z2318,Z2318⟩,⟨(R u108 Z3100 108),Z6739,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4073,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u79 Z545 79)⟩,⟨Z1520,Z4911,Z1520,Z1520⟩,⟨(R u49 Z2518 49),Z5792,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),Z6893,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z717,(R Z4292 u86 86),(R (R Z7779 u40 40) u104 104),Z717⟩,⟨Z1886,(R Z5079 u86 86),Z1886,Z1886⟩,⟨(R Z2670 u20 20),(R (R Z6076 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3445,(R (R Z7009 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R Z7215 u92 92),(R u65 Z118 65)⟩,⟨Z1049,(R Z4684 u120 120),Z1049,Z1049⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5384 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u113 Z2956 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u79 Z341 79)⟩,⟨Z1350,(R (R Z4809 u72 72) u87 87),Z1350,Z1350⟩,⟨Z2363,Z5619,Z2363,Z2363⟩,⟨(R u127 Z3153 127),Z6783,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4125 u86 86),(R Z7665 u92 92),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4949 u86 86) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z5828,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z6915,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4320 u87 87),(R (R Z7831 u40 40) u104 104),(R u15 Z738 15)⟩,⟨Z1923,(R Z5101 u87 87),Z1923,Z1923⟩,⟨(R u49 Z2718 49),Z6148,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3495,Z7045,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R (R Z7100 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),Z4422,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1968,Z5164,Z1968,Z1968⟩,⟨Z2773,Z6260,Z2773,Z2773⟩⟩,⟨⟨(R u84 Z181 84),Z3773,Z7247,(R u84 Z181 84)⟩,⟨(R Z1150 u24 24),(R Z4733 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2235,(R Z5438 u87 87),Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R (R Z6640 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4012 u72 72),Z7484,(R u65 Z441 65)⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z4863 u72 72),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2388,Z5698,Z2388,Z2388⟩,⟨Z3200,Z6830,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z4180 u120 120),(R (R Z7705 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1786,Z5001,Z1786,Z1786⟩,⟨(R u113 Z2576 113),Z5878,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3327,Z6969,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7133,(R u1 Z37 1)⟩,⟨(R u26 Z882 26),Z4482,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z2024 u104 104),(R (R Z5314 u86 86) u87 87),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2815 63),Z6344,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,Z7281,(R u65 Z238 65)⟩,⟨Z1287,(R Z4755 u72 72),Z1287,Z1287⟩,⟨(R u108 Z2285 108),(R Z5469 u87 87),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3071,Z6721,Z3071,Z3071⟩⟩,⟨⟨(R Z506 u90 90),(R Z4046 u72 72),Z7594,(R Z506 u90 90)⟩,⟨(R Z1497 u95 95),(R (R Z4895 u72 72) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2454,Z5778,Z2454,Z2454⟩,⟨Z3225,(R (R Z6866 u40 40) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z696,(R Z4273 u86 86),Z7744,Z696⟩,⟨Z1828,(R Z5048 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2632 113),Z6008,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,Z6990,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,Z7186,(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4608,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2121,(R Z5351 u86 86),Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R Z6472 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3873,Z7351,(R Z295 u72 72)⟩,⟨(R u26 Z1304 26),(R (R Z4791 u72 72) u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2343,(R (R Z5500 u87 87) u120 120),Z2343,Z2343⟩,⟨(R u108 Z3111 108),Z6746,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4084,(R Z7641 u92 92),(R u79 Z556 79)⟩,⟨(R u96 Z1542 96),(R Z4918 u120 120),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2527 113),(R Z5804 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),Z6899,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,(R Z4298 u86 86),Z7794,Z721⟩,⟨Z1896,(R (R Z5085 u86 86) u120 120),Z1896,Z1896⟩,⟨(R u84 Z2683 84),Z6100,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3455,(R (R Z7019 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,Z7223,(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),(R Z4700 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5388 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z2966,Z6568,Z2966,Z2966⟩⟩,⟨⟨(R Z374 u24 24),(R Z3963 u120 120),Z7434,(R Z374 u24 24)⟩,⟨Z1361,(R Z4828 u72 72),Z1361,Z1361⟩,⟨(R Z2370 u42 42),Z5646,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3164 127),Z6790,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4130 u87 87),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u108 Z606 108)⟩,⟨Z1712,(R Z4954 u87 87),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z5856,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),Z6922,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4336 u87 87),Z7852,(R u79 Z743 79)⟩,⟨Z1931,Z5129,Z1931,Z1931⟩,⟨(R u113 Z2732 113),Z6172,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,Z7051,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7107 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z4436,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1972 u104 104),Z5179,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,Z6280,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z200 1),Z3799,Z7254,(R u1 Z200 1)⟩,⟨Z1235,(R Z4739 u72 72),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5444 u87 87),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3037 63),(R (R Z6648 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4020 u72 72),(R Z7568 u92 92),(R u65 Z450 65)⟩,⟨Z1470,(R Z4867 u72 72),Z1470,Z1470⟩,⟨(R u106 Z2392 106),Z5704,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3210,Z6837,Z3210,Z3210⟩⟩,⟨⟨Z669,Z4184,(R (R Z7716 u40 40) u104 104),Z669⟩,⟨Z1797,(R Z5018 u120 120),Z1797,Z1797⟩,⟨(R u49 Z2595 49),Z5960,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3335,(R Z6973 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7142,(R u1 Z41 1)⟩,⟨Z935,(R Z4502 u120 120),Z935,Z935⟩,⟨Z2029,(R (R Z5319 u86 86) u87 87),Z2029,Z2029⟩,⟨(R (R Z2855 u87 87) u120 120),Z6412,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z249,Z3848,Z7291,Z249⟩,⟨(R u26 Z1292 26),(R Z4760 u72 72),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2293 108),(R Z5476 u87 87),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3086,Z6728,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),Z4052,(R (R Z7615 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R u26 Z1506 26),(R Z4899 u72 72),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2478 u40 40),Z5782,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3229,Z6879,Z3229,Z3229⟩⟩,⟨⟨Z705,(R Z4277 u86 86),(R (R Z7751 u40 40) u104 104),Z705⟩,⟨(R u108 Z1853 108),Z5052,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2636 113),Z6036,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,(R (R Z6994 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,Z7192,(R u1 Z89 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4616,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5373 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u49 Z2932 49),Z6504,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3877,(R (R Z7381 u40 40) u104 104),(R (R Z299 u72 72) u86 86)⟩,⟨(R u26 Z1308 26),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2348,(R Z5504 u87 87),Z2348,Z2348⟩,⟨(R u63 Z3125 63),Z6754,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z567,Z4108,(R (R (R Z7645 u40 40) u92 92) u104 104),Z567⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4939 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z5809,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R Z6905 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4303 u86 86) u120 120),(R (R Z7801 u40 40) u104 104),(R u15 Z727 15)⟩,⟨Z1901,(R Z5090 u87 87),Z1901,Z1901⟩,⟨(R u84 Z2693 84),Z6120,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3462,Z7032,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z146,Z3746,(R Z7228 u92 92),Z146⟩,⟨Z1083,Z4708,Z1083,Z1083⟩,⟨(R u106 Z2182 106),(R (R Z5405 u86 86) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u26 Z2983 26),Z6580,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3980 u72 72),Z7443,(R (R Z378 u24 24) u40 40)⟩,⟨Z1382,(R Z4836 u72 72),Z1382,Z1382⟩,⟨Z2376,Z5652,Z2376,Z2376⟩,⟨Z3177,Z6808,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z619 15),Z4142,(R Z7684 u92 92),(R u15 Z619 15)⟩,⟨(R Z1736 u42 42),(R Z4962 u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2548 49),(R Z5860 u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6933,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4350 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1941,Z5149,Z1941,Z1941⟩,⟨(R u113 Z2743 113),Z6196,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3519,Z7066,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R (R Z7075 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z758,(R (R Z4360 u87 87) u120 120),Z758,Z758⟩,⟨(R Z1947 u40 40),Z5156,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2755,(R (R Z6208 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z159,Z3761,(R Z7236 u92 92),Z159⟩,⟨Z1094,Z4718,Z1094,Z1094⟩,⟨(R Z2212 u44 44),(R (R Z5412 u86 86) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3002,(R (R Z6604 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3990 u72 72) u87 87),Z7458,(R u1 Z414 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4844 u72 72),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u106 Z2381 106),Z5671,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3191,(R Z6819 u92 92),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z634 15),Z4158,Z7689,(R u15 Z634 15)⟩,⟨(R u106 Z1752 106),Z4987,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2569 113),(R Z5866 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R (R Z6939 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7117 u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4460 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5186,Z1977,Z1977⟩,⟨(R (R Z2803 u86 86) u120 120),Z6312,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,Z7264,(R u65 Z221 65)⟩,⟨Z1273,(R Z4746 u72 72),Z1273,Z1273⟩,⟨(R u108 Z2276 108),(R (R Z5451 u87 87) u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3051 127),Z6672,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4036 u72 72),(R Z7577 u92 92),(R u26 Z473 26)⟩,⟨Z1481,(R Z4874 u72 72),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5757,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,Z6847,Z3217,Z3217⟩⟩,⟨⟨Z689,(R (R Z4255 u86 86) u87 87),Z7732,Z689⟩,⟨Z1813,Z5027,Z1813,Z1813⟩,⟨(R u49 Z2608 49),(R Z5984 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3357,(R Z6980 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R (R Z7156 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z4568,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2107 u42 42),(R (R Z5325 u86 86) u87 87),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6448,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z267,Z3860,Z7330,Z267⟩,⟨(R u26 Z1297 26),(R Z4766 u72 72),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2304,(R Z5484 u87 87),Z2304,Z2304⟩,⟨(R Z3096 u44 44),Z6735,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4062 u87 87),Z7631,(R u79 Z539 79)⟩,⟨(R u26 Z1517 26),(R Z4905 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2510 49),(R Z5787 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3236 63),Z6888,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z714,(R Z4283 u86 86),Z7766,Z714⟩,⟨Z1871,(R (R Z5073 u86 86) u87 87),Z1871,Z1871⟩,⟨Z2658,Z6064,Z2658,Z2658⟩,⟨Z3436,(R (R Z7002 u40 40) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7199,(R u1 Z104 1)⟩,⟨Z1044,Z4676,Z1044,Z1044⟩,⟨(R u106 Z2170 106),(R (R Z5379 u86 86) u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2952 113),Z6536,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,Z7422,(R u15 Z309 15)⟩,⟨Z1341,(R (R Z4803 u72 72) u87 87),Z1341,Z1341⟩,⟨Z2357,Z5608,Z2357,Z2357⟩,⟨(R u63 Z3140 63),Z6763,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4116,(R (R (R Z7653 u40 40) u92 92) u104 104),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4946 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R Z5814 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R (R Z6910 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4310 u86 86),(R (R Z7828 u40 40) u104 104),(R u15 Z732 15)⟩,⟨Z1919,(R Z5098 u87 87),Z1919,Z1919⟩,⟨(R u49 Z2712 49),Z6140,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3488,Z7040,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R Z7095 u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4366 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1959,Z5161,Z1959,Z1959⟩,⟨Z2768,Z6232,Z2768,Z2768⟩⟩,⟨⟨(R Z167 u20 20),Z3765,Z7244,(R Z167 u20 20)⟩,⟨(R Z1098 u24 24),(R Z4726 u120 120),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 Z2219 108),(R (R Z5416 u86 86) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3013 u90 90),(R (R Z6631 u40 40) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4002 u72 72),(R (R Z7471 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R u26 Z1398 26),(R Z4848 u72 72),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 Z2385 106),Z5679,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3197,(R Z6827 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),Z4174,Z7696,(R u79 Z647 79)⟩,⟨Z1765,Z4998,Z1765,Z1765⟩,⟨(R u113 Z2573 113),(R Z5870 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,Z6945,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7128,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4474,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,(R Z5190 u120 120),Z2016,Z2016⟩,⟨(R u63 Z2808 63),(R (R Z6324 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R (R Z7275 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z4750 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5465 u87 87),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3062 127),Z6714,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4042 u72 72),Z7587,(R u106 Z498 106)⟩,⟨(R Z1494 u95 95),(R Z4890 u72 72),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5765 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3222,Z6855,Z3222,Z3222⟩⟩,⟨⟨Z693,(R Z4266 u86 86),Z7740,Z693⟩,⟨Z1818,Z5035,Z1818,Z1818⟩,⟨(R u113 Z2622 113),Z6000,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,(R (R Z6985 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z7172,(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),Z4588,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u106 Z2113 106),(R Z5348 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2912,(R Z6464 u92 92),Z2912,Z2912⟩⟩,⟨⟨Z282,Z3864,(R Z7341 u92 92),Z282⟩,⟨(R u26 Z1301 26),(R (R Z4787 u72 72) u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2319,(R (R Z5496 u87 87) u120 120),Z2319,Z2319⟩,⟨(R u108 Z3105 108),(R (R Z6741 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4074,(R Z7637 u92 92),(R u79 Z550 79)⟩,⟨(R u96 Z1529 96),Z4912,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2524 49),Z5795,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3242 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z718,(R Z4294 u86 86),(R (R Z7780 u40 40) u104 104),Z718⟩,⟨Z1892,(R Z5082 u86 86),Z1892,Z1892⟩,⟨(R Z2671 u20 20),Z6080,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3451,Z7012,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7216,(R u65 Z126 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4692,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5385 u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2958 113),Z6548,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,(R Z7430 u92 92),(R u79 Z344 79)⟩,⟨Z1355,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1355,Z1355⟩,⟨Z2364,Z5621,Z2364,Z2364⟩,⟨(R u127 Z3154 127),Z6784,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4126 u86 86),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4950 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z5831,Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z6916,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4322 u87 87),(R (R Z7832 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1924,Z5118,Z1924,Z1924⟩,⟨(R u49 Z2719 49),Z6156,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R (R Z7046 u40 40) u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7104,(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4424,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1969,Z5168,Z1969,Z1969⟩,⟨Z2774,Z6264,Z2774,Z2774⟩⟩,⟨⟨(R u84 Z183 84),Z3774,Z7248,(R u84 Z183 84)⟩,⟨(R Z1151 u24 24),(R (R Z4735 u72 72) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,(R Z5439 u87 87),Z2241,Z2241⟩,⟨(R u63 Z3025 63),(R (R Z6643 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4014 u72 72),Z7486,(R u65 Z446 65)⟩,⟨Z1447,(R Z4864 u72 72),Z1447,Z1447⟩,⟨Z2389,(R Z5699 u120 120),Z2389,Z2389⟩,⟨Z3201,(R (R Z6832 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),Z4181,Z7710,(R u79 Z658 79)⟩,⟨Z1788,Z5012,Z1788,Z1788⟩,⟨(R u113 Z2577 113),Z5886,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3328,Z6970,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7134,(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z4490,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2025 u104 104),(R (R Z5315 u86 86) u87 87),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),Z6348,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,Z7288,(R u65 Z239 65)⟩,⟨(R u26 Z1289 26),(R Z4756 u72 72),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2286 108),(R (R Z5470 u87 87) u120 120),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3073,Z6722,Z3073,Z3073⟩⟩,⟨⟨Z512,(R Z4048 u72 72),Z7595,Z512⟩,⟨(R Z1499 u95 95),(R Z4896 u72 72),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5779,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3226,(R (R Z6867 u40 40) u104 104),Z3226,Z3226⟩⟩,⟨⟨Z697,(R Z4274 u86 86),Z7745,Z697⟩,⟨Z1834,Z5049,Z1834,Z1834⟩,⟨(R u113 Z2633 113),Z6016,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,Z6991,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7189,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4610 u120 120),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2125,(R Z5353 u86 86),Z2125,Z2125⟩,⟨(R u49 Z2926 49),(R Z6480 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3874,(R (R Z7355 u40 40) u104 104),(R (R Z296 u72 72) u86 86)⟩,⟨(R u26 Z1305 26),(R (R Z4793 u72 72) u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2344,(R Z5501 u87 87),Z2344,Z2344⟩,⟨(R u108 Z3114 108),Z6749,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4086,(R Z7642 u92 92),(R u79 Z557 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z4919,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),Z5806,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),Z6901,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z4300 u86 86),Z7795,Z722⟩,⟨Z1897,(R Z5086 u86 86),Z1897,Z1897⟩,⟨Z2687,Z6104,Z2687,Z2687⟩,⟨Z3456,(R (R Z7020 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7225,(R u65 Z130 65)⟩,⟨(R Z1075 u87 87),Z4702,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5389 u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u26 Z2972 26),Z6572,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3974 u72 72),(R (R Z7437 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1364,(R Z4830 u72 72),Z1364,Z1364⟩,⟨(R Z2371 u42 42),(R Z5647 u120 120),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3165 127),Z6791,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4132 u87 87),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u108 Z609 108)⟩,⟨(R Z1733 u42 42),(R Z4957 u87 87),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2545 49),(R Z5857 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),(R (R Z6925 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4338 u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1932,Z5134,Z1932,Z1932⟩,⟨(R u113 Z2733 113),Z6184,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,Z7052,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R (R Z7111 u40 40) u92 92) u104 104),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4448,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1973 u104 104),(R Z5180 u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2796,Z6288,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z201 1),Z3800,Z7255,(R u1 Z201 1)⟩,⟨(R u26 Z1236 26),(R Z4741 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5445 u87 87),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3042,(R (R Z6649 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z452 65),(R Z4028 u72 72),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u65 Z452 65)⟩,⟨Z1471,(R Z4870 u72 72),Z1471,Z1471⟩,⟨(R u106 Z2393 106),(R Z5705 u120 120),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3211,Z6839,Z3211,Z3211⟩⟩,⟨⟨Z671,Z4186,(R (R Z7717 u40 40) u104 104),Z671⟩,⟨Z1798,Z5020,Z1798,Z1798⟩,⟨(R u49 Z2596 49),Z5964,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3341,(R Z6974 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R (R Z7145 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z4506,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,(R (R Z5321 u86 86) u87 87),Z2083,Z2083⟩,⟨Z2860,Z6416,Z2860,Z2860⟩⟩,⟨⟨Z258,Z3854,Z7292,Z258⟩,⟨(R u26 Z1293 26),(R Z4762 u72 72),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2295,(R Z5477 u87 87),Z2295,Z2295⟩,⟨(R Z3092 u44 44),Z6729,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4057 u86 86),(R (R Z7616 u40 40) u104 104),(R u15 Z519 15)⟩,⟨(R u26 Z1507 26),(R Z4900 u72 72),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5783 u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),Z6881,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z707,(R Z4278 u86 86),(R (R Z7752 u40 40) u104 104),Z707⟩,⟨(R u108 Z1858 108),Z5053,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2645,Z6040,Z2645,Z2645⟩,⟨Z3420,Z6997,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3683,Z7193,(R u1 Z90 1)⟩,⟨Z1023,Z4617,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5374 u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2940 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3878,(R Z7411 u92 92),Z300⟩,⟨(R u26 Z1311 26),(R (R Z4797 u72 72) u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2350,(R Z5505 u87 87),Z2350,Z2350⟩,⟨(R u63 Z3127 63),Z6755,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z573,(R Z4109 u120 120),(R Z7648 u92 92),Z573⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z4940 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2532 113),Z5810,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z6906,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4304 u86 86) u120 120),(R (R Z7802 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1905,(R Z5092 u87 87),Z1905,Z1905⟩,⟨(R Z2694 u120 120),(R Z6124 u92 92),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3463,Z7033,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z150,Z3756,(R Z7229 u92 92),Z150⟩,⟨Z1084,(R Z4710 u120 120),Z1084,Z1084⟩,⟨(R u106 Z2187 106),(R Z5408 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2986 u42 42),Z6588,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z3985 u72 72) u86 86),Z7444,(R (R Z379 u24 24) u40 40)⟩,⟨Z1383,(R Z4837 u72 72),Z1383,Z1383⟩,⟨Z2377,Z5663,Z2377,Z2377⟩,⟨Z3182,Z6809,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z620 15),Z4150,(R Z7685 u92 92),(R u15 Z620 15)⟩,⟨(R Z1737 u42 42),(R (R Z4963 u87 87) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2549 49),(R Z5861 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6934 u92 92),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4352 u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,Z5152,Z1942,Z1942⟩,⟨(R u113 Z2744 113),Z6200,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3521,Z7069,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7078,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4362 u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1956,Z5157,Z1956,Z1956⟩,⟨Z2757,Z6212,Z2757,Z2757⟩⟩,⟨⟨(R Z162 u20 20),Z3762,(R Z7237 u92 92),(R Z162 u20 20)⟩,⟨Z1095,Z4720,Z1095,Z1095⟩,⟨(R Z2214 u44 44),(R Z5413 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3003 106),Z6608,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3992 u72 72) u87 87),Z7459,(R u1 Z415 1)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z4845 u72 72),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2382,Z5675,Z2382,Z2382⟩,⟨Z3194,(R Z6820 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z643,Z4166,(R (R Z7690 u40 40) u104 104),Z643⟩,⟨(R u106 Z1755 106),(R Z4988 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2570 113),(R Z5867 u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z6942,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7118,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4462,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5187 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2804 u86 86),Z6316,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R (R Z7265 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1274,(R Z4747 u72 72),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5452 u87 87),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3056 127),Z6700,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4038 u72 72) u120 120),Z7578,(R Z481 u42 42)⟩,⟨Z1482,(R Z4875 u72 72),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5758 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3218,(R (R Z6849 u40 40) u104 104),Z3218,Z3218⟩⟩,⟨⟨Z690,(R (R Z4256 u86 86) u87 87),(R (R Z7734 u40 40) u104 104),Z690⟩,⟨Z1814,Z5028,Z1814,Z1814⟩,⟨(R u49 Z2609 49),Z5988,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,(R Z6981 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R (R Z7157 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R Z969 u87 87),Z4572,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2108 u42 42),(R (R Z5326 u86 86) u87 87),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6452 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z269,Z3861,(R Z7332 u92 92),Z269⟩,⟨(R u26 Z1298 26),(R Z4767 u72 72),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2312,(R Z5486 u87 87),Z2312,Z2312⟩,⟨(R Z3097 u44 44),Z6737,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4064 u87 87),Z7632,(R u79 Z543 79)⟩,⟨(R u26 Z1518 26),(R Z4906 u87 87),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2514 49),Z5788,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),(R Z6889 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,(R Z4290 u86 86),Z7767,Z715⟩,⟨Z1873,(R Z5075 u86 86),Z1873,Z1873⟩,⟨Z2659,Z6068,Z2659,Z2659⟩,⟨Z3437,Z7006,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,Z7200,(R u65 Z115 65)⟩,⟨Z1046,Z4680,Z1046,Z1046⟩,⟨(R u106 Z2171 106),(R Z5380 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2953 113),Z6540,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3883,(R Z7423 u92 92),(R u15 Z317 15)⟩,⟨Z1343,(R (R Z4804 u72 72) u87 87),Z1343,Z1343⟩,⟨Z2358,Z5613,Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R Z6781 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4118,(R Z7657 u92 92),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4947 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R Z5815 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6911,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4312 u86 86),(R (R Z7829 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1920,(R (R Z5099 u87 87) u120 120),Z1920,Z1920⟩,⟨(R u49 Z2713 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3489,(R Z7041 u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7097,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4367 u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1960,(R Z5162 u120 120),Z1960,Z1960⟩,⟨Z2769,(R Z6248 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u84 Z175 84),Z3767,Z7245,(R u84 Z175 84)⟩,⟨(R Z1100 u24 24),(R Z4728 u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2223 108),(R Z5417 u86 86),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,(R (R Z6632 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R Z4004 u72 72),(R (R Z7472 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1404,(R Z4859 u72 72),Z1404,Z1404⟩,⟨(R u106 Z2386 106),Z5694,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3198,(R Z6828 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),Z4176,(R (R Z7698 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1770,(R Z4999 u120 120),Z1770,Z1770⟩,⟨(R u113 Z2574 113),Z5871,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3325,(R Z6959 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7129,Z35⟩,⟨Z864,Z4476,Z864,Z864⟩,⟨Z2019,(R Z5191 u120 120),Z2019,Z2019⟩,⟨(R u63 Z2811 63),Z6328,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R (R Z7276 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R (R Z4752 u72 72) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5467 u87 87),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3063 127),Z6716,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4043 u72 72),Z7588,(R u106 Z500 106)⟩,⟨(R Z1495 u95 95),(R Z4893 u72 72),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5766,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3223,(R (R Z6856 u40 40) u104 104),Z3223,Z3223⟩⟩,⟨⟨Z694,(R Z4267 u86 86),(R (R Z7741 u40 40) u104 104),Z694⟩,⟨Z1821,Z5043,Z1821,Z1821⟩,⟨(R u113 Z2623 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,Z6988,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,Z7173,(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4602,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2115 106),(R (R Z5349 u86 86) u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2917 49),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z291,Z3866,(R Z7342 u92 92),Z291⟩,⟨(R u26 Z1302 26),(R (R Z4789 u72 72) u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2321,(R Z5498 u87 87),Z2321,Z2321⟩,⟨Z3108,Z6744,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),Z4075,(R Z7639 u92 92),(R u79 Z551 79)⟩,⟨(R u96 Z1530 96),Z4916,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2525 113),Z5802,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3244 63),Z6897,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z719,(R Z4296 u86 86),(R (R Z7781 u40 40) u104 104),Z719⟩,⟨Z1893,(R Z5083 u86 86),Z1893,Z1893⟩,⟨Z2681,Z6088,Z2681,Z2681⟩,⟨Z3452,Z7014,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R Z7220 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R (R Z1071 u86 86) u87 87),Z4696,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5386 u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2961,Z6556,Z2961,Z2961⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z3895 u72 72),(R Z7432 u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1356,(R (R Z4811 u72 72) u87 87),Z1356,Z1356⟩,⟨Z2368,Z5628,Z2368,Z2368⟩,⟨(R u127 Z3162 127),(R (R Z6786 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,(R Z4127 u86 86),(R (R (R Z7669 u40 40) u92 92) u104 104),Z602⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4951 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z5836 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z6917,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4324 u87 87),Z7849,(R u15 Z741 15)⟩,⟨Z1929,(R Z5124 u120 120),Z1929,Z1929⟩,⟨(R u113 Z2727 113),Z6164,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7105,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z4430,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1970,(R Z5169 u120 120),Z1970,Z1970⟩,⟨Z2776,(R (R Z6268 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u84 Z187 84),Z3793,Z7249,(R u84 Z187 84)⟩,⟨(R Z1153 u24 24),(R (R Z4736 u72 72) u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5440 u87 87) u120 120),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3030 63),(R (R Z6644 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4016 u72 72),Z7488,(R u65 Z447 65)⟩,⟨Z1465,(R (R Z4865 u72 72) u120 120),Z1465,Z1465⟩,⟨Z2390,(R Z5702 u120 120),Z2390,Z2390⟩,⟨Z3203,Z6835,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),Z4182,(R (R Z7714 u40 40) u104 104),(R u79 Z659 79)⟩,⟨Z1789,Z5016,Z1789,Z1789⟩,⟨Z2593,Z5946,Z2593,Z2593⟩,⟨Z3331,(R Z6971 u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7135,(R u1 Z39 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4498,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2027 u104 104),(R (R Z5317 u86 86) u87 87),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6404 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z3842,Z7289,Z244⟩,⟨(R u26 Z1290 26),(R Z4758 u72 72),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2287 108),(R Z5471 u87 87),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3080,(R (R Z6724 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z513 15),Z4049,Z7602,(R u15 Z513 15)⟩,⟨Z1500,(R Z4897 u72 72),Z1500,Z1500⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5780 u120 120),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3227,(R (R Z6868 u40 40) u104 104),Z3227,Z3227⟩⟩,⟨⟨Z702,(R Z4275 u86 86),Z7746,Z702⟩,⟨(R u108 Z1846 108),Z5050,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2634 113),Z6024,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z6992,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R Z7190 u92 92),(R u65 Z71 65)⟩,⟨(R u84 Z1012 84),(R Z4612 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2135,(R Z5359 u86 86),Z2135,Z2135⟩,⟨(R u49 Z2927 49),(R Z6488 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3875,(R (R Z7363 u40 40) u104 104),(R (R Z297 u72 72) u86 86)⟩,⟨(R u26 Z1306 26),(R (R Z4794 u72 72) u86 86),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2345,(R Z5502 u87 87),Z2345,Z2345⟩,⟨(R Z3119 u92 92),(R Z6752 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z562,Z4088,(R Z7643 u92 92),Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4920,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z5807,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),Z6902,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,(R (R Z4301 u86 86) u120 120),(R (R Z7799 u40 40) u104 104),Z723⟩,⟨Z1899,(R Z5087 u86 86),Z1899,Z1899⟩,⟨(R u84 Z2688 84),Z6108,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3458,(R (R Z7021 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3742,Z7226,Z139⟩,⟨Z1081,Z4704,Z1081,Z1081⟩,⟨(R u106 Z2180 106),(R Z5395 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u26 Z2978 26),(R (R Z6575 u40 40) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3976 u72 72),Z7441,(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R Z4834 u72 72),Z1366,Z1366⟩,⟨(R Z2373 u42 42),Z5648,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3166 127),Z6792,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4138,(R Z7682 u92 92),(R Z612 u92 92)⟩,⟨(R Z1734 u42 42),(R Z4958 u87 87),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2546 49),Z5858,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),Z6928,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4346 u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,(R Z5135 u120 120),Z1933,Z1933⟩,⟨(R u113 Z2738 113),(R Z6188 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,Z7053,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R Z7114 u92 92),(R u65 Z26 65)⟩,⟨Z811,Z4452,Z811,Z811⟩,⟨(R Z1974 u104 104),Z5183,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2800 u120 120),Z6292,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z211 1),Z3810,(R (R Z7258 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u26 Z1239 26),(R Z4742 u72 72),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 Z2273 108),(R Z5446 u87 87),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3045 127),(R (R Z6651 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,(R Z4030 u72 72),(R Z7574 u92 92),Z459⟩,⟨Z1478,(R Z4871 u72 72),Z1478,Z1478⟩,⟨Z2398,(R Z5706 u120 120),Z2398,Z2398⟩,⟨Z3212,(R (R Z6841 u40 40) u104 104),Z3212,Z3212⟩⟩,⟨⟨Z678,Z4188,Z7728,Z678⟩,⟨Z1808,Z5024,Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z5968,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7150,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4510,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2099,(R (R Z5322 u86 86) u87 87),Z2099,Z2099⟩,⟨Z2870,(R (R Z6423 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z261,Z3856,Z7305,Z261⟩,⟨(R u26 Z1294 26),(R Z4763 u72 72),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2300,(R (R Z5478 u87 87) u120 120),Z2300,Z2300⟩,⟨Z3093,Z6730,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z524 15),(R Z4058 u86 86),(R (R Z7617 u40 40) u104 104),(R u15 Z524 15)⟩,⟨Z1508,(R (R Z4901 u72 72) u120 120),Z1508,Z1508⟩,⟨(R u108 Z2492 108),Z5784,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3233 63),Z6882,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,(R Z4279 u86 86),(R (R Z7753 u40 40) u104 104),Z708⟩,⟨(R u108 Z1859 108),(R Z5054 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2647,Z6052,Z2647,Z2647⟩,⟨Z3432,Z6998,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R (R Z7195 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1025,Z4620,Z1025,Z1025⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5376 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2943 113),Z6512,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3879,Z7412,(R u15 Z302 15)⟩,⟨(R u26 Z1312 26),(R (R Z4798 u72 72) u86 86),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2351,(R (R Z5506 u87 87) u120 120),Z2351,Z2351⟩,⟨(R u63 Z3128 63),(R (R Z6757 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,(R Z4110 u120 120),(R Z7649 u92 92),Z579⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z4942 u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2533 113),(R Z5811 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z6907,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4306 u86 86),Z7813,(R u15 Z729 15)⟩,⟨Z1906,(R Z5093 u87 87),Z1906,Z1906⟩,⟨Z2700,Z6128,Z2700,Z2700⟩,⟨Z3464,Z7034,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z152,Z3758,(R (R (R Z7231 u40 40) u92 92) u104 104),Z152⟩,⟨Z1085,(R Z4712 u120 120),Z1085,Z1085⟩,⟨Z2189,(R (R Z5409 u86 86) u120 120),Z2189,Z2189⟩,⟨Z2992,Z6596,Z2992,Z2992⟩⟩,⟨⟨Z406,(R (R Z3986 u72 72) u86 86),(R (R Z7446 u40 40) u104 104),Z406⟩,⟨Z1387,(R Z4839 u72 72),Z1387,Z1387⟩,⟨Z2378,Z5668,Z2378,Z2378⟩,⟨Z3185,(R (R Z6811 u40 40) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z621 15),Z4152,(R Z7686 u92 92),(R u15 Z621 15)⟩,⟨(R u106 Z1749 106),(R Z4964 u87 87),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2550 49),(R Z5863 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6935,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4354 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,Z5153,Z1943,Z1943⟩,⟨(R u113 Z2745 113),Z6204,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,(R Z7070 u92 92),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,Z7079,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4364 u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1957,Z5159,Z1957,Z1957⟩,⟨Z2764,Z6220,Z2764,Z2764⟩⟩,⟨⟨(R Z164 u20 20),Z3763,Z7238,(R Z164 u20 20)⟩,⟨Z1096,(R Z4722 u120 120),Z1096,Z1096⟩,⟨(R u108 Z2217 108),(R Z5414 u86 86),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3005 106),Z6624,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3998 u72 72),(R (R Z7461 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R Z1393 u95 95),(R (R Z4846 u72 72) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2383,Z5676,Z2383,Z2383⟩,⟨Z3195,(R (R (R Z6822 u40 40) u92 92) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),Z4170,Z7694,(R u79 Z645 79)⟩,⟨(R u106 Z1756 106),Z4993,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2571 113),Z5868,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3321,Z6943,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R (R Z7121 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4466,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),Z5188,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6320,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R (R Z7272 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1277,(R (R Z4748 u72 72) u120 120),Z1277,Z1277⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5453 u87 87),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3057 127),Z6712,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4040 u72 72) u120 120),(R (R Z7581 u40 40) u104 104),(R u106 Z489 106)⟩,⟨Z1483,(R Z4881 u72 72),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5759,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,Z6852,Z3220,Z3220⟩⟩,⟨⟨Z691,(R Z4262 u86 86),Z7737,Z691⟩,⟨Z1815,Z5032,Z1815,Z1815⟩,⟨(R u49 Z2610 49),Z5992,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,Z6982,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,Z7168,(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4576,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u106 Z2110 106),(R Z5342 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6456 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z270,Z3862,(R Z7334 u92 92),Z270⟩,⟨(R u26 Z1299 26),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2315,(R Z5487 u87 87),Z2315,Z2315⟩,⟨Z3099,Z6738,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z544 79),Z4070,(R Z7633 u92 92),(R u79 Z544 79)⟩,⟨(R u26 Z1519 26),Z4909,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2515 49),Z5791,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),Z6891,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,(R Z4291 u86 86),Z7768,Z716⟩,⟨Z1885,(R Z5078 u86 86),Z1885,Z1885⟩,⟨Z2664,(R (R Z6075 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3439,Z7007,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,Z7201,(R u65 Z116 65)⟩,⟨Z1048,(R Z4682 u120 120),Z1048,Z1048⟩,⟨(R u106 Z2172 106),(R Z5381 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2955 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3884,(R Z7424 u92 92),(R u15 Z320 15)⟩,⟨Z1349,(R (R Z4807 u72 72) u87 87),Z1349,Z1349⟩,⟨Z2362,(R Z5614 u120 120),Z2362,Z2362⟩,⟨(R u127 Z3152 127),Z6782,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z593,Z4120,(R (R (R Z7660 u40 40) u92 92) u104 104),Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4948 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z5816,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,Z6913,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z737 15),(R Z4318 u87 87),(R (R Z7830 u40 40) u104 104),(R u15 Z737 15)⟩,⟨Z1922,(R Z5100 u87 87),Z1922,Z1922⟩,⟨(R u49 Z2717 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3491,Z7043,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,Z7098,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4368 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1967,Z5163,Z1967,Z1967⟩,⟨Z2772,Z6256,Z2772,Z2772⟩⟩,⟨⟨(R u84 Z177 84),Z3769,Z7246,(R u84 Z177 84)⟩,⟨(R Z1102 u24 24),Z4732,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 Z2224 108),(R Z5433 u87 87),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3019 63),(R (R Z6639 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4010 u72 72),(R (R Z7473 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R u26 Z1410 26),(R Z4860 u72 72),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u106 Z2387 106),(R Z5695 u120 120),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3199,Z6829,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),(R Z4178 u120 120),Z7702,(R u79 Z656 79)⟩,⟨Z1773,Z5000,Z1773,Z1773⟩,⟨(R u113 Z2575 113),(R Z5872 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,Z6960,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z7130 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u26 Z881 26),Z4478,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z2022,Z5192,Z2022,Z2022⟩,⟨(R u63 Z2814 63),Z6336,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R (R Z7277 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R (R Z4753 u72 72) u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5468 u87 87),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3068,Z6720,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z503 106),(R Z4044 u72 72),(R (R Z7590 u40 40) u104 104),(R u106 Z503 106)⟩,⟨(R Z1496 u95 95),(R Z4894 u72 72),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5776 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,(R (R Z6865 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨Z695,(R Z4268 u86 86),Z7742,Z695⟩,⟨Z1822,Z5047,Z1822,Z1822⟩,⟨(R u113 Z2624 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,Z6989,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R (R Z7181 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4606,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2116 106),(R Z5350 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2920 49),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3868,(R (R Z7346 u40 40) u104 104),(R (R Z294 u72 72) u86 86)⟩,⟨(R u26 Z1303 26),(R (R Z4790 u72 72) u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2342,(R Z5499 u87 87),Z2342,Z2342⟩,⟨(R u108 Z3109 108),Z6745,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4076,(R Z7640 u92 92),(R u79 Z555 79)⟩,⟨Z1536,Z4917,Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z5803,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),Z6898,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,(R Z4297 u86 86),Z7791,Z720⟩,⟨Z1894,(R Z5084 u86 86),Z1894,Z1894⟩,⟨(R u84 Z2682 84),Z6096,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3454,(R (R Z7018 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,Z7221,(R u65 Z128 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z4698 u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5387 u86 86) u120 120),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z2965,Z6564,Z2965,Z2965⟩⟩,⟨⟨Z354,(R Z3911 u86 86),(R Z7433 u92 92),Z354⟩,⟨Z1357,(R (R Z4812 u72 72) u87 87),Z1357,Z1357⟩,⟨(R Z2369 u42 42),Z5639,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3163 127),Z6789,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4128 u86 86),(R (R (R Z7670 u40 40) u92 92) u104 104),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4953 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z5854 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),Z6921,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4332 u87 87),Z7851,(R u79 Z742 79)⟩,⟨Z1930,Z5128,Z1930,Z1930⟩,⟨(R u113 Z2731 113),Z6168,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,Z7050,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7106,(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4432,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1971 u104 104),Z5178,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,Z6272,Z2778,Z2778⟩⟩,⟨⟨(R Z189 u72 72),Z3794,(R (R Z7250 u40 40) u104 104),(R Z189 u72 72)⟩,⟨(R Z1154 u24 24),(R Z4738 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5441 u87 87),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3031 63),(R (R Z6647 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4018 u72 72),(R Z7567 u92 92),(R u65 Z449 65)⟩,⟨Z1468,(R Z4866 u72 72),Z1468,Z1468⟩,⟨(R u106 Z2391 106),Z5703,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3208,Z6836,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),Z4183,(R (R Z7715 u40 40) u104 104),(R u79 Z660 79)⟩,⟨Z1796,Z5017,Z1796,Z1796⟩,⟨Z2594,Z5956,Z2594,Z2594⟩,⟨Z3333,(R Z6972 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R (R Z7138 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z917,Z4500,Z917,Z917⟩,⟨(R Z2028 u104 104),(R (R Z5318 u86 86) u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),Z6408,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3847,Z7290,Z247⟩,⟨(R u26 Z1291 26),(R Z4759 u72 72),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2288 108),(R Z5472 u87 87),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3082,Z6727,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z517 15),Z4051,(R (R Z7614 u40 40) u104 104),(R u15 Z517 15)⟩,⟨(R u26 Z1505 26),(R (R Z4898 u72 72) u120 120),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2477 u44 44),Z5781,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3228,Z6878,Z3228,Z3228⟩⟩,⟨⟨Z703,(R Z4276 u86 86),(R (R Z7750 u40 40) u104 104),Z703⟩,⟨(R u108 Z1852 108),(R Z5051 u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2635 113),Z6028,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z6993,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z87,Z3680,Z7191,Z87⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4614,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5360 u86 86) u120 120),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u49 Z2930 49),(R Z6492 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3876,(R (R Z7380 u40 40) u104 104),(R Z298 u86 86)⟩,⟨(R u26 Z1307 26),(R (R Z4795 u72 72) u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2347,(R (R Z5503 u87 87) u120 120),Z2347,Z2347⟩,⟨Z3124,Z6753,Z3124,Z3124⟩⟩,⟨⟨Z565,Z4104,(R Z7644 u92 92),Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4937 u86 86) u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5808 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3251 127),Z6904,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4302 u86 86) u120 120),(R (R Z7800 u40 40) u104 104),(R u15 Z726 15)⟩,⟨Z1900,(R Z5089 u87 87),Z1900,Z1900⟩,⟨(R u84 Z2689 84),Z6112,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3460,Z7031,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3745,(R Z7227 u92 92),Z141⟩,⟨Z1082,Z4706,Z1082,Z1082⟩,⟨(R u106 Z2181 106),(R Z5404 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u26 Z2980 26),(R (R Z6576 u40 40) u104 104),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3978 u72 72),Z7442,(R (R Z377 u24 24) u40 40)⟩,⟨Z1381,(R (R Z4835 u72 72) u120 120),Z1381,Z1381⟩,⟨(R u106 Z2375 106),(R Z5650 u120 120),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3175,(R Z6806 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z618,Z4140,(R Z7683 u92 92),Z618⟩,⟨Z1735,(R Z4961 u87 87),Z1735,Z1735⟩,⟨(R u49 Z2547 49),Z5859,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),Z6930,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4348 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,Z5148,Z1934,Z1934⟩,⟨(R u113 Z2739 113),Z6192,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,Z7055,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7115 u92 92),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4456,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1975,(R Z5184 u120 120),Z1975,Z1975⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6304 u92 92),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z212 1),Z3813,Z7262,(R u1 Z212 1)⟩,⟨(R u26 Z1242 26),(R Z4743 u72 72),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 Z2274 108),(R Z5449 u87 87),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3049 127),(R (R Z6652 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4032 u72 72),(R Z7575 u92 92),(R u26 Z465 26)⟩,⟨Z1479,(R Z4872 u72 72),Z1479,Z1479⟩,⟨Z2401,Z5707,Z2401,Z2401⟩,⟨Z3214,Z6844,Z3214,Z3214⟩⟩,⟨⟨Z684,(R (R Z4253 u86 86) u87 87),Z7729,Z684⟩,⟨Z1809,Z5025,Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z5972,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R Z6978 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R (R Z7154 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z4556,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2104 u42 42),(R (R Z5323 u86 86) u87 87),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2880 u40 40),Z6428,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z262,Z3858,(R Z7320 u92 92),Z262⟩,⟨(R u26 Z1295 26),(R Z4764 u72 72),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2301,(R Z5479 u87 87),Z2301,Z2301⟩,⟨(R Z3094 u44 44),Z6731,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4059 u86 86),Z7628,(R u15 Z525 15)⟩,⟨Z1509,(R (R Z4902 u72 72) u120 120),Z1509,Z1509⟩,⟨(R Z2504 u104 104),Z5785,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3234 63),Z6884,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z709,(R Z4280 u86 86),Z7763,Z709⟩,⟨(R u108 Z1864 108),(R Z5055 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2652,(R Z6056 u92 92),Z2652,Z2652⟩,⟨Z3433,Z6999,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,Z7196,(R u1 Z92 1)⟩,⟨Z1026,(R Z4638 u120 120),Z1026,Z1026⟩,⟨(R u106 Z2167 106),(R Z5377 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2946 113),Z6528,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R (R Z7416 u40 40) u104 104),(R u15 Z305 15)⟩,⟨(R u26 Z1313 26),(R (R Z4800 u72 72) u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2352,(R (R Z5507 u87 87) u120 120),Z2352,Z2352⟩,⟨(R u63 Z3136 63),Z6761,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z582,(R Z4111 u120 120),(R Z7650 u92 92),Z582⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z4943 u86 86),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2534 113),Z5812,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6908,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4307 u86 86),(R (R Z7820 u40 40) u104 104),(R u15 Z730 15)⟩,⟨Z1911,(R Z5096 u87 87),Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z6132,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,Z7036,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z154,Z3759,(R Z7234 u92 92),Z154⟩,⟨Z1086,Z4714,Z1086,Z1086⟩,⟨Z2205,(R Z5410 u86 86),Z2205,Z2205⟩,⟨(R u106 Z2994 106),Z6600,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3987 u72 72) u86 86),Z7450,(R u1 Z408 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4840 u72 72),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u106 Z2379 106),(R Z5669 u120 120),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3188,Z6815,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),Z4154,(R Z7687 u92 92),(R u15 Z622 15)⟩,⟨Z1750,(R Z4965 u87 87),Z1750,Z1750⟩,⟨(R u49 Z2551 49),Z5864,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,Z6936,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),(R Z4356 u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1944,(R Z5154 u120 120),Z1944,Z1944⟩,⟨Z2750,(R (R Z6205 u40 40) u104 104),Z2750,Z2750⟩,⟨Z3525,Z7072,Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33877 ok33877)
