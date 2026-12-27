import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s36825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 1004423676470984774) (lf 57349)) (node (lf 8486285992611741450374) (lf 954876383787122766) (lf 9003001981259928535060) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 7896026214343152943150) (lf 48933166948361) (lf 48933166948361)) (node (lf 876645) (lf 860280996711710732) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3391835) (lf 747674506507681800) (lf 11476787339)) (node (lf 7583686697) (lf 105557411659792) (lf 7748515307749944885286) (lf 7583686697)) (node (lf 8781650092016033906830) (lf 123152819290164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209296) (lf 1098983322371915796) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3691175943) (lf 116559171977232) (lf 1098986069003108360) (lf 3691175943)) (node (lf 9076653868811560468630) (lf 756690504405811228) (lf 8560181064089500958776) (lf 9076653868811560468630)) (node (lf 64327135158341) (lf 981894675969966152) (lf 64327135158341) (lf 64327135158341)) (node (lf 1121531563521933496) (lf 990896932522786854) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 188431) (lf 109964249595956) (lf 936825694213242892) (lf 188431)) (node (lf 1581121) (lf 7822203205952626606120) (lf 1098986069003272260) (lf 1581121)) (node (lf 104576584825608357357895706) (lf 9150593984532266614870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 990896933730746424) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3195205) (lf 1044946171204460618) (lf 1204363)) (node (lf 57728185999397) (lf 1008923975214694486) (lf 9002812838871671652388) (lf 57728185999397)) (node (lf 1663051) (lf 981880382318805038) (lf 1663051) (lf 1663051)) (node (lf 7047258181) (lf 1004413776973873164) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154255887) (lf 3342691) (lf 990873288056143880) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 900822184887795728) (lf 882798991359115306) (lf 92487031301390908245950482)) (node (lf 53331750395921) (lf 963870383332311094) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528305913909) (lf 882810541331480612) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12349259924) (lf 878307490923020316) (lf 134148203937800) (lf 12349259924)) (node (lf 12416639145) (lf 963856087936040988) (lf 7674728343549600366652) (lf 12416639145)) (node (lf 134704470319301) (lf 963880278936961096) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105589) (lf 936853737262678058) (lf 2105589) (lf 2105589))) (node (node (lf 1826959) (lf 1116999922186387510) (lf 8117306064141126238228) (lf 1826959)) (node (lf 1728707) (lf 9150404808059149271080) (lf 8560226109981379395658) (lf 1728707)) (node (lf 53332555817037) (lf 122606552645640) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326221) (lf 936852082962071612) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 1099000918584492112) (lf 4630814725)) (node (lf 58827831894059) (lf 783712100156669968) (lf 882795692824231972) (lf 58827831894059)) (node (lf 51132727140427) (lf 102259682132020) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781927) (lf 1098955282677751820) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3424633) (lf 828753594659684360) (lf 1204243)) (node (lf 64325524299827) (lf 981894675969933328) (lf 9002857882564526833714) (lf 64325524299827)) (node (lf 15034097864) (lf 8265105217603160948794) (lf 15034097864) (lf 15034097864)) (node (lf 16712130803) (lf 90166329540644) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 900827139132686376) (lf 8117306059743079727116) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 900805692481929244) (lf 7748569363040101335100) (lf 103916399648939)) (node (lf 65426915254343) (lf 116555749425228) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105595) (lf 882810542271004722) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 927848738507571264) (lf 7674674278363839266836) (lf 319523)) (node (lf 56630687883271) (lf 900812291967615016) (lf 1098999263142838360) (lf 56630687883271)) (node (lf 14832853149) (lf 108864469516296) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 891820491177246788) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 127556167467096) (lf 13356032135)) (node (lf 1548429) (lf 92366493253648) (lf 8560226089090658467876) (lf 1548429)) (node (lf 100949364644900102929465358) (lf 1008916274136809524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136355080093896) (lf 891794096455729172) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1220629) (lf 95668450738192) (lf 936849882931986440) (lf 1220629)) (node (lf 1499191) (lf 1008922871206674448) (lf 7231970454783723536440) (lf 1499191)) (node (lf 133605361377491) (lf 927847083871420480) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943320) (lf 1004403883113906214) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121506840682645) (lf 878307492130979886) (lf 7305793435686459179020) (lf 121506840682645)) (node (lf 12953559227) (lf 8265069172313467502620) (lf 891820484265033796) (lf 12953559227)) (node (lf 66526426882121) (lf 8265105228598277226574) (lf 66526426882121) (lf 66526426882121)) (node (lf 8658034785) (lf 1099000916571226162) (lf 8658034785) (lf 8658034785))) (node (node (lf 30239724216359) (lf 981894683016511560) (lf 8560172037099036901396) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 8265105207707556298792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332555800657) (lf 122610311200776) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244331) (lf 1044942872669577284) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 1098987173548294214) (lf 155655)) (node (lf 2751782949) (lf 1008919577168183374) (lf 7674593222366639472676) (lf 2751782949)) (node (lf 57729796874249) (lf 837765193303277614) (lf 57729796874249) (lf 57729796874249)) (node (lf 843843) (lf 860288693293219852) (lf 843843) (lf 843843))) (node (node (lf 13624500363) (lf 3244381) (lf 990868890009567240) (lf 13624500363)) (node (lf 4362412049) (lf 116553870114832) (lf 891803991590617126) (lf 4362412049)) (node (lf 62127843434573) (lf 7822284278442500816950) (lf 62127843434573) (lf 62127843434573)) (node (lf 7718199347) (lf 747687704472633380) (lf 7718199347) (lf 7718199347))) (node (node (lf 1499287) (lf 119857706909712) (lf 1098987168514752520) (lf 1499287)) (node (lf 66524279136309) (lf 756690506821730332) (lf 936849883469054008) (lf 66524279136309)) (node (lf 64327672078421) (lf 7822347338732888768584) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255266875) (lf 1044957720237375526) (lf 8255266875) (lf 8255266875))) (node (node (lf 1319063) (lf 116561319460916) (lf 945832893468000268) (lf 1319063)) (node (lf 1153027620231151800) (lf 819747494782468136) (lf 9002920943954426413126) (lf 1153027620231151800)) (node (lf 138003542139083) (lf 122606552866852) (lf 138003542139083) (lf 138003542139083)) (node (lf 3350935) (lf 1098983324787834936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1099000918181838922) (lf 1597587)) (node (lf 7046766601) (lf 1117010366271782998) (lf 8560118002699601379364) (lf 7046766601)) (node (lf 50033081278475) (lf 8265105211006091182126) (lf 50033081278475) (lf 50033081278475)) (node (lf 6778560549) (lf 945860934504169484) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301985295) (lf 3342697) (lf 765702099425329160) (lf 5301985295)) (node (lf 133603213598867) (lf 900825483422728208) (lf 1098971775352111146) (lf 133603213598867)) (node (lf 62127843385361) (lf 864793388137316410) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434528969722038816768052) (lf 891802892548751396) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3959660571) (lf 927848736091652124) (lf 7305577262904345001996) (lf 3959660571)) (node (lf 136902151184553) (lf 7379535384781250838556) (lf 8560172059089269456956) (lf 136902151184553)) (node (lf 121510330671253) (lf 9150566955237920948296) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105533) (lf 945849386612178986) (lf 2105533) (lf 2105533))) (node (node (lf 4362346525) (lf 107214866579514) (lf 9002758786880050085908) (lf 4362346525)) (node (lf 97926090784102505085681668) (lf 8264979106917989695528) (lf 1098989367538155594) (lf 97926090784102505085681668)) (node (lf 51133398229021) (lf 93464864047112) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227925) (lf 105015977639996) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 990907373118521426) (lf 11074183301)) (node (lf 12550791339) (lf 900805692213133328) (lf 7453376408669798318116) (lf 12550791339)) (node (lf 51132458688525) (lf 102262098051124) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528037642343) (lf 1004392886789505044) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570256915) (lf 3187075) (lf 91265370996744) (lf 5570256915)) (node (lf 33538930286629) (lf 113254932774928) (lf 9002893911361545863218) (lf 33538930286629)) (node (lf 63228026216531) (lf 7822320312737077985344) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 1004423674189283364) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 954870334661230632) (lf 8560036924712169029644) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 8043681221830785957916) (lf 9002947960054632546364) (lf 9224227824150620029098)) (node (lf 135804116164807) (lf 117655261069388) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105535) (lf 1004411580500721714) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 981890282822516800) (lf 7231970434992514236436) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 963862685006004264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14832803997) (lf 111057050353672) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 909834883244310596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 134148203995224) (lf 79791760605864921497911300)) (node (lf 91277957943849737030778894) (lf 837765192095219728) (lf 9002956954059747770404) (lf 91277957943849737030778894)) (node (lf 114912858300559) (lf 119852807847988) (lf 114912858300559) (lf 114912858300559)) (node (lf 7181262891) (lf 936830092729516052) (lf 7181262891) (lf 7181262891))) (node (node (lf 10182981046450943836164) (lf 13086654480) (lf 882808885621522440) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 1008923970718318608) (lf 846777890921480248) (lf 93696104730989123407855654)) (node (lf 8043744303020015894674) (lf 9150539929242110165056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445145505848) (lf 882796792805621798) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730837) (lf 954870335063883822) (lf 882782498684698636) (lf 121508719730837)) (node (lf 12953559197) (lf 8265096193911231774748) (lf 7748542345840383574084) (lf 12953559197)) (node (lf 66526963769417) (lf 9150566958536455831630) (lf 66526963769417) (lf 66526963769417)) (node (lf 8657838145) (lf 891817741928415288) (lf 8657838145) (lf 8657838145))) (node (node (lf 88859811084653856798556166) (lf 1117002671837872200) (lf 8560181044298291658772) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 981877085260431400) (lf 57729259987013) (lf 57729259987013)) (node (lf 106389051217826615441096736) (lf 134153237331976) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3178801) (lf 1099000917779185732) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 936859779543466058) (lf 1106053)) (node (lf 2751782921) (lf 1117005970372755534) (lf 6936777502612443775012) (lf 2751782921)) (node (lf 128107132035271) (lf 864786791067549742) (lf 128107132035271) (lf 128107132035271)) (node (lf 106994141370981130044981282) (lf 1004406080392364044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3408225) (lf 765693303332175880) (lf 42333143965709)) (node (lf 1369129474180055056) (lf 136347495333904) (lf 8117513239619590307878) (lf 1369129474180055056)) (node (lf 44535523123217) (lf 9150449851752004452406) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 1004396186398179364) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 7516479504) (lf 990906273405468680) (lf 12282159239)) (node (lf 66524816023605) (lf 7084333436405832597532) (lf 945857082723811384) (lf 66524816023605)) (node (lf 64327403610133) (lf 9150512912042392404040) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056379) (lf 1004400584847409194) (lf 2056379) (lf 2056379))) (node (node (lf 1269911) (lf 864791194952532022) (lf 6567779561946705330196) (lf 1269911)) (node (lf 1597507) (lf 92364077432872) (lf 945864779305205830) (lf 1597507)) (node (lf 138003407855771) (lf 127556167467103) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260681) (lf 882808887433527356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 122609505861712) (lf 1409359877)) (node (lf 128105521160359) (lf 119857707090010) (lf 7674692301558441803812) (lf 128105521160359)) (node (lf 99740291233316286277107722) (lf 864791188308672564) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 6912794663) (lf 76972190007308) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706439) (lf 3482023) (lf 882795691481792520) (lf 13892706439)) (node (lf 1089973376418857106) (lf 981890277923356688) (lf 8560118010396182773810) (lf 1089973376418857106)) (node (lf 101553901283135817486237712) (lf 864793390553235514) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905641320661) (lf 1004413778584485924) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537361547) (lf 1008895937198424092) (lf 9002677717688710758412) (lf 10537361547)) (node (lf 1531963) (lf 837755300114546716) (lf 7748524327043827548220) (lf 1531963)) (node (lf 990909030104334484) (lf 954876376337989708) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1810621) (lf 1004423674591936554) (lf 1810621) (lf 1810621))) (node (node (lf 6510092321) (lf 102265521045562) (lf 7305712375291212873748) (lf 6510092321)) (node (lf 117111478853765) (lf 864783492532666408) (lf 1044949469739286608) (lf 117111478853765)) (node (lf 51132995575837) (lf 105015708942344) (lf 51132995575837) (lf 51132995575837)) (node (lf 3375389) (lf 990895278490615868) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3490127) (lf 1044957723190165586) (lf 1105927)) (node (lf 837765199679471754) (lf 783718697226534928) (lf 8560181053094384680996) (lf 837765199679471754)) (node (lf 51132458639373) (lf 954868679756480564) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500509225) (lf 801722103908155412) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403094675) (lf 3383707) (lf 1098971775351734280) (lf 10403094675)) (node (lf 64325255864357) (lf 123151745384464) (lf 9002920932959310135346) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 9150485886046581620800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 1098983323445657636) (lf 16577650871) (lf 16577650871))) (node (node (lf 85835946946058649289785356) (lf 92369916395560) (lf 7674674273965792755724) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 927827290380402716) (lf 1044938474623008828) (lf 1548349)) (node (lf 1108007568553951382) (lf 1117012562409111628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056383) (lf 1004418177570586674) (lf 2056383) (lf 2056383))) (node (node (lf 10773132748219717271556) (lf 105564055928896) (lf 846758099712180244) (lf 10773132748219717271556)) (node (lf 113812943986823) (lf 1116985074618302504) (lf 113812943986823) (lf 113812943986823)) (node (lf 778331) (lf 122609505796104) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 945863686705791044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3539287) (lf 1098999268176199772) (lf 1138699)) (node (lf 131403384938639) (lf 954858784151683088) (lf 9003001990056021557284) (lf 131403384938639)) (node (lf 131405532717255) (lf 113257214492724) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 105013293285396) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981059645553156100) (lf 105564055535632) (lf 990895278289027080) (lf 10182981059645553156100)) (node (lf 101717107957927) (lf 119854284357648) (lf 7674728341350577111096) (lf 101717107957927)) (node (lf 1744981) (lf 9150548936441364922432) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 909832139229970470) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414157133615939732) (lf 1008913530592428078) (lf 7453376395475658784780) (lf 8117414157133615939732)) (node (lf 532543) (lf 8265123215508996046876) (lf 8117504248913009967172) (lf 532543)) (node (lf 12691900403601495457864) (lf 8265105231896812109908) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 17249018081) (lf 1004413779926663224) (lf 17249018081) (lf 17249018081))) (node (node (lf 127005338443943) (lf 117658683621452) (lf 936830092259754004) (lf 127005338443943)) (node (lf 44535120453641) (lf 819750793317351470) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345474257) (lf 666609717040283660) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195187) (lf 936857580520210502) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 111057050468426) (lf 1597573)) (node (lf 3825541157) (lf 1008922877850550356) (lf 7748434241857140441124) (lf 3825541157)) (node (lf 1044949476249747652) (lf 864786793483468846) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1990851) (lf 891817738975625228) (lf 1990851) (lf 1990851))) (node (node (lf 10537246859) (lf 3514795) (lf 891794094777597960) (lf 10537246859)) (node (lf 1466419) (lf 963870381587218448) (lf 9002812842170206535722) (lf 1466419)) (node (lf 53331750395977) (lf 100063074943030) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 828752497765449764) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416458901) (lf 136352529055760) (lf 990907372917112840) (lf 12416458901)) (node (lf 11511308769138242388008) (lf 864776894657495068) (lf 1044936275599753272) (lf 11511308769138242388008)) (node (lf 64327135043605) (lf 954873079682203720) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056437) (lf 1004410480452206634) (lf 2056437) (lf 2056437))) (node (node (lf 1237135) (lf 963877534855512118) (lf 7305649324896429572116) (lf 1237135)) (node (lf 680003) (lf 1008898681950601256) (lf 1098987168514900038) (lf 680003)) (node (lf 9224371956933029609626) (lf 81370235961352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 1004411581171810364) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 1044949469739343952) (lf 2483134469)) (node (lf 127554691580068) (lf 123158389456992) (lf 7305793448880598712356) (lf 127554691580068)) (node (lf 981897982089117834) (lf 1008906378532012084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257831) (lf 1044940126306500620) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 3309941) (lf 90165859352584) (lf 44531361882121)) (node (lf 31339638579221) (lf 109956263641104) (lf 7674692309255023198258) (lf 31339638579221)) (node (lf 123159329751240) (lf 963872580610654266) (lf 123159329751240) (lf 123159329751240)) (node (lf 2023543) (lf 945860936114782244) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 1116999920441557020) (lf 7453223273088327909388) (lf 14698111123)) (node (lf 67623924949035) (lf 8043645193033766928412) (lf 7674755365147364638780) (lf 67623924949035)) (node (lf 1098999269653250196) (lf 113257214492748) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007735) (lf 1099000916034355242) (lf 1007735) (lf 1007735))) (node (node (lf 1581217) (lf 900827140743299136) (lf 8560090972305744085012) (lf 1581217)) (node (lf 116561454579844) (lf 864783494948585512) (lf 9003056057440805912656) (lf 116561454579844)) (node (lf 123709890978005) (lf 122608163454984) (lf 123709890978005) (lf 123709890978005)) (node (lf 3522845) (lf 1044957721713770556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 1099000918718709842) (lf 11208351879)) (node (lf 1400973) (lf 92364077334544) (lf 8117477209723059650596) (lf 1400973)) (node (lf 44535523139655) (lf 105560632983604) (lf 44535523139655) (lf 44535523139655)) (node (lf 136904835915977) (lf 1004406080929234964) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161207443) (lf 89620666875920) (lf 1044932977064558600) (lf 14161207443)) (node (lf 64325524299797) (lf 963883575726948368) (lf 9002956961756329164850) (lf 64325524299797)) (node (lf 133605092925651) (lf 981890277923455040) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306077785) (lf 1004396186532397094) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86322065875085) (lf 107214061076526) (lf 7674692288364302270476) (lf 86322065875085)) (node (lf 35738221977629) (lf 1008892084881031196) (lf 9003056046445689634876) (lf 35738221977629)) (node (lf 48934106603593) (lf 8043735292514105196622) (lf 48934106603593) (lf 48934106603593)) (node (lf 1958111) (lf 1044940128856637490) (lf 1958111) (lf 1958111))) (node (node (lf 10773348927598900822020) (lf 109964249628744) (lf 7674728321559367811092) (lf 10773348927598900822020)) (node (lf 8486466157489772093634) (lf 8265096200508301541416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827035) (lf 12818513928) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 122608700555332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597722763) (lf 3277145) (lf 1099005860212703327) (lf 9597722763)) (node (lf 1071961176664227982) (lf 95665028186128) (lf 828753596807315494) (lf 1071961176664227982)) (node (lf 8781650092566125297862) (lf 116555749425204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 1004423673115541524) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295474325) (lf 10939367440) (lf 936856480001851400) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 756690502795198492) (lf 8560172056890246201400) (lf 7010591510958326464662)) (node (lf 48933972369429) (lf 1116998268758130752) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956185273) (lf 945847187588923430) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270359) (lf 1116999921649516590) (lf 7674755338759085572108) (lf 270359)) (node (lf 1581247) (lf 6715398561528040243240) (lf 8117513256112264724548) (lf 1581247)) (node (lf 67626206978123) (lf 8265123247394833252438) (lf 67626206978123) (lf 67626206978123)) (node (lf 3187075) (lf 945857083193573432) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 123158389325900) (lf 8117513229723985657876) (lf 127005875364007)) (node (lf 48933703852101) (lf 1008901980485484590) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153045214564941984) (lf 1004392886252634124) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424565) (lf 108864469663814) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 1044943978019749958) (lf 90117)) (node (lf 8486322021408760414342) (lf 963883580894396494) (lf 9003056024455457079316) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 819750797209681966) (lf 57729259970569) (lf 57729259970569)) (node (lf 942181) (lf 765688908842614796) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3473755) (lf 828739301008310280) (lf 13624270987)) (node (lf 4362461201) (lf 109955995041808) (lf 882796792335859750) (lf 4362461201)) (node (lf 1712209) (lf 136347495825460) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 1098959680724262932) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 116561319460880) (lf 936857579513495560) (lf 5838921751)) (node (lf 1515577) (lf 7822176177757792567324) (lf 9002902921859335503928) (lf 1515577)) (node (lf 46734814781461) (lf 1008916274136842312) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315186360) (lf 1004423674323501094) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 778263) (lf 13086851124) (lf 8117504218126684389388) (lf 778263)) (node (lf 4362575929) (lf 8264925063722461151272) (lf 9003002007648207601732) (lf 4362575929)) (node (lf 121510733439179) (lf 1008926170815397978) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 990893079467360312) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1044957722653294666) (lf 1335435)) (node (lf 57727112224777) (lf 1008923977362178134) (lf 6936804524210208047140) (lf 57727112224777)) (node (lf 50033081294923) (lf 1008901980485681198) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047258149) (lf 936853735249412108) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301739535) (lf 3178857) (lf 1044916484389896200) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 102259682131984) (lf 891806190613872682) (lf 92487031319405306755432466)) (node (lf 62127843418129) (lf 9150548930943806783542) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724918087124272316500) (lf 882795693293994020) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12349341846) (lf 900809546141335580) (lf 1098999263142838280) (lf 12349341846)) (node (lf 136901614297257) (lf 981870486713958428) (lf 7748515319844572790844) (lf 136901614297257)) (node (lf 117112149942421) (lf 9150548940839411433544) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985309) (lf 936842187357421610) (lf 17248985309) (lf 17248985309))) (node (node (lf 8191210140627507527822) (lf 864793393975787578) (lf 8560027921910960783380) (lf 8191210140627507527822)) (node (lf 1613893) (lf 7084387486198430908456) (lf 945866978328461386) (lf 1613893)) (node (lf 53332555816989) (lf 105014500835336) (lf 53332555816989) (lf 53332555816989)) (node (lf 3457297) (lf 1004417078730031164) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 115461539430482) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 85765396856848) (lf 8117450188125295378468) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 954865381221548084) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 1099000914021089292) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3449251) (lf 846767993437601800) (lf 3422724115)) (node (lf 29140480991253) (lf 1008916274136809488) (lf 7305793456577180106802) (lf 29140480991253)) (node (lf 1728595) (lf 9150548933142830039098) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 122606553071652) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 107213658619944) (lf 8560027917512914272268) (lf 1286173)) (node (lf 138001394393267) (lf 7600959364060951412764) (lf 936852082492309564) (lf 138001394393267)) (node (lf 48934106488855) (lf 1117009263874179148) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105591) (lf 882803389875388466) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 954868685058244672) (lf 7748461254658811691028) (lf 352291)) (node (lf 98531217821735768226848834) (lf 9150485872852442087464) (lf 1099005860212703320) (lf 98531217821735768226848834)) (node (lf 15101305045) (lf 108858027065352) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 891820484734795844) (lf 3522847) (lf 3522847)))) (node (node (node (lf 891803995751956615) (lf 3277139) (lf 127550328922200) (lf 891803995751956615)) (node (lf 103365502861452) (lf 1116985074618007568) (lf 9002947946860493013028) (lf 103365502861452)) (node (lf 100949364644900102929432590) (lf 109958679560244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355080093864) (lf 909808494965243924) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 46731190509587) (lf 107214061027344) (lf 101160975794184) (lf 46731190509587)) (node (lf 31339772796967) (lf 116555749425168) (lf 7305757431078695960632) (lf 31339772796967)) (node (lf 133605092909203) (lf 9150512907644345892928) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950943288) (lf 860290894061338662) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506840682637) (lf 900815593925050414) (lf 7453367388276404027404) (lf 121506840682637)) (node (lf 12685107357) (lf 9150512887853136592924) (lf 8560181070686570725444) (lf 12685107357)) (node (lf 53332287332425) (lf 963883577471844430) (lf 53332287332425) (lf 53332287332425)) (node (lf 8658034753) (lf 1004406083345154104) (lf 8658034753) (lf 8658034753))) (node (node (lf 56628540203047) (lf 1008916278633300040) (lf 9002893894868871446548) (lf 56628540203047)) (node (lf 1646665) (lf 963862686750916648) (lf 1646665) (lf 1646665)) (node (lf 70925010313305) (lf 127556167467016) (lf 70925010313305) (lf 70925010313305)) (node (lf 3309867) (lf 1044957722250641476) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 1098987168514957382) (lf 155659)) (node (lf 22542605918217) (lf 1008919579315667022) (lf 747687704002871332) (lf 22542605918217)) (node (lf 57730333745161) (lf 7822257252446690033710) (lf 57730333745161) (lf 57730333745161)) (node (lf 843811) (lf 828739303625916428) (lf 843811) (lf 843811))) (node (node (lf 7453250302387237781643) (lf 3277149) (lf 1044912086343319560) (lf 7453250302387237781643)) (node (lf 7583834153) (lf 119852807651344) (lf 8117504232420335550502) (lf 7583834153)) (node (lf 44535523155985) (lf 7896071254737473241142) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 1004393987374891044) (lf 16577896691) (lf 16577896691))) (node (node (lf 1761431) (lf 119859854393360) (lf 111056580591624) (lf 1761431)) (node (lf 66524816023607) (lf 9150341751067296202780) (lf 8117504242315940200504) (lf 66524816023607)) (node (lf 51133264076821) (lf 7896134315027861192776) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255135803) (lf 1098983323579875366) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319055) (lf 117660831105076) (lf 9002956940865608237068) (lf 1319055)) (node (lf 9445602264933595545760) (lf 837761893560385576) (lf 936857580050448454) (lf 9445602264933595545760)) (node (lf 121510733373595) (lf 122608163479612) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 1098979471933562936) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 945870277333106768) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 1117010368419266646) (lf 9002839860469435924516) (lf 57728185999369)) (node (lf 99740291233317385855918146) (lf 963865985285799982) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1892455) (lf 945832893937762316) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3285391) (lf 801730896981164040) (lf 11745222795)) (node (lf 837769598262853778) (lf 105558217064464) (lf 6936804531906789441586) (lf 837769598262853778)) (node (lf 62128917192721) (lf 7822284280641524072506) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724904574675183108148) (lf 1004411579561197604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6107144219) (lf 954870333855924252) (lf 7674512144379207122956) (lf 6107144219)) (node (lf 16711688377) (lf 837755297698627612) (lf 9002893916859104002108) (lf 16711688377)) (node (lf 134705007206549) (lf 1008916275210747976) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007261) (lf 1004418177033715754) (lf 2007261) (lf 2007261))) (node (node (lf 6509830173) (lf 954870335869190202) (lf 9002776801278559600660) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 837761897184313384) (lf 945870276863344720) (lf 97926681079912863791333380)) (node (lf 53332555767885) (lf 105015306240008) (lf 53332555767885) (lf 53332555767885)) (node (lf 3277077) (lf 103360469073980) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 1004423677276291154) (lf 13221666949)) (node (lf 11745452171) (lf 85767007469584) (lf 7674737337554715590692) (lf 11745452171)) (node (lf 51132727140421) (lf 900825483422728244) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642313) (lf 860278798225293332) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570453523) (lf 3219847) (lf 1044926379994693640) (lf 5570453523)) (node (lf 33538930286613) (lf 116553870311440) (lf 891810588660383794) (lf 33538930286613)) (node (lf 50033618214931) (lf 7896107289032050409536) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 1044940127917113380) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 963877533915988008) (lf 6936777489418304241676) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 8265042150715703230492) (lf 8117513251714218213436) (lf 9224227824150620029082)) (node (lf 135804116066455) (lf 1117010363385823308) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 1004413779524010034) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 981891934036115520) (lf 7305757411287486660628) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 981877083783921704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1008927827197329564) (lf 122609103093768) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260709) (lf 1004413780731969604) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152082650513412) (lf 3408215) (lf 134155384815704) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 864786790262095888) (lf 990882084149723172) (lf 96218744414351)) (node (lf 131405666967751) (lf 123151745384500) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 945860935041040404) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645553156114) (lf 100066497314832) (lf 891816085010481160) (lf 10182981059645553156114)) (node (lf 93696104730989123407855638) (lf 117655261069328) (lf 8560136028093227171896) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 8043744292016778559552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113643749955257345633878072) (lf 1004410480183771174) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730829) (lf 963877534318641198) (lf 8117450174931155845132) (lf 121508719730829)) (node (lf 1581245) (lf 9150539909450900865052) (lf 909834882774548548) (lf 1581245)) (node (lf 103972048137830297584173128) (lf 1008919573745631310) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2105593) (lf 891813887665029176) (lf 2105593) (lf 2105593))) (node (node (lf 88859811120682653817520134) (lf 113262784528460) (lf 9002902902068126203924) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1008898683024703528) (lf 40136939708425) (lf 40136939708425)) (node (lf 106390194929471084095537184) (lf 134148203995144) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244337) (lf 909835989198389318) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1004417079669555274) (lf 1138821)) (node (lf 7046766631) (lf 963886881576763476) (lf 7231925407792333471780) (lf 7046766631)) (node (lf 128107132035269) (lf 7822284274044454305838) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990887) (lf 882810539720867852) (lf 1990887) (lf 1990887))) (node (node (lf 9887580933094851559428) (lf 3440993) (lf 801722100888010760) (lf 9887580933094851559428)) (node (lf 1369155863667130408) (lf 864791188308672528) (lf 1044926379995103270) (lf 1369155863667130408)) (node (lf 62128917192783) (lf 900819988549009462) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 860285396368900132) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 10939662352) (lf 1044949469739221000) (lf 14429642887)) (node (lf 66524279119913) (lf 783712102170083356) (lf 8117513249515194957880) (lf 66524279119913)) (node (lf 64327672045637) (lf 7896161336625625464904) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 1004406082405629994) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 900827140072210486) (lf 6789140490831622602772) (lf 1269903)) (node (lf 565315) (lf 927833887449972776) (lf 9002956972751445442630) (lf 565315)) (node (lf 9224371956933029675210) (lf 105012755791880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 1004410481660166204) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 990906280049344592) (lf 2483101701)) (node (lf 128105521160357) (lf 119859854573658) (lf 846766895805202468) (lf 128105521160357)) (node (lf 99740291233317385788735498) (lf 900819985864507444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 122604942458892) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892968591) (lf 3178869) (lf 891802890870751240) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1008911876090232848) (lf 9002839868166017318962) (lf 8929061901273685835922)) (node (lf 101553901350691461298454544) (lf 900822185156345914) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16443662549) (lf 936853736860024868) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550643867) (lf 1008913529384468508) (lf 6936714439023520940044) (lf 12550643867)) (node (lf 33539064487979) (lf 7379562406379015110684) (lf 891816086218522684) (lf 33539064487979)) (node (lf 1098999269653364884) (lf 963883575726948428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058959936684220) (lf 1044957720505810986) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1319069) (lf 107214866874426) (lf 7674647256766074994708) (lf 1319069)) (node (lf 116561655931074) (lf 7822284270745919422504) (lf 1098992666073038928) (lf 116561655931074)) (node (lf 12839366271999406669900) (lf 101161445556232) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3391773) (lf 1004423675799896124) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 1098993765584617535) (lf 2617319431)) (node (lf 12684976293) (lf 92362466721808) (lf 9002902910864219226148) (lf 12684976293)) (node (lf 12249052440094493458500) (lf 963875879145439284) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 108807456308923179341512744) (lf 1004400583371014164) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 3408255) (lf 882803388063301640) (lf 12013707411)) (node (lf 64325255864341) (lf 7516815376) (lf 936846584934170674) (lf 64325255864341)) (node (lf 102158438020455122562727954) (lf 927847081589702720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 1098968476817285156) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 107213658914856) (lf 828739303156154380) (lf 85837127537679366701088780)) (node (lf 35738222026805) (lf 954848888547278876) (lf 1098981670956761148) (lf 35738222026805)) (node (lf 1108007568553853078) (lf 123152819290188) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023663) (lf 105015306551346) (lf 2023663) (lf 2023663))) (node (node (lf 10773348927599102173218) (lf 107215269527616) (lf 8117414150532183326740) (lf 10773348927599102173218)) (node (lf 127008023060679) (lf 8265069178910537269288) (lf 127008023060679) (lf 127008023060679)) (node (lf 778327) (lf 115461539381256) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 945863680263340100) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885787659) (lf 3178841) (lf 1098999263142862940) (lf 2885787659)) (node (lf 855780147877691534) (lf 963865983540641808) (lf 9003056033251550101540) (lf 855780147877691534)) (node (lf 113813078204559) (lf 963886874261880884) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 81370236518420) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 107215269134352) (lf 1044938474622779400) (lf 10537312403)) (node (lf 135802102669491) (lf 123152819290128) (lf 7748515317645549535288) (lf 135802102669491)) (node (lf 51133264076883) (lf 981890279399964736) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283625) (lf 1004413778718703654) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8117414157133615939724) (lf 95668451278894) (lf 891789697939456012) (lf 8117414157133615939724)) (node (lf 516155) (lf 9150566931048665137180) (lf 8560226106682844512324) (lf 516155)) (node (lf 12691900407449987498056) (lf 8265123246295321624660) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17249018049) (lf 936853738202202168) (lf 17249018049) (lf 17249018049))) (node (node (lf 100616656707719) (lf 117660831105100) (lf 8117504222524730900500) (lf 100616656707719)) (node (lf 57730333745223) (lf 837765192095268910) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709890896033) (lf 1004384090159480844) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227955) (lf 1004417079401119814) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 122609103208522) (lf 1138823)) (node (lf 2751766537) (lf 116561319690324) (lf 801730899531415588) (lf 2751766537)) (node (lf 127556839325892) (lf 9150449847353957941294) (lf 127556839325892) (lf 127556839325892)) (node (lf 1990819) (lf 891789698409218060) (lf 1990819) (lf 1990819))) (node (node (lf 10537246853) (lf 3539297) (lf 909808493555515400) (lf 10537246853)) (node (lf 32439284441139) (lf 100063074762768) (lf 7674674290458467172394) (lf 32439284441139)) (node (lf 62127843418185) (lf 1116992771199696950) (lf 62127843418185) (lf 62127843418185)) (node (lf 16309182643) (lf 860290893927120932) (lf 16309182643) (lf 16309182643))) (node (node (lf 101165808402580) (lf 783715955829489692) (lf 1098993765584617480) (lf 101165808402580)) (node (lf 106115288719529) (lf 900805692213329948) (lf 1098979471933505592) (lf 106115288719529)) (node (lf 121510330785989) (lf 9150539933640156676168) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846332125) (lf 891817740988891178) (lf 16846332125) (lf 16846332125))) (node (node (lf 1564823) (lf 1008913531129298998) (lf 7674584206371291693076) (lf 1564823)) (node (lf 1614019) (lf 92366493351976) (lf 9003056051943247773766) (lf 1614019)) (node (lf 9224371956382669815962) (lf 122605478772744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 909830485197799484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 1044957723055947856) (lf 4630618117)) (node (lf 127555698237606) (lf 1117015865977405536) (lf 7453367401470543560740) (lf 127555698237606)) (node (lf 113263322349706) (lf 100063074762804) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040911047) (lf 1044912086343999500) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957261) (lf 3342709) (lf 990882084149297160) (lf 5435957261)) (node (lf 64325255864371) (lf 927851479636181008) (lf 846774592386596914) (lf 64325255864371)) (node (lf 14027440328) (lf 1008908577555447866) (lf 14027440328) (lf 14027440328)) (node (lf 8121147479) (lf 945846088077295652) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 783718705078321192) (lf 7674584201973245181964) (lf 12550627467)) (node (lf 67623924883483) (lf 8265006121918684200988) (lf 7748542341442337062972) (lf 67623924883483)) (node (lf 1761367) (lf 963886874261880908) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 860288695843356722) (lf 1007727) (lf 1007727))) (node (node (lf 1843361) (lf 105564055633984) (lf 9002812830075578630164) (lf 1843361)) (node (lf 1630279) (lf 9150449844055423057960) (lf 990907372917162066) (lf 1630279)) (node (lf 15101305051) (lf 107764957872136) (lf 15101305051) (lf 15101305051)) (node (lf 3359007) (lf 1098983325056270396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 120959097602136) (lf 13355835527)) (node (lf 12684927117) (lf 954855485616750608) (lf 9002920925262728740900) (lf 12684927117)) (node (lf 61028197556295) (lf 1116998268757737524) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835915945) (lf 882810540257738772) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013756563) (lf 107212852920336) (lf 1098976173398310920) (lf 12013756563)) (node (lf 64324987297813) (lf 1008919572671741968) (lf 1098976173398622258) (lf 64324987297813)) (node (lf 133605361361107) (lf 1008911876090331200) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077753) (lf 860285396503117862) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230805) (lf 819750800632234030) (lf 7748479264659274694668) (lf 121506572230805)) (node (lf 1423171021246464028) (lf 85769423781916) (lf 7453376426261984362564) (lf 1423171021246464028)) (node (lf 66526426882133) (lf 8265096221399022469198) (lf 66526426882133) (lf 66526426882133)) (node (lf 1958079) (lf 1044957721042681906) (lf 1958079) (lf 1958079))) (node (node (lf 11342749829) (lf 927851487487967304) (lf 7748515297854340235284) (lf 11342749829)) (node (lf 7896134315035445444742) (lf 954855487496159272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827031) (lf 6376062984) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 990899676537126980) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10403029131) (lf 3293529) (lf 1099005867393450088) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 1116988373152940048) (lf 8560118003799113007142) (lf 8781505959233624260750)) (node (lf 8191291231262545068174) (lf 1008923970718318644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407076245678) (lf 1044940126843371540) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295408773) (lf 13086851088) (lf 945863679390810120) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 6862945485923151052828) (lf 9002893914660080746552) (lf 9076653869361651925158)) (node (lf 51132995625029) (lf 927851479636213832) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284712) (lf 1004418176765280294) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270351) (lf 107214597963828) (lf 7748542315054057996300) (lf 270351)) (node (lf 1564859) (lf 7084333443002902364200) (lf 9002956971651933814852) (lf 1564859)) (node (lf 51133398212635) (lf 981902374027870294) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 105015709204536) (lf 3195139) (lf 3195139))) (node (node (lf 127005875298439) (lf 10939662412) (lf 9002956945263654748180) (lf 127005875298439)) (node (lf 57729796874309) (lf 95665028235310) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005126304) (lf 860278797688422412) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359031) (lf 108858027212870) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 1044943972181205062) (lf 155653)) (node (lf 8486322024707295297670) (lf 963883583041880142) (lf 6789149506826970382372) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 7084387489496965791790) (lf 57730333810761) (lf 57730333810761)) (node (lf 876647) (lf 801717705861644300) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 3539291) (lf 882782497342062600) (lf 11476885643)) (node (lf 7583834159) (lf 5100699664) (lf 8560172046994641551398) (lf 7583834159)) (node (lf 44535523156041) (lf 7379562420672666271798) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679251) (lf 1099000914557960212) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237139) (lf 117658683621392) (lf 108857557303304) (lf 1237139)) (node (lf 35737953558581) (lf 8043537106642709839900) (lf 909828285704781880) (lf 35737953558581)) (node (lf 64327135158293) (lf 109958679593032) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410180968632) (lf 1044940128051331110) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 86441664369572614215221262) (lf 113262784528436) (lf 8560226075896518934540) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 783718701655769128) (lf 9003056050843736145988) (lf 96718788228421268288241696)) (node (lf 138003542139091) (lf 9150593986731289870426) (lf 138003542139091) (lf 138003542139091)) (node (lf 3318163) (lf 1044940129259290680) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1098989372571549770) (lf 1597579)) (node (lf 3825541129) (lf 117658683834454) (lf 7674674287159932289060) (lf 3825541129)) (node (lf 58829174317131) (lf 95665028431918) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852564549) (lf 936825694683004940) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301723147) (lf 3211625) (lf 1098959680723648520) (lf 5301723147)) (node (lf 133603213631667) (lf 954865381221548048) (lf 8117504234619358806058) (lf 133603213631667)) (node (lf 62128917192777) (lf 9150593966940080570422) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724918087124272316468) (lf 1004410480049553444) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12349341844) (lf 900827138327379996) (lf 1099005860212703240) (lf 12349341844)) (node (lf 16711622839) (lf 1008892084880834588) (lf 882808886963765308) (lf 16711622839)) (node (lf 134704470319253) (lf 8265123239698251857992) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248985277) (lf 1004417077522071594) (lf 17248985277) (lf 17248985277))) (node (node (lf 1318945) (lf 878307492936286266) (lf 9002749779680795328532) (lf 1318945)) (node (lf 46734412161093) (lf 7379535391378320605224) (lf 9002956974950468698186) (lf 46734412161093)) (node (lf 51133398294605) (lf 122606686879752) (lf 51133398294605) (lf 51133398294605)) (node (lf 3391763) (lf 945859282216828988) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 115455096979538) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 837755296490422288) (lf 8560172045895129923620) (lf 10994736874783047434250)) (node (lf 51132458688581) (lf 963872580610506804) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076870068535266164902) (lf 860277698713649172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5570207763) (lf 3506553) (lf 882796790993436680) (lf 5570207763)) (node (lf 64324987412517) (lf 109958679560208) (lf 7748515314347014651954) (lf 64324987412517)) (node (lf 50033618231379) (lf 900825483691229248) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 990896932388569124) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025421) (lf 927833893154439208) (lf 9002749775282748817420) (lf 33537051025421)) (node (lf 102816351084699) (lf 7822320292945868685340) (lf 8117504244514963456060) (lf 102816351084699)) (node (lf 103367511432038939215151126) (lf 981902372551442508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105583) (lf 1004410480989077554) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 954870336271843392) (lf 828743701202665492) (lf 417827)) (node (lf 98530627489893313900199942) (lf 927833887450169384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890928797) (lf 122608834625544) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178789) (lf 1004411581708681284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3293523) (lf 127558314950744) (lf 9740061023700435124228)) (node (lf 1433647) (lf 95661001654288) (lf 945846087607533604) (lf 1433647)) (node (lf 114912858300615) (lf 116553870311476) (lf 114912858300615) (lf 114912858300615)) (node (lf 128108541313192) (lf 1004413777510744084) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46732801187861) (lf 10939170832) (lf 1044936275599491080) (lf 46732801187861)) (node (lf 30239992635415) (lf 1117009263874179088) (lf 7674692312553558081592) (lf 30239992635415)) (node (lf 133605361344659) (lf 7896161332227578953792) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950812216) (lf 1004406082137194534) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914386137229) (lf 900827139535339566) (lf 7674728317161321299980) (lf 103914386137229)) (node (lf 1548475) (lf 7896161312436369653788) (lf 9002902928456405270596) (lf 1548475)) (node (lf 66526963769429) (lf 9150548944137946316878) (lf 66526963769429) (lf 66526963769429)) (node (lf 8657969249) (lf 882810542673657912) (lf 8657969249) (lf 8657969249))) (node (node (lf 88858040197222780681601030) (lf 1008916280780783688) (lf 7453376399873705295892) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 9150548923247225389096) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332555800609) (lf 127550328922120) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326251) (lf 1098986074036666436) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 1099000917913403462) (lf 286739)) (node (lf 57727112241189) (lf 113260637323342) (lf 8560036937906308562980) (lf 57727112241189)) (node (lf 114912455614661) (lf 837765195719196718) (lf 114912455614661) (lf 114912455614661)) (node (lf 942187) (lf 860290892316508172) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3318163) (lf 738671705165299720) (lf 1155085)) (node (lf 7583637521) (lf 123151745187856) (lf 8560226090190170095654) (lf 7583637521)) (node (lf 53331750412361) (lf 8265006136212335362102) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 860280998322323492) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 123156241842192) (lf 1098989367538040840) (lf 12282159251)) (node (lf 66524279136297) (lf 783712100559470620) (lf 8560226100085774745656) (lf 66524279136297)) (node (lf 64327403610181) (lf 8265069196502723313736) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056435) (lf 1098969576328912934) (lf 2056435) (lf 2056435))) (node (node (lf 1564833) (lf 123158389325876) (lf 990868890010189836) (lf 1564833)) (node (lf 1153027620231151776) (lf 864783491727261736) (lf 8560226107782356140102) (lf 1153027620231151776)) (node (lf 138003407855819) (lf 122608700391487) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 1099000916973879352) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1004418179583852624) (lf 1089541)) (node (lf 101716168335525) (lf 1008926174237950042) (lf 7231970443788607258660) (lf 101716168335525)) (node (lf 99739700883462732043010058) (lf 1008901981559586862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274567) (lf 1004418175020449804) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892706443) (lf 3441009) (lf 828752495148040200) (lf 13892706443)) (node (lf 1089973376620322978) (lf 954868679756480528) (lf 7674674294856513683506) (lf 1089973376620322978)) (node (lf 101553901350691461298487368) (lf 8043645209526441345082) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13724918087123332661300) (lf 909832139095752740) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 7748299120674179547148) (lf 6107389979)) (node (lf 16711622825) (lf 8043618171436002656284) (lf 7453376421863937851452) (lf 16711622825)) (node (lf 134704470204565) (lf 9150593976835685220424) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007229) (lf 105014769680426) (lf 2007229) (lf 2007229))) (node (node (lf 4362346513) (lf 963877535123947578) (lf 6789203541226405904404) (lf 4362346513)) (node (lf 97926681115941660810297348) (lf 9150422822457658785832) (lf 8117513262709334491216) (lf 97926681115941660810297348)) (node (lf 53332555767837) (lf 97862910623752) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293461) (lf 122608163684412) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 1044950575089516626) (lf 13221798021)) (node (lf 12550758539) (lf 954848888546885648) (lf 7748524313849688014884) (lf 12550758539)) (node (lf 44535388872717) (lf 105558217064500) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 860280997248581652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 1098969576328445960) (lf 82814444134824463330082835)) (node (lf 64325524332597) (lf 117653516156944) (lf 9002902918560800620594) (lf 64325524332597)) (node (lf 102158438020456222141603906) (lf 8265042170506912530496) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 1044925280483532836) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 1008898686447255592) (lf 9002812825677532119052) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 900805694897848348) (lf 9002956967253887303740) (lf 9224227824150619963546)) (node (lf 1108007568553951430) (lf 1008926169741606988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056431) (lf 936853737799548978) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 1008911880586788928) (lf 7674692292762348781588) (lf 1466531)) (node (lf 118211393167559) (lf 1008898681950797864) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826911) (lf 114362027737096) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 936856481008582724) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083120300038) (lf 3424599) (lf 1044956066809110620) (lf 9740205152083120300038)) (node (lf 131403384971431) (lf 900815587817930768) (lf 1044925280483475492) (lf 131403384971431)) (node (lf 114912858267791) (lf 7516815412) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 945837291984273428) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981059645083369476) (lf 107214597963792) (lf 936852081955274760) (lf 10182981059645083369476)) (node (lf 93696104730989123407757334) (lf 1117010363385823248) (lf 9002857885863061717048) (lf 93696104730989123407757334)) (node (lf 8929206032956583854226) (lf 8265105220901695832128) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554793) (lf 891817740720455718) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6936696433977169445004) (lf 981891932828155950) (lf 8560172032700990390284) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 8043744272225569259548) (lf 8117477227315245695044) (lf 12953559197)) (node (lf 12691792317210438565960) (lf 9150593980134220103758) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105569) (lf 1004411580903374904) (lf 2105569) (lf 2105569))) (node (node (lf 100617059377319) (lf 116553870311459) (lf 7748542319452104507412) (lf 100617059377319)) (node (lf 48933703852103) (lf 9150593959243499175976) (lf 48933703852103) (lf 48933703852103)) (node (lf 106390194929471084095471648) (lf 134155384815624) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326257) (lf 1004413780866187334) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1004418179181199434) (lf 1204357)) (node (lf 31338833174537) (lf 981901280086278228) (lf 7305712384087305895972) (lf 31338833174537)) (node (lf 1044949476249747652) (lf 7896071250339426730030) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892547) (lf 882782499154460684) (lf 1892547) (lf 1892547))) (node (node (lf 9887797105876965343236) (lf 3473761) (lf 846758097832804360) (lf 9887797105876965343236)) (node (lf 1369155862459121680) (lf 900819985864507408) (lf 1098969576328855590) (lf 1369155862459121680)) (node (lf 53331750412305) (lf 9150485880549023481910) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 1004400584444756004) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 7516741648) (lf 1098992666072973320) (lf 14429905047)) (node (lf 66524816023593) (lf 783712104586002460) (lf 9002956965054864048184) (lf 66524816023593)) (node (lf 51132995510293) (lf 8043735289215570313288) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 882810541734133802) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 107214598144054) (lf 6936714443421567451156) (lf 1564827)) (node (lf 581699) (lf 963862685005807656) (lf 990900775847395398) (lf 581699)) (node (lf 8191345281055680184474) (lf 76972189384712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326217) (lf 891817742196850748) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 990906273606893648) (lf 4630585349)) (node (lf 101166412513444) (lf 1117012567442522202) (lf 8117414159328276348964) (lf 101166412513444)) (node (lf 120410416439435) (lf 100060658843700) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577798375) (lf 990868890211549196) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973581) (lf 3195253) (lf 909817289648668680) (lf 1140973581)) (node (lf 33538930286643) (lf 105560632983568) (lf 7231970451485188653106) (lf 33538930286643)) (node (lf 123709085573321) (lf 900822187572265018) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712114389) (lf 936838888822538276) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698127515) (lf 89620667564060) (lf 7231862344203410636812) (lf 14698127515)) (node (lf 33539064487963) (lf 864776895462899740) (lf 8560181066288524214332) (lf 33539064487963)) (node (lf 1098995421161226388) (lf 981897974504865868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056891) (lf 1098983323848310826) (lf 1056891) (lf 1056891))) (node (node (lf 12953329821) (lf 1116999922454822970) (lf 7748434233061047418900) (lf 12953329821)) (node (lf 954873085387358340) (lf 7896071247040891846696) (lf 8560280156475442823248) (lf 954873085387358340)) (node (lf 105180088500219139439820828) (lf 105015977410568) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3440925) (lf 1044940129527726140) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 1098993770618060882) (lf 4764803079)) (node (lf 1400997) (lf 864783491727163408) (lf 7748542328248197529636) (lf 1400997)) (node (lf 100344237589254090412032012) (lf 981890277923356724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751456828358694338600) (lf 860288693830090772) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161191059) (lf 3506559) (lf 891810587452260360) (lf 14161191059)) (node (lf 33538661720085) (lf 136347495530512) (lf 8117504239017405317170) (lf 33538661720085)) (node (lf 102158438020456222074355730) (lf 954868679756578880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621122665) (lf 1099000915631702052) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736280084) (lf 1116999921246863400) (lf 8117396131735627300876) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 963856087936237596) (lf 8560280145480326545468) (lf 35738222026781)) (node (lf 9076798001593970114710) (lf 1117015860944044108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 990896933328093234) (lf 2023647) (lf 2023647))) (node (node (lf 10773348921001831055364) (lf 1116998271643877440) (lf 9002857866071852417044) (lf 10773348921001831055364)) (node (lf 118210990497927) (lf 927833889731887144) (lf 118210990497927) (lf 118210990497927)) (node (lf 778319) (lf 115455096930312) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 1004418178778546244) (lf 3227943) (lf 3227943)))) (node (node (node (lf 5033271307) (lf 3211609) (lf 1099000919389798492) (lf 5033271307)) (node (lf 1071961176664260774) (lf 981880382318559248) (lf 7674647266661679644710) (lf 1071961176664260774)) (node (lf 131405532717199) (lf 981901273039798324) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 122605479329812) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 109962102112272) (lf 1098981670956531720) (lf 14295408787)) (node (lf 135802102669479) (lf 1117015860944044048) (lf 882806687940509752) (lf 135802102669479)) (node (lf 48933972369477) (lf 1008911877164236864) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956283577) (lf 936853736994242598) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117414155484147122316) (lf 107214061568046) (lf 8560181039900245147660) (lf 8117414155484147122316)) (node (lf 516151) (lf 1116978477548830748) (lf 9002947964452679057476) (lf 516151)) (node (lf 1794139) (lf 9150566961834990714964) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 936849883938816056) (lf 17248821441) (lf 17248821441))) (node (node (lf 127005875314855) (lf 119859854393420) (lf 9002947938064399990804) (lf 127005875314855)) (node (lf 48933166964745) (lf 864786790262145070) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214564942032) (lf 860277698176778252) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326259) (lf 945864786217418822) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 990902975072010314) (lf 1204359)) (node (lf 7046766629) (lf 1117009268907638868) (lf 8117369123332002562084) (lf 7046766629)) (node (lf 127557309112518) (lf 900815590502498350) (lf 127557309112518) (lf 127557309112518)) (node (lf 133056343589026) (lf 1004411577950584844) (lf 133056343589026) (lf 133056343589026))) (node (node (lf 85771370446980) (lf 3162467) (lf 936830091722391560) (lf 85771370446980)) (node (lf 32439284424723) (lf 1116992771199516688) (lf 828755795830571050) (lf 32439284424723)) (node (lf 44535388905489) (lf 9150539923744552026166) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 846766896274964516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10738647188) (lf 107212853116956) (lf 120952453791752) (lf 10738647188)) (node (lf 12953526455) (lf 85767007666204) (lf 7305793462074738245692) (lf 12953526455)) (node (lf 134705007206611) (lf 8043744296414825070664) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056413) (lf 1004411579963850794) (lf 2056413) (lf 2056413))) (node (node (lf 1826967) (lf 100066497790006) (lf 7748371182666264117268) (lf 1826967)) (node (lf 1630403) (lf 7084369471799921393704) (lf 936859779073704010) (lf 1630403)) (node (lf 1810525) (lf 105014366601224) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 1004413780195098684) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 1098992671106433104) (lf 2483200005)) (node (lf 127555698237604) (lf 136352529055856) (lf 7674728330355460833316) (lf 127555698237604)) (node (lf 119860392116362) (lf 864793387331960884) (lf 119860392116362) (lf 119860392116362)) (node (lf 16040911015) (lf 1044957718492545036) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957257) (lf 3252619) (lf 1044925280483049480) (lf 5435957257)) (node (lf 33538661834789) (lf 954873077803057168) (lf 8117414167024857743410) (lf 33538661834789)) (node (lf 15034097870) (lf 102262098198586) (lf 15034097870) (lf 15034097870)) (node (lf 8121147447) (lf 1004418176631062564) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 107213658423336) (lf 7748371178268217606156) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 864776897878818844) (lf 909830484728037436) (lf 94902964506261946789871642)) (node (lf 48934106587207) (lf 981901273039798348) (lf 48934106587207) (lf 48934106587207)) (node (lf 974959) (lf 846774592856358962) (lf 974959) (lf 974959))) (node (node (lf 15101075617) (lf 107215269232704) (lf 6936804515414115024916) (lf 15101075617)) (node (lf 47834058006599) (lf 900812289551695912) (lf 1098993765584666706) (lf 47834058006599)) (node (lf 123709890977949) (lf 107758515421192) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408159) (lf 1098981670956818492) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 120952655151192) (lf 11208417415)) (node (lf 1548453) (lf 963862685005709328) (lf 936838888352776228) (lf 1548453)) (node (lf 43435743043599) (lf 109956263641140) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108608430249) (lf 882786897200971796) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161240211) (lf 92369915805712) (lf 882806686598234120) (lf 14161240211)) (node (lf 93089501971846011145191444) (lf 113257214492688) (lf 9003001997752602951730) (lf 93089501971846011145191444)) (node (lf 120410819158163) (lf 105560633081920) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528305946681) (lf 1004400584578973734) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572230797) (lf 837765199141748782) (lf 846753701665669132) (lf 121506572230797)) (node (lf 1423172670715232284) (lf 1116978477548535836) (lf 7674737355146901635140) (lf 1423172670715232284)) (node (lf 53332287348809) (lf 9150539936938691559502) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445859000902036996286) (lf 1098983324385181746) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 92370051022980) (lf 954873085252239432) (lf 882786896731209748) (lf 92370051022980)) (node (lf 8486430125394151096454) (lf 9150539916047970631720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1827023) (lf 14965997576) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 1004423676336767044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11476770955) (lf 3342681) (lf 666609712007053320) (lf 11476770955)) (node (lf 4362461225) (lf 100059182432272) (lf 7674692302657953431590) (lf 4362461225)) (node (lf 8781650092566125297806) (lf 117655261069364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211049) (lf 1044916484390510612) (lf 7584211049) (lf 7584211049))) (node (node (lf 954848892909928580) (lf 113260637044752) (lf 107758045659144) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 7084306414808068325404) (lf 7674737348549831868472) (lf 9076653869361651925142)) (node (lf 64327672045651) (lf 954873077803089992) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812360888) (lf 105014501244966) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 221207) (lf 107214866432052) (lf 909804096448970764) (lf 221207)) (node (lf 1564855) (lf 7379481348182792060968) (lf 990899676335767620) (lf 1564855)) (node (lf 104575551798932480008470554) (lf 9150566962934502342742) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3219847) (lf 101161445818424) (lf 3219847) (lf 3219847))) (node (node (lf 6715398561535624495238) (lf 13087146060) (lf 990873288056700948) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 6863008546213539004462) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214564843680) (lf 747674510333100044) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408183) (lf 122608834773062) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 1044957722384859206) (lf 90119)) (node (lf 1384489) (lf 981897979403911246) (lf 6936723459416915230756) (lf 1384489)) (node (lf 48933703852041) (lf 7379535394676855488558) (lf 48933703852041) (lf 48933703852041)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183))) (node (node (lf 13624369291) (lf 3178845) (lf 76971719622664) (lf 13624369291)) (node (lf 7583686673) (lf 113254932578320) (lf 7674737338654227218470) (lf 7583686673)) (node (lf 53331750412365) (lf 864791189114060854) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 860278799299035172) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237127) (lf 117660831105040) (lf 1044943972181000200) (lf 1237127)) (node (lf 31339772813353) (lf 8264898035527627112476) (lf 7748569360841078079544) (lf 31339772813353)) (node (lf 51133264076869) (lf 1117002666804346952) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 1044926379995160614) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 116553870237748) (lf 9002947933666353479692) (lf 1319067)) (node (lf 869299194305118368) (lf 9150368779262130241576) (lf 909835982286176326) (lf 869299194305118368)) (node (lf 121510733439131) (lf 105013293342740) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326211) (lf 1044936275599810616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3293509) (lf 1098989367538212938) (lf 1335443)) (node (lf 7046897705) (lf 117660831318102) (lf 828752497295687716) (lf 7046897705)) (node (lf 58829979639883) (lf 954858786031042606) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852564517) (lf 1004417075508805644) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301723143) (lf 3309929) (lf 747687700647411720) (lf 5301723143)) (node (lf 133602945163411) (lf 102262098051088) (lf 9002947950159027896362) (lf 133602945163411)) (node (lf 53331750363153) (lf 7379562422871689527354) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724918087124272185396) (lf 891817740586237988) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1269787) (lf 107212853313564) (lf 6051198665889813790732) (lf 1269787)) (node (lf 12953526441) (lf 85769423585308) (lf 8117450201319434911804) (lf 12953526441)) (node (lf 134705007206597) (lf 981894677446475848) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105565) (lf 945860936517435434) (lf 2105565) (lf 2105565))) (node (node (lf 2214830097) (lf 900827140340645946) (lf 8560036929110215540756) (lf 2214830097)) (node (lf 97926681115943860034904130) (lf 7822257249148155150376) (lf 990902974870650954) (lf 97926681115943860034904130)) (node (lf 51133398294557) (lf 105014769303560) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178773) (lf 1004418178241675324) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 122609640079442) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 864776894657298448) (lf 9002893903664964468772) (lf 10994736881380117200906)) (node (lf 42336231399437) (lf 1008908577555300404) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 738671709124853780) (lf 1908841) (lf 1908841))) (node (node (lf 5570224147) (lf 3539321) (lf 936839987327189000) (lf 5570224147)) (node (lf 64324987412501) (lf 1117002666804314128) (lf 882803389405626418) (lf 64324987412501)) (node (lf 47834460741651) (lf 7600959383852160712768) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130743) (lf 990882084351082532) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129505521677) (lf 927848736896958504) (lf 7674593209172499939340) (lf 51129505521677)) (node (lf 7010609527555859234970) (lf 7896107269240841109532) (lf 8560226102284798001212) (lf 7010609527555859234970)) (node (lf 103367511432038939215052822) (lf 1008923970718318668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105567) (lf 891817741525762098) (lf 2105567) (lf 2105567))) (node (node (lf 1351843) (lf 963875884313002048) (lf 9002839851673342902292) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 954855485617045544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101304989) (lf 111063492804616) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 909834889686761540) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 3342675) (lf 134153237332056) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 819750793317302288) (lf 8117513238520078680100) (lf 3154468903)) (node (lf 131405666967755) (lf 117653516156980) (lf 131405666967755) (lf 131405666967755)) (node (lf 136355079848104) (lf 936853735786283028) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 10182836931262867980292) (lf 4496719888) (lf 1098979471933243400) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 981902372551442448) (lf 7748479288848530505784) (lf 65424633258023)) (node (lf 8929206034056162730178) (lf 954868681635692608) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643491687329514818043960) (lf 882810541465698342) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506572181645) (lf 107214061273134) (lf 7748515293456293724172) (lf 121506572181645)) (node (lf 12685107357) (lf 8043735265026314502172) (lf 7674755369545411149892) (lf 12685107357)) (node (lf 66526426865737) (lf 8265123242996786741326) (lf 66526426865737) (lf 66526426865737)) (node (lf 8657969217) (lf 882806688410271800) (lf 8657969217) (lf 8657969217))) (node (node (lf 88859811120685952419553314) (lf 109964249923656) (lf 891794095985967124) (lf 88859811120685952419553314)) (node (lf 48933166964805) (lf 8265123222106065813544) (lf 48933166964805) (lf 48933166964805)) (node (lf 106390194929471084095537232) (lf 127558314950664) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3359023) (lf 1098986069003329604) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 936859785985917002) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 113262784806990) (lf 6789203550022498926628) (lf 3825541159)) (node (lf 128106595147973) (lf 7379562416274619760686) (lf 128106595147973) (lf 128106595147973)) (node (lf 876579) (lf 846753702135431180) (lf 876579) (lf 876579))) (node (node (lf 15944059559947) (lf 3375457) (lf 747678904554258440) (lf 15944059559947)) (node (lf 7583834129) (lf 7516618768) (lf 9002947947960004640806) (lf 7583834129)) (node (lf 62127843434569) (lf 864791191529979958) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 765702102982148132) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 123158389325840) (lf 114355115524104) (lf 14429642899)) (node (lf 35737953542185) (lf 6862972507520915324956) (lf 9002947957855609290808) (lf 35737953542185)) (node (lf 48933972254741) (lf 927851481917931592) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 1099000915765919782) (lf 2056411) (lf 2056411))) (node (node (lf 1826977) (lf 13087146036) (lf 1098955282677694476) (lf 1826977)) (node (lf 1153027620231119008) (lf 900812289283096616) (lf 9002947965552190685254) (lf 1153027620231119008)) (node (lf 120410684874907) (lf 107764958093380) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 882810542942093372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3227975) (lf 114355585351760) (lf 872488965)) (node (lf 128104447402149) (lf 1008926176385433690) (lf 7453331372673524531236) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 1116988373153480750) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 105012756414476) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3457393) (lf 846766893925957640) (lf 11745222791)) (node (lf 1089971177395601554) (lf 963875879145439248) (lf 828760193877082162) (lf 1089971177395601554)) (node (lf 101553310987325458780586000) (lf 8265006138411358617658) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712114419) (lf 909817291058266148) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361555) (lf 981891931620196380) (lf 666609716570521612) (lf 10537361555)) (node (lf 1116998273120780456) (lf 8264979100320919928860) (lf 7674737350748855124028) (lf 1116998273120780456)) (node (lf 1098999269653364932) (lf 1117002666804641864) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443482301) (lf 122606955724842) (lf 16443482301) (lf 16443482301))) (node (node (lf 6509830161) (lf 1008913531397734458) (lf 6936777493816350752788) (lf 6509830161)) (node (lf 97926681115943859833552900) (lf 7379562412976084877352) (lf 990906273405534288) (lf 97926681115943859833552900)) (node (lf 53332555702301) (lf 122607492284424) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326229) (lf 990896933999181884) (lf 3326229) (lf 3326229)))) (node (node (node (lf 882795696851353733) (lf 3457359) (lf 1044950569250971730) (lf 882795696851353733)) (node (lf 102816082649227) (lf 85769423388688) (lf 891802892078989348) (lf 102816082649227)) (node (lf 51132727140365) (lf 927847081589604404) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129453998121) (lf 1004396185324437524) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10134659219) (lf 3359103) (lf 93464394285064) (lf 10134659219)) (node (lf 31339638464533) (lf 119852807847952) (lf 7674755359649806499890) (lf 31339638464533)) (node (lf 102157552558725185994768402) (lf 900825486107148352) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 1044957720103157796) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 1008913530189774888) (lf 7231952416195958210572) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 9150485866255372320796) (lf 990895278289256508) (lf 9224227823600260169882)) (node (lf 999917328870719638) (lf 119854284357708) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056415) (lf 945860937054306354) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 7748479269057321205780) (lf 1351717)) (node (lf 127007486189767) (lf 92366493548584) (lf 127007486189767) (lf 127007486189767)) (node (lf 794719) (lf 114355585286152) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 1004417079266902084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083120300036) (lf 3490135) (lf 1044957723861254236) (lf 9740205152083120300036)) (node (lf 131403384971407) (lf 95662612267024) (lf 1098968476817227812) (lf 131403384971407)) (node (lf 131405666967695) (lf 1008919572671742004) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 1004418175557320724) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840616371454885892) (lf 102265520603152) (lf 103359999082504) (lf 83418980840616371454885892)) (node (lf 93696104730988573316399126) (lf 1008926169741606928) (lf 7305793459875714990136) (lf 93696104730988573316399126)) (node (lf 8929206034056095482002) (lf 963875880890449984) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 1004411579695415334) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117288054694580748428) (lf 1008901984982138926) (lf 9002893890470824935436) (lf 8117288054694580748428)) (node (lf 1548445) (lf 8265105201110486532124) (lf 936856480538820676) (lf 1548445)) (node (lf 12691900407449987498068) (lf 8043744303011894837332) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2105537) (lf 909828286174543928) (lf 2105537) (lf 2105537))) (node (node (lf 96218610196615) (lf 116561319460940) (lf 9002920916466635718676) (lf 96218610196615)) (node (lf 57729796874311) (lf 1116985074618597416) (lf 57729796874311) (lf 57729796874311)) (node (lf 106390194929471083827036192) (lf 860268902083624972) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3162419) (lf 936857586962661446) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 111063492919370) (lf 1335429)) (node (lf 57727112241161) (lf 1008922875703066708) (lf 7674647265562168016932) (lf 57727112241161)) (node (lf 114362699792580) (lf 8265006131814288850990) (lf 114362699792580) (lf 114362699792580)) (node (lf 1892515) (lf 1004410478438940684) (lf 1892515) (lf 1892515))) (node (node (lf 9887797112474035109892) (lf 3490145) (lf 882786895388639240) (lf 9887797112474035109892)) (node (lf 1369155863667081232) (lf 100060658843664) (lf 7674647268860702900266) (lf 1369155863667081232)) (node (lf 62127843434513) (lf 1008906378532192310) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 860288694903832612) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416376981) (lf 13087146000) (lf 115454627168264) (lf 12416376981)) (node (lf 94300641436780481776877608) (lf 837755296490618908) (lf 990893079266000952) (lf 94300641436780481776877608)) (node (lf 64327672045589) (lf 8265096218100487585864) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 882798991828877354) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826971) (lf 954870335600754742) (lf 7231862348601457147924) (lf 1826971)) (node (lf 614467) (lf 981877083783725096) (lf 1044943972181147718) (lf 614467)) (node (lf 9224371956933029675162) (lf 122604941836296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 891816086688284732) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1004423677142073424) (lf 1409392645)) (node (lf 1044936279962468516) (lf 123156241973344) (lf 9002857874867945439268) (lf 1044936279962468516)) (node (lf 119860593516738) (lf 954863182198259764) (lf 119860593516738) (lf 119860593516738)) (node (lf 15638257863) (lf 1004423672578670604) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140957193) (lf 3277173) (lf 936838887815544840) (lf 1140957193)) (node (lf 31339638579237) (lf 1116998268757737488) (lf 7453331380370105925682) (lf 31339638579237)) (node (lf 123159329751240) (lf 954865381221695546) (lf 123159329751240) (lf 123159329751240)) (node (lf 136355885498580) (lf 1004417077119418404) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12550627475) (lf 107212853608476) (lf 7305649320498383061004) (lf 12550627475)) (node (lf 32439015923739) (lf 7822284264148849655836) (lf 9002902924058358759484) (lf 32439015923739)) (node (lf 9003002017000365523092) (lf 1008919572671742028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056887) (lf 1098971775352168490) (lf 1056887) (lf 1056887))) (node (node (lf 15100813469) (lf 900825489529700416) (lf 801722103438393364) (lf 15100813469)) (node (lf 109964384813188) (lf 8265006128515753967656) (lf 9003002014245277368400) (lf 109964384813188)) (node (lf 12839366271999406669852) (lf 103360468844552) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3490077) (lf 1044938474623066172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 1098993765584724050) (lf 4765048839)) (node (lf 1548459) (lf 900812289282998288) (lf 909817290588504100) (lf 1548459)) (node (lf 1695823) (lf 1008911876090232884) (lf 1695823) (lf 1695823)) (node (lf 108807751488355205353373736) (lf 846758100181942292) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3539327) (lf 97862440861704) (lf 12013723795)) (node (lf 64325524299813) (lf 954876376337989648) (lf 9002947954557074407474) (lf 64325524299813)) (node (lf 120410953392339) (lf 963875879145537600) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926621122649) (lf 860280998456541222) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 85837127663781805736280076) (lf 95668450787374) (lf 7305757406889440149516) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 981870486714155036) (lf 9003002003250161090620) (lf 33539064504349)) (node (lf 53332287348821) (lf 136347495825484) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023615) (lf 1004423675128807474) (lf 2023615) (lf 2023615))) (node (node (lf 88255274414891845003001860) (lf 109962102145096) (lf 7305793440084505690132) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 7896161319033439420456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1843423) (lf 122609640030216) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 107758515585092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 5033517067) (lf 3227993) (lf 1099005865245966440) (lf 5033517067)) (node (lf 1071961176664260750) (lf 1008901980485435408) (lf 9002812839971183280166) (lf 1071961176664260750)) (node (lf 131405532684431) (lf 1008922871206674484) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 990873288258060308) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 109964249595920) (lf 891820483057057800) (lf 10537312389)) (node (lf 135801968418983) (lf 136347495825424) (lf 8117450199120411656248) (lf 135801968418983)) (node (lf 64327403610195) (lf 9150593972437638709312) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641238713) (lf 945860936248999974) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615890572) (lf 1116988376039227438) (lf 9002902897670079692812) (lf 8117414157133615890572)) (node (lf 516143) (lf 783718697629237288) (lf 945863679793578052) (lf 516143)) (node (lf 51133398278219) (lf 9150593983432754987092) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162371) (lf 945860937456959544) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 123156241842252) (lf 945837291514511380) (lf 100617059360903)) (node (lf 57729259986953) (lf 954858784151732270) (lf 57729259986953) (lf 57729259986953)) (node (lf 1013431976714698912) (lf 738667311078342668) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391797) (lf 945864779774967878) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1004423676739420234) (lf 1597575)) (node (lf 31338833158153) (lf 981902379597906006) (lf 8560090981101837107236) (lf 31338833158153)) (node (lf 127557309112516) (lf 954858784151928878) (lf 127557309112516) (lf 127557309112516)) (node (lf 7852597349) (lf 909804096918732812) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 3228003) (lf 81369766199304) (lf 1171471)) (node (lf 63225878470707) (lf 864793387331960848) (lf 7674692304856976687146) (lf 63225878470707)) (node (lf 62128917192781) (lf 8265105215404137693238) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 1004406082002976804) (lf 2007157) (lf 2007157))) (node (node (lf 101165808402580) (lf 864780749122306076) (lf 127550328864776) (lf 101165808402580)) (node (lf 136902151184567) (lf 954848888547082268) (lf 7453367414664683094076) (lf 136902151184567)) (node (lf 121510330785941) (lf 8265105225299742343240) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056381) (lf 1004413778987139114) (lf 2056381) (lf 2056381))) (node (node (lf 1564815) (lf 107214598438966) (lf 738671708655091732) (lf 1564815)) (node (lf 1663171) (lf 819747498674798632) (lf 8117504252211544850506) (lf 1663171)) (node (lf 53332555817045) (lf 90166329114632) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293453) (lf 936853738470637628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 1098992666073096272) (lf 4630683653)) (node (lf 1400875) (lf 756690501989793808) (lf 7748515306650433257508) (lf 1400875)) (node (lf 44535388921925) (lf 900822184887795764) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 1098983321835044876) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907356971112272592904) (lf 3375481) (lf 1098968476816801800) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 963880277192015888) (lf 8560136024794692288562) (lf 33538661834773)) (node (lf 123159329751240) (lf 1116994970222952506) (lf 123159329751240) (lf 123159329751240)) (node (lf 7986667575) (lf 105014367027236) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 864783498371137576) (lf 738667310608580620) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 9150449837458353291292) (lf 9002920938456868274236) (lf 94905178124558541550665754)) (node (lf 48934106587159) (lf 1008922871206674508) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138689183988937637950) (lf 1004406082942500914) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 303139) (lf 927847087293972544) (lf 7305739396888977145876) (lf 303139)) (node (lf 47834057990151) (lf 8265042157312772997160) (lf 9003002015344788996178) (lf 47834057990151)) (node (lf 14832853205) (lf 122608700391432) (lf 14832853205) (lf 14832853205)) (node (lf 3440927) (lf 1099000917242314812) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 122610311200856) (lf 13355901063)) (node (lf 1351821) (lf 1008898681950502928) (lf 8117504231320823922724) (lf 1351821)) (node (lf 100949364644900102929465414) (lf 963880277192015924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835670185) (lf 1004410478975811604) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161436819) (lf 107213658325008) (lf 891813885987192840) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 963886874261880848) (lf 9003056040948131495986) (lf 93091568025198314593337364)) (node (lf 133604958691475) (lf 1116998268757835840) (lf 133604958691475) (lf 133604958691475)) (node (lf 66527500640313) (lf 860288695038050342) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521223348365) (lf 864786796906020910) (lf 9002857861673805905932) (lf 88521223348365)) (node (lf 12953559227) (lf 8043708243428550230044) (lf 7748524331441874059332) (lf 12953559227)) (node (lf 66526963769431) (lf 8043744299713359953998) (lf 66526963769431) (lf 66526963769431)) (node (lf 8658034801) (lf 1098976173398679602) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368103) (lf 963880284506996808) (lf 8117450179329202356244) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8043744278822639026216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843297) (lf 120952655151112) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 1044942878508122180) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624254603) (lf 3359067) (lf 738667307118723080) (lf 13624254603)) (node (lf 3154452497) (lf 102258474123280) (lf 8560136018197622521894) (lf 3154452497)) (node (lf 8781650092566125265038) (lf 1008926169741606964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161873) (lf 1044957719029415956) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 113262784528400) (lf 1044942872669356040) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7379454319987958022172) (lf 891813887195267128) (lf 9076653869361651826838)) (node (lf 51132995624981) (lf 963880277192048712) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 122606687289382) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 221199) (lf 105564055535668) (lf 8117477196528920117260) (lf 221199)) (node (lf 1564847) (lf 783718699239850024) (lf 1044942872669519940) (lf 1564847)) (node (lf 104576584825608357357961242) (lf 1008923971792142422) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 122607895248952) (lf 3260675) (lf 3260675))) (node (node (lf 8486322024707362447522) (lf 136352529055820) (lf 1098959680724205588) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 7084369475098456277038) (lf 57730333745221) (lf 57730333745221)) (node (lf 843877) (lf 1004393985764278284) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 990900776048754758) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p36825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c0d585ad0bd5540e31c8662aa03478c9c084f926f553fe90093830a064efaa5cc393007e03b4a5c83ac89d71a6c27554fd87420e6c29a54fb826202640b654f98bb61b341e98552a9ef06ec08f44eb81be13aaa7ac41b083e11941f054f3873e1872a78c5d703761db42fc434b86f60d2a08dc191023553be0dd85f88fcb204c3f254ed809a0ee2a75c0d509d9499693284fb09e64902932d2650a0e48faa74c5d90bb6139aa73c6410c7a1d72a72c24906910a860e282a098370a1c60d54e38742035427554e18e220d2a8d0d4e1233a13ec8d054e18a2a140c9334cbf99be2d741aa8cbea9bf0e8427554dd8c5a0154a6dc65500d6229e4538793911a1e4aa6cc10905fd07fe0e4863903fd0d361bd834ca9af0dec388834ca9ab04cc0b9427986fe09e2a69c379036a0e1aa68c6210ca9090e0e180730485533e13a94cd8cee18722b8c53d0ae10ea61c983a8a997070c0398246a993107c20d846b07c14e5e9cb937f07ee4d829cbc40307d64e5a1c7c775071d531e201862107594db6227844d08864db2841c0bb017a420a8a4c22904224522a62c10b0aa1530e0c38191023953060e18077048d209e4468826a97f061c0c88122a97b01340ee54bb818a00f416d8505284250aa3d6c88d0f5952e641487af90261eba9fbc64327ed52de0728154a96b18e4a3e54b38aca17aaa58c3790eea06f41c554af8eea52b60de838c86db0db43b7838ca95702649e78059005552a63ee87c4a94f51f43b5875ca94b0e742ee85db07c117f63ba85fca9471bc437c875ca94309ec04180b30875527e03b8244a93b092c21e47ef91921fbaa4dc1c700920772a4cc281051629aa2fec5d7037a17f2092c6af0c39048609081890249525e06f84ee85d70dd41755495806a0eaca49c06729231e34410548f806a0eaaa46c39d00b602cc1f0548b80564ff415382fca91301fc21c54878956124c56447e791a21f9aa42c5cf0bda054ca41c8910f6723343d95481837251fe0858122a8fb1c3430e420183920802a3dc07f08754fde0e493f6a8f30de43b9831f071d51de1bc838ea8eb1bdc33154738256160223ec5dd016611f2a38c07f087951be38984db0b2d51b640c88979132225aa35c10903720c7409154698e1604b419f54678bae17142fc546580960edaa31c1dd009a012429c54618cb21beaa2fc6b50e65517634d80df055d05de345861d0d861ada0bac175030e05daa2dc2c70a32030c07754598c46075aa2bc63100ae0f22a2ac20b28a70754a28c069289f1f1c3c6c8cb0f195136021809ca897006c04e5449898614ba382c2870ca51c0638287430e01511e021944582ce0272a21c22303a951063bc881ea87f13c4076543d828603baa1dc1bf05ae0762a1cc1b3023d50de10e81d48f031e0445b86aaa86b1b4408a82fc906f20dc464881ea867031407654318296025aa17c625007e14641d7542d8a0a0314077542b8c4e0b6c0ec54298da204542a85427835606142f587bb11a2223aa12c0ef28471f2c3d5c8ab0f5550863e587810f5603b2379c6ed0de61d72a0fc047076d50763878596a837175c2fe4785873e1e12a0cc11703451e16044843a8efb187c3c687930efa1e1445a88a70d52181c32a541781a2033c0d1447d8cf211f213bc37f04ed50562ee867909014f3e0ac815f0132068c06781c9013a00ac0ac815f279d4fce0e693f28fb7177423e47898f121f6aa09c7d910672234419482b919220da3bcc779105550460e381dc914720ac46488a2908f22c442354038736500a3eec8c90fb9503e08581a290c71e04431540d8c5a0f1aa05c655114b1df445254098caa181c351482d8efa20b23f8c83b117a21823e9c7d311961fc241fc83f0fc5501e46587d2a80b0e6c20983b6a80714b41dc427386fe09ca41fc785107d50063e988cb0fbd1f4646487d08fe71fcc3f0c8bd0fc11e8e44a88b10f454ffe087811300554ff6088810d00554fee083810500550e361bc838ca7f31c3c09a8596a7ef01841014c9181a60aba5d0c7490e8a092c13b4ae595ca0c44182830f17412b965728c91060e2eea572c30906262e72570cae515c2157c56f53f5a7ea13cc28392f2a7eb4bd427d9310a7e7034c34882aea7e306240c88172a7df06cc9f6c10902454fae9f593ed255a0b0498753ed859a0ad496b53eba5724b9415d9348a7d3062c0c98172a7cf0fa420183ff220907560df81d4a7c3072430982a504094f6690793e127b14f5e9eb93e7056a0b2490b53e7a5720adc91853e5a29644cc162915ea7c34f8491b82b725814f8e3a48741049a0d32907d20f059a0ad41649220a7c30aec168921092c34f544e988f3050e25829ead3d512ea0a0c48b53d3a7a626f29ecd20f27b14f76069802b0c320ac2907d3dd05820b5c90753dda4560af49594a69850a0a3c53453d9a4464aac16292ec890b12149ec93dd27bf340c2558ab8a7bb12942478d36890b12146a98ad3094e3412242c48527b734ac2508ac4890b126424e848515b54f6624d849f091234329ebd2ad244a0af497253d5850a0a3c47153d392ce0a144fe53d180b24f3e02e81a2a79b0a141478a7aa7970c840848120a793011c1dc53c7808603f2893c4f50a0e47e283fc3930a1e0ea283ed07f20fa00bc0199126a0fb41fc846803920f941fe0188037007a41fa9e2c1b10709) (ReplayFast.packedGroup 6 0x51daaadc18b03320472aacc6390401555e0db941aaaab04d42cc417f82fe19b423055538c860f7aaa8c7af10f9553e0d980f902dd553609f87170b31552e3a98552aa93171ca92554781c20472aa2d46d0bd9550e084811eaa77028c230553982ae520c2f655318e1e1662a92c1b70bf1544e33c8276aa1b218c412550181f204721c7c379071d53d605681a2a9cb1f943df54dd8f86223aa6cc787111d22760c2889ca99f1894a9754c7879a154aa5dc0ab04e552d606f869b056152ce08e94ab8022007407e54a186fe54e2a4fc043295552761cf94f4a9170df4a4554278b9e509aa04c61f281152660e4953aa92b0df4a6c548f86fe533aa42c3f729b951ce0d59484a8c70e4ca4a5461873e5282a2ac03328a9517e0e39462a8b70724a925459a3ee5402a1dc76129654f760e693dca86f0deca98542b8bae544aa06c5d12a194f1601a94c6a0ff0dfca7248d7851a526246ac1c92969234e0df94ba91a30e4ca4748cf8cd2527a466c39f2939232e2e8947291930e54a0648c3807a50aa45ec627287522de0df9458916300fca2d48af8d86518244cc76b28bd2236311943683a306fc0e842478386091a122c1c3048910ce1cb84328bdb173c2f643c3872a0f0a1e4c39507910bb61ba82ec83d707040f541e78382079a0f4c1c103d107960e081e4885f0e5c21742ef86ea0bba174c37505d109a61bb826883af06fc0eb41d3837e074a0ecc1bf03b10a8e0e282a290a30dc49e2438586e20e121d5c3930755207601f907e874f0e4c1d343af87260eba268c39909a10f161ca83c4878f0e541e343cb872a0f2a266c399099913561cc84d4899f0e64267457d8ba215f22c0c5d10b0111862ea84608f7720743dd481b903a206a407c81d101d200e40e8802830b22640c247b791321eda409c89910a1003e409800e8fdb204c3f647cf90261f3a3d0c8130f411e5640987948feb204c3fa4783911a1e0a43dc88d10f51e7e446879e90cb223443248ab916222ba427c8b1109d1fe646187f890db230c43640cd919a0332440c8cd1101211646688449013233440447f7919a1fda3e1c8d10f851e1e468878690ff234443f486991a221a2424c8d11091201e46888068ff723443fd48a1915622da445c8ab111521e64558878902322ac408480591562012444c8bd1111216645e8858907722f441d47eb917a1faa3cdc8bd0f3521d6465887490af232c42b47c191921f023bbc8c90eed2176464885c8e7f235c39f489f91a61cfa44ec8d50e7d1f0e467873e8c23227c30847c1913a18423dfc8a10c2106163e081848f771f0c0c247a58f7e06123c3c7bb030903363d280cc801f1e1c00747838f06003a3bfc77f001d1dee3bd800e8eef1ddc0075541809614a41dc433d86e60cf219fc373067d15fe2e8857e8a8b174c2a245478ba6151a22fc5d508bd118e2ea8462885b0e5c2164431872e10c2215c3970855134e1cc84d28bd7173c2f545e78b9e179a2f4c5cf0bd1449e2879126aa431764a905515836254528d0c37b234150762ec941c871f06f41c754ef8bae53ba9e4c39b279153b61cd94eca98b176ca62553f839653caa70c37b29c153ae1d094eaa98319a4a605489873e5222a4bc69b292d51c61cf9470a85f0e4ca175467836e519aa34c37328d151ee1cf947aa8af0e54a2b546587365192a0fc39b283d51be2ec946ea7f317049fc427586fe09d213dc37f04f512062ee8480876f0e6c1db45938bb2164a1dac39b07690ee61cd83b887670e6c1d94439873e10e221bc39f086d32460e68c9088f7177423d44798bba11e223fc5dd08fd0bee1be82fa85ff0df417f430186fa0c02273c3a109cd0d3e1bd834e86930dec1a4434786f60d1a101c1c9040508160e482048557073415542af839a0aba277c3a109dd13a61d084e883fb07240fe43df873a0f7a2aac5db0aa9154e2ed85528aa3176c2a842f986fa0be217ec37d05f92e860558ba08567073415942ad839a0ab2158c1cd056109460e5825087c30e741f043dd873a0f721ecc39d07b10f6e1ce83da88770e7c21d443d873e10f2276c3a109d915362ed854c8a9f176c2a7438986f20e221c5c37907150e1e1bc83868bf3175c2fc459b8bb2166a2cbc5d90b2d16562ec85948b3317642cc45f78bae17da2fac5d70be917ee2eb85faaa3b0e74a8e5517864a545aa74c3a129d152f60e394bc86db06d41b654298bb650a2a2ec1cd28b950d61be9434aa7b011ca0254038096500aa9dd3f7040618e420d47bd8f7a0612a9cc0d5282e5314a465537807e0eb2a9ac10b023921be44c886e8fff230c3ff553380b2068aa98c249068d07760fe801103b954be354952d875a209c45c552b818652e2a94c1b90719549e3d688b8aa4b0164a8d8200aa4706ec0915521827a5072a8fc06108355476030864307c1546e05780ab00550eb61c983acaa33185400f8200aa2f0df4363810905f954562e787690bd5544e2e185f8a90f127ca4353e382764f8a8fbd1f709ee144428691daa3ef47dc282850123b947de8fb851926ed13ae1d084eaa9f3042ca7c551183520d540948154aa1f14149bc55058ec215942d695050f7306ac44d8155103a1ee2a86c12d0e1613142bf51a18e220d228cbd1a1247e465c27f92428bdf173c2f7550b8aca156c5f0550986fa042417c55079126230646188c0aa0b)) (q (ReplayFast.packedGroup 6 0x3bc636c85110d513b8e1bd837f0772004c1284edb8a4e4f2276bc37b06fa037c34d82b29d0f07446d180949c97000c00282470fe60a8a5bccb791de937ee62c828317f52fc634882ac96f32fc4785837d06f6575c76d8b791d0e0dfc1bc8dfb1dae097477182c1066630f45f9828314fd37ee5bc82551d0d2fc65bc8e8706fa0decaeb8edb031a06547258ee304aa097c76b8dfb06662fc43958f0102e6053c5954bf196f23a1c12f8dfb17e21cac7804ee782ce01fc04e4e4b96f209747434da38f361f225f8c45128063b9a5bccbf11db62de41628f0b057a1cb47714b799de2392c7738bf11db6066c0c6811d16f21f2c4508da30a5a3c2c3138ef78d0e1aaa6d1c37f06f231445fb828518f12de65bc8da30066081c0e84ef19c963b9c278819b031a0ee4025811c9c972de46d18033040e18a40eb87cd104e3bf420083ad075613c428784f50a0e14347258ef71e023c2c06a868f29d6160c77884471bf6595e0b393c6aca31b64548564f87ee18b402a83c8a9a300f45d44eed87d218b4a684edf8c6e0f7a603c7490eae1bfa5f8cb79040e0dec1be82ad05565174aeb869101823bdc7258f0b0a0a0b6c01e8627175350840eb4b7986f60df46038e8716f23b6c156945d2bae1a4477b8e4b11a63c2a5d2c1d90d522e7645087ca96f3301c7438eed174a0df41bf837917e20adc5d48edf065e368c019964f173a2de4b2881d497e30df45d2837918622e241bf8bf0acab0dec1be82ab002a5042b29cba7065d3bb6b298f0b0c4e18947765653980e3a1c3148f051dce500c7254bf184fa2fc2782c0e11de93bb674394bd1dcd2e966038e871b46086c1be837b031a59340cd811d2bae3b6c7768da32ca63c1437b8f0b0d0e301c743862700661b4c5d286a583ae1f2c45086a4aca7301c74380331dfa0de45d2837f0816088c45b8b8d16ee59463e68793050601bab26c19b031a048ab25c68f29d53bd60cd818d02393bb65d2837d06f22a441978edf06160c345c64ba78e921d5c37d4ba5ac9a2e9c5d28ba9180e3a1a5d4d64b1db60df41bc82b7058a3b7c785832f0dee3bf46d1840b1e092e9eb258edb06f60df41bc8c071d0e0adc16282bd1dbe3c2c771832f0da61bdc6d18f052c9e00cc31194851dda2ea435a8ba697533bf41bd8749031a1cbc2fc8f011752141c2f08ee7081a3bd2603c19b031a526c08e4ba5ac9a0dec1bf8379194e301c13e8ba4ac970dec1be964aac9f088c1628f050dee3c2ab26c37b06fa0a6c76d964b855a0aacaeb8691002a392ca088f0b05b63a1ab24c7fb1029591eab781d4ac8b072c0e48274ac87138c2aa558d8d325632b20c6bd05360c24174563fa3824c3c16d9224ab8f00aca8d95c6ac7b00f40e8563b8d665332b1cc27903e21872b1bc18b0fb558d63d380ecac6706e41c3563187fe5342b17c033043e189c168962d80d658aea2781d6ac53014c01a806b29220ea2b13c6470831589609f87170b2d588e3b586b50dfd58863b886feac3f1dc4a92561d86ca535ab0dc6cf060158662d08423090e4e7ab0bc7710976506ab0ac3690719584e0d784a70bdd584635f810305d95826194960890171ffc405560f9012227ab06c7cf0f7d582e31483acac131dcca3b5607ac0e08a410d9228ac0f439410e90acac0b224c44a88c111561ba439e8680ac074ffc2a95601822a155206ec6bb0dc9036606e80d9034557fe26b854cabfb06dc2e285f6abf70dec09981a2abf304cc1a655f78cf202cc23f55f5881e08e2ae6c1032b9957ce207823cabe3575c9ec559786ce565aaf7c13329c12a761828a9cabdb1a4435b55eb82665672466c6792a2602cc13c88cd03de07c41ef8480830b040c35f818510020baa0fbc0af03ee09e2af4c0f501f600aaaf3c4d70aa15776aee81390555579612c834cabc712ecae7c6792b9d5786139819906015776a2e95dd05591dd63ba85f8abbf03e40b855dd8d32165aaedc84f112951a614d9468abb302dc87a55d781a60aaaaeac1150aa5574ea8d8278aba30e841cf8594ab9f02cc13c55cd8d7e0baaabcc123024203ec9fd484daaf22132429c7bb10a5572e2cc95c983261f6aae3c24b04ed571608594c6ab87064c2cc55c183da09d4139875303320bfaad1c35f2b4556fe12495138166544aadec0950f4220a2addc8a5104104be09780f302e156e631f83deab6f14b41da55b5a7f6048aad9c3cd082956c60d98172ab5f220444855ad82ae56ae3db8818ab5355bc1d655a78eda555aad2c1b302d9568eac28249071a061c0c5957eab431d34ab0559f8eda5522acec24929ad566e0978131005556660858552ab2f04cca6b5595845e526aac9c1b329a95646364875cab1f108c3398460ab1b1a543ae558b8caa562645287c6ab0f206444b85eeab0304ccac0555f8d161ada641c2492ac2316e0c994d695232a44641955f051e316aaafd55f2a531dbca94558584921d043a2834d03265582ac1d41d28ba5382ac0c2492aff55843a6834ca81f176ca07557d81ee03cc015557b82d20482abcc86d0a8d55de3ba955caaeb03e4a61954eaae7135ca62557186060482ab7c7cf105155b62dd85f8aad71c2c2118580aad34ff417f555f99060dacaaf55678e2e166aaaec1b92ab9559608482fcaa7719b4a9d55638e2a04dc154834eaac3092413b555f98b60a3c548555d864e) (q (ReplayFast.packedGroup 6 0x38fa6d3c04103ba083445b87cd104e3e047bb83931dae3c9c28193c51b4d3e0602081dd041a22dc76b837b06fa3e045f890549f030774317837b06fa031428182ad0d061a447c04f359ef601040ee862f1dae0dec1be837f05b60aac15680c100421a0c34882511c7e3cd482a8503111a3e061c981dd03821f1442e87c109a619a42ba947120493dee14c837b06fa3decaeb96b505b6396a7bdced71fa20e6470981dd0c5e083414c81c106f60df41bf82ab2bae0ab4b5a80c10042396c341803d0a0a094445b8f150f8a21743e084d30cd215d4a388fc69eef0dec1bf96ae9ed315dc2184f5987ee5aea7aac62d07de3d3e33f86529e8f3d1c01a802f1c253d1e6dd803b1b253cee31686529e371e5c415842e9e0b0dec1bf8ca29d2f075cab783aa96f30fac1fe8fee83bb2de4b3d81dc9cab03141bd837d1dae0acc34890549b6300d41d6949100d1328e128826283fb0df41bf8639040a006c00881ff040e08c411796671d2e3d946d88f690c5201041f581d50f9a1e4c651809d06fa0dfc0ff82311b6208bc74b8041040e599c7b483eb0c5207543e68793104e0eb465181fd02ce3e042838f7a83fb0df41bf81ff046236c4b338f6907d608bc74b80410c5218e41028051040e3954b4587cd03ae0b0cb5c8f3a83bb2de40fe81dd045a5932765c66929ca530273dc02f1e3507760e4837d06fe0772651cf691c12015478d41fd994607f46d5cdab0c4618847504dab9fbe18a476541fd994607f45bc4425851e0a1c60941fd9d4e07f42128ea103360634838811c884b3b2c7688ba715221b6475f41fd9d4e599c3a48757084a07f480190090df6599c54886d91ff107f61be837f06f23d1c6d59077174e39ec10381fd065e01446f18f8507d658ba73dc04103ae1f3441396ab075a14348304e198a3254aa6d5c7490eae36ac37d83e900820df41bc8a91065e081c0eb87cd0f265aec6f486d91bb136ae3a487570dfa598c5484c5f8db62a42212cf051d4e599c7aa84251b560fac70c8e7b03361d5c2a9841b20c2317c29e8fb520993c6e05b80689c330fac02a8041044658b26e3cf8109f63dda6d5c69f1b56010475396672006088c20181d70f9a209c1d58dc71e36599c70c872d1f2938661bd8333083630fa6e3c2592d3238642238fea884b599c6f18dc10d3e3d546d5966706f60df41bf83e9084a081c7a781fd0036094420d8da7066630fa212c3e92d4e01041c981bf0ea206541be837f03ae1f143e687c70ef2209c45283ad07563bb427886d30d6e1cac30986830d1e08143e0859700a2006c1e3843d084a371a7aad6671f823d1e7ef8dbb044600cc1fb80552c593a9eb5c8ea71d423d04b5f82bd1fca1cb47c74ea7ad72599c7a38ecb1d4e3a4c1f48f591d2e367401a80551eaa3b441608e9b2ca6081c3988ec50a265a541d64f559e8e5ae474990711c8a0afc7aa5071acce3a9c6ce8055006a3b2c1f4862d03361d5c2a98ebf0e563b1428383ad103e1de41e4853d1d723ed634780d50a4a537a7acc2bb056a3b447aac72d1d353d1e7a38dab057a3d3c7ac8f549f5f13c41d64f598082599c396872b1f6a3e547d783e91f52141c1d6969f1b693d567a780412cce402483b8fbb07d237a402a9695075a419c398850720e13d3e7a79077044637a27a7c21d0e5a3ed26d5d6b92cce3d74b598f591e9e088c6d54f4f808207541f487cd0f8e209c45283ad1dda13c436986b70d1e1cac7a784fb1ea93d1e02096b92cce1a7c16282d11e763d1c7ac83e92ca6081c0ea87cd0f8e209c45283ad0d423bb2b29c37d06f2594ab5fcea1058a3d02b5ed5a903ad5aee02a806aad730dec1be837f2d6f0ab41558613003a0812b59c37b06fa5acab5ac37b06fa3f945f88f40ad673d1c5f89008ad630dbc07e56af80fa0942b56c07301295aae1f39060ad53081c0ea56a7acce18b46e056a5ac8e0eaab51d69507555a8602a968ead3f00cc1fb969d80aa5a52b4dc0552ce95a661bd837f2d2f0224128569590525a4e3ca806aad2300cc16288b6ad1f00ccb46d67503a95a2e3c9806aad13148c08e4ca3ad12328c5bc568996f259ee0cd818d06fa0dfcb3d81fead0f00441db5685851e5a0e1438c10ad0308b4a4d567f955629bc1428ad2acfb15dc5ab567b8462048a651c19b031a0474025946519460ee2b3cc37b06fa2fc2b37c61f058e59bab3bc3c90c0e1342ac5c8631061330e311958b116d328e3ab96670336154c1bd8749031a0df41bc8123023a500c29186fb2bae0cbc103822d2cf6328c6f196791bb1328e3a487570df60f8c02a8ca320c2419c7a98ebf058a00ccb3b4ca386f60df4b3e80331d963b4475c8e930db214f45488cc30536328ab3ec05500d61e343e3967d20ee3b2c7ac8627058a075ab3ec05500d61e2c3bc862d290a0f2429e9054acf71d243ab86fb2cf63fe2b3ccde91b5659e46ce567ba0063a9c7a390092cf31b641628a90acef22dcb3ad44f00d559cea2781d4a90b187c36c9484ace3115c25d566f8d0e3bc2464c7c50ef22322b36c8650f9959ae3c187ccacd31d440ca85210a4e165ab33c37d06fe599632180610409598eb31966520ce1b6c83056658dbe1b7483b56639ef63e1436c8f88acc3104ca32565f88ca1e12b2ed5a903b1596e31683c2acb3160ca384f0b80ee19a42184f018cba08e277ed42103b1) (ReplayFast.packedGroup 6 0x37a46f68eb903aa449410383429d5b18e431b90cd00ae44221a1c6650cce184c31982b10686528a60fc63707b92d963d5879c90cb03bc269885d0f4d09060258b65214a012c7c28685009a012c84686270766004c2618fc1212201cc8128ead0aea418421d88652a2641c460f87310482589465b48658026012c848906108760ecc026908d07c600b439890a1089e4274206841308d2119c84c90a3213e223429e88650f9941c60259091009a423401680112a2641c43e281d5111a081c10490a32ab2423a838c04b009a42340df801107321f7442e87c1048a0a7c266862b04ce424c8478201040a0bc4af990990a7a427a830c01300960ecc7568575009a42340df802d0732426c33490550886427420684132132428c316960d111941563348073086221043f287a10f9e091404a827f03a93ab621e909b0e623ab27fac4c30b3a3fd2812c04d008e098a7e0c685009a012c8468627005a095c84a82d71f7707643c087ca9d5b3f048504b65876601340168013018a3ab4342850511a62d9481290b520aa42bc16c90090f4e21742688fbb216e110c63250558e622d92826c6d90ad540962828685018a10f42ba84d310ce1ebc8048731215d402616c814928592d9602688d31b4214141d98013098642ec0a59009087a50749fc819116a6113c85b840d1f76153c5b25009a176130c85a8577089234f4801c70f0b253fd62c98fc18aee112469e4f7b8aee34f2756cead09f24482756cead224a013485f80c507660f8c016801700260e6c7e0840d221218b4311821d1ef64484884853d098621747fa84d11a761a0c2a68ff98d9a187275cc62303b2075416182cf040e083486d90e7219a0bc475c861304053fd63bc885d0786133c22b8423087644327e0c623222a3f04884821d111a56247aa4fc1a22a03147e08443221a10ec21e83cf0aea187434184d32cda22327f5c2d5029250940ec4fc1a22a02ec5654ead809a42fc06283b307c600b400980110986104c2079121222a442427c853d1f82110c886843b087a115cafb85751d5a133c31585ff0c62219c86687cf2d5208027e0ce931a753eee026840d216614f485c4f95837e230a7c4d58903a93e1627b909e9ef71f140ea4f778c5a0fdc02a83c69da30bc41014ec587be442275cc2cf055e0bc48734ead8786562c2674e019c02219a749c10b0a9d2196432883308ae12041e283c3087a0024303857509a93a3636896009cab006c21d4e4d80820762722c039006642123e9c0cb057a0a8c3e981d89c7f1fac3ea4e398c5201040ea4ba98ec60e1465686e48fa71fbc3e242a197521f140eb86030bfe0a843e981e697531f443f78ba89887030ca10429f81961a2426941e383ba07041bd837d06fe30dc6218bf7053e078a714c00b0545382614381e89beb3fd40ee4cad9036231a5f8c8b71d2637d47048bf11c8a3a6c15f81dd06f60dfc7bb8e8d18170ccc71c4bf1916e37d47048e9b1d2638fc5f883331eee3a325f8cea11d360b047688ebf17e21d441bd819506f2302c292852b1d72165c07c8e29195a0d645964c0b86f60dfc1bc8c0b19560a0c5524bf1808613c427a85071d723b1406a8bf09c7f0dec7048e9b116e3a4c6fa8f771d1a0ccc0ee837f1c73099c5f94e298aea1caca388ec50aee3ab2704c2611be938063d780ec97e3059c07e4ba983ce181c15048b7916e2ea45f88df49bdf083c7bd4bf19dae0dec1be82ab2bae0ab4010869104c22fc26c9c4110cc12fc61bd837f04a23a347688eb91d42391428181dd1d360b64133837b06fe0de45fb8bf317ea14dc1aa85c916192ea6b3c88b717522fc41c98f811dae077412a825f1c5238042808def1c12595410382331b2638e402993c50c5e099c40f8e0d8fa207a26f7c25d1bde0b4c12a8e0103ba0dfc1bc8e0d04ce0e0c5fa4bf184be384a5d4ced104be38fa45bc299116e18a431396b4916f22dc7c08f8517523e247c28f81116e2ea46f78ed71c5201047e08f9497533b5c0ee8e4d175241345f8820900823e525f8d67920ed2ea60ee8bf10da63fe472a82091751395616a967904c23eea5d4ced71fd639540208ba89ff301041bd837d0a320b6c7e081d70f9a1f2c3d688a10d521a0c15980c1287a3fba7fac20903ad374e10481d497e33b5c5f885030a3259e482a4bf18082374c7e08bf105b6075c3e687ad1fea050c0784ff586f60df47f782aa97e33f040208e5517e22ea27f7c015004202725f8c37b06fa0b3c5f84dd386fa0de46e9832f1caa59e402081dd040e37a402981d5072607740e0837b06fa1f143e687770f5a01c407481430556005404e4dd386fa0de419782db00823b5c10381d71f2a1f346e98827075a0f8c1f58ff51cd718dc3304e4d9dae39acb3c8e810a0207741bf83791eee393429a8267182629c41478c269fd7143c28190429cab030472a4f89acf238fa5f8cbf11f113e5616d8f9503ad3f461fe8db09f8308240ee4f859f023e1472d4f958a0a0314a104f859dae3f4446982992d693e061bd837d2bad078e0f182410f813dee133838305213cd6029806a916f0dec1be95d7116d369e36d86a8916f3dec76b88b71cd6369c27a8e709b4f01046d38f27875a20a43e7888c9b4f0ffc73848b79ef601040ee820d1dae3cd445b87cd0f5a209c6d38519075a0ffca1990429b4f0dec1be8da717e2)))) (q (q (ReplayFast.packedGroup 6 0x1894b07881f1bce4192b07c447075d580684790512136131c26595538bae17646b987470eaa419437d855f1ae93cce850907b1f76408c03a909b0e8e1d542ec84f10a52147c7f1905120ca1bec223803b0c4a0ebc40f8de7099635442eb85d90abe35326f3c5dd0bb6426c29e90072a3a3c240e08fbb20460e5c3bb80531bcd1ea62ed85d909e214642828fe320a21e761dc801509d1003683d8fbb204601d422487a91e66583cb008e7f0296145c04b879d0f3e1eac3e680e9001a554ab00d60f1f76408c224907b00ea58047f186250a26448c41487a1012e053c12b8fb8ac1f00dc01d8e7f2c023f8ab06c613055d58067dd90230892426ca1890510aee54ae3a385d70eaa176483286fb1a9a17642af8d5096e7175c2ec8b710abe2dcaa18c523211d1ea683d960103863eec81194310f521f24aa98e7f04ba54ac01c8eceac031674ac4c74f0e8e1ccaa95c4492a5609748288ecf0aee189c82a5553806e052c28b80f111860b64767825d1f7150c6334844900ea176c2ec87e10f3620eca608eb920a20e84a4b8f5b06663ee4a958e7f006e50c2a95c5db0bb20e84a4b8f5b211e148c12e84f11fc63b3c01d8625058a53961d7956f1c9950fe2ec85dd011210e2a1ec691056150ce07090a0814f10046f340a5814a029c3bb542591421a8aa10c5db0bb24182886d10d1bcd448e22883aea21b082cb1450f5aa4e1aaa873c25f1d9d4346224814b16a943360ce818f024542ee2b690b590ea2082854cde708024192850c19d031e047256cc5d70bb617748508ae9159a121c56c50a18bb617748508495094234ca850c5d70bb617746b0848b1a8d426e2eb85db0bba426c25e903b290e358424b8ae8a13b13c429583ad0c4a41ea84dc5db0bb217746b18d491af6108c7dd9022a12b1c2cb079468a12700bc05b9025ace601ba7c2c19d0bae176c0c785d91f0a15842b4856717c235c46bc811d0246038407c8303064e2dbc63d8ced025606a41ac8763070a20643db81550b52351a7c2c3e30bb617748328ddd1de3100c1fb8fd91ffa38b6b4383da81df176c2ee8e3d0c423bc471980ef1f0a38b481283ad10521e546cb969d1c3a547479a8dfea123099c0f45025806a365a716c4f109ea423c7164f859c7a081ca4d90249c0f035427740ef9c6638f43a387551be603bc72186fb0db22a4416c82db1c0e3842077cdf31c7a38cc28780ef0da600fc7788621075a20844528f850452365a077cdf3007e3bc43108e330a1e0eb441487af074637cc84880ed01de1cb47084e0784ba37e2077cdf301de37cc2ed85d9057e381c348872b0a62037c27750918bb6176406080c5018638b4703869b09dd03be35b872b0d1e1a4471b8e2d1c0e053406282bf01dd423e2ed85d920e1423634794e8a0ef05b42e5507181aa13a2830c3a1292d409610e8df89c13194c70480689f833874a8e8dfe9f7717642ee84369f0b18842ed85dd1dda3874a8e8dff0c5e1954778c4031b2d3b1638b813f069938062ff83ac9bd31b94a8385ea917306e419594768fc707240e382368f4f0184aa94575aa0e1b921a1c32105fd09060268ec521723b14026804b0686090400984c30a6615d485a85bf087915d6026804b211a15d416990ad05b242bc75680150f4e219c3f282572152070ca6088cf0662099c15582f1214d1e9e026804b211a15d416c90af1d5a031434284f1002a0e642688fbb1bd214f485386130c5642cc0e082b10c6e0cc41a090bd2152187c7654575809a012c84680c50d0a13c401680130f4e42d421e85751c02134a3d3cf8511720134025908d018a1a14278802d21721f8c85790090f4e21742688de90a7a42cc31b90bd0c3e3bc23f1c04d21721f8c025908d018a1a14278802d04ae42a40e188cf04ce429c7008fbb809a012c84680c509e213446f4853d0c8642ca7c2c04d0096423401687ad201250b4857814b0e6242ea762c34311a63b127b4c05703d13bf631c8ed09d8b012c1a182411d8a0b5c84a84c30e6214ca762c6270d0a13c40168fba9d7301d42248f689bd30ec4278804d0022134485c853b0a7a37a2756cead058a0b1c8464eada1260b6c8554de987be42ca1a1cec5221a013485f804b214a031412084f1005a0054009843d0aea0d0c3ee885d09a60a7c30686030d06436c7f590f504ae4344a65833105610d0e12080131d8a443421e8575009a42fc0df804b214a03146f48ded076213c4016801500220e643e28efd05860b5416790db21ea439c12b8eb91f0a434489286010c0601cc26988670fca003ca658ead06620aac1a183230cc13bf63d3943e9d8b012c85280c5009a42fc12083b109e200b400a80111f82409489091252c6a01d40df80c5073221743bb8ead1dfa180c7624efd818a3bf2812c0c528423ae27e0c04d217e012c85282d521ea40942248fc0a04b013485f804b214a0b5487a8075037e031412083b109e200b400a8011204a3ae47c291250c02180c838879720c24482838c011002a00b412083b10096429402690bf05aa43d40df90251f0a180c3008eb9224a01d406284f1073202548909071108220f400788631d5a3b16268853b0a7a3b12838c075085e115c25d80bb222941861cc882b10ba1ddc21784d11d5a115c29e83dd2211409603a87cd0f3e025c0a58fc18e62448a7c2c2cf21ce0b5487a82c321b6) (ReplayFast.packedGroup 6 0x3b227add01f05be10bc2658b3928913d2e2eb85dd09792ce600690750c3e1d1c3aa943120961bec82f86d91672102c6f04b3993da176c2ee8b390a7a4004a8e8f031bc23936029821729b52ce62ed85d90bba35f46b284231a9510be21784cb805e3782217d075211e412c342800d0c3e407c03a8b391b163f7428084470bb617642ee8d3b1a7a34c41d784cb084e10bc40f4d8b80960ee259cc1bf03863b2412a8f3093db176c2ee862f0c5a1326781951d20010b7e16f8b39280639346c584c91fb910be41583971e9610ba264c44700760034310908d209601d41cb85db0bb217747278d3b1a7a34c44f683af0992132c213881f1e971ddc3e08051077e3d2a727d08d209613d482f4d8b9c9a1d3c7278f5b1ee2362a596c5d70bb2169c5964f71a11a141c8234d8b889202346c54f5b89f63fd2727c449211a02343a785d7031e065c2ec8fd50aee3fd46a685ad16ae0dbc0b94e4da11a023480a901f1f96114427d8d8b8bae063c0cb85d91a7a34fc2d18b530e5a05ca59cd08d011a063c0cb85d91cf239940b78e6f0aee2ce45b384f31ce92ce67328e79211a39bc2bb84490e9e3fd42eb85d9165b16b46a642df801a13c416f8e791cca112403a8b2d0a42397c310803b224620a43d087cf012e053c72c825d111a3922596ce79011a063c0cb816f089217647378577165a39243118b391cb2053c5ab4b398072095c82a8e4e965b1d3c3a3818f032e176412e82551cb20d341c6814f165a2ce41a98b2296e715dc14f42df801a13c4296852505be362c03981c316e6417c825901f1fba0e6433486210076111c1d7881f10521f7442e8e4d1e563d5c065868909a2003c3e0853d00a23d2e31594a520012dce00684f10a5a149416f8d8b00e6070c04681970342022c3a78f5b202a406c7e58621007611441d7881f105221747b8860d1f662dcc7a54fb38a4a40541cc901b09e2032c268800f0a7a01447f694a5073a185caf44f7190ba1f741cc8073038639347958f4b01961a24268800f0f8214f4028862b294a3fb27adc6691eb63f542bb8eb9108220f43f28863053e3d147268f2a9eb719a4224862100760ebc40f88290fba20ac3e78eb91c9a3cac7a88f5b111a3af27adc25d1f4e0ccca604f2b8d223c4606982b09c9b0cc4a654d8b8e9e065c78c8f1f1e563cc4310803b0aee583c40f885d053e3c445b9c69101a60ac4396834c85bf149429684f1001a0b7c12a8ea51d923af4758862100761144891857700ea207c414885d0f420a7c74a869101a60ac41a08e9f0fef053c04b42df801a095c278852d0a4a02342ed818f032e17640b982df1fb23f547e58fdd1f2615dc0a78b6d0d6a2dca16fc0390c460b7c1d6912307fe417a16fc0390c46207c414882b10ba1e843e78e4d03aa088410682231b16111c03a80970fee3ecc7d3857705bd362e7ce82bd1b150b7e34f829f05be362e7798f711e960bc49f942df853e111c03a842d012e10c404a860d034e028c26980c701920b7c3fbc14f1bc10b7e2e68d8b05be1fdc3de4f338c523932784c5d90bba5222767cedb0bae063c0cb85d9280641da73fc0570c620f1a71ec68521ea50b23bfc8630efd379e05c8ac89163541c37447a98a4242323c0c19d031e029ea01811c801b06740c787a9014e00347998fe2801b42a4832819d031e047405387a909e2003471e8fbb2046426c2ed85dd0a561494837825f20a21114767853d200e54748868f08814f1ea4278800d1c7a41ec458906f1bce3f8c3128e7f0a3e097c82890650e623b3c34280a71f72010484e82d70f02209273fd07b116241bc6f38fe30c4a1ea4278800d1c7a176c2ec8e7f2076439c1d094971eb6419406180a72971439e458906f1bce14d43d4503b85b6439a6f3d541214122c60ce818f023a22c47f1800d1c7a507c8328fbb2046426ca1890510aee14f4a9590070882103481d48b18b3a1ea40068e3d1f76408c2eb85d90746111445880f904be3b3c6f3942f98d62c742d18c689bcf41ec1628f5b284214ba458cfe320f613c42ed85d91cfe14dc01f942f0742525c4148f5b0f5e030c16380ec8f53003471e85db0bb2379c82883a1292e423c27494e9211a3d6c73f801501820074309868320f60b1ca5290070f5241bc28b8fbb2046426c2ee83b91fc6189422294b9077a34c23d4c2c70bae17649e487a90b963f8c0a186250d56549c4584de7801a38f42eb85d91bce41ec342954f20de4f242e587311fc6050c0b38fb90c4a140473f82d9007e43d4078554f9bce41ec7dd9023213615dc27e95529bcf3eec811909b0bae1764395906f0aee4194279853d1ae6401c2f0855d207634542068d3d088a3f8a006cfbb20461764006872b20de11246f38fe32a9e423482885772c0313ec69e554f9bce3f8c01d8fbb20461cac83784490bb61764278954f20a20e84a4b85251eb639fc83280c3029603a43d58825014e0ea2aa7c72b011a065caa784f11bce3f8c01d8fbb204641bc224909b033a176c3aa85dd0aee5804832853d200e547405383a9103e217414f8f5b27e60bfc192872d16e6053c7dc5601898614c26f3c19d031e379c799c52d0239379e3958fbb204641bc224808d0bb6063c0cb85d90772500c00a8e7f02de13a40a5967d20a100367dd902300ea41ec006906f21423ccc84790512c0255047f185010076)) (q (ReplayFast.packedGroup 6 0x3ac47528ec90c42111427d83a7103e21745b98e951e560984af240efa142003407794030e563f740208e092096188c82f84f51e4d03be00686232142051c2ec878101de51c45ef8bcb1f96010427d8f2697bf1764a38859d001a188c7048fd51c2e01041d588290f9e38240068d111bad2f2e3c085770daa3aac75c800d0bae176c2ec85dd0836547411c821d17962f7c2228be71fb2157c311845b1b7e3bac10e84cb8066132a75cc5d70bb6176468a8d251a3a34042228fd90abe1ad46944eab89f63aaa75bc79510693aae2798fd89cff13ec2228f7a9c9b014cb164e17a096111480a4e098a4a423a077c0ef1c2d37ce10e800c9b1b188c10e8f4e8dab097c36a4b6b87e60fa47ec46d58daa051c6f980ef2a82385a36ac1470daa097c6f946d58daa097c07794031c2d1b5612e9588828f3eec0a346118a3a42322f2c62f0c5a27b21d7c05328a9051e0a390a1075e2dacaa08039001a188c5a785d70bba22343e688270bca3f5425e86108bcb55045a7872b001a1b5480a90290a0217925b5c00d09e214acaa080390c462d3c5b585e51052352e3e7888d807222322f2c3ad07fe17925b5c0390c46175c2ee845b1fd23f6410e86d903aa1f1c452865507c6101425b8fce875f051c85083af007600bcaa08dbe8c233f3c33f80bb0bb617646a543af828e4284aa0800d16d6187c5a7808d0e9e06840cb83af1f963f54752845b072e1a14024825d1f260954045834d1e32070c3348ecb0c220ccc3f08f45119e034c9ee82ab04ce50440f98eea875f175c2ee83af089a111c6bbc4bd20250ebe6c6800d0c3e2d3c75e8eb10a0201d47a583af1aee3ada6c6c00d0c3e1d3c3a3818f032e097412a838d069a382472683af1b1a20a43d08f4b012a02ec7d14e4d969e140428690469c5b116473f4d8d801a187c5a783af105220943d088a1012a363405d86851e9640b2704c07500e63c7a6c6cd8d012d381e6588287180936366c686ab06b232a26c6c3570d552dae0a390a116d61cac8144b6b9b1a111c5b54d8daa821cac7f44b6b80ea0034310872b1e9641045b58d77817656f26bac62f00a6085c0f44d4b95c62bc42628aea9a23188ca214b6b87560ffc1fd9030969f147c84746d58daa003244dc62f0c5a214e745951d1d551b562f2844707fe0eaa2f2cfd9203641ac82385012c1d10be293872f1d9d0b7e2ed85dd1c59051e046818f032e0b7c0a38e791cca05bc2248e85001a1d1c2eb87551cea1bec36c8853084f2d742d18d54828f0b7c21784270bca051c22494310e8e1d542ec86fb0daa226c5a7857709e635d25a7d0590a12350a44dc5d710a6355407c85a316b9214e2ec8d508dab11242ec90470aee35420a3c42f05be109c2f28449286200342ec8853169e2dac36c86d5208e15dc68881471a96226c2f74d4b8bb2177469a8459091a3ff46a58d009137226c40d85d9028e0c0c07c8b571bba053c7d6838519b20c9c12e8bcb04463b0a0a3c14701f22d5a6a5c5d9081a377481880b9159d34462eb85d91a992dae2eb85d920d641642bb8d4d0bb617642af8d44969f175c2ed85d9169e41ac82c84f31c0d2d3e006874f0db2411c27e8ff490a7214c36d86d91efd214e83586df1f191796006902910a6179436c901a90a71d1c3aa86fa8bcb40a4a18901509fa003480d9431202a17944298b4f0816372a5a7c5d70bb234a46968d1b0b4603e45a748538bae176c2ec840d1fda14f46be8d810b42352a2f2d01b0bae404c22785e11aa9178e2ed85dd0c5e18b4779951d1fd915ee42984608af3188420182230ca9116e2ed85dd0c5e18b4775951d1f89109e21782df084e116c7e545418af615e444e445b801a3fa47ec86d91b1a1d543a386fb0bae176c2e685d90bba36fc017840b16d63baca8e8fc5083634446968d291a46117422d85e50bc615ec2bc85430a8222725b5cfd908163fa436c861f0c5e3932265c05329b5109e3aa82df0e8e1bec217800d0bae1774310803b1aee448c40f8779084e132c36c8b6b1bba085c0298e091f0a36c405c84b9206138267a5841e96d700342ed85dd1dfe547420d89ed203637747bb845920622ce62eb85dd0971132e5b584ca93db176c2ee8eff2a3a3ff2213c00d084e18bc3168b62884f003483583ff007618846bb9123103e20ac81489ed1042229441487950ef20e4c3aa87470df6176c2ec84cb0dbe3e3475c8b390c2638241d094971ec207143e084271e1e5a0476a8ded04465aea213c3bb0bae1764a2b8e7f0abe109c20d8d249c131f440068b63201a52940288ded042e382275cd06b0bae176c2ec852f20b2381e2bb8d730abe35ba6bbc5130a0e41aa5b5c03b0c42181c317862d16c6144c891942510492d8e2ed85dd1e1e547480644cb88a200ec31083930bb61764265902920d6141c891881f105627b45b583a1292e423c7b081c50f8235442eb85dd084e35b42d180f916c52dae2ec852f20b215dc6ba4b398bb6176470349ed8bb6176430686831d72381c82c44cb807618843a787470bae17642899123104a2284265852f1aea35dc2d186a316d61a0c34386850e660d9c7888f508997144c31085db0bb2035427786830d4510be16f800d0bb6176480f90750c3e27b421784f109962ce47ee8447075e20844528f5b20960e84a4b8f5720be1a1c1ff86d92c6254bc10382c528be) (q (ReplayFast.packedGroup 6 0x42e492083eb249d492e1f5924a87931de41e44fd1817a3f42a2ac75f28a954061b082b0a9d31af437254e587fe4482a6ec1b10ad252a2a6dc7dd119d51b6a8a946d10a152a63b4958710a1229e4538068a94b19e425e549f8e165372a4bc7450ea61beaa48c569116322c42f7548b83da0d0aa42c6bd0dd1518601a806929222342a2fd5070bdd515635e94498d021ba4456c8c11159510e44a88ab0d0150ee136867aa86300d420180531aea2e4c0344e19858e3862a16c0db055d50960e4949e9e1f00cc78747d38d121f4a9fcd6452b8d4f16a669638830b174c0c250938c32522a7fac6c91fe9369e30f8da68fef01cc3fb4feb8436424a753c0391fd536ae6d58ea6a71b0dfca3050298a1a40a2961c6330c393bce0d58ef29d5718a47554e438b46390a5c8c623172146e601c81d4a24700ecb074bdf8c422f7a804c03720114436054958ea1eb0d8cac050e7825a55aa82ac5cf287507ce3149054822304440f94e4b89e2392a688c0331a212cb62d88b2c868704241a14e4580823912854c6c92c8542761b295eaa13706eca3f508f8eda50aa83dc3932789233e0e188ce90a31da4428507781c21b52837c5252c9541962ec93f8a0ab01041d550518c5214547554e178a0a385a820d6070432089c85e503b8802143c1d650298c4a10041d650238b0610f2806c049200f05a407e4ff58c3618649ff802b07aa154a7f1d41701f9182631080410c113f0636895d49f7318cc31a875c836b06d4b0a4fb38d7a0baa7d7c36304923b127c2c5ed2bb6118a7bfc1b70bed3dee0d995009ee318543304f6d9eda0ff41f893609edb44141f290fc9eb718ec1ee4f5180b6068a7a7cf4f094e129424c8ad29e9f3d3c579849b15a13d3e254849d1aa507ce0f982fe9e3b0894b034f199e3202f405d90869e33443c05b91809e273d3c7898f1d07ee3c62789cf4f1e2643e41f790fe9e9f3d4478e8f4f1e313d4678990f69e9f3c74204935c9e333c649b94f1d87fa3c727a4cf4907d20f949dc4f49a7360fec9c74f399e720b0c16d92d69e7347d416291b29e4f3c9c96f82db23713c9e16282c324053c7e9b282c525853c7620183eb27193c6620483f126c53c4e789911307d2440a789c3fb07ca441a787c20b2ce6019277fd58d05613bee0e4839d0c8651f2779c5a30bd538762af8e1c9ddf173c2e98d809dc342e486b82bd21dd3b761a9835516493b661a9835516413b3e04485c108793b2e8f9925f05b64eda75cc74d0fb53ac605184970cda118a3bac1bd0ee93aae02094e49d231dac37d48b98ee622e2725c4f90a22143c7f4908d1fa9390e09581569c7b06ac0aa41578356055a70ec76101b91e762ed85d920be146c3ce4e17807a0b6c71e4dff85b60b1c74a4bdf87d254da5ecc5db0bb216bc2d18d448f03175c2ed85d916aa2db42d08b6e81df1e040774bd7a912406a5b5cbd70abe2f62077c19d031e551c0f38b6b0c8e03ba5e9c869117d2f2e116941096c700041d648c3837e230ca5488ce90a70924b0e465589122f4a305c8330f99132e01896ba83cf079c22d86471795116e2ed85dd10a5079e2f181e7081627b20f3cdff16c6178c01986230c8e19545c8845b05b60b4430581e7099519566ff8b630bc6088c31180510f8e22945ef86549bff191ca1985e313da102c0774d97a95253025efc6d913d918b606980fc81db508c07640518c5e18b402885e2979706740c785e5aa8e1b52028c19d031e048c0ce818f2a8e1794205864700a1182e2ed85dd0c152e5e11694bc9723088c0eb4b73973a075a076c03d01d91efe0b385ca8c173d24a8e8edc8c1308840eb45e38bb617746e2951d1b49132e2ed85dd1eda5474770445b84465a42028c1e701de428436a8147001a1764315860b0c1217fc317862d0f7e2d8c26594710bc62dcc7778edd294a014410e8da500665a443e287cd104e096476c80770eee032c77d9431211e3ebc22d4b73801a176c2ee951d04b218b47a482c50bb251c42f186070c0a3c7403b82611f320ccc1238e4b0fba1f1445e44cb8bb617747e041e7828e00342ed85dd099618bc3168fc1001a132c31780ef0c5a2d8c31581e72142096413086230e9e065c1a695d705e23bbc77294a505ae014410e8da503a600ccb3a44cb801a079c85080ef028e132c7218b731e1e08343118ded0066014cb464b738bb251c4814942120b20e640068623037e077c178825916c6324479c86830cd21f046f6878b044600ccb5d44cb83ce03bc3a3875509961bec85082f12bae17742ed951d0e9e065c5b9834d04c2051c0068d97172238725b9d0a105e2575c2ee85db2a3a051c006834104b238745b98b91844600cca428e328997079c07786d5028e00343a387550df62e442654b938fa21e2a5b9cddd16e636e25c8c2591721132e3118dff1c66365c10686d909952e460d0875904f600342ec947104c2087411c8bcb17260b5c5c84b939e263eb413386d9170d2e462ec85dd17222a445cb8b930db2108c80d4bcb9dca3bfc5b9c2d72ca1226e02096bc83cf4284a1080ef0daa051c0068df91daa3af430f868503cd1efe2ed85dd1135079e2ec94711d62508475e83990e9e065c1308259069a3a44aeb81c30cd20b841788e8b0c5e084c13387bf0f12079a077d0a10daa051c006874f032e176470480ef1d7a37e4a3894030e56) (ReplayFast.packedGroup 6 0x322abb8c7611532231444b85ef2da306c4b684a998dd2521435d8a98aedf0d64ae3576d94ee0a14559576ba79a2adab72c7532dca5b8abb4c28f050e303abb3c01700460272bb2c3d100c55d8e87180b722a5512e008944aaec330741418ccead9f1d343a996cea3834c3c8e082d925c95d7e1f48f3a82af04a40ab575da5fe4c641f492f4aeb70d5c65356758eb61d6406b9674aeb3093404547678ece0e12babc08504a15d5630b867aaea71d8c1c257518b463362ba7d2d7057a498aba6d23125720b149a448ad8c961d7c456574ba2ba4cf4ba4c44726495d1e34882ae96632cc462c8cb106ae2cf2ba2c7610ec633d2ae3c7632b8d5d0e02a94538066514aba0c03328a20742b9fc05d2e2d5cf602a805325115cee35d86bd19414ca699483ff081643a2994d329080243ca9c5d351264a100c877510f9eda4e2c8875739a21e4dbc20193b0ae4b18ec1ec4ce199c230640549724ae6f0afc9595735a5da46f416392aaa12704448495603adb6580ab85c6912e155cce3ad874d0eb21d147dc867a93d327a4b97d72f2e66157c4ef49e993d228eab99c5692e5d32561888c94ae631d8c3b38d2e99e34e749b793ab1cfe4eba672cce519e215842ad8cc8a993532431d841a93d328ac2ae89e8ae5f288c2b089e4ae5b15a42af8ccaae5718cc31e8238ae4f323c66e8cf518b25c9c67356878dce0374b438ceeae5306a41ac96a92b560542ad6c1a906b256b4b5457278d7a15d226fc74d0ea6186434e84df005531261ac8353161d2cc65988b2706aa3122598c35906a62cc2b91c75b0e9a1d643a29722ae2f1d6c3a687590e8a5c5ab92cce119de323c4268cceae4708f411c83212e2d5c864dc892506b22602b8fc07b00f2068ab8ec05b07b95c6e14d95cc978f16bc5e3571997da15745f24cf199a215646744ce599e2332c2b38ce4ae2f539c1025715a7f63deab89c8172d5115d62b28574a84f157c0819426ae230ac4180570f87420e6c297570d9e4e14cab85cf270a695c260c9834ea93f5bb44c8480b90160cf2779c5cf293e3bcaa13c5a30256509ab83c49f14dd5c16b6d8a26ae070c0c11a55e1839607240e695e083c30784b0855378c7654dab80c6330cc95aa60d4835907093d267a496a8adff07240e38234adfb138434e56fb84364322b39c3112ce55be6309867a913f1754873870b113d5bde2df946e9bd316ac6f456f583225072b79c29b1126223c3ff88072c82099c19e56f182520d5ca5b56ef88d6154ab76c1c9039a0bea44fc881113d5bae3198662add318cc33056e78066514468856e5879a4102b71c6750c395b862af85ef10da224ab04c1bd2c1121b6460886d0d3e0372ac7c3052b1d5b7e7938e8cadbb1874b6dc3a1073a1532b6cc115060250a4793c1cd07421a6c30e41cf9e4e073ab6ac30b290921b635f81030e9a1d4c43687ff2da95b5e163921aa4a349441f59244adab1514ae684c305321a72b69c68f0d6d1bae26c94c48dcf1bac39b86e6a08313642a64f1d9e3a4102b68c1ab148d15d63b086a10b5615d2aa2c1b106b255122f4c6bd290a0a6ca4888bf02f21fec7d9415782ae17a2b59c5532d661532b67c59b03221552426c10310995b362119338909b0ef435f884cad97087410490caa51b1b6c9d84f499e924e141f793648aeb15d42f35261ad964984104928cad9708741099208a41b08a4108821b241955562e09554ad931d842f756c7822a0c02b62c1030a895156252856928a95b0e2d78ad2a12b0dd484a47b98f7217b2b5fc76117dd3c9e114821b1e4e5afc9394f399e72498c8cd82c7242d055ea418156a17f0154b278eb700d1073e0e790bead83461436d9186a8ab192ca2a48ad8d0222b437556bf858e0b6c90f568d894a5a32419c8331ed15af60c38596909b213423156b98b921ccaa24c75f28915ace08784ecad570e942d8916aad533d249ba56a5ad4a08a410e90b6ad4f0644180477b80d21e343bd56a5a4c2086c88955458b5e5512b4fc7692a8b5514428569d8eca17ba8d1c7650bcd3c9e79391a2ad1b192cb4656958b761662ac7c3592a9d4e5e9cb958ead23100c1fb9238a47b42dc91e840324c158aeb158064ad1b15a4b3e568b80aa01a2b43ccf10c96332ab3ec765288617bab3dc3cd0cf559d606d81a2a04b00cc812567386b251b29c5d38b07d64dbaa00d401119d598e09f813709d91e8e3d181d4acab00cc68883f700aa5142706ce0d0f8959463a2955ca9b70104b5247a3a9b61f1205fc7a3017d3da63188f68ac9703642764ead80725ab46d1cda303a9073e0e78ead214a0b0c86d56438906506ab1cc1292a0b0394a8256358a3e595ab18d51d291a09cab17d5e500c219e47ad4c7198e22a3c24a8c80ac5b2a4c1848a80abd72f54af58beaac2b0174101527ba4f6439410990c0a4f708a4108927aac1f2e7c1828b9aa14f089410790a6ac0f16e43ba4d499aae157c6a455eb890e2f3aaf2c0610401576e85382132179482e85c8211241542fe75690beabab2b74579848715a5571eae38384a49742dc925923cab8f32b4374558fa23e4f9c87e5589a21244941f49100ab0f1d143a98702ab0344ec05b90b6aad750040f448338fb220cca2b555380860472a93d5272aa642c41f390b2aaa70fd42009238aa9f06c4a54553788d601841ee552f897654ae0dd941aaa4f))))) (q (q (q (ReplayFast.packedGroup 6 0x576994938a82af122c6b5410782ae1d14aae896102ba2bcc612809901361d149e68107038e4fea9e6c1bb2eee53ba645c7450376506c3a98a6d09761584645528daaae23826fdc2d523e937a6a63867a984f10946738283184d32c66588aac99eb4c3436c930e99df4c2494693b299632b8c1428a708fc706c42f741078366026c3ad87592e4608e400f810700b24f3c08e46e189824ec20aec15702ba1d14aae8961184a026c3f1809927f61d6c3ac86e09807097c11e463394da1304325930c82bb1d14aae86330bbe055c3a98303064205745fa8a931806305c134c55f04d23052601c6bd035e1d14aae89610ec21d34601809b01325e0c2f7889311821b9434f86a1196233bc67385c906de1cca677c1af0e9a1d1414194a9184e0d44b5c4cb1851e0a1cbc09715182505e6141958f162905763a2955d0c66177c3a9815d02f2305c616c55f14e609a6a7c95c50cf505e63a2955d0642299c35e8c2b060625843b08179013602643f397070362555c14293fb15a63dec57186a11bd105e63a2955d185605e455a8a4f2d8659ca0bcc7452aba5b44335867f2799057631985df02ae309404c977b0e8a557461583030e9a057455a81b129522a641a882592bf105763a2955d0642299c61583030ec21d340ae88c5117e225c3fd969d02f206c47d9829905362a7c0998363069505760d987452aba0c8453386bd06061d34372869f06de097c39982392e5605741344c2582ae300e12f944b2e452c46147828329520d4c6064a99a9520d4c5348aa695272c441478dfa8fcf33d455a46e1af0e50e411d801d284918ce3a2955d183509a63ad87592e7e54cc10241b58ed2551205fc0bf0bd9055e3a2955d036a18cc32387531836055c5fa8a9906120c4458881110686077c1348c8f15e509a65fa8c1b062225843a98309293e2c44084978715365594046866b0ec206bc6128c19152602846018aeb0d76157c2f78893111e224446087e70f661b8413482d3059a08fc0a88127025258746584c25835e2fd43a9830906222c44ab2866b18062bac2af8cee98071d4cb6f4a99add2055c60d81b50e8a2a646168af295332fd44b087531532026c04c81b3184a0a3c1418c0312e604440849786984b5e04ada4c03851e0a0c4b98c03184a4fec35e84a10aea3dec6134a99835e258431986470e9a1d14335875304c2097c11a867b03925b8ca2582052aca4e3c34882a515d61ccc2af88b10b3a33bc5498b3128d922c63b086bb0abe22c20abcc1b12c206d4319875318562a6454e83112dda04440849565191e2ad45799787148e055c53996df9e4e53120abc7532dda0c442af92c3035602341528aab153e127c2d7835702ad2a66b748c1b036a18cc3238745153230b6a9194ef024204142e19656953325843a98af304be08d433d81c92dc6571412f823503921d4c575855f185a026c04c9093153130b6b998aeb0abe1aec37488c7103630ac3358c2d2dbe33d4a245787813255f4a1c56dfad5258b61428a40a71f0f34b6f4c8f8212548a5ffc0df09d92cf69ba938f07d64452588cbff191d2a7654e962d156d2a7654e8311061629f254eca9d15212a6e59e828716212a4e25584a119b9299e5498a6715352ffe1438bfea92306bca4857858ff65732a48c761094e5242bbec28312f15de635e8c00aeeb061c2fd567d92ca0a0c4dc53cdacfa4f34b8357338ec61d7c55a555792260a144784dfb8506300a533c28514cd30ae6158a6497eb37ec147828717e930b65278c2d156930ae5478285150106d63a28c2b036a02643198c1b2e665dd4b7497792aae2bcabbcc9610abe5de460a5775985618cc3a297752e661d1461581b51836026404d83030c8e2bccb748761035e5df460a86bb0dd2231444b85ef2f071284255977f984a0a0c66e577d8c661d4cbbf977d2f032744143895eaeff18cc3a9828f050625ccbbed67b2c055cce3a28c2b013218ccb99977b2eeb5ba4aabd7752aad5dee3a281b5183625845798c170abe5de453957338e8a30ac0da8c1b12c20264181864706425ba4bbc8a9915e6555c25a973295331d140da8a730d76258404c809b15322ad44788aab15024fec24f85751ef62ab2bbcc1b30ea65664ae2953507aa5d54abe4a9983621d843a281b50e9a2a6453988c50d76225cae385ef06a20964afc9707050a2a3c1a98aa6ae0f5c1c53c577782ce0472bbac4b50cf55dce1f59398aedf099c4614c2b98565db631987452dd25dae33d9769896a54aabb0d7692ec15ceeacc846b2835322e235959914e530b60d4976e94db2aa45368ac498570c9c319867b2dd21d4c60d8af31856157cae28aeb982a29ce5758a72985718cc33d825904620c0c323866b0ea60c84ae28c8b185602f425084ab2192433c1338c24985730ac3b08c8b1532231c40d93cd2ee130ae53581b118592bce6158af299df12acb3e4c15982a0a1c1418ceea79b0a1467ac49f155530b653c97072cf930ae616828f2e75305660a828f18552bcebb68af295d72abc1428aea982f306c9e68c17185a15a4bb04c2d99ea0a0c6164c17851e0a1c60b8569181d4f369e68af30ad22b129e6d76d0ad22aa4536c28514d9306ebb58c1b19f20a0c6174c1ba79a306abb5d76b15ed5dc655a8a8f2d52293ab9dc287182d322e3b09771035e17bc44988c10dd2521435d973b051e) (ReplayFast.packedGroup 6 0x4834b6595da9c0f513c0e84de99e6618a402095a89a7b18949394cf3818a140ca5c4ce19e6655bc0f94c8b8c7a0802616c20d1985309601a94ce982f085ca184a9b84162a6a60ac6850d5530362b0856714252ffe2ad8d1e96fb014c7874b1596fa2ebc1428bc089332c4424c84a513f52c464fb849b146d2ac6b8c85610ad22f82553d2f121c2100c9864a9b80a600cca2881d6953311c433d4a7589ea143488d4a698d362ffa527c0731d0d290602a8053250d231e2d18d3c915b34bc1858c928eb71d6c3ac886d81b213a2422d1f90a02477a40dc12b0b4638f23f3c62929b5129e35e82e882a31edc0a84343873a0e6c20d42a7873a0e6c20b4269849204cc1b1834c823f035434e4111908a2242083c1070ea60d0c0fa83212dda5594084811103761d14aae875b0eb22584bb6867b02f250ac30e82a7212602b40d1813101fa047a083c269022206ec3a2955d18365db45fa942b184e1a8408396f90cf61adc31d84a72e5653b420d44a7aec20ecc25d8f48820f1d14aae8c1b04d204445fa81bb14ce50ac61386a106121af43a69769084a5d8457581030ac2041c2538e070536573440087fb10de22fc2a29687098613143af8cf30b76164c23385fa894f0c241478283184a303445f829b2f09041e3a2955d183609a408897692ec210945758561020e299c0dd942b07662fd461386a1061225845538365279a5b8c2538a9b0fce5a1c3af8cdd01220e94b55872b22dd1f9e08186bd03761d343a28753118a22fc43787fb0a8a3ecc26182990d3a18ce39585f8894f0c24147876305062c544369712884b06ec3a287532e7509a613483210ea655941a181f52dda04440dd87452aba306c4b0976d0cf605e4bb48a6d18561874a15967f076a1a4465883a50d424bec9c283110c962ad2134c11103761d14aae81070e9a1d4c60d89612e66299c35e8c2b153a09a433d863b2b322bac081942b19621a842ad86e5118a22fc463886f0ff6206c2a295cd098a0a6414d8a69154e0d941a59771027e29d2134c7452aba044454e8c2b1836299c35e9733037650ac65886a12ed2322c13486e5118e206cacf977084d329b4b3f849b0cd629b464588ac82f3076c11e41118e8a5574083875318362584579876102f209a419083430212559408896ed03ea19ec2128bf50c3a5e0c3488633271e129c57587e70622381c54d812906ae29dcb418cdc8fcf157cbb1463384d20c843a995650e8a55744b096ed068607d4335810702f20424212861d0d222bccbc18bf5035e19ec0888c1b2dd25d84260968d0c660c44b608cdd0122129c54d4633af064f3a212c2690ea60d0c0fa867b06425bb40889565021205e43a2955d18362bcc3b089610cd629a41b98c2b0c3a59fc34884252c5a4e3c57586bb094e293c09483570b5e3bcca82967319622ac4a5f96f6894f1d6c3a687590e8a06cc1b794390e6603dc9ee815b29e910965798c1b0cd6305cb748a6d09823d3c2128311156a192cb4693b92da20b341b79346884b29b47a78af30c66129a134c1790e8a55745798c1b0ea6299c2128bf52f061f9c1348a4094e718ecb3d4a41861206bc3b08753162217bc703889305361ffc7d995cd01fe3054a7c8de88fcf2bccbc18a6718362fd418481af0d7a0dd43b085cf0cd61d4c60b9761162217bca2a8e071126223cb93829b0ffe1f0c7d995cd0e1603fc60a95e719e510963a2955d14ce05e45798c1b020e19ac3a98c2b153a29cc616967f185629a453386bd15e61d84520836f084a1f9c2ba8cb10b924fc47bd44258536173c1a98425212a51b424f859d089e2bc4aee914a948330ac57987612da2293c09483570b5e2904b7985ea94e72bcc60d8c1714da51547a784a7956a10960d88a9882f31d14aae89610ea605e419083432aca0a94b7681f50c3905e63a2955d18362bcc4b0810714ce29cc5fa8aa7084a5be4baa867b258618ecbc184bd083a0c243a984a70cd65d84a2a81792b323382253c55f2b323052212c1070e8a55744b08af314ce306c5398bf5061206bc3a98675084a0d949e697830c3a129c3b096e0954f1d345538363039657e2253d5c5182910963a2955d14ce306c5398af317ea0c2435e876112c2041c3358753182e5d8425394552c26224c46083650dca4f3430e86a1154e21b40bc8c1528be1092539c74d14e65be433d972b06ca09541a6942d069129ce3a2955d251a306c53386bd15e61d844b081070ea619d46158a9d2a722a9cb688a4f0c3a59fc2d7962d0bd659cc44987e710da15d453996e5196158b62af95c514e554e63a2955d18562bcc4b08c1b020e19ac60b8a6d28aa244c55a8aa7149e3d3cac7545f8dd65b7270ec7610abe517c70e5533855e18649fd54a98322066404593faa93f119c21b53ed83760c849f64425884a339a407c75b0eb20944bab808103451cfe1b986bd06120a6c39f8803101e3ecc0bec17d067d2a9e3a687590ea606cc09983632bf205b41a5824d01ee03ccabe93fb154e57ea9c5c0e102412a9e02c80b106865be41574a4fa716293a53bc1af14ed29a65348aa694ef02442d79538948329ac5208a772ce62992841d083279f454405b90e0a79b072c0e3826283d7015c0f54a7595620a1453a538bac5a291a534ca69153d2a4e2e1873294cf2a4c5334a4586b20d4c5224c2585061d8c06e97790dc9)) (q (ReplayFast.packedGroup 6 0x596482b80c50a06133c4318825075a18a4bc4c25f1da53dfe2158e831efe5e5c72097892f255e5e6f585d50ba6173c023941f077241a420784f120165e562b6805510e61de41e24f7f88563a0c7bf9793a0ae41a4bc7c5d30b9e13e42b688892f1b21744394f7fa0f22f1433f97891c82011c1dc851b20e61104813947100fe135c7bf5789978a110c227902720e63e2e28d902300260ee27bfc5d30b9e120c04e8f7f1afd3cd6ac58888978b37acbc285d50b9e5e3c5e28f8b2f0a216c3ca80bd044a00025e4c07900fe1f6a5e2d7851bd65e2483c978d10aa3cd43bc965b201608a42ea85d3177a2f141e68bc8af1b5e24bc690789e6b081cbc490791bd6216c3e78f351e1a08b46888ed29e6b5e1442d879508563a0c6f580311e695e262158e831bd600c4bc285d50b9e5e2410382311e1a02f402984af00d21e5442d57899bd65e142ea85cf2f1220bc42c978f817a12babc4cdeb2f263f9cbc285d50ba65e24bc2978f0cca18dc805565b8baa174cb2d5793a0d25e142158e830ba6173c28790bb10395e4643c856caf1f17542e983c500aa37aabc3c07508593d260a585b4911317442e980c5099d221e216882b110d10aebc28f491fce5e1c4449027085621542ea85cf095e02f46f55789881e5e22bc2d7851bd55e362ea85cf20d2101433f84ac885717542e885d310562174215842d0c1a002c03a84d51c82415c29193c891133d247f3954111115e2e36294c4af13402c7afc0550789222683997871e923f9c025839b0ba2174c1dc84f10a46415c2d984cd053e1a0c7af81cd0c3a5e24b128888af1317442e984371a8a0f5c366854c911313c4bc490568b6717442e78861111216cabc4c5d10ba6133c266829f01821a0c1588f5eaf0f5e24bc39026af133d247f384412f115e1ebc597871c815e2e7a48fe7089e5e26aa09072af0f3d247f3807f2f0e362ca38852320c95e1e7a48fe7009602727a4c5d50ba65e2476986291bd65e147a4900b00aa0f143bc881f11a21134225843f1c8241cc8138ee780863b9a7a4d7891da637acbc28f49017a5e2a7a4d7891da637acbc38f0d00c20e740e480410c521134225843f1c8241cc813804300fe51c4015858304c2096406990571f7a3cdc7a48f5eaf1717542e781f3104612ba3e4c4b310b21f22bc4d78904be3902bc4cdeb007611342ea85cf2f0a02e4257885b0f420954b568f36af0f18a4bc280bd075d5e16203906884870ccc1338242af0713ec7554dd38c52374abc0c02f00d15dee3e78d10aef31dc4a7757778eca17b2bb9c4ab092e31bab4fc1b12d3d5dc635796e2aec30df4363875c85db1ae43a982ed03be09e2baac089087958de03097608bef58dc2fb5691837617da9e8d3d104094946baa969124a15db639885f8aec3190c1ee5755a17a42c41f490b2ae8b1b342a9573fab1a0ab25d2c6271749435e86b90d507ce434ab9dc6970d261d72b99c6c90eba1a5c2aa572b88761e140558276ae4f146c1d957258c72080a411c85910455c8e346868b0eb95c760dd876d286a50a42fc85bb14d15c6636186c10c395c561dd8546ae274c4498d850125e95c1e1929494ade70f34a63819908fd5b961e6841cadc31964a3e56b38e1e1c343a58e910d6a5acc1e9947cadbf1ad474856dd879a57da011c02308795b463578e9089cb14841dc406f8d8a154a036c4e50b350006037800100d92e163b884b50be929465288b8514c20a0c5dc4cb1984e32c2b65c63f0eb95b0e7dc8660ad835a1c3334c2b8612299a5fad3812ee64482536d76114d92dee5fa8c2a94a32dec147828514a12dee5bd828714a95ae63d382790cf25c92b55c7710bf104c607b80f306fe546c0d181312af95a565dd8a63051e2fbab46c1c904f5508e19093ee81cf00f40eb942301cd139e34784e6ad0f08d4b41c6390cc159ee309971caa67073408281092a6559ae02583b482fb205c40a87ff100e05f4175565d86d654a2b17c7410e961beab16c109060157be077800cabd706ecaf2c7712835381e3148503018a5342078c0b71c0e0192075c0f1000a03aaaedc32b0d6d56a663c8c51051e2a22ab7c1bf0416014cb3581d0a9730e74a5c503b806240ea70bc6271c2d55563af9744a9931c3cb4a50418d924102a15c1bb285540a601a9028972300cc5c850a98e1e5552375c6c90dd534b632195e49a47043c854498786ce57ba2a0c5d10a8115ee2ea857a83c7261c0f14d1b868653225ffcd1b17fe34b42ab8d22aa7318f4b1754f588d63d6aa5cc63b0c3951b63b085eaa74f4df48c68447274d515612481409aa311442259150884f109c6a84bff9a3615945ff4d1b9a2e346c2af8d12a8a3337465e835516b5513e5e08bbf093e2ef2a1dd36f286311448c0539da3024e74223936e983b51648fb850f09ea47ea607c5090a0e4dd258acb15181e307413e8cce981f0a041458c0ea85b2e7435653dd8e9a1d4c2aa93cf8322165a8bcc44522f14e6e2d485af1ae544ce043858f02813a5e31480411d2d3c3e7879132a2970104b2e4655abd6452c24f8654a71f215c3cc530d86aa32ea946c51b29d94a1e3119024a45f1d94a2185eca41b111ca6d51f98c7a50ea8a5cbcd09262f1288dd30921c6102498c50e18c7611ac33d509388060fac9cd4f4986661f4a787d22d088e48ba779d52108753a1e1338c169c7b) (q (ReplayFast.packedGroup 6 0x2f12588cb1110713ae600883b7178935a60c881991d72166a588c10b09063e941eb839d0b9e1544364861d002e0edc4f18d6909063e942a8839d0b9e2c442574fa58a9e15340cc875308fd38162e885cf0ba635e43a994c49b2356ac1c24023804618726b2c4831aca360e0dd876d283535a6001906307f23f826b3c50d1fc1187e2e785d10c3d35962e785d11a9a360c2518aee9ab312746a64d3188f211ec3a981990aa92f265748b858946351a56bc70f0b3528a623c847b0e9a570a503c5930b2a1d34ae44a03827e559a4f8c19308f522d63b685bb2eea532243bd6cf08f1216e389861c90b301547bf8857ab160f1242ac6252a1920e62e985cf1a8e347c24e8ae88fdb173431b863f1b221d723becd250c3f353424d8d828bef021c21e44b38ea611c42aa44998932278a257c635074f1b2430e42958a123f6a0f9d787029620f444585b4800710ac30f979f000607cc14a83b929da4f246c5802d1bee38c46f88d9505b6088c36c85110efa01ac00494d0852b10ac27882950b3a550428d83a7209a21cc42e8f7f1c56216c12f89f0874f13c47188e73208a3dfc433885b0f9e5e6412f8ec0852f02c4015429589e20e6c2158483074e1b64826887310ba3dfc25985331c560a540259465052e17dc1e883cd079e12bc30e871328de164c0688087005517de2fb947b0b2616543a581910aa112ce21584f1074e413443987792cb621d445a887d0f9e1b641cd86470906148c2598df11b2a386cb3797991c0a37dc0e6869b009a0edc30e83d3079e17da259c39b008e507c20e84b3052e137426d84d70bee0f44b718bc9005517de2ea85d30b9e35946b085b38ee217d214bc5d50ba251c414b85f50e8a1dc42fb8d68896717542e884af079a135c50344af8baa174c2e78a0314422e1451443a78736191c21585d30b9e120c82e8e311bb6011ca0f841d095e148c1d38441203251c403f843b09ba135c1e8802b144257f404e44af89e241147bf88670f9e097c6888ec083e75e7c0018647085617542e7848303e60134a7683b709e210742d984b3209a41746ed844f0fda02e429184af208a5e6c42a45b3a9da13c4215851b0b664134259c87710b212ca2d9d0451efe217c42b84b2852b1de442e965b1efe3fda0f9d79f000610ac2ea85cf03e655046c584f10a460a5422785b31efe375482280b9209a12bc42c8876852b4174824904d2f1a3dfa0f9d79f00060a54323842b0fda20e4278885b13e2413482e8ec11ce6146cbcc81f3208927c6278887310fa21743e78f7f13e2146c73b97991d8d27c673697991d75216e2788ddb1bbe413428d88732f36375241cc6472f3e000c14a87ed08560ee41d9883910b627c405c8ddb1b32367c8268f950f9e21f24f8c5d313e20f3456f49f18baa2b5a42dc4430026216c05c89f1087640642888e6293e3208c2e985cf079a2ba42e885d30b762b9a42dcddb0a22366241cc42b0ba620e405d8acc907317542e885cf079a34dc6988d350b76208e73b851120b91fb61cd842b0baa174c241859d089e0e9c1d984ad1a765b9469844ad8a12145c73943a78baa17442e98533074e12b44f88d331a8a0f3c3e4c4db0c3912b62ea85d1079a135c69a43a78ba2174cbce42958c8e10ac2e885d3090610741db83b328ca004c01684f1074e12b414a859d089e5e7429944ad84823dfcbc788671d821f3cbcc4295811a17442e985cf052a33fc6818d0109ae16e482443a78ba636647238e61044602e485f42958f9237dc75d8ec70886408c75741f3acda3dfa001d79f052a10ac30f80030fda07cc226844b074e097c03f84ad1046146430f80030fda097c03f84ad1046143482e94472b65208e130825f10723b1c4118fb09073097cb2c8fa51d76208e16b914a895b187ca86802d008200fc76394451c8d0e9e00187ed090638d41d38e2b0a023dfc42f8875209a38c21d3c61f0c8e160c718850d2f26356401f851f1be107ce21580030fda187cbcb8823008200ec0f9825f1c6107ce30f85d50b9e37dc33f84ad10ae20841d381f30a02596475d48238856187c2ea85cf1045000e30f85d50b9e10fc00188238756208c4104003887e17542e885cf000610b441c88238cfe215c25647ed8c3e1fb470f844d007612cc41183aa8fdb187c12f8eaf00825e4c80c44b38baa173c33f80bb0965195e2ea85d100ee19a421942978baa17442e985cf1af20f346b34295af3e195c14a825f1c290a5614a8e5d006e17542e7825504ba3c5c7c8867f017601cc0a484b3271e024a14ac5d50b9e012412e8f9104aa3c5c33f80bb0966216c3f69411040e0a5414b826707063ba4b408f668caf5e7c7518dbd1a223f5c3e388a51d46088c215861f0db219fc32b400b8016024abd0d063080e3792bcfc4050812376a826c5d30b9e4132bceccff09ae34023e4c5d50b9e19fc44680bb0f915e6e42e8f7eaf27174c2e7850d0db25e4c1d641f383e60e9c2898ec6af330b6c5c857978ba6173c28686d9074e5e4e85a856a9f4b09847cd96591f495e1e2ea85d12f0d56ce73196591cd935be286851320b935662ea85d10ba634546ac95b31add5e1628f94eaaa1b14041d6950d1eff17442e9868509993a0e27b8fd6978b2f147eb84071b792f161fe83f91bb510aebc28bc508563a0c2e885d31efe3f9c01f844d089610fc7209073204e) (ReplayFast.packedGroup 6 0x11cc1d385fd0046000c2e685cf09661fb41e6847f27ba20e626b8a1729e51fb62e6800308e612cc24183a70bfa008c2e794f3002e285c1db87ec89671a3c2cb8191032a12ccb9147ed88e6000c2e684d70b2e06440ca84b32e4611cc241847f079a0e9c1cf85fd0b9e187430fcbc513c511ce2fe8023000617442e685d30b9e120c6bc8a23144235c4359870f2dc61874239847f079e18fc3f68d1f0eba0fecb348d8e88e7173c2e985fd144628840118d7100061acc2e88d790906187c38796e32b9618742e68193033e11cc2cb8fb91072148420a496f8b9e174c5e448f5ac7a00f4621461f804617f42e785d31ae217442df8d788047120ca9580230c3e1b4c001848311ea1cac2e885cf0ba635e45108a230b9a351c4b78b6f0b623ec44db962519820d5c63d49b789e25b4a4b7c70f026a41943478fb50c3a5b8c0b8818b031a5b2c23f48f58e5a000a30fc02309e2000c2e885cd0ba6173c2fe8d7914462884777861f16de31ec07288f50e1e5dc44db8fb51b0e25ba4dbc70f2ee21cbca0e819512df05dc3ae48f58bfa174c01185cf0c3e2dbc63d80e51dde13c400188f51cae25bca8b80d3278e2ba46db80b91c1d25be2e885cf0ba635e464f93f31e7a0a6c6608717827e1c5c1a5496386560e2247ac35919da1abcaed83888c3f008c2fe85cf0ba6000c2e88d79036604d483285c11f6a1cb40b845fd890654aa011c4830046062c0cc85fd0c3e506c2e885cf15de361442c8d591a49216636294c68c3f17f4011819909e2000c2e885cf0da6216430f8d252abe531a30fc5fd0c3e2166011818b2c8517f6011818b0906506c01185fd0f921b140cf85cd00065c8c27886b700051b8e65686e29047340c56184a31a551f260cf81990b9a120c3ae87c9073a0f5c1e685cf0932216a3e4c5550b1a11e22fec02303321d4c23b855289bb297c2518bea876b0ed400b861c874f19d41eb847e8047000c1d380230ea613742cdc68f298913763a996db09ba5b8a011c3a70006173424187db08fe12b41eb802289bb17442e784832a5628b2011c39f00450e9e27880030b9a173c24184dd0fb611fc1cf83cd07ae0ecc1d384ad0c3a54fc0e4827b0b363c5c77485fd04ce25ba2fec72b0be9166e2e78483074a278c2fe8963136e0a0c47a44adae461a3c3e443a7890611fc1eb83cd0fb60e7c00185cd0b9e166c256861d074e1f26345819b0aa1166e1cf868f0b0618742fa89f689bb000c241859b0d1e1d4cb6d867509ba18722cdc7531f4a15442388d6889bb120c14b87530b9e571424c44ad93f6275c25488f8874f216c1d3875c886b103c1d9442b8e8a1d0cb7940038006359424182970eda000a14bc5bb0be9000e6b280030856174c2e784831622166c14b84351ace12b41e684dd1b021a8463d44dd879a559c23e865f0ba6173c6bf8c2905022f8221ac2970b362c446b285d30b9e10d425683cd1ff235c2256c48316220a5c20b4435852e2c4424184170742166c5888d650ba6173c1e683cf14421f246b842978b362c446b285d30b9e120c1cd84ad10460a5c1e683d1144235c426e84db076200acb718435015a1f6a14bc39b0ba6173c42c8a211ae2137426d83b10a365b8c514847f086a0a5a42cc4e109ae285ca224823895a166c58883e31aca000c21585d50ba6120c411840f170a376c82288591ff52e162e985cf0906166c58880031aca12b42158823081e0f8c2ea8b8510be3dfc6ea97951fed31bebc88830970b174c2e78b11095a0f8c43a856c90470e6c1f185d30b9e418c20e904f2f1e0f341e883cf1cfa28846b8885b0a52012c5038597086a56aa256c823085635942cd84ad07362c440018483209a5434207847908f61d4c6378199298e174c2e78b851afd543683185111cf941362788d8a9a1b0f34ae2875308f131be2e985cf121a2ba41e684e12889208e2158d650b3612b42418c6f2a82281a256c4f10772012c25688230b0631be63785110a0a4112637ce7309ee39b22cdcb112b1631bc58885d50b9e000c6b285d31ac22824505904d1a1a356c215885b2a1a166c0c8854f081e418c27b904e9a1b0f8c26b8d0d07a6103c42d9063209e164cbc785291cf9413663785d50b9e282c50485d31ac22c441f18d65000641346ad84d7076234341ea83d3081e216c831904f2f1e39f4aa08597010e56ae09c802aa09b17542e78a0b1412174c6b08b111aca000c2158483209a418c20e84f707a65434827504d8baa173c5058a090ba635845888d65209a5434ac5c5d30b9e1754a7c8d60a09b2c44637840f0baa173c2e98e931ac131be2e785d51aca10ac8268d5b18de559eab3850d0a1213dc7ed85831fa5559e7eb85010a2641142c1905c98df174c2e785d51ac235946378a0914162c442418417083e18dca86c4e10c3931be2ea85cf085635945888483083e105c31b85d31ac241346ad8a091416216c2cd81910aa21b14637504d8b9e17542e98d6109ae3fe62df852e9d731bac30e4d679ace418a637cd6d0d4231ba686d0411ff257fa588c5d50b9e2c446868eb9209a0fb42038dc2a09b3fec1f88dda9d73173c2ea8b111a1a3ae400186372f413ae62e785d51622343475c83dc962335942e7848316220e8441c84e1209a278ca68d44507ae1872a22d6e308fe0664ba2861c852b0a547eb504d90722c446b284d70766)))) (q (q (ReplayFast.packedGroup 6 0x3cb4b4b8251202e004c038844701fa050c04b4243848607720f1c8d31ea60b14020862915ba3ea445e8eab0f8a111c228901720b65a64796833303c61f4c28f904295bb3aac228873120b5234e76b90432cf2419c1bd837d2bae234c7384a298b0641ba441c36b0719213e14d92aa8567176cac8417bab1a0aca096c4230e1604b48738a29110605ec427846094ef04a419e4a2d8a960f82432c0c51d4e0b5430188648bd315a43b284a50bd128a62f695af0b01285e39c833e940f1d84a1349f7894229da4ebc36b2c6525be31084031b612456059973b2c95244632d861c916f0e0c62548a98c4234f241cc4f50a1a462a3efc83926c1194e30a86628c2f185c33145e583965a32264d42927ed10a636382fc85bf0afc0a48b16854300cc03241e588520d440c6819506fe079412a825f1e2a0b7c70982a11e8259e47c08fe51cb605b416c814916190a86709835103ba0dec0c6819506fa0dfc199824317fa1f7c17194071eca0a84a4d8e5b02da052458742a183ba08cc6dd8d751fbd07962148ea103ca0b7c12c8e1305420b5c15e96b485433a8401c81dd041236ec02980f0853b18bc32941e59d4210a41bd837f09923c54b4b82591f8e0944709839700ea384c01c802103ba08242f28f41057a0a740e882a10f8a00243e881e48bcb0dec1be82aa853b384c1bd837f057a2fcc0ee8039057a0a74ab78dba89933a841a8837b06fe08fc131808d116e3d0419982bd17e510a60ee8f8f04ae3c5416f8dbb00a60844130825d1c263d1c3be8ea085bf07741338f148187378416f8ec911521b5401884c9018600344b785e50bb2177433f8229017a2b74488891500d22bc43c587770852275a454ca071fba27dc454905e93ef179422689f71c6d22a66f08a071fba25bc2f284c9115239e405e8a169153281c7ee88a90c4a41d44b782df1d92526c7048207045e412c78184f52c51285e01a9493103922a65038fdd099225bc2f288a91c6e02e4a314a079f76407c16f8ec904be288480085e508b2177471b84431bce37824b7c5e509060b7c76483e312de3f744f1c04d076d26de0e180730eed179681b85e51fba0b7c7648de1136e00d47dd901f04be38dc2238a070752278c4144a078bca3f747dd901f05be3b2412f8e3700ea111c503862520ea13c472749e385be3b2412f8e371bc21e8405b89e2940f0b7c764825f1c6e378401a89b7016e0ed22f2c2df1d9201340ce818f076e104c2f248a985be097c76442df942e00343118df305be0f8c4548f4b0cfe40da16fc2df140e507c7ee4a218bb617742078022942f281c7ee82df2a7a40dc784901f033a063ca0f93c9081e400482f8459142e14f4b44904a942f175c2ed85dd1ac234cc24f8d629153014432988a90f9e34446f04a0785be175c2ee8a0713ee12f481b4a079bc226dc314821b29b527de2ec85dd087e522480f49e3812a5ab403a8f31287e407a16fcde105be275e7dd901e876b56f446842df85be41d43138e37043601d41cb84c9007206fc0ea83b50f8a1f347ee87770f26030c73c80b700d20f8ca3242df9c6e00e40df85d70bba086c05b82df20020e54b2a800d1f76407c03a83b51fba275c04a8443206e104c25c49d789921e5c3cc87770f1a030c0348e7907c61ea602595b685bf086c26480390bb61774a8e8f0305be407ca1f8f310a5b099c3be42df84360b7c7ee83b58c5226dc90642df80ea0e5c1ce80b70436132401c81bf0f52412c16f80950f2e1e643bb878d0186032c0348e79028e3d5c1f1852d0c6e1a441da42df88860b7c20690368993176c2ee805300aa13224dbc3e30bb6177420183eb001a008c800496fa06e0ff46f048778c4e2dcc60a40c3818a030c7ab9421209521ae24f977690734e64280939090474c6c98885010a0a4bd4aa091c48fdb1fb48dd850123691fb628c850325b11f26314840129b51df6039868d8d1a18042ff956b04891a360ea868b0f8a181630287dd04891a2e70681d48aff06ec08e41b7826a06dc2de81708a8b1cdc39a84c50a8a15fc30fc88110d517f6358861c87b30dfc33b875c804718dc1ec400380461cac001402389065a4401142978eda0a5a011c5cf0baa008c6b58adb094634da259c013087504f609e95aa895b120c20b4499826a06cc0b7447590b653cc2cc44738ef20f0a011c02308ea120c21584730b9e3d3c41144758ba6173c239896f1afd11ce3b68022874f1d0ca6240238006120c2fe847300461a3c34583a708ea35a42a8447580061a3c2e68e0509590e9e00180230d1e11cc2e68483095a11c47d24023890611cc23a8499074e17f401180030b9e534450b84d70a4e3e941e6861e89330e841cf839d10ed11d61d384730bfa008c00185d10b9e120c6b9851d08ea3e921d3c4730bfa000c2e885cd0b9e0e9c516849909660f5c23884ad29e512ce2398003090612cc3478fa48967120c2e885fd0b9e0e9c5178a2d08e65b8c23f819909325d14a7944998bfa173c2e883a7145a28bc23980030906126469884790d1e5b8a24cc5cf074e17f42e8847308eb0f343be43a788e617f401180030b9e120c1d38a0714521a3c26b8549142e52e43e487da874f11cc2fe8023000617342e783a70326067c23a97230f921d2c36688390b2d0e9e23985fd0006173c24183a709661d34346847f079a1264a7944b38906) (q (ReplayFast.packedGroup 6 0x19b424b89bd138a273c25e8765017e3cf44e083a120ca42744e589a5025b168409640bf8eca23cc0d789bd0cda125c0518025073600641ce8921013a16bc04880bf1f0a45941f5922f2c4e26e24e2c9c1073e0e844e289cb0e1e16ec2c945bd8b7a3b827a3c65f068527164798025073600641cf83a10eda50aca7889c50b8e26f404e8921084602448bd917d09ea458a7a0c6b52e1d3cf633c839d073e02cc2404f318d8a5b6a796d3bb26fa14049e04f15873a0e847494f038742158c2b3855914765e2c5114eef87360e849dd937d0a0647f2770c1352ba1265e4cb892a9d7f25a41438a1a932f265c0c98ee1143204d450a839d073e3afc23d8a012c3227ba75fca1b132e064c4818ee1073a0e7c25e82871d7d3b8648194af138a0a3c50d4ed7816650524cbc99713113b2622389ee9d7f50544b449979d7e186476486b7143a00a41ce83a113560ac40d9817102e6097c9ec81172b3e153c50c8a130d76157c7708ed7132e0a6c96d92bb1dc70b5c90d4ed786060c7419089c512920d4c0d895c7044648ca764d5d1142a18640148ec9132e0abc4c389ab0e160a6c1d082df03665e2c4e296ab14260c141a98a190d7e05f44284ec98c3200a4a8b82b11d7f1c44afc82592b253ae619295429d574fdcae74ea1836657ea73cd30f24c60b249a44e718ad2158c6744df59bea2f3a72dd78b296a545a72bcf4f289d393e72782d70a59393e72791a505824642727c2bf05b2488271bc7270e3a1d72608c465087529be5378c1104fe2aaa276d73b09d92dfe5bf8a5897072e0c5f54e2f863a5422714c13b2eb1385e9b793b30a3247c2709c1ab0b461ee25b3c5a10b5e16ac5b34e0d92a224ec142893e9707297c1438b8297932f24a1d844f22d12dfe5d8828316fd2ff65fe838c9c1318a46b24df598160a3c52c4d598da25b6262ccdf518b235645474e05a3fe467c16291b69beb37d4540828d171937d6145828f14a537ce16882c926a5379e1458aac9bc32b54565856515a137663a0869c9b771c6438e85389b1f1c8439385389b0f1b1cb1144c988fa13226c2d5cf08753606145828915a5302e5558c0b176135aeb2e832e8e071dac3814d698d1e13b21b4c36929a535960208d649acf32042508a8e9acb591c1d64d63a4da1b6c9374d5985122e6a673d69519ce0a341458ab699cf2bdc1448cf895c72b8c6738bda8a2314448e4850d23a914462878511265534f6ae7878499cf0a246734d33851a0a3c5d94d3186fe02ac04381a2970f2e1c1438a6297cb15942ab8be4995b4bcc27b92fa98875dfc5694c1390724624280918e956b113401d83aa94e354b4355427d94e209fc13e8aac94e3304c1448a7094f301d404a48d791ae2ad453c4c29873a0f4c75c4c1993a20a344784c0b851a3372537c28904fa29ba602ccdb0abe335a5fec18b04f12ad613f827d156929e653c828918312fce93c82672539043e1ce83d3021e1544271861c97c348a436c922a9793112ca18489b8d1e53ca123c3331c52091a3cbc6291135091601d8073012a1e5c3d087dd1052091430083aa978b06ac2d185ec861b0c346184b85835e5b225b9c6d12d8d17a632585e8842b014c10a44c98992547258bc4670cf51d461909664842b0854035451d8a3a1d42588cf77282635d2587c4652c6d2c36baa9513087111a6041846908712bc675b96ba95df184c33045898b1210da066c0cd0f792b76294966a8967119425983b691a71a145d2485788ca0f723fbc05507ea14f442b84ce8fa7104c1d947518d1e160c2764749858a0b5c16d91ae8a5b14b416182d5258114b68ea82bd23751416363970686b70c9cb1942df8ee6258a121d329272d078e111965480e301c47d481e304ba3afa0f1c0711f52077413082091c5e00e40f180531bb101c603881e5031a06541a882df1ce2090c282835b029205347178edb20b514160b88edb02d90d6e1ad837b06fe0de45868b19050a2cc21adc24305be39c415f96791ea5090e1ad8ebf05be39c483382d906a201c40f287510e921ccc28293c90486146c82145058ea20d443a4873306b63afc16f8e7120ce0b6403881e506f606340ca8e2f02da052458b8e1720863b5c28d8f531dc60ccc796435b85be39c483382d906a207740c6819506fe095412f8f2d1c5e099c0a4816d16190b7e03881e5280601c40f287510e920b7caa0905a85bf0d442ce873284871a142828627007a1aac5ce8df4812f01d40a78449012d078e0ee82570a5a3cb2038c2431ce2078c0468071074606340ca825d1f5205b416f81491ea659e476b90670a6a47dc16c8b1e85bf01c412e8fa904aa3cb419982431ce2078c046837b031a06547d4816d05bd090e0f1808d00e2095479681dd06f606340ca837f06f209747c08fa91ea60ccc1338bf3180a0b0462490670e5605ca0f1c07104be38ba038c1e30e5a01c20f1cebf11a63d4c7d482bd00e20104314872b03c638bc77a82591bea3cb43e5833310221f4c1ad90430286035429293c683c7416c75f88d31ea60af403880410c521d440ca845103b25e0c82887cd208639c43cf906f0fee1664b4c8f2c80e3419c75f88d31ea60b140ee837b06fe3bd40388e2f04b23cb41308c0b1f5101c60f1851320b601c43988fa880e3078c280904301aa13c44698f5300820dec1bf88bd0f8a1f343ee879f0486) (ReplayFast.packedGroup 6 0x7061ce839b272e03fc30a81c1040e19920e0c39d220a07141cd939707420704117873d2a323a3479e894b077a251a0e0c1c5014a0e7488290c903d61f543f087d7100a1f6402b81c1073e442c1d0911707364e5c07f83910c2a19947b8823321c60c5c1a090d701960ad43c190ef00ee094c8674341873e442c30c8029055e0ac4363833105fe53040c490cf28f209244b043178c3200a44bd83170d8e0bec4ac82b1049257020e2c0a5073a0e6ca9386530fde0cd40e283eb219207ac3e887c51ba507163f7833507360e74a9386290ca60e7c9c3884d038a08d497f8341127921361ce839b272e03fc7b841c587360e74a9387ef07424e4419a8653272e03fc30c80290c2a1bdc9cc8685038a0b1496582af064619923f7c39b073a4e5c07f86150fde08c433247ef87360e74a9386290ca602949cb80ff073e21341f5821b270e4bfc3f78341859e0b4415b82c923ce4e6496593331e560d0419888ab254521361cd839d2a4e18a4329839f2216438c10c884d059e0b4415b82c9213e448486b90ef1e560d0419890cf1157365c0ea484d87360e74a9382190c52194c052939701fe1fbe30a893d12f6075c0f687cb12b2201433083178da60c5c142898e814b0e741cd9397003e18541d082e1109a549c05291050fde080c10282311e7a02fc87183050616261454883bd2f16262a3f7c39d073618641708029055e2134a9380a521ae18a4329939701fe185445587ef058a1f7c890484d8c320b8401482af073a0e6c9cb801928221cf411988aa814b0e841ce83eb272218641708029055e4b2c344803507364e5c7b680ff0c2a086c05288ab038a0b149cc87df8dee19820e2c629073a0e6c9cb80ff0742075c7b887cb0da61bdc45087de814b086c31483a1073a0fac9c8861905c200a415792cb0196071401a801f07221854101820504623cf405f92ff060a0c2c548898503ae263c3e2978b0cda0294426898a8fbf1f7c35493988fdf0e8488b80cb0d120e7c885839d220a06fc1c883352192075c02b87c50eee1f443f7807700ea3da415190cf210e099419896ae91570e7445583eb25964bfc171928891570e6c1ce90d721c60b8c864473d803e185411782028dcf0e841cd9377073e4dac4c086190052264c15792c7058a0b0c14d938123ba27044d386e70aee14ac9be46e7805200644c380fc8ca700d402090b885db0064a0840ff81fe081c00c82ed017e5464a088335a4160824b7d42ed81fe0bb4145891685db03fc144828d04fe02fc4ba40ff8ca603fc1768335017e273c37382872aee25c2373c335139e0a9c1ce839b0836194c07f82ed0cbe191c241890f096a0e3c48c8fa511fe0c0c3369448866b03fc1f1839d0736106c3298335050a0a3c1cf86e726c24dac87e80550e7a490401980690f161f743e888cf1ed24a84941825904ae08c445f838325e91cf6119825d25ea0e0c99246e7873a0e6c20d865301fe0cd4147839f0e7a1b9c119825d04be22ac9828383267922ae22388bf0706454a373c39d01fe0cd41f1839f24ae42e4927844500aa49ac39586e724de18946d8473d81fe0f8c1ce8335051e010431481d51aca1f343c986e70dd24474b4593948dd30e7c1d0844509f64e8a373c4f101fe0cd41cf83a10e563e043738c13088e22ac9d446e78052595a19ac8fb051e02fc143896685db03fc1ce839b0836194c32f8647054e120c3b2833513fe1b9c39e889311821ba418182ed07025b549e98f5713291cf63b287e32d3a273c0d5836d124d1b9e35c86bb2db627ca19ac39d0736106c329865f066a03fc32382a709061b9c4bc828712311b9e3b285df11d90cd607f87650ca60a9c2418335118a225c3f189cb139d0cd607f8765073a0e6c20d8647054e120c19a86b90e7a1aecb6d86e7142616aca2191a28dcf0cd407f8765073a0e6c20d8647054e120c1d0899f0dce1a7c297859d2c0a468a4cfc6bd0d725b6c35d8999133e51ac4e7499f8d725b6c35d831113150cd607f8765073a0e6c20d8647054e120c3748303066a1f8cb4e89cf034a1dbca3b48bfae924572455c39b073e0e849b5850127451a06a2083ac866b2254455839d0736106c32380ff0eca1ba418186530cbe0a9c24186810cde0cd43b285df11da238a19ac0ff051e0bb64eb89ce81ff0e741cd841b0ca6197c32382a7122e3ea451c84b5141e028c51e8fc712ea02fc0d680ff06164fb44cf40ff817e1d8c1b884b5141e17547ee86e92b8e22fc1a887fb01fe289c9f6899f020657343c38299066a049ca1b89b281ff0e741d08e8d2db6153c4cf80ff03320bb27eec6b90d765c127e3c2652aee25827d4ca3d09060e741cf83a10bbe06bc25e8f3d27aa273c083848106d6062c0cc83870a9e0c0c4588a269f4b1ae435d96db120d23b605f828f1232243c0d8969d11262304b6a8f5711d9254e3a587410dfd194e1ce839b0836194c4a988b9139e0a3c46f4f8f82120c94a9141eb8c6207aa7c0c39b074247dc9c08f65a3fe140c9de4f578c3200a419081ed2b82542412482b09ea7095411a49d3888e27624e7c0bf12c11d262dd89a48a5b1d2429649cb864e275a4e2c2f5040527061cf83a1134e280c4f049bd86d652ba4dcc9b914761d9451e49b98ebe1d8451c40bfacba02fa4d2c39f0742400a490c4f522f523ce1248262817f274c4798f3d1382))) (q (ReplayFast.packedGroup 6 0x2a601b84f10e620e741d080a90aba03342588377085a14f489b82d705aa45dc2959128885b44f416b82d5231614ac896437787360e841bb853d227a37a48b3437787360e748b08de9226d03362ae84f107360e741cf83a106ee05240668145072237a41dfd3690a7a4d6a1c8c39d073e0e84924853d24a905161cf83a1028a14f492a91ed05ae14ac9d24145873a0e7c92491e505ae14ac9c440cd82921574278861900520e6c1ce839f0742033429e81450a561ba48cc91d70c52452c1ac82c9055e0ac44e784d3237d051629e84f107360e740a2923926ca0b5c01c88d2828b01d430c8029073a00ec22383a9103e20a4412882b0f9e228421886010c1a1a8c3b992532296194c1ac9303055e0c744e740cd8aba13c41cd839d074219cc29580cd272649349af82d71bd103360a481450aba06ac2a1839b0742033491f937b05ae00e4313942d1179033603a85d307220e8401d84470752207c412882b114210c421686010c1a183c1df845d0d461ddc82980cc8ce7052430c802907360e7c1d086e923b646746f4835905920abc15889cf2386134e501831f14690dde2ae84f1073a0e842be8075014200ec22383a9103e2094415885d114210c4300860d06ee1a8c9a686b513fd0dde278853d09a603148e5852b0d464cda050c39b073a0e8405040a98b7e28ba050d3230a7a4c7201bcf150e6200dc51d8a2305be273c05084b1121e02444fc40a186b2263201bc0a902563c5439880a1006e2814194c9071e7a0a0c4b540378e623c5409580a901420ddc01b8329096219cc47f809113d519ce79e88e30122259a194c359065100de14180370a7f0d644744037806e027c3b481ab025616741ce839f0a7e1ee4241847b11fd14fe07086b529f912c61ce83a122ae14f48ad40378a7e15f42ae876906e206ac09585d1050a1ef43c387b3111e390c40d8bc500ea00dc2218095271e12c229fc39d074214fc2a1933086ef284479e977d123102860d580bf139e19cc16f897903720ddc2bd80a1070e0c0c18e8185134119ce4e782df145515ee16f891881533c54398859d0af628ec51189f905da108c2be812b03520d544d78a39091202a447989708afb0e741cf83a1265a14f499d457b82560e6c1ce83a1035615ec4f989ff0aba1ad416f89d90a6a273c070876913060d6425687b88af706ac09584870afa273c2bd82df015228aa2bec487084606ac09587690bda223c43f857d1092117a2bec76903560e6c1d08a2b0d6a14d407087b906b21b9a2bdc0bf139e0b7c4bc445f8b0215f439d853d08bd02a62118377221a19cc054884b0af6220429f857c8faf52bc4e747838aba27723bec21b2d7505560d4812b02a91dce1ce83a125b214f4966473d873a0e8490c853d24291ba61ce83a1236a14f48d846e79e2a262a199c1970eb90bee36382fa8547032c19982a30fe65302329c2c91e6517ae14789ce89ab174c2e884d4871303e42984329930a3cf44ac431786aa25f2176c2df139d094e45c89ce83d74e9c18b936b089245a20e2d2af058a4c6a0b2c3592a52273a07fc0290032401a052c0390ef9019607f81c513b20e6c07f8065073a3dc49cb4065838a0e6c07f839d00ca4e5c4ec4065873602941c4924105da03fc30c802900ca4bd419486f70646273c9c086e7055e189c96382c5131e0a141294065873602941c49241060607ac992806522d255c40b285bd804a006404e40658736029487e803305da081c0e2839d26c201541cf936b016e01d404a87990f1a01921c4c2ed0736029411992f503d6097499242ed8736029487e801905da086ca08924085db250c0e2c39d073607149cb910f01fe18543328f71098212ecb0482b59e7a2582129c207073a0e6c9cb80a521fa4d8402a82330462549c94180330c621a2a0e2c0ff11ee0e6c05290fd073e4dac07f8025003202f405b936f22d202740e28f3d04a625920e2c9db0972108c2de89e0814b03fc05281c5017e259447b8253850e279a0e2c0a501fe276405280ff05da24941298355038a269a129c253004a0e6c00c839f0569071605280ff05da094c1c081c5004a006447b809d11e659f2176c381014a03fc1cf90a92b3e27844f28769036216842f5888f10fe0e244d3909d05d90e2687389db1e7a0bb6b3e88f6856b4cf404e88be84a7029407f89d9014a03fc1298925038a0e6c1cf82b5062e4e9c1768341a4ae111c89f4317888a11448be42ed8c52029407f8253124a0bb41038d6502d21cbc7c042b587360e840b2816b0a6227743748eee84a7009400c839f02860c5c129809d05690c5e0a182ed040e071405280ff0052009400c83a111ee027405b913f231218a46b284f10a065ac489742ed814a03fc4a0828911ed071605280ff0032504412e81c505da0d6c4c089cf2cfa5c841a9909d134d0bb607f80a511ed0ad68858447210d094e07f80a513b1071612e80192822081c0e280a507360e7c877933d006a015412980690f1e1e6c12f915d117e29e2129c25d21de02dc12f915c838b0e741cf9387014a03fc12f89d322e5029605283eb073a03fc1cd93971ee2071430a866504664bfc0f5825d266507ae1a88383139e07063b98388814b0714052839d07364e5c07f9105038200ec84382ed040e08cc11790e3219207ac3eb87d5100a1f847b8834104b60c5c86b82b521dd) (q (ReplayFast.packedGroup 6 0xefc054855d0b922492176c0a1077e172449c40a18c3200a405082af05da2464a3589cf051e28f2176c61900520abc01b801928220efc1918505045e04842958700814300dc00c94111e2a0ddc05482ed01420b7ca8b89cf1e8e0c5c2ae843113150c5e4c0830513250286176830306ee0284a5f94e085db0bb401b837704aa4682176c3bf09e20ddc01b80a10032504416f832d139e0bb41ac831685db0e6c1ce83a125c24aac97192e705da15c429e80cb0d125e3426840a19e2a0ddc5158a91136a0d5c05089fe877f02a41df84b11e2a121a258c5570abe2872243ca130aca28aa1dfc0a90bbe3cc41df845d0aae1e0a22eca131e06277a1dfc03700323d1ca0840cd825603321dec30513350bb61f3817f880243aa054c0a90b863c5451185c913f224cc39880a1131a03fe1ac965d139d02a607f80a902fe0bb41bb89ef01421db43a48a15077a240cbb480911402108c2a143bd93ba158450e82df139e0d644c4437784ba00da176c0a9006e0974176417f815200dc0bf82ed0152156c1bb891913fe02441de4377828600dc0148019282203f40a2417f80520e6c1d0900d0e5e307207fc0ff1e2a288a0b2c28b139d03fe07f8a18828b0cb409040ff8ab628ec3b58f0313ca1cc44b18343139e197c51c828b129d00de01b80a901fe05940a2817f14321cac39886530c1e028433982c1131905fe39880ff028a0e841cd872b0a6a02a44c680f91266059401b80a1057a0b0422e9144828b02a42af855702ca03fc2ce83a10e6202841bb81450b9205fa1bbc16501521cc4050872b0aba157c2ab8037077e02441bb82bd058245121dfc57b0a7e273a0bfd06502fd0e7e336866f14163cf44b84169851e0a1c05f89cf117225e20b2c0ff015227e42af855d13fe27641a1865f13fa250c14688fa81ff02a40b2803705321674acf876d0e92170cbb4839f077e03fc481890b11fe108c3958168877f0efc1de8a0081ff170cacf839b07420244176892b0e5e03fa1dfc0a90a86108c1de8a14873f174c4fe88fb13ea249c4f789eb034e04ac2ad80a313fe545c4ca837502061eec442940d13520a3c4e7839186c20b7a0b2c0a902ca27642ac85c313dd05962e180a902ca240c2ac88f682d305a41cf83a1098a14349d2416987360e741cf83a1077d059605481652b3e170c0b441658b8602a40488165072227741dec72b0c1d0e462ac8a011e7a3afa0b2c74902c905a649285591255059605481bb006e134c176816508460e4424381692b3e24920b4c39d073e15641de892b02d247941618988890f115c27884870ac2585c2584165925e17140b244d38122150c21184d28a870e741cf83a122e214f48bd44d389a628ca054cf150151134e143828f017e25b2258ca1d0b8a24e2243c9dd0b8a249207fc0ff183902a651380a9120d094e2b285631456277c129845f8686197c513828b129510c61828998856b111c99f40378e623c5401b82b5125a0e6c1cf83a10b92567c8548a13144627cc50f856514560b7c4e7843106522814211933b09ea4c7a218c6192b3e288c2b28a2b05be273c0d98029004a00644c58353135a261c1579533064a048a15ac0370e620bb415a84310b92249a218c9f90aae27ba15ac731006e0bb405081450b920ad42ad855f14310ad61cf8731006e0bb40508145215217242ce817f0aae28ec51784c505be10c421182b5141510c61cd839f07424da48bd850d0e5619ca0bfca1d1432285416f89cf0362286c435849f111e212443f8431090e28040bf845e890f3cf465844318846280479e8969050e240a0a2c39b074224cc2ab855f125624e416f85bf0d6a24bc29a80e1123a051421182b512510bb62e1959f1256156c49c82df11b617ac49b4165942a15644f04037806e0bb42ad8731086202844f785c302c910c60b2803705da15842ad86d30e6210c41bb8983012223a2218c14306b2273ca5885c30c3200a400c80fd0d6e0c741578e4e82cb00dc17685610abe156c3988431014211740b2837688bb024448740a18afa12c422380a08863157c4fc42ed806e3c541768a230aca1d8450989f31446241c2df8a1f0256167404884a128e6038439594fc85db0e6c1cf83a10eda1d242e189f3143e284c60689df2ed2241c5028091084624848b140a9850e0a3c05f896a806f3c54398803708ba28ac05485c3142502a60a180a9090e0bb2054c4f100520e6c00c80a9086203f48e4448786b2262a22ec03702861cc4014839b00320e8422e848709a6273c1ac85428ce70e6c1cf83a1274a111c9bd465387360e7427a84f70a7a4d92307c39b074220e48b384f722dd150e4c480fd0e563072269c1430c3200a400c94b109a603f42a1831d055d150e37482d50e79134e16f8a90890f170c01b445d806e1cc425885c3028602842188ec90af910c60148019074213c422e403782863c54398802900320e8401b842d086215f425880a1088e27bc22ec0a909ea03f48e7443182860e7c1d0845d143a0b7c4e78355086226aa22ec143073e0e842ab8a3b05be273c1aa8431135d10b60a1859d073e0e845098a2b14460b7c4e7842d06aa26b4218ca030b9510b616f89cf0ed20ca450280a90862287c095842d1c2510c60d5839f0742280c4d681290f7210b624389f281530e6c1d084f90a1e4c8a01bcf15006e02a4066c5bf143d) (ReplayFast.packedGroup 6 0xc9c0e481cb2c8a09cc3a2818b0676220c49f433b864e0ce4b2287532bc21d1419d955d13210cee19396450392072c19c82e70a8227440e6874d04e6064c1a789a30eca141423196ff12fe0a6c95c9275252e0c0c1ba8199013e19ac3a981af0b9e0cb44ea86bd0bd21cfc84a833b139206141b789c71066247c7c285ad2bce270a2a0d6512c89118eb228745095a26fcaae894486730b9c282832706720a3c3b484ad066e2544231835106aa24d49e6964528f627ec33590a9025a28c2231c0a3035e071c0e481cb2c8a09cc3a9866b0e9a064c0cc95e1133a5c0c3b4837110a25a7c40c859d1026118c23083bb0842154c2cc8a2514621afc081854086730c9c14781cd0392072cb2282730e9a5c244d84337895a2832173c487064e14144a68a372c8a24343a2828f2aba2732172c33706720b94173889c8a0b0c9c25685050a86131448984951419150e0e48207038e498430b88b90a7f14fc489828913a114fe1458c188a0b121c51b828d121913162438327095a1414262890c8a0b121c19384ad0956125c50444d391e223bc1aa88d8898b124c47e44b1839a072c1a3834903261d342f244ad816619e42f2448d8c3e5032243c3270392072cb22874504e6062c24385f92ece071c0e5873104c5121e3a2954888bf127cb4f445da6ae48d416292bc86bf1c3c399432792e60c9c4af828f11c10c9e0e681c9064e38bc4ad4327917211741af895d039a25dc193895705360c241b592aa864f0c9c4ab897306be25744bb829b127611740e6864d0c2e0dac95f445d86be25744ab835706da246a218ca1705d50d7e0e681cb06be4682195c32b290110b63b09484877f19e421d43bd80321ad43a596e11d210e86a858b6a873f47dca2c8c1d1ec90dde887837386ee0dcc1fc83e722050e76a2695348737554c04e4389858a2e921bbc37321ee0fb487c437387ea101c200935c8687143427b93788653142428384f326f50c5e8ac934502964732187c1ab0352069c5594307aece4f3217cc8d714a10bb60a48864854f2b8c6998de714b5094e6058d811be9078600c86b1278905ae31283ac80531afc01441698b5a5bc20aac74d0e6503fe0dc831d0ede0d841c540cd806a5a8a05fc7610bcd01963a58732806f0dcc3af866d113d00a626296c4804b0f8c260401f83620c4470e401980ca3c5401b825301fe009401b97791432007c49980290032269451785a7019900de07f803702d6156c05f898d02ca262205fc03702d6156c07f802502d202fc01b816b0d7603fc2e9801f004a0e6c1d0852f02ca1a7c49989e9134a28bc1a18647147226e41cf8155139e06a41ac83110dc65d4a0aac1b9064e51ac1c3899b06a20d8484a89ae817f05ac07f801f004a0e6c1d081e10a6205940708933129e26940aa80bf12e20a0451c4155945e0c4c0d483592ea620643db81550b5227e20f0c0370ab603fc012816882d703fc01b8a3b02ca05ac50e40ff806e007c012839b0742177c2ab855f054e28744f489390a62038454889a5146a03fc095839b073a206c0f08769095a384a0f0c7b50ffe273c3b7955d139e06e405f89790c3200a44aa951903c22684084831d05f254041c341e1860e0782153c253006e155c2ae89dd1e8e2524481828d1435094e0128f40806f00941cd83a1006e284c29786b5003e24b401b8a1302ca288c0d583a1004a0e6c298898b01c228ac4f48761134a287c09585a304a603fc3dc42a38ede220a129c39b073a12b20b2c1bb211d00de0128253006d033607e802507360e8489391df09f24de200fc0cd02ca0094b0f801f08ba3d1c5118ee1143e284c2cf82a31332252c4c58307054e0cac4e7828b144d0a9e012839b07424c4c27a92f685470c949f7401f804a587c77082a3004a0e6c00c83a10aae1564517898d13ca13147a3894f2822007c19285052a3202fc18793f52625007e4a78025003e18541d08203054e499c948820b22310a9e1cd83a10a0e4994940820b21f50a8e012816502860dbc4cb40cd82ca0a8c066416b896200940b542a382ca12c4012816902d7156ca788a3a82d353c450c4165804a0e6c1d08388819b00942438037a9e2288a012cf15054605acb9780cd004a15744f3816911ed00961518f1502d627a451c8165054605ac51c84c105463c540b589e9065a27944c680cd006e009400c89f909360a9c04e82ed11720ef44e7416b854605ac01b8f15019a28e41948a3b0ab60c5c50c43299e8e05960b2894e82d73c5406680370aae05ac50d8317804a00642e4809c82cb22e40b2416b9e2a03342af816902d63d1c45c816511bd0a9e1ce83a125fa14f4983416b85463c54066890f0abe2462066c0cd0b7a00da066c2a7006e05ac06689cf1446172416f8486854f00dc0b587d7019b00dc046859d13160a8c5118769054e121c51583110b9224b406695ac854f0a8c511898b0b3a18640148317055e2664153835306b226b44c3892c862f1dac3698037064a1b1c6c382ed0dfe24b4397842c85db059c0b18eb8854f0ca4502845f060a277c246969e854700dc01280192b3e027208dccad0a1a13d498a40a98d120a8a01bc0a90bbe0ddc78a80370abe5cbc08d892d13e654a44e7876113160c4415384832a89046e2e483be814306cc08d816c806f028417680370032504478a83bf1e8e0c5c2e4892c862f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8246d244278422086c74542fd8bb2176c463906111ee39ba142c627058a3bda0f3c6850d0e3af4a108e948343192c3278b0a832f087410b8da082df00f461640a78b3a1d3c3a385d70bb2177417e81a10e6610dc0f385e1014e1e04846816f097a404c7e78e7f2059029e2ce81a10e9e063c0cb88992bbe079c17e80a70bae17642c0855f084d079e2ec80a705fa0a140f384930bba175c25e9030850b0a140d0859d031e065caef42858bb217743a781a10e8e167421b8733014e1e04846816f11f6411cb008fd883430dbc17e80a70eb206842ec836b1202095c13b84e70b462d6c1428b1289cf353c1428c2085fb029c2eb84e719b61d640d089070bae029c2738cdb18d6220c65d835305fa17646a685dd1f4e15dc21b8f9c9107175c05388831846139c66d828315a1220e0cb885285fb175c05382fd19b6139e3a3818f11050bf62eb80a72842241465d8c6b0bb6351c1b882fd06a6139c6aa86bb0ec6242440a8903070924262eb85d91a9a1c2c2ee8d370b9a1f0c3368d5289cf16743a787470bb6176448487331132139a484c5d7014e1d640d0890784ae354c13b8285184524163a7819706ca0d2a17ec0a7033a175c3aa830305fa325c1828c6a920706b45684901aea22cd247ecfad1d860b5c83548fba03615dc823416f831e065c9e48d8b02dd23de82c82db1d79231e4638e851c920b1472948c79bfe3d841618ed48927124c5ad85a31a9d1e0605385d90f0212de25b85ad118d12de5ab859f16a5079e05385d70bb2177469a8d370b462d42053c5d70bba3eec05388fd014e079c7dd85d70bb617745108fed096e104c809901b0bc250cc73288eb202a14f46b084891afd12de0538fbb0bae177447d40a78bae17742208449088a029c25b88f6814f111422085d70bba029c48048f9850a3122053c1e7082611242208e270b3a1d3c0ce8747031e0984053873283cf3eec2eb85dd11f2110422281e7120312f47e741e79f7623e42248441001a24040f38f4b1c4e00346e882591e4a099ca008d7492030eec2eb85dd2142519447fc4bd083923e62eb85dd11f223f67e5844b1aed23e62eb85dd11f223ee25b9013283e113c71048f99e96372c809800d0bae176c2ee841d077654740f382170caa50cc36a823891ef3f3c2eb85dd283e12e471348f180aa23c2421c6850d0e3f54a108f448f03175c2ec878116d22d642d28b708f03175c2ec8b2d090e34fa2c0cbd90f011156095842308aa210c424887f08c21cec2c048f38cf217741bf891491e314f4062856d10e61de442e967691df02b405887b891db18a4020850114e123ae2918d8a91d3209441088a1114a5022472c6c50dfd17a618485e886730c1c1b5833891c70f9c8ba48e18dc6047246fc05f1ea1237632c843091b71acc26d852e91b304fcac148d7851e297246ad237058e4842469c0b10055231624f81b4917f588cb6f87e12945229e10e86230066015405e88a71ea911c631b840f076e004400983dd07be10f423884af10b61d743b58660915708cca4d48a98a4a1a3c37b86b6913f189c16882211b4e2e740e941898b7217e40c495e6913b0dbc0ba48858d1e1484a6f4881806a2bc4b274031806201aa435c63b2d951236318805704ce0f2ca098f688053123401440198032574a432c019122117f600c85fc88eb006423a485b8032216a257c019095d04f600c813c90a30064acd484f80325b82426c0192d65212e00c9718826300640984839803255a240dc0192ee11fce00c95b48fdf0064a5447e380325b8a3f0c01925851f6600c963a8faf00649fc47bd80324f123ddc0192af91ee600c95e88f6f0064a6647b5803255e23c3c01928b51e0e00c948e8ee70064a1247498032235239ec019294d049600c812482ef00640bb46e9803251f2373c01927f91b8e00c93fa8c3b00649ff402b803200aa218c0190c3910ae25a842b2ed10e2640b88150ffe201c21843338d0e0e220cac195066505a60d58168868714241a1453f8a7e3832358c36519051a8e1a88e4e8ce701046e9466f82ca5c72329c7690fc5187e31f8a2c827318a4454406d827201b230dc6c12da112ce20684b28c33000c734461780063f3230ac0031b9d183e00190388bd7000c81a45e780063dd22f2c0031e4517160018eb48b7b000c712457d800640422bdc00320551576001903e8a87000c7f84541800640ba282c01904ca04b4a8d44df8c36137a269c6132e15131601c8a4e8963088cb7344ad87ee42fa0c2c3750309121e2d8939a88c702c4bb2433baa2658c2183c30706da0ce6096833b05060ce219dd55702590ce614389d0866f16eca7842fb86a60bea193c0332add0bee182884e85cf0c8c17d42e580063e82037c10b00dd04b60968327095a121c25e412d864e0b9c09684c5066e1254489412d85ce14141938339095a07340e481cb2c8a09cc46e87530cd61d143a68913013e064c0cc95e1069e55743b288f1036223bc47585cf025a0b940d8837506de239446c8305053604a4b4f81850b5a168c48289012bce2422172c375039a07240e592b9253e0b9493e412d91de23f41a884d3279a51ec47c90a9025a242219cc505064e12b40e681c903960ce419d83510962591413984630ea61d140c595e1071a26444d1897f279a0d5c14d947b123e4b3c85489c9084626ea19dc3390a0a) (ReplayFast.packedGroup 6 0x1bfc32c81248ee70cb4647452d8a5a23548ca475d895e580a127c24f027655fa3aac5070ad913be3b6956c80bb017402c813489cf00d422684e6821b586c08684ee8e9f14acb2b47478e8e1d3c8fd851323b51d3e27d84fd23c51d1e42292008e7b197c60f46f3810a04d2128c26d04a11b5e5728b8915220c2c5c6400d801a237a36ac00d10d5184600688be88e3003423845e3801a5cfa2f0c00d1a6113b600684ec8bbb003475045db801a38da0bdc00d02f50f6600683d88bb3003443645d7801a5cca2e6c00d1dfd168e00696c2826300340984579801a5c7a2b8c00d2e7514a60069722892700349e84459801a5d82217c00d1fc5109e0068fb887830034ac640d9801a03621ccc00d29410e5e00694e6864f00343b941a3801a528a0cec00d0e79065e00686f2831f0034a0c416f801a505a0a3c00d0eb904d600681a2819323ec5ee40c786de04d42e095b0818706a41aa8d912a21029e42586fe80ef003446f83dc80a3184c33240238d0a23b2006c051018e3d2c0118fd9206200346ee85e11d8601dc71980a71f76406a053c0b9028e032405380c30bba10bc564906b08b2189c54d89ec80ef031c7a580231fb240c46ee85e11d86029c0618f0927923b6c56c879d203614a483590471cea1a140628627072e00cc0df80c900ed051e01981bf0192029c0618ad9085e1e7483590470c4e0e6434281471c663c249e4901b0a5239d4062807784c209647d68f2f0cd201dc45e87c5064e1f043bb83c113d9051e2ec85dd088610dc80d4023a06200346ee85e11d8603241d18629082e0eec4f6820b15363a5c05c80231c6503be3e388a51e75031e59c85d70bba121481840238bb2177421f8bd6801b37742ed85dd07c6008c778800c80470f8c0118b390e9e3ff2028d0cd018e065c02883e3028e0ecc6df4051831e37b421385e11b42032436986f7001a57bc0778051198605bc0208d9b120e36fa0c7c19d031e047434f8197014e030c5a78dd70d0a13dc24989071b7e051c2f08da11b7e01042b84493814e030c5a78dd709ee1b520cbc5e11b42032405380c309e2168c31385cd032e36fc020960b104a22842498b4f182a375a249c69f0b9a065c6df8d9b0a6a130c2bc8492832f17846d0862709e2032405380c30a52146c6cd8dd7007a1a14062861109a214f46e285e31442003402886d9032e330a308c4f1019221744598c148b9b029c061819d031e051c36b8dbe828f0e8c0a345a3814e030c6f6852b0a4e366c6df85a3028f0f9c0a345a38bc2368431480a7018637b43088dd7019233ca077c5e1001a065caf740c7a19a173407780c7084f178406480a7018606740c78a91023a109c36a852b0a523b546f48fe8884f03242eb85db03af15942ad8c7a818f029c061819d031e0474aa090cd0b9a03bc0648a910db2003434f87470bb606740c7811d018e189c2d1842703ae086c5ca44278192081c11887971dd5075e06490cd01de2a442af86d9084e0032063c0a701862d3c07085e103ae031c75244278192175c5cc86630bc218e421346d58192175c2ed81e798ee157c63941d7814e030c75e8b4f1c9103be36985cd019203bc37b81e700661b543a387550c4e1efc42186a911761f3c10d81d68eab03243be8fe88e8f029c0618e4b0e8e3fa474284f5169e41623a3ce4b014e030c28684f71cbe2d3c7ea46d5833a063c483811c83cf17342f080c9014e030c76a81e7286639245a78ebd09ee30944838ea481df1b4c2e685e1019206743a3818f0eaa003437d805101de065c3e995470da91f4e0198cc28f7f03243bec21b0f2d1b5e294811c8b9b175c2ee83e308160fd4203800d004612e47f945a38066082c72645798c4a38622bbc795006115c60648dbf299e37b2249c5db0bb236bc8308dd6828f0f8c0a3800d004637142008fc48193240c064414787fe168a064c9010bc2029c06187bf01923b547df82d51d0a41ac6f68147092655047f4449389ea100470441478192178410d8ed4819303247d687bf09ee03240a385e11d3e0b6c72c80a70186176c6dc84931f2614a451093c90fa63e647088fa30a7a02e456f4493819236e4200902910521e542f08e9f0066176c2ee845b1dca54743be8f9888b700cc029820b00d5051e2bb8f3f0bc23a7c16d8e5901a6029c061800d028e014470896570a523eb47c98db90db240a4add857885fb08c477e40c985ae17843df88c71d4a0bf447e80c79b4240a4412887910521e5440f885d0ef2100401a85010926362434280a70b9a116c47b80550ae213441e2856d00ce1b5c06380c9014612540d794d90bd9231e16b82d9120e39223dfc5e105fa3af482c82d71f4d0bf605380c3098618445a782fc8bc343342f090a08aef231c2bb82c1057e0af44808e851daa241483b46d5814e030c2eb85d90daa42840a3852b0f7e37e22bbd4330532240c2bb4907814e5504061449383be014c249806a920b3e344558ed49207029c39880c28aef231c7b18e59120215dc74f88ab0da92406053872b018523ee5f28bec8403004410048f79d7a14f422d48c786064332441c2111fa11e0631b83e08e9f1d3c6ee83f1206115de2bb8fbf057a3d823acc6390cc91d3e1fa83ed1ba1178645590768047176c2ee80228b473f642058dbe8b0314f4a2b4577858a0b5c79f44e781720ed2249c4271b42)) (q (ReplayFast.packedGroup 6 0x29ea512cc2f04fe2bda511d36f19c24972510cb8717dd287e3f1847e943b1edc13c4a1b8e22328a50ccbcf14b212ac5e641f783ee1f5a50bc64f0c962eea50ac1f90861284e3678838942334b4321833a934f13c44d34a0f9bd20d0241fc8cf107e3c2a506ca0d141e490c2249134941f11142239140941b44e491d845124b1235622188d491d3100c47444e787fa139a505c3f52d75220e029888294130424b8841e1867207824b5c339086104c60d9813081e3086c0784441890611020cdc19b12d5236e2df88da914f10244534019ac8a0062426c84f10991ef619c87bc8f070ce43c1424f8156093a503c0412c151c4e24b953a8c3f017c30f406d8e2601b21cbc1df072d0ed601a83b4940b1d7cb0240f1806603c2176c03d05d9091605d824494074bd4982843f2611280612b951293ff29bc5bf49fd85aa0b5c8e342a9826e0aa24fdc1b329f62412141cc0519bd09f613e82831765237e46f963e8507296c1418b8093f30b5c160921c93eb444410d925e93e70c1c3dd95a48bdb48c410e93468223114c08885ec92db11049cf9183088e4dc2220c44112d9255627f895526f527b69128e0925e11a6e34d9663296920e6b768838925f24bc1828c94920327b44f98c35120231324f9c9ef1936337cac78b5c93df0c441848c8693db3554635831119b527ae1fa92ee93b326644ec844f229d27a648a8125180d0aa618382a893cf036c09a49e58abe34fa4f0c44d25e9277e5c78aff177e06d45d749dd9aaa32fcaa78cde93b7042cacc8757133527664cc92f693ab27544ec8c5706ae32ba4eccedd06b2311a4eacb3b1dba2cba4e9c763018527465e4918d275e11349be49c39ce233442b28cc885530aa41a549ad8c3a1542087c9c32989009e013810e8a3353fc28c950f0e8d25b64d6936d12d9273e3628702929f253c0a349cdacea0aaa4e4c84b2dbd271e4e290ad042248124e2c2090436086486049c38e96253a4e0c84b12e21c640a34087810e10e24dfd0e30436489a4ddc5290d6d26e63878146936b07746da820b1d3526ce913821d26310e5e0ee839693631b541d049af883a25d408e49ada6e24db48b549aba46a43c41119354935316842d78b04934f13ac1cf49a5869a04dc4368348934700ac21d806c8883113c220844b22c5169e25b8d4d1a7e169c5ac44b796ce12da4d0c9a1160216ac58149a18b5a2f1a4cfcbe70b522c1a4cec451089a40ca4cbccff132e341a4cdc5d72e8a10c21e9d04108621b341e949999aa24c2c2269154932f157c681499586f604d2186cae50619264e019962a92eb017c08583e08daf2a9c36b840907fa4be236bd0dd07f643921f6c97507da0fe491c431596e658dc7e0422ba4da08ac85c430d8dae2a4418a830c923f2c6c2d78c6091bf247c46f82d123e9264620083f51e3d263e3679564931b02ac3da498ba8ca04824c4c30f148d26162a4814693073fd40878d2292a3109ca3a434f92a20d3a4c0c639092525fe29485710a6925f6136823492f71d4c3a286fe8e2b1c5443249798eae066c2a949778e2a0d3a4bad24107ca493a4b9d2f10db64dd24b8c84b0df525b621f917e92d7035c4364969801a0f824b3d4350f4d25962b894de874300341ef40c9874203224b1c10b2a6a15e43dc93c692c30e5c249495f8d9e051a4aec37f04ea09dc02c820292b702bc3dc811c92af0dfc0a386d1128d238e4ab88e3272d25663b584588f2f44ec3cb916484070e5c1014957a2c245b41fb908492ab14543a345198e8e1464a7f44558b5211524a8c7150861253e159894d8d9a10c2481c90319ed211670288452dae49ba471c3ff11c50f4e1e98644929730c46278a911632314c62a83750146281a4a4c1990316048a4a3c37f0daa523242dc85b2df9251636a83dc9287250c8f090a307d647a24a1c94308060fa484c4943a12e0fdc8eb46cf8d9e1b2c2184941a90e2502377c76b04ca04b437783d90249250625095d4927f0594260493d856654fa37ac6ef0dea051a49dd45d1d2524e6a438a8c926f02dc89f49358e3e1ca40a34917922e24d487583e521d124d61f883fd263924ce1ad8c4a925f32141848cd08a97017c2a5492d925a24bc9ac86dd26a124be36d86df26a50fbe49790f307de43b2497c92f266a0fc49a3492f925e0fbe1f7840921d51bf642586fc925f0fdc997492da5da4bac36c92e8925719044e2492983be07741e08430924f547420d4925aa2612ea490d23d124242c4204924492430fec1fe90bc923f237c8cd491daa2612f248dc1b3281d246697682db23790aa61548430917722ec9a44917a65e43b41f59320922b212c0ce49138ede2ff2488c76b0dfd243e390852891d31b6428688e920512436178966492175be43f0490985a648da483c39704092416371943892070c24646490186162a42076c0ed2c7923f6045802a91f7216c2c948f7828204d2476cc1b15d6158453648df859e0b4c93148d591be180446a48df817600e46d188c691ab02ec03a8f1b118f00e453c48bf8bfa029a45ed25d27660b1496948bb85b64732436c3c1055d16462c881948b33216c2cc486ba96a553483045698ad2158463d48459c0a0b6c16192da908704ec09b802a8a97152cadc47d3a1de0fac99947bf8a420eca252c4a50ca51e761be810902691df619195c08eef0c94363876b0e06) (q (ReplayFast.packedGroup 6 0x56c09a4b738e3a176c36a867a959b2dcc4fc9428955b18d42ed4985af0a16144c289aa954b2a5c5518acf00522b32526caad149a0d545524c1d83ca382474d40c396a6350466a8d43196e1d7c0614c19897a23f61e8846d08ca23f2605cc13012233821a0c3410a1a2f365e6914496e318bc3454ae5884e198a22ecb7115ca1172243c487141a0d0c16a8e0923bd2ff60f58bfc96e3302c5b84c15860e1ba43994bf7a45a4ad4162932a8dcf4c847049230890f12dc243413d8e1e5484a0e85930dce04f4231843a827304e4313862327092f1e15585e3055a1d1c23796f8935715c4a714343935648d4704932686530ca41a14b1f98ea16846324a3394de1d2474844fd98ee2c7c2d78c6486530ca4519851309f928ce1948a332701167e5fb8c690b3e31aa572cbc70a0e14245729246981b12dc24385a69817302c28385092655302e9a9851326492f960d98be4980f5e2ca14832e980b042c2a88bfb8e862fea1a4cec514d20d221a1cf2d06864e0c27a93be96e34d3c9ab850d264d1a5e34b85ab0b5a2c7234bcb250b6231aa1a4c349068e1a5cb3145a58b4e16942d88b7084f709ec5c684bd08812ff66a08acb99aa0a3c5654bef883e2fbc20d4bfb8e961d4c4a74bf78b56169463f4bef879e12f25f3cc91055e041408e49f993f229a25f2c17529aa3c420cdcc91033604724fccec5296911764fc845c97bb283c9204bd98b7613a23ecc7d915bd2f5e359871917152f36223925a979314d4a2e852c954f2a9cba749f993f249c415e92dc978b2f145e3cbc705823b8a5e3d2db057a49ba5e2d35325760b149194bbfa98a2eee3a587530eae253a5a2d13f2482111c92b48c59a32345c67e8cc9118a2d1255ec8bb0a5a51741cf8d19157a12ac68b44fd89fa4dda544cbf718f20a1c5444b8da71a17841df4b8b8daa10c2580cb01153525b621e85cb088122ee4b688ba96032c046b3496d92da498c16c919a96b3336c9868b5895f32e2c57c83551719241648280a097675624849936507ee4e124ffc3a513fd2e965d28b8906220c1464e4ba5971232241848ce8973306bc5234903a5e21404983430b92062a4462b830b18712e567f793c697132a44628830b186d175e08585d685730ae416982bb235d0ae68ea82b925812e1e0dd95429703003409a8077015a00aa5bfc00d026a0204015490392060c141888ca496ef1b8c0314b758d9e52524e9ccc51a0e2d044e98cb2920b026c04c8904925f24bc5ba49ef99be27bc6264b75952230cc1858c4a8b9b034c2e643a187be0e8400d814096d739541ed4b67a28a33848b749eb93d6438c5b392f496d30f948844a59a1fa02dc8b44089811229625b3c3eb25fd2d76041813496a30b0416c91ac927b5a6449e4b398d6610c2589ca552d3e297a57ac57901392bb608d971295c32b845768ae90ab62bd24f5cb1313d643723e9c7d326491ab67e086ac95db15942ab8aec92cb172c4b28ad683af2a440eb81e694af4bd43f392268e371c6c0cb470d94ae2ebc1478bc0821f253c087870d0e1e53aa2cdc10b129e266c3a9859b29712cbe59792ac960f1b3c0fc949494332c0c4ec49c7881643da26ec4dd1431079e0f38a90937f26fc5838225137d27164e389c5214d0bfe36782fe84f719e413d49b3ae7226cc88f83fb21f926ce20483fd26fd08ae05c8a56844326cc1158221167109ee059827a80bb006c0a0805c8993132420e4b4fa86a4fda356d6150aa51a9e35686030d4d2cee16b92e49673087c88f486b90d614ba597d30f058a4892376c6ed03392cb629383b2962710041f390de960f086485c4b058c6e1992581cdf324660b3493749199232488a4ecd22725d20b5c98d499993b22664978486d90da517406985329603128c24f8a8c95a30b5415f92168c9b33443268cce93cf4ae416191cc8e2f1c5c274496d85ae37ea45dc8bb2461055e2518156888311044b689e715a1121e2438b6881534eb4952939f01524b5257bca4f0c762702578c2d715cb0af49644ae3a48e0b0490944f789ee491a351c6a3265513de92084f7247d1a8e28684f7264514b6351852c95bf1c8438c895e93cf11448bc44c9899234b24aac5bf2ea91fae015874781ae279a28cc2c52561145e28c87470a2e2552148c7eb052129e6651834504c519463288a78947308747044995ae8e1a4406d80d7132a0ab240dc81b292d24464258125122126e63b789b88a535be42944495892a28e256cc58309d12b468b2844926cd2ace1558f38892b521c56984951a71137626e84a1093e298249ccc712ee624e2553c2c105ae485a532c6231f1129469b98a5127411ede22c82028503186c3db89c084ff09fc5cd8a53050e2dda13fc28104fe0a345fd4281951e0a045324a9b98da2a142558c6a9337552c4cd4a7baeba285e50b92f907ce4c0250bc3f307fe4bba328c651142e33e253cca17177129c63b586fc94df1dac399497992f2253a4afc37d12bd29769a29183029247ca52dc76b014d29666c28a3694a3111c8c24a4f8c3610c251ec43d090128ee75595f694732b4469b84971aa528debaa87172d2d28d63098662946713ec9de4a3189b623ea517cbbd198a0a2c6824a2d9a7e2b2c2558d409457071c4e0c76b1381289e0c6816c9147228c7764a25a6fa338493541a183422dd43288b08944328845128281051a) (ReplayFast.packedGroup 6 0x25fe6c7897e8de7072c08c81170de61ee2464cc6318960a3c54144d385e25ada02ec05d09a6026c04c8261060e097c46482391c7a1c3420f841b097a0f444aec1b30f762382464c05d1192134a48fc239121b38f438648c984c20c1c3d1c1df03ba026c04c81b311c203cc193445f98ba318c6258c61123e117a294c7210a521ada2f6cc3f18960d5458d44d380ba097c18187a30bda01743d184d314d91446083848089a7077c0ee805d0a221e8c130830705023fbc48681f1064210c426993c72986535c2d344d39fde232415584d3049e5132486c32f05e223268d085a68f47097c3d18239083e206e48e82f88f47106c20f891d0ea31d4469645ed847238f4a2789df1779169640d8106896f12dc2d28c0c8a230174130825f0bda144236cc05511911446130825f0f46144229ac75104711446130825f0a2248cc8e88a6d16f60be4161841b0472243495d45118db23bd413083070a6a2b8c26084bd149e10c420d90e1079a243c5708511184d1e8e7f793c7289a046408b84f1136a15e22f6c2652a2612f40ab947b0bda48c494f90ed268e4ce401986230f45256e1a98afa928331446558357166d21c6aa789dd19523134b1c8b3490d308e4190890690a31b3c61247d983622e62146ca110fb10a261468289199d200ea8996370f0659ec139449580925a0408f42bf857e46cc16c92d6857f0afc16091f482af12544a081568fb31e0c309833a8d3b10c4374869c8f2f0554b9584408f0f02dc3cb474d93aa2cc424f8a9a8ca7172444e45a78b4e2aa45228a828b4f2cc41478b332eb6312a236cab915862aa454181b5149105b60c9818b02d9116620f846d08350c5613982f8823f09d43c182730ea61d3428280d3023d02ae38684bf090a5a9202ec05d08b208b418a825d06060cb4055955b04e6530c36c94d70906130425e841b079a0eec2cd40ab88b20cb4329805d03b608b418a825d038e0c0c08b80e10156169c36c46f5a98a1d5c60245a781c202ac24184c1097a2b8c20d83cd08c610c41dd85a701e621422d3c0fd2ac6166a055d513123a09d43c18273083e1d340c980ab015e535c4f989a312da169c4e9465380ba116411681c709b2194c77a86d90a6b363c2608ae315e2106c218853521c215c2329c05d08b20c540e38117045a136418186530db3107c53646539392120c26084bd083630a44778463077611943dc8e290b37299c5bd8aeb18362bcc35e855f0206151c43888691006223cb8d8653170a2a7a29fc9d5197e0a0c2af8ed919711366139818b033202ac4ad4459862a0174a4d81c728220cbc008876b12e2293c4258ef50e321bd42cd83d91a362c5218ac32100ba071c1be831515ee0a0420d8b14862b0174a4d94110026042408e818b08b20be4a89891d04ee09cc1df841f05e2121418a825317fe4e7222cc05d29360974a6194d72822004400989f3002a071c367837d0606363c6dd814708b2322c61284d314111166a89891d0fb20efc20f848504a630cc528939d19ce08a436c911480bb098c396871f0e621ca41b2805d08b214fc11c81c9072e10c426c86adacca137e20d8a6c89b308e40ef81dd039225c40f79513123a107c5df8485128a52d4349959917fe274445e8a2288b30c84131872d0e3e1ca422c805d06ca1cc40848c1d083e0ce45df86cf12be52d418083972a721ab45ff8f1913a22ae202ec26306de0d9439487310e3e1cb429c852f01aa52d43c3853f047207240ef839712e2077421888db0ae2136408c80fb022e017468d84df2e2e178448e8441186e31744cb88bc8a7f0cbca4b897112ba14fa3c3c26306421cb438f872908b20d94398852f296a14e406a836f023203ec60e83390d9e257c612863d0f0e1e74899844104a51166a4b8458983b1ca438f891d13670df419c84c10d9e30e420d43f993660fe460e83ff081643e260ec3f926e6100488940378d7a00da4dac9b51839249e25a892698cb44042049384989f0afc8cd4c49960a0dda47ed0b71bd243e2428c85111f9101e78793e517ee111c20382c5256d311eb1490ae95b74b4c9a1925d057a288a244d1d91c12466a0abc15715b61224aea48d383ba0794b148e091b3902b605688d2987343840a34b29989a2cd41ab8ca88e8f27543a385af16660d4c59447478e8e331261bcf4f27be341261ad3b926ea100c88a4a9b9536275459884ab148a2aaa604d3711c12497a5e6c8bb1e2210125ced45f0f4d2bc659c8ae397de1302474c8771e1e2b8c5e682c1243e23a485548779c122bc45fb474798120d4c59541558e8a05520ecce4510ee4b14722862703b22e74142417b8e8e05ea604c357197a30241438aa2933f26a44cf4af19c122bc2032c74300c930cea2789de985f1fbc08e4bbf8bea2efc4e88c2d998a34141478ab8977f2efc5ff4c25ac5a0cba611d34b23a6140c99349b19de610da4d2c39708610e860f2807108020ffc6f140d183760c1c38e85c70b76253c4d886d5134a530c06883a098432ecc16b925096e72eec2a84a7592ea058408e461f982613d42868447274913deaeb94ab10b61e0215acbc509ee29d427a850d056a1f2493444f7978a13dc57886a286831c748708b730daa253c30f94b307c10ad62868341154e0af415a93e4954f4b44223914c880f0ad48af4405954e5d321fcc40707f2101487f416182c2)))) (q (q (ReplayFast.packedGroup 6 0x5d543a6840717ee311c903406d80ba197c08783390cba10c4119820700da09647f793c705563bd4296890f0e561a3c288848902ae544c08345118cbe2474083406d80ba043c32e823304620ce4131806d0a22120c3a681572b9e5a5c65197570b3211046868013004212dc51684e901fa308a288c05d021e197c03683390cba10c41198231040e1b9428888bb2bda1a3c244c489232e1c264f382d5057a46ca288c2630cbe12f4208955b2b9e5a5c28846e58cbe08cc32e823106720c0c08c8117295614e437d88a90e42105c5b983bb07c2573c2cd406d8466098c19c865d086208c439585cb0e12055cae7969719461b94036801328ba03f429647098466098c1188539117614b425e945d2b9e1b9229cc2330462046408b95d70df61012087c321021d121e598922f13a9043e19c805d0462043c243825909ef13645bd4487821e0ce402e865d167208c424381550a7203d407d801916f5121e087833900ba197421888db0466197c2788a91160208c4103859d16f6573c25e8487006d043e02e8231021e09647f793c70b8e2dea087c4fd00ba2c041198231021e0a0425e95cf16f50a0688891832516497c02980f0821f172c393872b00ba08cc1318b010672197421886e90cbe08c4087804f16f6573c12584bd1346105c1ea95a903ae385a087c65d046608c419c8119022e1bec20b8b7b2b9e043c3a984f6821f0dfc08782808df7098c25e84112b9e5a5c651880f0de7020424046e5ad2e5d5c56b4271ad6e178c13889cc806f29f45438a7f151e2a1401b8a8a8c9329643f389372171161e0d78b851c3a224c46085870d7a1922244c48915a21b9a34bca4303562a3227ec69709f90b1e2828272857f0afc8e69349058e4ae2364c1ef005506ae0d585ee893f30dc9ed84a3093e2b0a0c7c8031a590176b2e805c810b0c1ca4d87b9031e021413146b98f0a098a356c6ad05b20b1c95d46ada36e0b048e846a3a30602dc88846498c92328233ecbf919020a1c5464649850e30022c3c7610dc904c6a89847d079e092c58696f70861017602e8131074f1caca78413180ba07e40984341874e53ba0fcc1bb0eda5db2098c13103f20d0412f823905f10d0609882f9026229b40fc823903b609541968131060e01742c3841f096a106c0dd81650eda53c4acf834101fa1d5c03880270c3f306c575855b1961161e0dd841f185e12d4277843689bf15c44c2449583be077408b80430f462bd20fcc13103f234b426f41f982620c8435641418eda05940dd85f92b3e1c74a558868826307e4098814104be096471e870d04e602bc13a8307292e346c26c8acd065d05060988495060e04c40fc805d0376098c486841b0b0e0cbc08481410239161e3b894970df658bc13c86c5128d0a06a4682788283092c124837f0eda0504a78828104de1c744ab832e826307e41bf830700ba04c4144951f0c9104c60fc805d02620a221ccc37f037605be30f81418376045c0b7959f09de23da098c3070376107ca8f841b2932161c25a892b0c8625d4a9a8399293604c4131826b0492092c3ce84ef028119260dd85870f463fbc4b1461f809e23820fcc1f90472125612a84950b8f556c13941f980ba1db41bf830703e208b40f78c150b8e16ec0fc82632a263fbca9781bb12c6161a0fcc30703e21ba43b6837f04da253c0fc88cd2a5d16c63b8897082e705cca6a975688bb11745bd45abaa2609dc25d818b2bc9161e493841e8a7f5d2c30f86a285171e14a5d42898e1a0a24562828b15511216a8997551dad04363099061021907e620d841f0eda249cb338efb129d04e60e581f104da2452055c5b10b562d2a02ec13914da04e402e825503f2121426080ab064a28ea242c32d03f304e402e8255123e09b4242813909820174125837f04b2072c135832f15be0bd450a81f905e2176c29f843b2eaa11fc42d96b88a7f1104517448582720174125837f04b2095412b81cb047207bc0f8826d086212143dc897e890b072c11c81f10dd209ac13684c1090a10ecbaa847f2d7224f436484e10e4e5bd42a8448586fe243c11c81f10dd2130423e84852c6e14fc3a187272b321e5c5ff8f19157114fe4a783c117fe4e7456d44878f0e23f222ccc57051e3202058c0b1040904e609c841e860322ec62c41e784ae072c38b869c827312f4241830100ba095420d8bef08b2597c1e683d108d604e40f3434394b2304c22380b7221507665ee8a0f03b24e020f3c23903a7573c17c413980ba072c527843104b2095412b9667121e1d44ab0824b0272013c4ae87d70de601b410385cb0fd6269c5fe8c0d03ce0d0c243853e8273038402e81cb0862243c3418a4f04b2095412b83032ac2092c08c81170f7605bc09a81410de6081c0f682ab0fd616742ed85870d7221ac15a8a9103ae5554474974b168a2cc44ea81bf0272074c2e791a30f8a223c502867d0c921c245408b1918162962384c371051e1f0c4738a7f0e121f02474cc6d150a0a3c626486b818656a44748bc48fd71fac22e81d70d2e07ac51247eb97fa079c43b8a0d1a86279469d46f39da224ac2ed82a708ba3162180c301083d1b2e0ef81dd039609ac0f7824b0fd50c0602e81cb097a095420d8bef08b20f341e886e90862597c0e589c915e212f437982392b9e0cbc4d981090d961c9c43583008de712f423596670de6) (ReplayFast.packedGroup 6 0x9542e3413b865232c2099cb01152219f43b085ef11262814460842d1875043e0a6814f225502ae38c8950804f597401340998e321c842d140818dee1be432d8c1480db44842809116804f017419c806d06de009c1bd87112bf242744c38259049a020404c81a32e020dec0d181332bf2196446e82a50cf602acad280f703fd02661bd86632dd618d42ed94d5023205d2040c02700da427419c805d14da08c4388836f2bf2093412c8133130e42741bd865d08621a540d995a501ee05cc0ff890b0bb5009e036805d004e0a2411880992dd2020412c827514d9020604c823304620dbc131810f01010266119849f09820dbc37b86f90646196c60a85c91192166455e40818cc218d42608081088230b2040c71d0e4e0f645364027810201b41b7805d013222ac12f825502da05d438e872702760c54378872b11560c0c0fe85db004e19e4aac80112821009e32c86f1097a105c5088061004e0bf209dc6632dd618d42138195144d0266040806d06de0ce402e81610dee213c537813b0132026c0b1816711c104ee036836f00ba0ce40408161109e1bdc53786f90cb21bc418182630276105c0f382f9082e01b41b7826306fe573c2ed826f036629d20f3c1fd1a5a018413687b6827701b41b7805d067202040b0884f0dee29bc1318ecf097a104476b8ca32eae006caac813a82c30ce4a8186632dd618dc20b84bd0736573c1318ca3021e1bca040c16100da020404d809900ba0ce40f3865f04620c0c20b83bb064207fc4ae815707aa166a0b0c06d0102026c04c825900ba0ce432e843103ce08c413a8753082e260c19d408180ba01b419c865d0862079c32f823304620dbc131810f082e058465197570036020414183e112361bac27b807085071f6c0d995a5022e203a0b0c41706de098c08790a906fe092cae78157036625d408e8f7b01ee03cc00c85051fea1d6c0b0844119e20a0c6f0828f1a92354a0f3c231067212f40f3839b8132026c0ffc95d0dc6118a0f3c231097a573c119836f04c65d5c09dc1b32b4a045c37d406d80ba01b41bd8711073604ec3339701034504ee036836500ba1014036839b00ba117419c813b06ca1c4437b837b0346196415486f104c607fc124824d082e34b433d847714e60f4401581e7009d04ee1b2813a83ff01b4388837b00ba11740d184bd0cf211bc233841106720d9432c82a90de21bdc1cd8e2903fe01bc28b41ff86721ddc0ff440591560954202445d873601b402e96eb0d620be2202d4c329ad0e6e036836500ba08c41cd865f14da092462d827287370174036871106ca0dec1cd85a32b0a29b21cdc06d06ca04ec02e833900da0d9432e8431073608cc1318249067208c429b823306f60c0c5798c1b020e243c53383390c8e105c1dd840515d612bc3758c050bb632c4a2e845c880b1af42af81030a8e2f4c216439b80ba08cc118806d0672191c24184c1097a104432e95cf080a10c209dc25929ae061c0c8813b073514de36782a52d4e538228bc1e7009e2ddc01541e786ca098c12695cf06f6046408b8463026a1ee453c81e6880b0d94083840504b2535c7628193027628f2202c10706ca098c1908b7b06f6243c60d8af3060610143a187272b32236457597550abe22c40f5830f035e292a202c5d707822bac06fc55f178901b6036828900da017406f86f70cb2101412c82611036105ca258fef06720be417e837f051a04644b1440580ba01b406f86590dee101420b85171156095412e94110022005417ec2f918b2544c1468157057e0bf46ac82aa8a2f017403680df080a105c19c88dd0dee145c12b873105f2094ca89828d088226c427084368a2f105c19c877727ee0be462c95cf02ae17b2202c06d097a101412a951305f1101602e833900da037c3bb805d097a0ce403680df109e1014236c2571035101613180ab03a5037e19c95030cc65bac51a832f0c6a2b7c1be8a09184a176c06f8f110a6e145c15340ab860607fc0fe826d034501b619c805d060608cc03684c1093e02ac1be83230d9e1224b748661126a2b7c3098bcc815701b424f84c100ba08cc1038339060602ac1308fef09120aac2ba840509e21cac38c872116721b9c604863507b21d1a055c06d093e130402e8233040e0c0c23680ab09e21b94398871f0e520cb42d181e511a6267471146e5893e13042d386e68bdb22ec2ccd5d7080902ae18184890466081c46285750e5a1cc435180ab181e19222bac233065a198430986b7179912262f6845e821f34f4b4b406d864201b4398872d04ae0ce402e865d0862197c118810f0dd61364297869304f72bcc60d810715d624d42af8070821f017432f806d021e1ca4398872d04ae09841a8865d046608c4181848904f614440ab95130a22055c20b83cd0a720aacaee89a7004225b451645398c3e2112288cf391d96577425b427b8232045caeb841704f6055ca8983cd020e32c430f832900e226aa13dc8bd04f613de5798c1b0aca32c213dc33904e609ec5c681931bc2166425b86a28913197c2418411123a0ce408389db0c3e2bcc60d8aeb196221c435d8574821f1cc412b826100ba0ce4119823109ee2c0427e8281123a2dea036c321021e0ce402e865d086208cc103806d09e22ce446d8bc90232045caeb887709120234a268bf10af1122610382332bae21dc11882630a72)) (q (ReplayFast.packedGroup 6 0x1a5c05f8458822f10347e04085851e2cd2031c1ff01f2021403186f1064a07fc07a80250a46012caa08339076e196434e83bd11320d941554063804a07fc025808500c603d4a8196eb04850216031965306720214a4b89c0810b00940258119022e07fc0319653076e148c60380f52a820ce4197808505e207ec20e813d06720be4146824b28aa2dfa121c01905f107ee0b281d383a612f2042c02500960edc08b81ff0232148c0318339010a05cc20e8061099234b42f087b8810b018c19c817300c607fc197965305ea046419c8495004a148c0b2869d097a18f40fd88ef126a02120ffcd8b004907e63319503146a18d41588c2480c7018c118802500965014323954106720c0c1db83b911d6197432f840f0642045cb4880f91d2607e412b8365023e575c34e8753035623bc23f41f981ea03e419c815503f2305400c82ab27c61ee423181ab82ae066e60d8af315d622c418787d881bf07bc3eb4063804a012c1dc83b711d60c0c031811901ea0cb419080f904ba08e40ef81dd06a20ce438f872906ca0594602839704e21a743a9807103de018460d8a6715e62bac20e95552c22157c24188012a9e225c5c281ab148d01c63eb820480c70094475804b07720edcaa08339060601940aa89c901ea0c8408b94c502ca037c11c801904aa299c60d8aeb15e6040c35e855f00e2066c14c95d710da3ecc9f1961d100200ac0c9886f2e2a018a0cdc339033607e48d083bb079e055c2cd40df804a012c1dc816511d6550403294c50642046419c81df045a12540ee826301be2f9caeb86cb0c260d1424940df867207e40f88c1b16f62bac06f8af283f3019434e419b82aa0194322869c82e72144197416fab9e05ba044c08904c505be14583be82831d0c5b9413394361cca086c6231d4d03463908bd6804f200cb324025804e03440868133065a009c068810d004a0f8c33096e90c6e18d40b78934821b00941b5810d004e0f8c0128257124a0cb417c410d81a2009c1f18661004a18d4b7487310e5224d40b984c0820b08c43ac40d1804e0fe4012825704ba0ce401383e306d61cb438f8729098212eca8985b1067203449288bb305f22dec16d8239128636ac0a040d1a1c20a0c4af8239065d00960688027004a04cc08695eb2b4e1db4a578133046608c419c83e30cc25ba430986370c6a245c082816f0132176c2d185fb0e22062c50f8b7b16622f3447c848f0936334a0b7c1e502de0f941fe8dc082670f8c624410d865a04340688233004e3d3c012864707c60c0c330863706e6245c925816f01322cf416b8b7b0ede0c6c1c681a5026505be0f28b791b9904360688231004e0094181832d2b9e0dfc7a7864707c61984b7486370c6a1ac413a82790bb65cac1b9891704b2062c9f484410546514465f8b590eca2814b0984a515550096068802707c604340128759295e578c17c410d865a034401294af004e0f8c0b786610c6a18dcb74876d046608c40fc810d01321cac0b9410d96f6184c3b6810d03760594acc819b0c3e2f12086c37d1f8204342ed813b8a5e04ea068c02701a20fe20b0cc3518ca0fec1fe912481a307fc0b094af05f2009c0b081ff295e0ce41f1876d0976090c06883a10b4a28aa068c02702c207fca5780d10eda041c19c83e3272e276c47640d1804e07fc0b094af0eda090c12a8321004e07fc870816103761db41f183a101a217e2121c3390472077c0ee828304862dec6108719072e04942188107121d0a0e87096651df6257a0ffc1ff07f2009a0ffc1ff02c109be1248924849b5ae405780b307b507fe19c802707c612eca8980b304aa096412582490731013e07b804e82df0dfc19c876d0976573c33c80b303e21ef4374890f0e66253c2dd88cc804b00940134161804e0f8c26083f88187440416290d280bb17fc1e4878a804f009cacf8027018601744de828880bb009c1d3816128963fbc130825900ba009c0618339137a1db40b7884f14de2a4c2dd82f9054e07fc1bf82c704e6010c0c58199073e506c2748411133505be0b082590186009c4de81fd00b9058601380c3137a0be4013805d018626f40b7825503fa0584a08801103ff3e3ca4c41fdadd6540c13a82f883f31db4277870f031a109a0b7c02703f2017401380c3067207f442786590de226f43b681ff028e5dac013876d2a5601740fe86f1004e1db40618339109e26f437b826303fe051c124826f049629bc2f9816e83ff0dfc17c41fd804e01740618663137a53c431a876d0e3a0f6417c4173831a17e2082c76d06fe28742ed818b0bf5030e013876d2a5601740618231004e26f425d95cf14d9030e01383a700ba009c4de80c304b2098432e83071fde1ba432f823304621db43998a930b76595c77a81bb0642556ca619535283609cc2ec94d7178e14e41cf95a88187009c4de805d0cba0ce437484310cbe08cc1188207004e1db418181bb29de05941d383212ed213bca95859d0e6210dc208826302c6030c1bd8249055219ec5ec83c119620ad45bd40c384c60ce4061804f2ab6047477a88e10bb20414125839f055614e45444163895e5662061d5d701c241c40b9816301860ad4548855b18cd05ce0b981e72b52101c5988941051e29320f3c2b50a7e2a44598855b006e07661478c5282e72f1454881d9068600da0b1c0c3154a0cd432441619156) (q (ReplayFast.packedGroup 6 0xee4009843b2a260be45bd83230a2102fe01280590ed6047419c80bf02ae11f4099c2f90cbe25c205fc02500b21dac08e83391096020438f873106de098412e835100c602fc29988af1d223c9c098c65f02c502fe18180bf0d4627d41968b12817f12dc27e95310b261a6c79c4081817e016419c80250ed6019460a8613026204f4040819b076e004c09985b31466578a0cdc8dd0b6104f6457941e826322bc4f14081817e018c01280590ed61ccc08e8c1502620edc0e78013117604cc62c808103e208e2098c61306722374b17411d867213042098970817f02fc02c95eb004a016419c884b017e018c09893c9283e0474b6f4131804a016419c884b0e3a1dac05f80630262278c1db83b32e4e073c1318013002a5b7c45d8f0518b22dec213832304920aac34e4131804a016419c884b017e018c748811d881e197ca5e82f918b257dc0ab88ba817f009405f83b30b86130205fc02500b20ce42099497174e270202cc13d00b20cbc0848063023a06ec05f813104ae097419c872906ca1cc438f86cf0a66257ca5a96eb02e60e5ca2f8a11083a073c0b1cf3918b102fe0988059004a0ee405f801506ca07e209ec059065e0424031811d037611b4098c059004a52f4098805900c604f4b75955b04f20be209ec059065e042409e813100c638f42bf84dd060104f6098805900c6556ca61832f0f3a06ec0e9413180b2018c012832f05e252f42968c5880b301640318025027a04c412e82570e521cc438f816304723bd42d14163867257d4a77823908261974aad8ef502c610c4139819b0a661a4c121419b8772004c0cd843a826304f402c8321004a04c44f1941f076e08e404480152c1a1982098c22d004a04f402c806302620ce411c95f50cba556ca618431034a4f24b7b9470834b098c3c295cf0337041c23f413d80b2018c0128303045a04f412b825d06de1ca4398871f0bea066c0e782390b46077481e8e671d663c84bb7900e83370ce4afa82390c8e058caad827308f606aa09ec22d00b2018c19c8025027a4f2412f8259283e0594afa955b09b211ec0ab88bb16f504f6116805900c6009409e89e3076e0ecc11c80130ca6059433096e91e0a073c31a88bb0bb60a040878a43164e0a3c58c413d845a01640318025060604f4098c233026104f61f18207067208e4afa86472ab6058c23d8d8302ae09ec1d888bb1b06530cad2955b04c641f419c819b027a0994125824904f207ec470866b02aa48c40d2859d090d09eeafa83b9002a530cad2955b08f608e4323827b29e205540ab8279033509eea6195a52ab611ec77a907d07c6081c393952b12ca055c08388bb04ca075c09e81fb24b909c62098270845b00941168271927e0eca116c025082604c202cc02504e2507c0ef81dd045a08c41908339017e0edc008801300b210ec21e81650e1e130413d82570e52544c483427b8b7e098c03288d92d2e07c45ce95f680b3009413883b7002a08c405f941f045a0c84031830304f624fc02c83510672194c0b2872906ca1cc438f81cf05560e5c79c84311522117c47486eb146200dc145845929ba252a145ca430b5e2a3213dc02504e208c405f941f045a018c18182630ca6059426081cf00b222ecb1b8a9116f655540e784c1067207c4124843109121bac1f7856903b22cc44ea86bb0c962814a48869680b308b4118832108fa14d402c4271846204c202cc47908f60164b8b424396f6041c13d852d0bb65c32098c063017e3bd4a61955b06420ce4012830302ca04c45cb825f04aa097413986532c3a2dec0838c1b15e6090c138841d057e30a43a68aeb0abe1ab49a9427195e6306c5bd83390906103425e83d308ae2bac2cd819b0abe1ab41384243a8ba090c2f14271a2424aa494a8267162104c605f816500c63bd4a61955b06420ce411c8271083a30a429a81312a3909c60318025081a12f41388b7b020e306c579848105165174269853312aa5872145c3390a5a21142af87290e3e253c57542718f7a5bdc24242438e4e14ca0e7cf4f093d043e0878316817f02fc17c8063004a0ecc12181090afe02fc1f193c929da073c71e95cf09ba12f462c8ce7054e1a849dc9115230e498c135c6231fd5073e0318025021215fca7682f118b2073c2968257123a137479c4243817e0cba0ffc1bb2a6907ee0e887c50f9a1f443c98f6908b6440a09ed0c72412451c52080f0817f009403180bf07724f24009801106de530c4f940bf804a018c19094ed077208e40ef81dd002a004405f9717040a184c32082af126a14b45bd40bfa9da0ee411c801500260ce40f88431027a02fc13282570e520d9439895130bea0aac21d81571e7213f49cf925f254a4edc46191f2817f0ce4218813d0772005400983b3279253b41d1826304d6092413682ab0a5a2a4419c86e90862077c0ee841d017e26bca8e81bb180a0acc58084fd09c21c9c01bc6a3006d02fe54887db2dba10845868297160213f40eb80be827b0ecc1dc801500264f24a7683a3081a04f20eccc451db2314a09ed4c3027a10ec25e94c929e206ec2ce87312a6a098c12482ab0a5a2a44ad480370052156c0ec8c7c805300a41478b27166231b4048915c805330f462a8c310052314a09ec4832a26121425a8ed704ae092421082ab0a5a2a4427e80bf03ae138474940bfaaaa23a42298847112a) (ReplayFast.packedGroup 6 0x5d1ca6194e0803f0094040833901560c8400f81732bda1adc9e483b905b2184c0088013146e08147828ca3023a57d429489f129c105ce59c82a51e01007e055832101020094a018303074e5974395869f0672097ca76823302ea08b477a80d1083a120c5bd8c1b15d62bcc2af801f1c3a161c4c440ab804a59740408721067235ac1be8adf01560bf4af686b7077205cc309820085fb02041d382fc861f049442586590e050c061cb820485fb020419c8b3901a219d447f42f5a6164bc427d930685e352f401242df846a599420b42378cba07c411b42d9a79253b413142d7882608f2164d0f3042249fa160d47b0d7102060408022857b086c11480b7228502ee05d86a2839b07344c7408185720b7c04042b98672296a15ad2d5268a0af492f410d821a4d0a159cd8b02410aa698b915308a24bd2152c6b30e321c844d242a3a9565594b8b428d8e4e1bf2145c4f911e109ee3b68a9284ef0ce450e425186f226e2121c1cb086107360e6892884730fcc44041f987da492a0ebc93903ad07de32e843083d7197420c864304710766ad18a20821f043c52e40bb817a02ec84441d7a44a338497841af9dea530c20d953512d1036e15782ad01b6535a0d5c76d0b760d7a0d2c5f716ba10f2084c59f163e31da07ccf11192204242ee406d93da240c9874037806e06bc0368909232901b616682cb234900de48c89fd24560b648c94023804600dc1b68058806f008c19c8037034a09540d9959f120a51fc02480f929da01b20d2c03706fe008c0d280f701e606ac12c8327023d06ae07b83390366098c12587f2834b0ce4482411b8e862eea01bc0230236097c01b94ed03371724aba403780460da45bd80230236097c1b481b3018e0284a4d80f901e6508ca3f84e9006d046e011959f00460da45bd833903ae2862014c1a51cf20b3416892308047008c09889d680470164011819b0051032667780c919e900a602c812100460be4014954102aa008c02c811a834b39e459d92248237012c62c93d901a614140fb95612be1032636e86df277100a601182f90236008c014805904a60df419c81a50d9e2dd44c78613146a0a94a8f80d31e4e50a406480fb1a3607da064d51f278e03f4131801304a2527478e85db019207aa08dc02305f2008c02c8c59023657c20d2cb07086103d61248348804700a402c94bf00464f2c0d2833903b2286412f825503b607e407a94d716ea56540d5954104ee5d8c8a992e9262e29141214277805201640d281d91432008c9e58339027a52fc0ed81f901ea095412f8b752b2a06acaa08c1b062224b41669121231e4f0405b8243829e291a0ecc02903b2008a0fcc059067203f4069898e83b30ce402c813d03af2bcc60d84f70abe08b457541a580b2008c09e8b7a828326b430e81408047008c0148059067204844a494bf034a09540eb8b7b03b207e45798c1b045a2bac2af92e926360b04957422da9f207ee375843083f300a402c8121034a25240eb81e796f630ac60d41d9a9ae575a0ebc25503ae09dcaa08154834b008c0148059024203ec4a48339047a08d432e81a52cca081400d875d16f62bcc60d8a6715d60c242af89d8834b03ec07a8339034a1ef4a8982770dd612f4a8e81552a82105a0ebc91d04e608bc20f41af859e0b2416891d482231404658406d923a544c08f951d2b2a1062011c02900b204846c5964d0672008c12a81db01fa0354602806d08362fbc11d833b2cc901b60ed80fd01aa09546c58059045e047c5bd80379962306c533830915d9008e014805902422e546c594ab297e59341f18339047a08d432e8749040a10c4131824904da575caf88a91160213f4aaa802300ca01b40eb95992b8a216c208803680db4df48c6911d278249ac3128fea80470f8c19c87270b96253c2b88ad703ae008c210830b153a2e9448081af0222304c05b806c83a725cc9b941ab8672106c60c841e8047489c98d92f500464c420d2c24b0d91058e15c97348237093c124944d04c5033e28f84de80531db4a5680590eda0ce4a7881652ed216ec21b802902c6033c0bd811b0337526c090411ba7b227641538a69023505eeaa08120819f06ec067825f04aa05ea0b1c02929e216ec0b280590242362c0b18aed2b51058e84d907080531db4bb494f10b7610dc0dd8059067200a40b1825f04aa05ec186949b170d05ee0ed87ef0245058e0b28b03019e0c3467382a70cde0c4c188855b1769033e0dd93ed024208f411a964d297e57c4ace8980805306ec0b2805918b2048401489492c9a0124217402995221db4bb494f10b7610dc2ce81bb02ca01641f1820727da048411e823502462524b26909b297e2e2454e8d8b20e2260406793c704c60924136817b00521b742ad81e716ce0764aec413dab8207b47a94133a3de110c8984131acba016208ec413047104368f893ab018a49748c0810d276102fea32865280c750bc2d085af1645016605f80250766059401280bf076e0054040806304ba0d9402c84c1039e047417c8b7b06462aca08ec0bf004a016419c884b0766020438f876b04ae0f6421883390c36041426c40bf8102016419c80250e62212c05f85b308263a4205fc08100b21dac12b8339017e055ca898132817f02fc01280590ed6047419c884b01021cc41b2836f04ae0974031813d0a663a44a5a8130827b))))) (q (q (q (ReplayFast.packedGroup 6 0x20a40498143029e052496e91bb2a824b241c9907b136e13c406080fc831b0f8c0c641fb870608940298def04ce07ec30287e884db0774959949b23760b2c52941e588164b6a0eec025039b018c4f1419588024b6a0c6c40313c64b220b9d14d25ba3b9c96841718826278a0b6d6711eed0446088912529ca4402088c1110802100c9e14111a70a102c9c040f9929e073205fc43d004213b2040c6b702ee1a3c4d6406596a25cdc8e3404f8d2203e200fc06506de0c1cacf804f0e561c8438c801f0982073c040802506d2026c33096e90b4618d41ec8adf032a06341bd81dd1ee605c47958f4d05c6299a04dc6af10c9020605f83b2809f020404d804f01ee2272027c0650102076c04d836f003e17241d9804e8103567c1b7801f039e130403283b7004a0da40f2826d0cb605cc2e4816d27d600a4793822f04aa020497891c1261e4c1c08f8110810302049a4932126820b4c28091cd023e32c2040c2cd05964a9c947808123ea099c1c1811f14d505b6136836f00ca196c0b983071096567c00f84c1039e0edc012836903ca0a442ed816d16f619e413191f9046905b6117825516f609cc08f816c85230dfc81e8f731f3e0b345bd426d83ca0dbc00f83b7004a0da4acf81cf0982019418386612dd22bbc31a863904da0a4412a959716f64fac15880d705fe0ab2148c36f2b3e007c0e783b7004a130401481e506de007c1db802506d20194b748aef0cc218d45bd826d86de0dfc3de85db27d107961b7801f076e00941b4959f039e130412f82590052079433096e90c7209d45bd41e586de007c1db8025060e296a032c1e506de172416f82d90d6a0194012962283cb0b7c01280632e020a4413681e485bf0dbc16f82fd003e507a17ec65305eb012c03183b685bf018c1d940bfa83e02fa16cc0630ccd0b5eb0a81228593174c2e88d44858b189c16886a4856b2f8436f86dd24e50ace3808c5e85470a8c3b296be85472fac3af8bec8523199c33286350ed6051c38c86fe851b018c3d3428586d6244a141c663004a2442140c9150cc109f631b841110ad036606c851c831316e426b81890bf21d2cb5e42779a0a2ae424b8cfa84db0dfc1bc826d162908b69f38401045909b64ff827c846f0dd41b88c84845b0f9c8834153834e02440a94201859208a410990c283fb1d0c6ec41fba122099c14887d483ef18ec54c41eb872a01543bd41d7909658820e6c6d507bd030ea9389910185067e395828c82eb0ecc0124173860e1ba4537413d8236155206dc69101b504ee5b280e8820f0fe476f83768187435ca9380c3020e0b141f38bf4821329ec92882d11765021e2c58086820f42cc86a82c5221102ee328864c81631c2490b8c4f246101b67e0893a80471cac398802280c70ce400f81090e5a1ca405480630cbe1bf2031c01f01521c7c39483650e621cb41b5836f0212081c130825704ba0ce403682d70bea02c4a898237027a055c2188683020e2a7418582b3024252fc05d80812b02148c2cb82d100c5041e9879309244a45449858627007214240ea87cb11420a1435592ad2bae237a058c0b10672306c5bd81070612257c53340b18bea57cc19c80b10276055c08395f312be11fc0c9818b033e258411a413b840e3dcc0ba88df165e041c2e640b18bea0ce460d8af3020e25e4575855f22a64c24227931680db007c054872906ca1cc4396836b0212081c130825704ba0f8c19c80b10bea04eca898237027a055c0368a9d1e3202ec11a823d082e303c0f7878103f62e92036c99900d904ee00f80b10e5202a4084825d067207ac16f810702e502c600f80a90e3e1ca4398872d06d6042412b825d067208d41cb84310162544ca7884bc816308d41cb80b1162e077c0ee8571027502c619c8235050653c411a8339097a041c1cb895f016212020bad29b244a454484184c480db075c03694b5165d05162e785d30baa3582084c01f04ae0ce4084814506d61cb439480a703f905ce0e68b74828b042400f825704ba0ce478e81450e5a1cc439494f109ba1bf417c891d0192339a0a2c9d70213007c054c36b0e5a0162040d115016e461a00fc33901021cac38c8721003e0dfc0a2817502e607dc35b86130d1e1a444878679136223ec1d384bd02ae080411a93d704da042405493448403007c1bf8081067205140b981f70e321c840ba86b7121e19e410083a7097a05dc34794c50c26095419d8416840353b44be82d883ef2ce415286b3046e09543c14173810205cca018145024105ce19c8081028a1c64390801f02ea04741d3963306fe1cac0fb86b7061a1a3c487867902e60a9a0fbc08106721c64390801f02ea0e9c1bf8ae5054a0344ae784bd082905d6092884b07b105ce25e815705e9051600f837f01021c643958339004a1bbca0183a7028a53b4af682d927921adc12581750c261a3c48783bf0cf209b447d84bd02ae12dc15a8280828b0a94359955b04ed007e0408339003e0c3c19c8081003e047439080ab028a05cc11e823503ee19740ef820502ee1a440ee8011003626ec09087f303660a8a0b9c3390102007c08e80ab028a5974a7686b70d1e1cac0838b7b1962306c533890f0612371c0f2414596720a9432e823a823b1c8438c898f16ea1a444d240abacba0be200fc08106720094a01801f028a1ad43bb82f127920ee400980151946) (ReplayFast.packedGroup 6 0x12b40f5896f0a76030426384f115b247ea066c063161d02362018621061d0136031804d1d0202348fa81cf2bd60b8cb48408d837a0132034d46f08610136852804d056244c2026d203045200bc05b808d062a47bc03a80950f321e7c3c687cd1a2246940268313076e0f8c206806900aa47aa046d203016e023418a91ef026611248fa920123fe102c18b91eb081a278c1d99727234a13c48fd888d096203343e280090c861e9c42e853b12d61a0c2684317816e00bc11481e3095a469429e928d23f50c5690180b7062612cc8f581e3039a4692189d1f5081219fc0318ac4861f518400383b4817b02f4812430b84be44c217fc2232d410bf61fe90a484170ffc8ff40cda3520334311820b23fd033601991f5081246a410b862f0199000615b8000853b1194a3d41bd824206f4012421584be0954117825d226246ac8d491d5016e01cc0fd420b8416014c10a91e308025a3a10ac033041607543e388a50f9a1e4c02982fd042a0ebc8e381bd24060a741438b70837b104c1d984c1211e06f402c42fd9d020f8c20583f5076e480c8f58011002e18dc76f94f50cc21b140ce42f78b06408ca4f80210e4e13b2171d6e9155a198216cd67f2d0a310a040d78b01010b4e06a96348563018ca0f42a19fde1d3a148c1f516e90a3603684ea84570ce43f9421dab0e2702106c84329ad0826204822a83fb568483f4195965206545958353163906561aa8359188105ce17b8234829b2fec2a640e78012039a07ec22f0eb1017610d9452807b142c0a680ea800303f4910800124ee017496b803d25be083431790db00661024066ca651b1900f601e80cd259900f6000927721b6014c07e9221041600cc01e805d25ae0fc40b992c925b60654034878b0ef2160447592d8832b436c02e80bd25ad05ce86d805d25ae000493b805301fa4884105862903190336000927721b6014c07e9221041600f402e92d7032a4b2431483fd019a02f4a3040cd80ba4b5c225843f089a05ca01ed0db007a13c48dd81fd25a2033496483b900264b6c28584f925ba408c96c40cd800249dc02980fd2442082c8dd805d25ae0ff43f68515019a4b74226858328e245320fec00124ee014c07e92210416017496b81fd25920ff421f80cd8c5203320fec00124ee014c07e9221041600f427891bb00ba4b5c1d9843507c64b347168577106900f602e92d7000249dc07e9221007a4b24314888321b500f601e8195832a4b44207800124ee03f4910820900ba4b5ca0f83b7229a004446a8457183d06567ae833908e100f607e9221237600f402e92d7000249dc966863100ae082486d80bd07e25d040fe8068831b02f40c640ef8802085202ec00124ee0174077826704b24a62077c00124ee065407e922101de4b2433987c50fa208247b492cd08222c140128234832b03f4910800124ee03bc96492df21b603c631786730f8e22943e287d10c5208242018d750e0a0eba077c05d000249dc07e9221041254f4a0f92df21b60f8c20686230c5e00cc02992cd075e1a2c044c28701dd0176000927701fa48848a6805d2592436c05b80f080bb01748a6800101fa2a9c22892dd0e62022202ed2db229a0654000927701fa488402e92c921b603c602980f12cc2519496f83e3096103c6000927721b6014c07e922104122df407882a10bfe07f6296878b0fa2424412b929880bb000493b80fd244208243e490da80030174000914d032b02dc86d400180024b7c0ca867f25ae03f412c806304c2507c26084bb258200941c79513241e2dea0cac00125be03f49108623043a06549648e390f8e2294baf92cd00c2190c03183df004a07f2136cd2d04b2200a0fec23d169d065602e800125be03f4910819521b602dc077914d259a0796206941e832b017496b80bd21b5017686d800125be079407e922100024b7c10e92868003018c86d8001229a03f49108039043606543e681d100ba4b24a3291bb059e041495941958002453486d80b701fa488410d8793032a4b3402a978107ea4b6a0cac79f00ba4b24000914d21b603f4910821b03923d74207963708ae065496b88d508e24b420cac0610c720174964840f07be00048a690db016e03f49108f5d096654dc96888c7089219843a492dd0d8a5c9c0a381fd12d50176000914d21b602dc07e9221043618a471c87cd0f261e7c413805d032a4b5c0ee92cd00c209f20eec05507d65e020cac3fd156901768a680fd24424b4455388c68003098431c80fd24424b0400091bb0a5a01741f190db043658f43e58805032a08c4959838306321b4c330419580ba0f8c3ac405d81fa000429691bb21b6017496080fd2442086c5c7823125660e0c499405d81fa488486d821b2c7a1f343c9882700ba4b2420784cb2599017607e92210c5240ec96d4001a1b60174964800125ae065407e922104364b2471c87cd0f2600cc0ee8411259a282c96d41dda58218e407e8661020a070495993d9116d000607e9221043638e43e68793017a0ff4000405d81fa488410d80332a7a507c47592d707c6103c96d92d9017a4b3429e805528a6017403440ef8c46088c68883f701dd06361f8945281fb097407e825f229903f686d92c103ba4acc12a9299016e0894039826d03b607ec93b822f25be063407e8055259a0a34a1a8063004d03f6039802f2f021e2c3c787950f36)) (q (ReplayFast.packedGroup 6 0x18c2ae8b0f18221194786801b183e03c483c406985da409c6f5802f00c615742ea85d30b9e0edca3283b30966004c00b804d09e2402c21e839500aa0d1406290570b1e01a4834862b061e0fd463740c5911203143bf43458aba12cc805806328ca01346f585cf1f16415c141906885db018c2e883491fce51941d989e3009a13c47698085089241ccb93905711120bb44308fbd1076095c1a24349888e02121a3c1d520150d1632b8f368687218c444433f8baa174c02a83eb0789075602085d50ba6086c02a83eb03aa182c1e2418d80aa0632092c12512f506960d28440826b0ce4282824b026908b61169396826b1b8c09a422d845a0cfc1fa83f321fd0cfe4e39362835f5da420881ae82eb018c0ba42c3858623d20fdcb9100665a6a074c0e903f502fe07480be85ef03a417b421d81d2087204cc0e901310b8e07482e281f303a407c414d81d20532140c0e90501036607480d8867b03a438d433b81d22e2a0d2c0e90349034607480d0819f03a4067433581d22e02197c0e90dd90bae074893485c303a44a742d981d22512101c0e904050a4e074890e84f303a448a407781d201da006c0e90019094e07486d4842703a430841e981d211c20d1c0e90bb50676074940e832f03a4213418381d2068a0c0c0e9033905f60748196828f03a40a3413581d204d20b7d5e709ae4f3a0abc2f900c6096425d8157051102ee05d8651175d00860098021003102160428279026f0b7c012408585b2021409b88e882af200c789413784a6084c0ab83650e22093c09b809d04f2011c012415785b2055c6548aa3051e32f20abc15705b20cec19a8a9682af0b64170834302de055c18289ee82df069c0d48aaa82af0b6414d83570252084c132834503062aac56a86bd1f665d4cb20817d0302206440a81df0e761c2c40988072b9e2b3c19e8ac9047e20fc23082750906055c0b788b4830704a41ab82d9068a0a6c10982650306206440a83891026201c0c0833d28d20cfc11f883f0e721ceca8982e903be09d4139816f032607a4147832e83d3353c69c94c902ae11820c1c29b02520d5c16c834505d6060c0808347101a204c1a481e90ece5d4c6ab41e985b2094c103821304ca337cb2081df2b9e334c0f4873f0ebe33720f4c66d0ce20a4c71f81e886930a6cae682d90e6a1ce4385838505d2337c66c821303be573c6698253040e099466e87131d62108441983e30bd212ec45a8cda868f0a6cae683570252084c19e9469067e08fc39a8739070a0ba466f8cd919ae077c13a827302de33743a981932ae65324565950519b50d1614d82d90426099440087fd0ff6204c4048815067a51a419f823f107e1cd4a89838519a62aac3898cdc85d73ecc1758cdf0e6e5aa21a1c279065a094a19dc253064209e219acc87051e3262197c71319a50ca60f695c1049620e2042cb5b010a292a13cc32902420b641298213067225241978063185a12ec19a823b046a09e40ed89e30e8a19dcb7487f306ee22fc0d994ab0e790cd60f796370f7259ac1bb432f86520cbc03184ba865f0b6403182130496004c6168803076e0dda194c0630242084c16c951304960ce412995cf03de1ee433c966b065213040748c2d04a6084c0f8833905020fe2194c1bb213613bc466432783761ed206fc4a9091e2b2200cc0df00310b664e58253acba094a109d65d05b108462328b6a841f0ce44fd4007800e089c93d821304030e8c0124007800e084c1d190cb041e009493d400784260c9c71e825d0452084405b8329234e00ec1008149000e4a4a194c2072935084e71e8207042608a410894bd2509084e71e82070652084ca5e90c4865338f410394bd21fd0c9e1938e3d0652084c12f908086530c9c71e825f21150c9e71e825f22910b1e5f2862c82ff1f4c0bf83f507ce43a20bfc17f26390afe1f59742845f08bca8142b588ae2352128d49f08ce16ec25c403784be00da0fec249068e064c0fe413b856a358c9134137860e0924127834d04c604dc0ed802b03de0b1a074c0e900c6519477a40e9804a5932049c1cf09820afa005c5212da5001e200850f0016019c00380090276024a005c7910f1e1eac3cd800b01d1077605b8211062e2e4c0ee419584a2065218dc07f08ca027425c81b708710c662af946c862f01543188211212102fe2c1949f017d0c561fe88d0848f1a1c1234313860a0a6c16e430f80aa0fd41e342a182ce0a82185c33129690bf656e8120854b086c076c993001203b2106c307041903be01a80ee85170724152428387ea0a2a112c38114d904e61bf8138842b128c2458d0e84170c1454a4153814604ac21181530f62212443f84610e76232a0fdc10b0af20e720fad3e1086207d415741bd8aa2153c31f83dc8267507c01240cd999a12ac66740bd85f200941c3404d809a478c05e920304160134066813300c602f49018025238e47fc38086df047a2f0a05ec04d23c603348d28629026642940de91f505fa02f2099c0cd234a086c85240cd809a009485291c7044a0334099825f226202dc10a825504ba46ac8ea8073070607ec8d4950303822ec2099c30b019a471c85281c7009a478c740845124021c743938215084e0a0a066d0a5238e089402691e3006a480c201825f04aa44c48d580b7038601cc7438313011a46a4223845123de480406691eb00aa) (q (ReplayFast.packedGroup 6 0x26471d41ff854a38d42e985cf1c62142c16d8e15007e07fc71d82e38c420ffc140d0bb075907fe1528e351c62142c2de81ff08220a020ffce3105b638541528e350a1603842e985cf1b2a100468b81ff1a250b6e1528e350a1616f46ca81f31c3610341d942b98446596c75b8f5885670fa40ea8bde854b1cac00142819c3607cc6ca42678baa174c7af40ed80fe01f40764247806a00fc6cc407787c610041f38de51b86119431b808700ed01a62ea85d30b9e0f9c2b6887310f21de44128068848310046ca4227abfe1d0c0c4421b96de024457441458baa173c0a284d71ab5015e03a85d50ba21124443805683e717542e985cf07ea5e520b5c5d30b9e15b20a7c40d08223f82096ceaf1d8e3e2c75d40ed9e2e195c7e440eb87ea36f2034cb630789015e2e885cf08923d2201ec5d10b9e37246ef844903e5000e034800300ae04b401e84b300c60edc009843b087a005c1d985d306aa13042dc877503562804575403d80ae01a4001806328ca278c1d984f101d637c46fb8e1f1f2a0b6c3e287cd105621743d686571efe380c71582570a36383c71a803d1c6103ae02b806900c60ecc27889e328ca03b46e48e6301d63aba076c05700d20ecc1db8085089203b41208dd50a36377a076c0b7010a1124a3289e3076613c40a7816b0a3639dc0768ec682d739b475d80ed8c4e086c16d80ec829f01d42ea85d11efe219c43087af0f9e20ec32b84330c02053c723821b2371053e8048f951d3a095c747412d8b7a018c1d9946513c613c430c86150b8a03ae16d80b70c4e0a9202bc003004a015c075860f00c6021414a82b905c503ae02b8247000616f430b80690c4a03ac2be803b004a179c2e885d30c8e1b6c1768543010a0a54096857b0b0610dc2a0870107fe35f41e68d28825b1a14175889f059a171412e82e481d7111cbc388372245015e012824700d2015c096814f0076099c042844701d640847b78f9b044e1b6c166816b07fe40620b5c62502d6533c4108607281503ae159814f00ae01a41238267007604b401285d30b9e0a040758fb70db63eac1ff856b216a05aa140cf8705da3dac23284371efa160c1ff88551ef103ae1598069048e015c0a78625025a0e0c166828101d6413c7bf868510ba22cc35486dd20c503ae16682f70a3e418c0758e7c85030acc0348247029e04b401285d1044e1b6c1a3828105d63fdc2c180630e023fec1ff8d2885d73dfc342885d1166369a140c465086e1c0414042b3829e015c034824704ce02142238451060e04b40128fb120da3e0c80e8383044e1b6c1a38fff08ca10dc53882818baa173c6ae8d6d2c0e338a133c25d029e04b4012824704ce3a647c38a3907fe3df2133c14f00ae0214223845104ba04b4123806904ce41b48108ecd04320d1470487c510ba3dfc8278583086e119483183e72009099e0a78057010a111c228825d025a009412380690baa173c11386db068e099c7578ec71d52119421b87011aba16e46b642678db60b441338344829f04b402b8025048e01a47f08f670db6053c12e82571d463c5c01c8345113e0ccc3e2860d0d0a3d0c3ee94cb06163f4a0a7c069004a3d9c7c882cd025a0acc7f0412d80c6015c0128069025a5ba433086370c7218d404282e32bc6275c00f82eb14da053c0ebc45120ba0f9c7ff414f9ece3f5c7ed8f910dba0e0c0a78b3e825b009415c40f98dfe0ce44254057800603e4031812d004a015c31b866112f60a0202bc003048e03e4031812d1c2a009470d835d03ae17542e986670cc2081c31586391bfa015c24683cb1c0620d412a87cf1c7237da1aece1b0ba2174c2e78e3107ce349468b8d1f06ab046caff40f980c603e21a6d07b1b2903e60348003048e38540128e0b1c761b6c09685cf01f20d346fb825d1c1e0e0c3a0872713ae29bc3b68cf6869b1b6c168860904cf1f2c45086a6825b072c0e4812d1c06099c6fe40f98006385471d80251c1601a436d86fd1c76382c11383471c36275c25d8c1b19ce11acaf181ef1df603e21a3c3e91146596a187cdbd08163f5a14ac5bd0bd6114430b4247804a01a4001830f0c2e0a540428e150ba63d9c3988f910706091c0488063098217c41c78fd7155e1b744728ab6848f01a4001830f1ece0a541a38ea3048e3a0c7e9424784aa3c5c27887311f220b3430b82f71f92195c33488410fca1fd412389f91e850d1e0348003061e3d9c70a82950e623e4416683450f9620441a34295800601a41878294868f0e0c1ae43458c4e08648dc430f9ade143471885010a1a15042788085088e406417b904485db0fa40b581d5a882596a075c6dd0ba6173c0a4856f2aa203aa001c26104be096400185d30b9e0ac401281d50bca171430b85e700523ccc10c87c51056195c2be947b28e2544c1768af306b62e0a176c26103550756158802500c6098412f84c1097652bca8982f915d6300c11a86390cc203163b888e480d301a472082591e6e5e242ae806300d23904a0f8fe71bd618a410d81d51c72402c3e2829d1056195c8134069810a0bb481380630aba01a476989e31fce114483980c520163044232801b097216242f882d8818b018c0348ed313c63f9c6f5802f00aa0fac19f88350f2a02dc033406985da409c031855d00d23cdcbaa84c104ae06aa034c073037e0bb48138deb00d23f9c31483471bd6) (ReplayFast.packedGroup 6 0x1c8400783a30ba2174c2e780250e5a1c644d8830708ce2b7c170808302ca35e2041c0030e5a174c2e79625283a061c847947718f6327c66082fb19d9015e001872100ae1a3ca71906f0e5a1634183811b0676566202bc0030e42018c007803900060a944d884670106015c3968719060e0b8202bc5d30b9e015c68f408380060ce43b6871902ee051a02bc5d30b9e351c1d28d70809f000c395803900064fcc79580570ba2174c073804f2c4a020c0658d1c809f000c9f98f2b01c6013a073c057000600e49f98f2b01c6045400980e718220a32073c5d10ba6173cb12808308ca12d407340e3800617542e885d30b9e14ac2929625285235e46af84b51a39015e0018f2b27e600e400783a301de0f8c02b81170a4a50a4071821103ad045e001800f074600e402b8f2b27e6045400995ed0e222564233843a822b3cac348862d06ce0b1a073ce8d1af1020e2ea85d10ba650a46af404f81ce004c041804f0c59039e34893f329c61b4408a843b08ca154a071c5d50ba258941648d3501971194746405787c61a449f9852b1452015c11694290421015e35b8251067900e6152800f07460a54042400f81de003c01c80cb00ae038cacf80e680af015c2a040e781ce1854205860e81cf0f8c00183b30a4e13c43df87a906820f8c2e980e71bca41b473e83f521a24014108902081cf0f8c20583f31b32370c108803c80af000c1f183b30a4e13c43d48e731bb64174831805707ee40642598ffa81c7000c01c800f07c61efc07785d10ba6173c0718d791a8e419410d40e38072003c1f183b7002e046c01c8003001e0f8c3df94c48197032c001409987661ad404c4039800600e47f080cb801e0f8c04bc0990e5a1c6435783070fc205f204ac6390392199404d866080eb1d040b74039861e003a018c5d10ba62db4164809115cd003e0318039001e397403a80ef000617442e98031054a3f6c0a58b4912462d042248fc90e421c3c17540678ba216e45a48d0101222b02018c2a52b3e00e42e885cf09323492007c03900ea0b7c00180ef012a1034209800f006213c4293852100ce36646e18dd51e6a07fa033c06700d63fec036d78f1fed01ae13381f310620d0c82240678ba2173c7308e7704ce20c444585b68063003c077809508261034a76907d006236647308e7d0572391a018d4ed08261034077806d012e01ac01890051f2e088c31182d501ce5a3a018c267106a1e5402a8031057a019a035c0030772005400894ed082610342e78ecd1d523b040f9828304ce01542858ebb106a3b1c6b488850f2a1c8c2c2811700d6081c10b82031d11025ea76840d0006025c7548ec103e6142c3978ec6812f104c2068097106a099c1359004812f000c1dc80150022104c20685cf0f2a5dec802906303e60a0c02a850b209e00c422d906d1ad222142c282071e0e1c8c08b8202811f142c0f9406da9da104c2068de51b3e370cb2d8d4b1069003e077809508261034001806d0a4e53b483e80970292003c3978db6801f0524001800f0e5e3eaa007c14900061674007872f1f2d003ebc7839503e6099c02a80e3106a20bc3ca883b00ce02440479787001e06fc096406d88261034077806d29da025c0a5905d1d8e377c7ff906d044607cc07281fa812f36647308e7d1c8e188c17f406d881a000c2ea85d10ba6173c2788521012e366473b8e6d1ce6398406587f71ca20304a1e806d2c4a35e425a8d5e812b000c2e885d3165a0ecc1db87bf09e2005400b8095012e366473b8e6d1ce6032c7288691287a0abcb1294291a39032e2ea85d101960a7c3fb88611cc220ec2598e6308925e1a04bc14b20ba5e3c824409580062cb42ea85d10ba6173c5a18b4b168e2d2411383d7096623ea03ac03901de17442e7861900ea0a942f5814b012a2d2c14b8b48812b03bc2f5814b0baa174404a8097052e2d7a04bc0ef0bd6052c2e885d308560a5c5b64095829617542e985cf16c224c45b7811b2b8901d600180750e5617aa03ac59d113900e600182f7054a03bc031800305260ccc01c8ea32936095412e880306b629b201cc03900060a4c1998fdb00ea3f2423284ba80eb00942e885cf00ea1124bc388410f42025c04a8f9104ae3c5c401883f14da0a1c1c78d2a866710343d4429380060a4c185d4031f850a4e001829305ef500c30b429380060b94185833305ee3f2439587190e5a1c841838197113653cc4d8846705250cce1338dbc86170b947f0965b106a1f3c3ca8dbd00aa3444751949b040e39ea17bc003105e20ecbc3844905db1cac7ed42eb898212ecacf846705c22d1a172d403000507feb2d82671bc903be00181ff1be203bca018e14848317fc239887281df38c41528e350a0e174c2e782410eaa21f443c8795104a281c6fb80ef069a38ea077ce3103fe37c4aca88ab1b2a37f40778e0a8483090471842db8d12032c26a41ff83fe38c44128879054a38d416d8e150ba6173c17241ff854a38d416d8e150ba6173c0ff88791c620b96176875483ff0b9470f88311c620a9416d8e15007e07fc27880e1000617542e982eb0a6238ec34782ed075a281c2ff8df70786071ca7986371c350bb616d82411c290bae1ff862107590b9600182e50e5638d2172c2db1c2a111404242db83fe13c400185d30b9e14847158e311112217c43a8d952f1e15bc1f1840b0da6)))) (q (q (ReplayFast.packedGroup 6 0x142c2b6814510fa1f3c6888ea3008a096c0db809c8057000c004978f1fa61a3c2e985cf107a21e42b6857309e200aa018c00f0cae096478b402b8da61ada006c009001e000c02381e500620f8cbc784e50af50026002800f0012003430c8e5d03ca3982006c009001e000c006802b00fe01f408c825f05ca03b47518dbd1ece3f2478b88410066087c3f287cf2982074419882b71e563d0a015c00f02be5132006c0090056003c19c803d0082056400687ba80830024007944d007b003c001807900fe01ec3ce819d27e63ed401e8edb01da3f4c0658f42807b17442e985cf0b2a2b9c6bc87751af60a3c675402b800a0c2c0014009801e000c004868f007a1494a7180410376013c00780430006149419c80d500ea00aa027c07900f60672020c00f0006149406a804f0082057c9e3404f801e000c19c80d520de010c0028079015a00ac0a2805b0a0e511c7ff4041801e010c020807b02b20272020c0030a4a1a3c0ce94e2807b08040904009801239b41238d99080200f200dc6371b250026004804107c610046ea8de5000a003c0018dc3009e006c03f807d1dbe37246d494290cae4fcc41e80e71b59013e0028dc30c6e0ce400780430006015c0278ede80af513402f801d008605640af8334809f1ee40404041809e0104001803d0072141c39590488073174c2e78038807b174c2e784f50079013e2e985cf00763aec27a8d9f006a100401ec56d0ba2174c439887910ba20942668603075900261ff85d30b9e00246ea84f50076367c01cd0bb140d00261ff86210ba6173c01a8281001e000c27a850705424122002c5d3000a00f401c8009208a37548278057047239b4103822329363aea004c00300ce1cac01c8247007a00241dd822d03fe1de440f80690c420eb4027812d1ce501a601e90631cfa3794047906c80cf0354001906f0d1e1494a7183bb001e566419c86cd278e0b4c0ac847480af00e42ea85d30b9e0f9c287856d048201a201cc0091fae00f47f083f32cb620bc41d88350f1200147e980391b7900f6001803d0d1e003c13083070fc210c431a87210e32051a01ec063000a00247e98dd5067e20d43c4800f000609647948317012a3be201dc25f001d00e600480030d1e003c12c8f17062e195c7748fc9039251c4a79858d0e420e5a018d41f001d00260018005001e4f24278852101b24112002c00f0006130c00480051db64174a01941f1ce60f8c27f806b1bb5001600480051fad0026002800f0006002427884f309f200c4a0182a11fb5002600285d30b9e002442f8875007203ac2b640398012217c416800f007254f4a0f83e303fd00e60f986148013001400185d50ba2174c44484cf099a002430383cb106221e40b583e307ea0fcc01c87a91b7900e60078e5d0c3254f473e4031801e4f2472e40058baa17442e9803109ea0f9c01c84cf099a001402b40398baa174c42f8863105a20941e183c50bfe2d8a018c00f000600c428184fb1ce60a8482e40318062207c3bc803c806317442e98077099e13340028603075a0fac6ed400f801e00c40418067007200ec7398503111201de42f882d007b0cfc6ed403b8072020c03380ef001e00ec2ea85d10ba613d41f3803d099e133402bc0090c061a041e2403d801e020c03383e7007213d4077803b0baa174c42f8863105a209470083c28073020c0338003007200f402b81150be601dc018800f1cda411428780d983e63752041c039007a015c08a85f30be200c400783a308ca021c2c4800d04a606bc16c406780ce3fea03bc58308d20362033c00f00623984287807700c6045401c80570be203bc2e880831a2a519c0334083822a16ec02b4077807a00e402b81150be6003c1ff807680af00c4007811b1ce6015c2008d9880af015c077800f0062046c73b845100c6174468040578062046c031800300ae025c73e405781de003c018811b1cee11447398063010600f408a80390baa174c1ff811719fa398402b84651a15046e0318083007a045401c800f0006175408d87210292417483683ff05663ffc2328b6b086e06246844149822a000c39095250106003c07785d10ba611440a58b5316ae015c5aa411b812e000a041c00f0106046c096c51520b9046e04180311ce5045e007862101de00ec1f481d50755020e018804f001d00f6018800f054a045c01e804f8a1e141c73b403d81de0a94041804f2f0e20ac40f81170062003c01d83a9080200f46cc404f822e0a940418031001e03bc2e885cf203a398c027814b0b6a222c412881d080200f208bd01901de0d24007404f8062003c0278e62822b00e4071c0630981013e28790188063013c01882a5010500c600181170d1e0454a7180e30062013c01c85d50b9e34dc69f82a52a9a54c48548191032604b4240811b0a920652096c68f29c61d4cb77411b832617542e78d37000612042a483cd0b22340c3b587251aaa159c7d5411781c6013c001872b200504560718031009e000c2e985cf0a56149404185930b2a1d2c0c895e71a8d038e018804f000617442e780e30a56020c6a640e380c6038a073c86305b5038e2e885cf006235cc0078d25074a3532065c7f105b500c619b959f037603bc001906f006253143a186328107003c077844708a2407203ad59f2955015e0c4874300e9013e152804f0006015c29280030072) (q (ReplayFast.packedGroup 6 0x440098015002e002411a823d0c72198402a8263009600b44328683003e015ca1e89d7047a08d431c86610da607b41038a6d009a1cc404284c1133211040fb802a80af002400b898e803f07b400b8015002207d400f897680ab07b412b8ca30e2a07d41a5801f832210a2004c04b004a018c024801f047a5a1c00f8049047a197c004401f803e275c027c04b0049007e031804b00220a2400f972527ee08b200fc28905f2012c00f880304ea5c04116401f85f201240258025138a0a2407b824904ae007c0bf8b0502b9002602580250022012411e82350c7208140258043002e004cb41813904c609e43989779077e5294004404d8d8e0602023c77102fa029a022c65b065d010637b8666807309dc06f8d3909222b4a015c1f9058a00aa011c06300721cc439596330046130425d81ab008e121453640238e6258cc031803900460c1c0cf872b007e360c0e780c8807f2b1c697828f19a1008e01f8045004500fe393871d032e00fc33040398e4e1c741f1803900820f8c02682fd0dad01361f1802f008e05ec50b4047898217cc02381a308d612ea023c54b024500e601c80458e4e1c740cb803f8e620c1c395897b04f100e63958700806b0b34165804c805f438c01c8035263200bc018c063012d00be01a9319005e011c984825900624bd402783e3008a0fac11a92ff0c721d24030803f0cc1013e98d802f00624bd491389bf1c12144c576812105a64c5a023c03125ea489c4df8e390f9a209c314802f09060ff418a8e090896280c98b872b2cb2208a018c063006100e612f802e8063507c017c0352632011c91391532ec626fc027929d005e018c33296ff00724c2413892f50c520afc756803125fd00e60238035263200bc0318665046a5bfc027929d137e489c8a9803925ea015497f81e92c6e0ad49824055809e4a74023922722a600e497a80352632018c4df818d0c4e026498d405380c61982017d153009e4a740398047137e489c0178035263218dc31c973d24f22fcc346404f806a4c6402380632d82018c12b803526320704027865b008a0a22027c1cb024a072c4f44047a2a600d498c80472612073497a844d07fa0954031929d01fa2fcc1224047806a4c640b880352632071c8a992f504aa018c94e80fd24f2077497f8085006318dc97a91530552111c0189304806b00d4984804f24f2191c031804722a6097c12c9227047a229c0c792fe808f00d498480b90c8e018c88d822904122ae411e89e313c100d60279279008e014c97a80350806018c12a825f253a454cbb18229038601cc046844705524c1458792ff00aa12b40f5896f0a76030426384f115b24c42029c1cd008f191c0298063283e454c11e804680a74bd420186470442489c027927900c6344452b87c50ef2014c9828b0f02da4bfa029d2271a221f143ee864700c6013c93c844722a6096411e826d253a4bfc467808903c5013e0ef8647047601140ef8063009e489c4f1825504be4bd45f99763182d013e029862300ba03c4bb182b125e9011e98c804521c6018c1db89e3008e004c9139305182210ec68892ff08ae1b62023c085089205ec98b4045808a0f8c4c5404587c6438c97a83eb08064bfc5829318805700ac59e4041832e198201fc4c1097658843b895130d8e0c02000c2d1000100f63d382348077062c4c6403980e618a4273403786720a42015c02b07fa2da2019c0b716f900c6108827d08ca004400e81130972021c2f9833480574dd49b283f1220100a65488b250abe2c8200fcaf9003e2bf41ab8ba2803f0d644ad401b85e605ca001c0030f49003e00187c2800b007c09b800f047a003c09b81b3003e0b7c1b7800506720db4acf80850e56018c08e80bd098228ec16081570881003e0d982df06de0014acf872b00c6097c2608085018e4fc40d24005810a0dbc00f836d000a04dc5bd82df0672567c0318a71039e29b42608c1b03a600a41d2825f033632c2002c1b3001e04dc002836f003e05e40aa812f0031003e2e08137000a007c0d98179001e059c0ad80f30456006428281350cf210dc045400f800a04dc00f8179041e04dcabd400988820212002c36f05be0db4acf80050012316401280632936073c0144009ab3e038a002c36f05be0db40128c59006e0282001c00900060014152905c800b00140018541010a000c0078445053a4062002c003000a3fea006c23b12ce009a004c003000a003c7fd854103ca3f5a001c00f0ba6173c004800d007e143c01580310066000c6f28ecd080201145e580070ada3c1c43e80532d25000e019800f0006011411994108007000c01986f7003618dc0188d930b8900ce9c580088063002401880331b660b3c00d802b1bca18dc006850f04320b0c7038dad1e4e3752019c01b005600c46f286370006185420887de80630024006850f080200e2015c009001a143c01f85d30b9e0b8a00dc0051b860014004800d0a1e100401c803b1d5100360048005001e000c0068fc3008e507c1dc83e30a4201b2006c00d1b7a00340158fe10006185c00480e102421bdc00d402b801200cc006861701c2003c205803d1d46011412d802b00620c6c7e4403d88163444001800d0012174c2e787cd10f615b428582ec806700341f180090c2e36f4bc78fd3029e038400785d30b9e00ac07680311f921194a4485831fb6) (ReplayFast.packedGroup 6 0x1161ac81a900b60c4a016c381125e232401f80e1044a2b1464981ad008a0174016975300a2205c14d87f905ba001402d8040808b2b14004822500ae034caeb8b4d0a0a43d200cc009070223245628289044a0114069850500321d4c02c95d7005a43d41ac804080b30c8c194404587020a24112804503da0b9a022c381158a0894464805d005a0144649829b008a04a402c405d86a20d4c0fe8cb4808b0e04144832d008a01660028b4c808b0e04562802d00a22324649830501c206b41448225067201640228d212e36061440080b502a101163b5804503c2239202dc29b02520d6418283810512081c1128265007e5cc435e97532e52205c40a83890ffe201c08082e9014a29da02cc00907022324562800500820d640168051053604a418281ad044a027c0cc80b3015e14140c280d5037a348202bc299051e22b46499731070200fc1128339119251741ac96a9005a205c02882ad05561ffc094971b0c26007406b80531a420f7409e404b867207b4190801ba9165424025801a805b0a3c112802d1a4e04fc429402d844a00b41b281fc805b0e04016804102560a3c14482250492015c3be8c932b7e343c0518803035a0a644648305030a01bc690402d851e0894adf8d0f06c63ebc12784391a4e021425d802d2d99015e1478c63070200fc112824905120c4400595c10d621c441b28745006e036c0114055863a0c8414440038ffe000a029d5cf2a26077c11f880b094d0146653828f1969012e0ed81ed0095013e00596c08087192c327801280832d34524828f166500e625d8d828067486c15d926e8053002c090402583ce27aa005c0630262009459687a9283e00cc0188039067201041968321001605d4278957501a21cb40e789e3076e0534087810d002a00a4ba380b080730104260402d805a00e2019c033008305940ba403380c600cc01283b3051604c2019c0e30262013c178804124c202140318133004a010c596925f276a4a2c8c191110c4600ca020c0630cce5c040c1871100c6199c0208059063e014415680630082016401281052e0202a41429465012609fa027c063039d01163b5832d00de5e2c00288e5139e1a3c02287e31eb652ac090403786ca41fa00bc05500a62f6c53081a7002e004c01b8bab009e2fac2d6905511221ecc0b48b9a809f005c02d403780ae2f8c00b80130d76014c5ed855b14c2069c5cd86a1006e26f45dc835906222ea201bc0170026014c5ed8b9b0d42015c5f1855b14c2069c5f582a30b5a59cc01b8bb9061203fc5cf40179736013c0298bdb00ae2f8c00b8beb0aae16b453081a707222ee4a8a835911221ecc17c94b7024e214a027c05317b6015c5f1801717d6155c2d68bab1736039402788b91771005e00b89bd17723e3cb074017aef21dc402b8be300a62f6c02e802f0ab22f0400b8b9a80bb5de42ce89bd17721dc40dd805717c6014c5ed8a61064a2e6c5cf8103002e2f042ac84ef179e2fa4048812b0a8a56b200bc05317b60394530976917aa2f3c00b85bb17d1015e02b81bb00a62f6c53084ef1b062f3c5f484830122017402f80130ace2f042158bd50146005c287845480bf015c0dd84ef17d22f3c3b689bd00a62f6c530978b1736039400b8bd511e60be202eca6100ae06ec5e7809109de2fa40a180e91b0653c43b6805317b60174bc5806f017e45f45cd842301ca2f548978425019d017602b805b837613bc5f4812b14c22f3c04894f10b3a26f45dc801317361d8c18895ac80af29840d3805317b62fac2d68b9b00ae016c00982a320aa1a84b39889311222ee446087b30ede06e4b788bab06c203fc1c58b9f060653a202dca61034e014c5ed8beb0b5a015c5cd978b0656014c5ed80e50b5a2ee40278bab05f20d9407a405797d6042c0298bdb14c20ce42b185651782004c42c832b109a1dac362806f17aa19545dc81470776028c3b4866b1f0900ee02b803b2ac1015e4bd86770bf9014e0318bcf1736015c181805313ae2ee202bcb9b02ca2fac72b8005161206d4b2e8bb880ab0014584405386060c4418280131b0e2e7a027d51129065452026c0050c59012eae0824b1425008e0118732805700ac0b14043800a012c021965d176e297c1478bea80971674a784043934226a42d785df0b3a28fc250804b0026018c57f80430342199c370404b8d6a012c29782f50a65012e26d83390e1e212c109404382ca0ce43698ab10dd600144cf894d2ae500de2af80dd2a0e0c6201ac0010389005e2458016805b127410a402b806a019200fc321006d005e2d481528027004c5f689bd19cd004e00981d919cd004e5d68bd10bbe298c0028b0b02520a8c4fb835715210046541820b1551002602789d70012005c03180130092012c1448c5905f2004478986d71242200c16882491e560582008c0630026014478882490eb21e0a004c01700c6004c004804b002250d40838288802f018c00980090092012c0218017003e50d4a8487a70cce0a2462c8ce71e3a29ec92888e3056e0c4405d8a55016e436200fc01701f6018c00980490096010c333828918b20be41538ce70d42007c7958110803f092413188030e5a042200bc00900c6004c1448c5905f209bca8b804900963cac72d8f11049a01440844013809208d411e86390026197c0294013809208f411a8639001219843b980430092))) (q (ReplayFast.packedGroup 5 0x5c09d800318b2044402180010a31006e0318255100607340084015874e0062003c0190016323c003801b055e0ab400a801d04ba0954106401b80161a5434896210d321db4a2e8063000e0e3c12e89e304f6008c5d2801b073d001e00f8021055e1a54309974728ba002c00c838f00c6588433080270476001c1868013002e00bc0018561005200ea013c01900c6007c01082af0c26002c34a97472c4219840dd823d05ad008606980d7001653dc00c401f8016323c00cc00b00321dac016803101f1006603180190cce130401f80028033018c005801f0476130400c401f803e018c00584c1000600640bc83b71e2658dc3d380610c865994013804100e2008412184e3006d00660058e6b0242519400c40418cf25c5a00fc0630006007c03184c1007f00141fc401f80c6198400f86668077235c5da4011845a004200cc377003100e619c8046806f0ce40a0402d86720872014c3390de9006e024804c8033105c00140118836000a007d4650051001600580631315000e007965d155200640668ccd0006004449788c9001600fc6428a6d005e270cb9686eb0036329c156829b255a001425f80410b4e04a4029401bacba000c008892f005a29b200cc0032cba004449788c9001600fc0078a6d2b3e010400c95bf005e006c84d8ce480370ce41938ba12a5d0066acf892f190a329c2d3829b0252014c01c4003800a59741448019001e006c653804102522aa40d381df0022321411b8a6d11920a6c09c88032a2601bc6638ccb01461afc081800305dd006eb2e828914da00640f781f10672092400d82310e2a09a401d8121001218b4421834e8037002cb2e8a6d051200640f7833902f2210c4294019acba0a24196965d051208ecb2e8289065a597419c82890cb609e404d897a80235974144804b14d9003e1c08289044a003c00c801b04921df4008802c803700640228ac5001e0e044648289044a2a841a9801b10061df454a80110ece205c3ff971b00de2afa00dc01915420e0411f801b152a004401b8045836206a4561959f149100de1c088c905360d4c00c8ac50ece2054002880714ee010200cc00f051e0064014402d8016214c1b28711030e064c0fe9585132a008a007c01b001e00a200dc3810512089419c81ed00aa006a007c0e107022324497802d006e0a3c3838a9500a20e0401f86bd051e5cc411283712d52205c40a87f9001e01143368aa12b7e2aea01bd731070200fc00480e1044a2324497802d051e2a5401b829901a6575c282824904d209cc02081df2d5259242534037952a0e0449788c9006e01460028a48806f5cc411296a9102e1fe402280371541) (q (ReplayFast.packedGroup 3 0x199401e800f000a00340618002801f018c00580152c421b0c360824312f626f42d58b7a8013002c00c838f002a002c008800100c603f400496210d821b0c121800e8023018c12e8019295e0954000822f00122bbc007c78316f500260008015000e002c0e6806304ba095407e8019295e00ac0018009023e54240078e6b0049003e000800b002a00644a9897b00710036007802e8003018c00980012cba2dea000c013000e0004008800b0156095400640118002278c008400f806a00ca000c00b002a001c9ec800f0026095c00180ab001a49440008a7a8027018c00d800f002a002c3808007003208f478e89bd0026) (ReplayFast.packedGroup 0 0x1900c60024000804f00c600240008015000e002cb1080c50d86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36825 : (runProg 6 (evenMask 217) (s36825,get4 s36825 0) p36825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h68 h72 h76 h86 h88 h90 h102 h108 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u118 (R u86 Z2788 86) 118) 126)
  have u120 := (R u126 (R u118 (R u86 Z2794 86) 118) 126)
  have u114 := (R u126 (R u118 (R u86 Z2797 86) 118) 126)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z6588,(R u1 Z3 1)⟩,⟨Z966,Z4624,Z7169,Z966⟩,⟨Z1833,Z5437,Z1833,Z1833⟩,⟨(R u49 Z2510 49),Z6042,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R Z6715 u68 68),(R u65 Z232 65)⟩,⟨(R u24 Z1189 24),(R (R Z4815 u72 72) u90 90),Z7356,(R u24 Z1189 24)⟩,⟨Z2029,(R (R Z5581 u90 90) u120 120),Z2029,Z2029⟩,⟨(R Z2880 u54 54),Z6166,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4022 u72 72),(R Z6847 u68 68),(R u15 Z529 15)⟩,⟨Z1393,(R Z5064 u102 102),Z7657,Z1393⟩,⟨Z2144,(R Z5756 u102 102),Z2144,Z2144⟩,⟨(R Z3121 u108 108),Z6278,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4384 u90 90),(R Z7017 u108 108),(R u15 Z735 15)⟩,⟨Z1606,Z5215,(R Z7762 u108 108),Z1606⟩,⟨Z2319,Z5858,Z2319,Z2319⟩,⟨Z3324,Z6478,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z6619,(R u65 Z28 65)⟩,⟨Z985,Z4678,Z7226,Z985⟩,⟨Z1871,(R Z5476 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2544 49),Z6072,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,(R Z6744 u68 68),(R u15 Z308 15)⟩,⟨Z1259,(R Z4839 u72 72),(R Z7448 u108 108),Z1259⟩,⟨Z2045,(R Z5640 u120 120),Z2045,Z2045⟩,⟨Z2981,Z6194,Z2981,Z2981⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4148,(R (R Z6877 u68 68) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u76 Z1428 76),(R Z5109 u90 90),Z7690,(R u76 Z1428 76)⟩,⟨Z2170,(R Z5776 u120 120),Z2170,Z2170⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6322,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u79 Z755 79),Z4464,Z7049,(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5245,Z7800,(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2350,(R Z5964 u68 68),Z2350,Z2350⟩,⟨Z3380,Z6507,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z6652,(R u1 Z45 1)⟩,⟨Z1038,(R Z4753 u72 72),(R Z7252 u108 108),Z1038⟩,⟨Z1926,(R (R Z5523 u90 90) u102 102),Z1926,Z1926⟩,⟨(R u113 Z2635 113),Z6099,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z406,Z3860,(R Z6767 u68 68),Z406⟩,⟨Z1295,(R Z4863 u72 72),Z7587,Z1295⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z5694,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3045 127),(R Z6215 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,Z4216,Z6913,Z669⟩,⟨Z1478,(R Z5148 u102 102),Z7712,Z1478⟩,⟨Z2197,(R (R Z5799 u102 102) u120 120),Z2197,Z2197⟩,⟨(R u127 Z3248 127),Z6410,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4524,Z7111,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1785,(R Z5274 u120 120),(R Z7845 u108 108),Z1785⟩,⟨(R u126 Z2384 126),(R Z5994 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3465,Z6534,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R Z6678 u108 108),(R u65 Z130 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z4781 u72 72) u120 120),Z7275,(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2001,(R Z5547 u90 90),Z2001,Z2001⟩,⟨(R (R Z2694 u114 114) u120 120),Z6135,(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨Z459,(R Z3990 u72 72),(R Z6822 u68 68),Z459⟩,⟨Z1341,(R Z4885 u72 72),Z7633,Z1341⟩,⟨Z2121,(R Z5729 u120 120),Z2121,Z2121⟩,⟨Z3092,Z6248,Z3092,Z3092⟩⟩,⟨⟨Z710,Z4328,Z6992,Z710⟩,⟨(R u126 Z1530 126),Z5168,(R Z7736 u108 108),(R u126 Z1530 126)⟩,⟨Z2250,Z5824,Z2250,Z2250⟩,⟨(R u63 Z3270 63),Z6448,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z922,Z4572,Z7134,Z922⟩,⟨Z1817,Z5299,Z1817,Z1817⟩,⟨Z2465,(R Z6016 u68 68),Z2465,Z2465⟩,⟨Z3521,Z6559,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z6598,(R u1 Z9 1)⟩,⟨(R u24 Z971 24),Z4634,Z7181,(R u24 Z971 24)⟩,⟨Z1837,(R Z5445 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2516 49),Z6054,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3745,(R Z6727 u68 68),(R u65 Z239 65)⟩,⟨(R u24 Z1199 24),(R (R Z4819 u72 72) u90 90),(R Z7365 u108 108),(R u24 Z1199 24)⟩,⟨Z2033,Z5601,Z2033,Z2033⟩,⟨(R u49 Z2932 49),Z6171,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4030 u72 72),(R Z6855 u68 68),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1398,(R Z5070 u120 120),(R Z7668 u108 108),Z1398⟩,⟨Z2148,Z5761,Z2148,Z2148⟩,⟨(R u63 Z3139 63),Z6284,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4396 u90 90),(R Z7022 u108 108),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),(R Z5222 u90 90),Z7775,(R Z1654 u88 88)⟩,⟨Z2329,Z5886,Z2329,Z2329⟩,⟨Z3328,Z6490,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z6628,(R u65 Z32 65)⟩,⟨(R u24 Z989 24),Z4686,Z7235,(R u24 Z989 24)⟩,⟨Z1886,Z5495,Z1886,Z1886⟩,⟨(R u49 Z2551 49),Z6078,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,(R Z6749 u68 68),(R u15 Z320 15)⟩,⟨Z1280,(R Z4849 u72 72),(R Z7482 u108 108),Z1280⟩,⟨Z2049,(R Z5654 u102 102),Z2049,Z2049⟩,⟨Z2989,Z6199,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z621 15),Z4160,Z6892,(R u15 Z621 15)⟩,⟨Z1438,Z5128,Z7694,Z1438⟩,⟨Z2180,Z5781,Z2180,Z2180⟩,⟨(R u126 (R u118 Z3218 118) 126),Z6327,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4480 u102 102),Z7067,(R u15 Z761 15)⟩,⟨Z1734,Z5254,(R Z7811 u108 108),Z1734⟩,⟨Z2357,(R Z5971 u68 68),Z2357,Z2357⟩,⟨Z3415,(R Z6514 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,Z6659,(R u65 Z69 65)⟩,⟨(R u86 Z1051 86),(R Z4758 u72 72),Z7257,(R u86 Z1051 86)⟩,⟨Z1933,(R (R Z5529 u90 90) u120 120),Z1933,Z1933⟩,⟨Z2652,Z6104,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R (R Z6774 u68 68) u108 108),(R u1 Z424 1)⟩,⟨Z1299,(R (R Z4868 u72 72) u102 102),Z7596,Z1299⟩,⟨Z2095,Z5710,Z2095,Z2095⟩,⟨(R u127 Z3056 127),Z6220,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,Z4228,Z6929,Z688⟩,⟨Z1495,Z5152,Z7717,Z1495⟩,⟨Z2229,(R (R Z5804 u102 102) u120 120),Z2229,Z2229⟩,⟨(R u127 Z3252 127),Z6416,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4534,Z7118,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,(R Z5279 u102 102),Z1789,Z1789⟩,⟨(R u126 Z2393 126),(R Z5999 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,Z6539,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3716,(R Z6687 u108 108),Z164⟩,⟨Z1155,(R Z4801 u72 72),Z7282,Z1155⟩,⟨Z2007,(R (R Z5554 u90 90) u102 102),Z2007,Z2007⟩,⟨(R u49 Z2719 49),Z6143,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z3996 u72 72) u90 90),(R Z6829 u68 68),(R Z481 u12 12)⟩,⟨Z1363,(R Z4890 u72 72),(R Z7638 u108 108),Z1363⟩,⟨Z2131,Z5736,Z2131,Z2131⟩,⟨Z3096,Z6255,Z3096,Z3096⟩⟩,⟨⟨Z716,Z4344,(R Z6996 u108 108),Z716⟩,⟨(R u86 Z1540 86),Z5174,Z7742,(R u86 Z1540 86)⟩,⟨Z2259,Z5830,Z2259,Z2259⟩,⟨(R u63 Z3274 63),Z6458,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z940,Z4584,Z7142,Z940⟩,⟨Z1821,(R Z5304 u120 120),Z1821,Z1821⟩,⟨Z2476,(R Z6026 u68 68),Z2476,Z2476⟩,⟨Z3545,Z6568,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,Z6603,(R u65 Z19 65)⟩,⟨(R u24 Z976 24),Z4644,Z7216,(R u24 Z976 24)⟩,⟨Z1850,(R Z5455 u102 102),Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z6060,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3759,(R Z6733 u68 68),Z262⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z4824 u72 72) u90 90),Z7384,(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2037,Z5606,Z2037,Z2037⟩,⟨(R u113 Z2947 113),Z6176,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4037 u72 72) u120 120),(R Z6865 u68 68),(R u79 Z555 79)⟩,⟨Z1407,Z5091,(R Z7673 u108 108),Z1407⟩,⟨Z2152,Z5766,Z2152,Z2152⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6300,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4426,Z7040,(R u79 Z747 79)⟩,⟨Z1659,(R (R Z5226 u90 90) u102 102),(R Z7782 u108 108),Z1659⟩,⟨Z2340,Z5943,Z2340,Z2340⟩,⟨Z3355,Z6495,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R Z6636 u108 108),(R u1 Z37 1)⟩,⟨Z1005,(R Z4698 u120 120),Z7241,Z1005⟩,⟨Z1896,(R Z5510 u90 90),Z1896,Z1896⟩,⟨(R u49 Z2610 49),(R Z6083 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,(R Z6754 u68 68),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R Z4854 u72 72),Z7575,(R Z1286 u90 90)⟩,⟨Z2053,(R Z5660 u120 120),Z2053,Z2053⟩,⟨Z2994,Z6204,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z646 79),Z4174,Z6900,(R u79 Z646 79)⟩,⟨Z1447,(R Z5135 u120 120),Z7699,Z1447⟩,⟨(R Z2184 u108 108),(R Z5789 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 (R u118 Z3223 118) 126),Z6336,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4502 u120 120),Z7098,(R u15 Z768 15)⟩,⟨Z1753,(R Z5259 u102 102),(R Z7824 u108 108),Z1753⟩,⟨Z2366,(R Z5982 u68 68),Z2366,Z2366⟩,⟨Z3451,Z6519,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z6664,Z88⟩,⟨(R Z1075 u117 117),(R Z4769 u72 72),Z7262,(R Z1075 u117 117)⟩,⟨Z1942,(R Z5535 u90 90),Z1942,Z1942⟩,⟨Z2667,Z6119,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z6792 u68 68),(R u65 Z437 65)⟩,⟨Z1303,(R (R Z4872 u72 72) u102 102),Z7611,Z1303⟩,⟨Z2107,Z5715,Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z6230,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z692,(R Z4242 u120 120),Z6975,Z692⟩,⟨Z1500,(R Z5157 u102 102),(R Z7724 u108 108),Z1500⟩,⟨(R Z2238 u108 108),(R Z5809 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3256 127),Z6428,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4542 u120 120),(R Z7123 u108 108),(R Z885 u22 22)⟩,⟨Z1798,(R Z5283 u102 102),Z1798,Z1798⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6004 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,Z6546,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3724,Z6698,Z194⟩,⟨Z1174,(R Z4806 u72 72),Z7289,Z1174⟩,⟨Z2015,(R (R Z5563 u90 90) u120 120),Z2015,Z2015⟩,⟨(R u63 Z2823 63),(R Z6150 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4006 u72 72),(R Z6835 u68 68),(R Z485 u12 12)⟩,⟨Z1369,(R (R Z4895 u72 72) u120 120),Z7645,Z1369⟩,⟨Z2136,Z5741,Z2136,Z2136⟩,⟨Z3106,Z6262,Z3106,Z3106⟩⟩,⟨⟨Z720,Z4356,Z7001,Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5183,Z7750,(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2266 u12 12),Z5839,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3296 127),Z6464,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z950,(R Z4598 u102 102),(R Z7153 u108 108),Z950⟩,⟨Z1825,(R Z5418 u90 90),Z1825,Z1825⟩,⟨Z2494,Z6031,Z2494,Z2494⟩,⟨Z3555,Z6575,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z6611 u108 108),(R u65 Z23 65)⟩,⟨(R u24 Z981 24),Z4660,Z7221,(R u24 Z981 24)⟩,⟨(R Z1867 u68 68),(R Z5461 u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2537 113),Z6066,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3763,(R Z6739 u68 68),(R u86 Z281 86)⟩,⟨Z1235,(R Z4832 u72 72),Z7422,Z1235⟩,⟨Z2041,(R (R Z5622 u102 102) u120 120),Z2041,Z2041⟩,⟨(R u113 Z2956 113),Z6187,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4044 u72 72),(R Z6870 u68 68),(R u76 Z603 76)⟩,⟨(R Z1420 u12 12),(R Z5104 u90 90),(R Z7679 u108 108),(R Z1420 u12 12)⟩,⟨Z2156,(R Z5771 u120 120),Z2156,Z2156⟩,⟨(R u126 (R u118 Z3208 118) 126),Z6312,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u79 Z751 79),Z4448,Z7044,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5231 u90 90),(R Z7790 u108 108),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2345,(R Z5959 u68 68),Z2345,Z2345⟩,⟨Z3373,Z6500,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,Z6643,(R u1 Z41 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4712 u120 120),Z7248,(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z1919 u102 102),(R Z5517 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2624 113),Z6090,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z366,Z3848,(R (R Z6759 u68 68) u108 108),Z366⟩,⟨Z1291,(R (R Z4859 u72 72) u102 102),Z7581,Z1291⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5674 u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3018,Z6210,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),Z4184,Z6909,(R u79 Z657 79)⟩,⟨Z1465,Z5143,Z7705,Z1465⟩,⟨(R Z2188 u108 108),(R (R Z5793 u102 102) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3237 63),Z6348,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4516,Z7104,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5265 u120 120),Z7831,(R (R Z1763 u102 102) u114 114)⟩,⟨Z2375,(R Z5988 u68 68),Z2375,Z2375⟩,⟨Z3458,Z6524,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z6672,(R u65 Z126 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4775 u72 72) u102 102),Z7268,(R u118 (R u86 Z1112 86) 118)⟩,⟨Z1978,(R (R Z5539 u90 90) u120 120),Z1978,Z1978⟩,⟨Z2681,Z6128,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),(R Z3978 u72 72),(R Z6815 u68 68),(R u65 Z447 65)⟩,⟨Z1307,(R Z4877 u72 72),Z7622,Z1307⟩,⟨Z2112,(R Z5720 u102 102),Z2112,Z2112⟩,⟨Z3085,Z6236,Z3085,Z3085⟩⟩,⟨⟨Z702,(R Z4316 u90 90),Z6985,Z702⟩,⟨Z1512,(R Z5161 u102 102),Z7731,Z1512⟩,⟨Z2244,Z5818,Z2244,Z2244⟩,⟨(R u127 Z3260 127),Z6438,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z889 u22 22),(R Z4556 u102 102),Z7130,(R Z889 u22 22)⟩,⟨Z1812,Z5294,Z1812,Z1812⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6010 u68 68) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3505,(R Z6552 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3729,Z6707,(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),(R (R Z4810 u72 72) u120 120),(R Z7338 u108 108),(R Z1180 u88 88)⟩,⟨Z2024,(R (R Z5569 u90 90) u120 120),Z2024,Z2024⟩,⟨(R u127 Z2852 127),Z6156,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4014 u72 72) u102 102),(R Z6841 u68 68),(R u76 Z498 76)⟩,⟨Z1388,(R Z5059 u90 90),Z7649,Z1388⟩,⟨Z2140,(R Z5750 u120 120),Z2140,Z2140⟩,⟨Z3115,Z6271,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z727 15),Z4364,Z7009,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5209,Z7755,(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2303,Z5853,Z2303,Z2303⟩,⟨Z3318,Z6471,Z3318,Z3318⟩⟩,⟨⟨Z961,(R Z4608 u102 102),Z7159,Z961⟩,⟨Z1829,(R Z5427 u90 90),Z1829,Z1829⟩,⟨(R Z2503 u108 108),Z6036,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3566,(R Z6582 u108 108),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,Z6590,(R u1 Z4 1)⟩,⟨Z967,Z4626,Z7171,Z967⟩,⟨Z1834,(R Z5440 u120 120),Z1834,Z1834⟩,⟨(R u49 Z2511 49),Z6043,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R Z6719 u68 68),(R u65 Z233 65)⟩,⟨(R u24 Z1190 24),(R (R Z4816 u72 72) u90 90),(R Z7357 u108 108),(R u24 Z1190 24)⟩,⟨Z2030,(R (R Z5584 u90 90) u120 120),Z2030,Z2030⟩,⟨Z2912,Z6167,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),(R Z4024 u72 72),(R Z6849 u68 68),(R u15 Z531 15)⟩,⟨Z1394,Z5066,Z7659,Z1394⟩,⟨Z2145,(R Z5757 u102 102),Z2145,Z2145⟩,⟨(R Z3122 u108 108),Z6280,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4388 u90 90) u102 102),Z7018,(R u15 Z737 15)⟩,⟨(R u24 Z1617 24),Z5218,Z7765,(R u24 Z1617 24)⟩,⟨Z2326,(R Z5863 u120 120),Z2326,Z2326⟩,⟨Z3325,Z6479,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z6620,(R u65 Z29 65)⟩,⟨Z986,Z4680,Z7227,Z986⟩,⟨Z1873,(R Z5477 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2545 49),Z6074,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,(R Z6745 u68 68),(R u15 Z309 15)⟩,⟨Z1260,(R (R Z4840 u72 72) u102 102),(R Z7456 u108 108),Z1260⟩,⟨Z2046,Z5641,Z2046,Z2046⟩,⟨(R Z2986 u62 62),Z6195,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4150,(R Z6880 u68 68),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1429,(R Z5110 u90 90),Z7691,Z1429⟩,⟨Z2171,Z5777,Z2171,Z2171⟩,⟨(R u126 Z3215 126),Z6323,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z757 79),Z4470,Z7050,(R u79 Z757 79)⟩,⟨Z1712,Z5247,(R Z7803 u108 108),Z1712⟩,⟨Z2352,(R Z5966 u68 68),Z2352,Z2352⟩,⟨Z3395,Z6508,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R Z6654 u108 108),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R (R Z4754 u72 72) u90 90),Z7253,(R Z1044 u22 22)⟩,⟨Z1928,(R Z5525 u90 90),Z1928,Z1928⟩,⟨(R u113 Z2636 113),Z6100,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R Z6768 u68 68),(R u1 Z414 1)⟩,⟨Z1296,(R Z4864 u72 72),Z7588,Z1296⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z6216 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,(R Z4220 u102 102),Z6914,Z671⟩,⟨Z1480,Z5149,(R Z7713 u108 108),Z1480⟩,⟨Z2198,(R Z5800 u102 102),Z2198,Z2198⟩,⟨(R u127 Z3249 127),Z6411,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4526,Z7112,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1786,Z5275,(R Z7847 u108 108),Z1786⟩,⟨(R u126 Z2386 126),(R Z5995 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3467,Z6535,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3703,(R Z6679 u108 108),(R Z139 u68 68)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z4782 u72 72),Z7277,(R (R u86 Z1123 86) u88 88)⟩,⟨Z2002,(R (R Z5548 u90 90) u120 120),Z2002,Z2002⟩,⟨(R (R Z2695 u114 114) u120 120),Z6139,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨Z466,(R Z3992 u72 72),(R (R Z6824 u68 68) u108 108),Z466⟩,⟨Z1343,(R (R Z4886 u72 72) u120 120),Z7634,Z1343⟩,⟨Z2125,Z5730,Z2125,Z2125⟩,⟨Z3093,Z6250,Z3093,Z3093⟩⟩,⟨⟨Z712,Z4330,Z6993,Z712⟩,⟨(R u86 Z1534 86),Z5170,Z7738,(R u86 Z1534 86)⟩,⟨Z2253,(R Z5825 u120 120),Z2253,Z2253⟩,⟨(R u63 Z3271 63),Z6452,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z935,Z4574,Z7136,Z935⟩,⟨Z1818,(R Z5300 u120 120),Z1818,Z1818⟩,⟨Z2466,(R Z6018 u68 68),Z2466,Z2466⟩,⟨Z3524,Z6560,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z6599,(R u1 Z12 1)⟩,⟨Z973,Z4636,(R Z7183 u108 108),Z973⟩,⟨Z1838,Z5447,Z1838,Z1838⟩,⟨(R u49 Z2517 49),Z6055,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z244,Z3746,(R Z6728 u68 68),Z244⟩,⟨(R u24 Z1200 24),(R (R Z4821 u72 72) u90 90),Z7379,(R u24 Z1200 24)⟩,⟨Z2034,Z5602,Z2034,Z2034⟩,⟨(R u113 Z2940 113),Z6172,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4032 u72 72),(R (R Z6858 u68 68) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,Z5071,Z7669,Z1401⟩,⟨Z2149,Z5762,Z2149,Z2149⟩,⟨(R u63 Z3140 63),Z6290,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4400 u90 90),Z7026,(R u79 Z744 79)⟩,⟨Z1655,(R Z5223 u90 90),(R Z7777 u108 108),Z1655⟩,⟨Z2330,Z5910,Z2330,Z2330⟩,⟨Z3351,Z6491,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z6631,(R u65 Z34 65)⟩,⟨Z990,Z4688,Z7237,Z990⟩,⟨Z1892,(R Z5496 u120 120),Z1892,Z1892⟩,⟨Z2594,Z6079,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z340 79),Z3823,(R Z6751 u68 68),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),(R (R Z4850 u72 72) u102 102),Z7567,(R Z1282 u90 90)⟩,⟨Z2050,Z5656,Z2050,Z2050⟩,⟨(R Z2990 u62 62),Z6200,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u15 Z622 15),Z4164,Z6894,(R u15 Z622 15)⟩,⟨(R u76 Z1439 76),(R Z5129 u102 102),Z7696,(R u76 Z1439 76)⟩,⟨Z2181,(R Z5783 u120 120),Z2181,Z2181⟩,⟨(R u126 (R u118 Z3220 118) 126),Z6328,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u15 Z762 15),Z4488,Z7081,(R u15 Z762 15)⟩,⟨Z1735,(R Z5255 u120 120),(R Z7818 u108 108),Z1735⟩,⟨Z2359,(R Z5978 u68 68),Z2359,Z2359⟩,⟨Z3417,(R Z6515 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,Z6660,(R u65 Z70 65)⟩,⟨(R u86 Z1052 86),(R (R Z4759 u72 72) u102 102),Z7258,(R u86 Z1052 86)⟩,⟨Z1935,(R Z5532 u90 90),Z1935,Z1935⟩,⟨Z2664,Z6106,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R Z6776 u68 68),(R u1 Z426 1)⟩,⟨Z1300,(R (R Z4869 u72 72) u102 102),(R Z7600 u108 108),Z1300⟩,⟨Z2096,Z5711,Z2096,Z2096⟩,⟨(R u127 Z3057 127),Z6222,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4232,Z6960,Z689⟩,⟨Z1496,Z5153,Z7719,Z1496⟩,⟨Z2235,(R Z5805 u102 102),Z2235,Z2235⟩,⟨(R u127 Z3253 127),Z6420,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4536,Z7119,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,(R Z5280 u102 102),Z1791,Z1791⟩,⟨(R Z2396 u102 102),(R Z6000 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3493,Z6540,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3718,(R Z6688 u108 108),(R Z165 u12 12)⟩,⟨Z1167,(R Z4802 u72 72),(R Z7283 u108 108),Z1167⟩,⟨Z2009,(R (R Z5555 u90 90) u102 102),Z2009,Z2009⟩,⟨Z2806,Z6146,Z2806,Z2806⟩⟩,⟨⟨(R Z482 u12 12),(R Z3998 u72 72),(R Z6830 u68 68),(R Z482 u12 12)⟩,⟨Z1364,(R (R Z4891 u72 72) u120 120),Z7640,Z1364⟩,⟨Z2133,Z5738,Z2133,Z2133⟩,⟨Z3097,Z6256,Z3097,Z3097⟩⟩,⟨⟨Z717,Z4348,Z6997,Z717⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5176,(R Z7743 u108 108),(R u126 (R u86 Z1541 86) 126)⟩,⟨Z2263,(R Z5832 u120 120),Z2263,Z2263⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6459,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z941,(R Z4592 u102 102),Z7144,Z941⟩,⟨Z1822,(R Z5307 u120 120),Z1822,Z1822⟩,⟨Z2477,(R Z6027 u68 68),Z2477,Z2477⟩,⟨Z3547,Z6570,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z6604,(R u65 Z20 65)⟩,⟨(R u24 Z977 24),Z4652,Z7217,(R u24 Z977 24)⟩,⟨Z1856,Z5457,Z1856,Z1856⟩,⟨(R u113 Z2531 113),Z6062,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3760,(R Z6735 u68 68),(R Z268 u22 22)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z4827 u72 72),(R Z7389 u108 108),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2038,(R Z5614 u120 120),Z2038,Z2038⟩,⟨(R u113 Z2952 113),Z6182,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4038 u72 72) u120 120),(R Z6866 u68 68),(R u79 Z556 79)⟩,⟨Z1409,(R Z5093 u102 102),Z7674,Z1409⟩,⟨Z2153,Z5768,Z2153,Z2153⟩,⟨(R u127 Z3162 127),Z6308,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4432,Z7041,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5227 u90 90),Z7786,(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2342,(R Z5954 u68 68),Z2342,Z2342⟩,⟨Z3357,Z6496,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z6638,(R u1 Z38 1)⟩,⟨Z1011,(R Z4700 u120 120),(R Z7243 u108 108),Z1011⟩,⟨Z1897,(R Z5511 u90 90),Z1897,Z1897⟩,⟨(R u113 Z2621 113),(R Z6084 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R Z6755 u68 68),(R u79 Z346 79)⟩,⟨Z1287,(R Z4855 u72 72),Z7577,Z1287⟩,⟨Z2055,(R Z5663 u102 102),Z2055,Z2055⟩,⟨(R u126 Z2997 126),Z6206,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4176,Z6906,(R u79 Z647 79)⟩,⟨Z1452,Z5138,(R Z7700 u108 108),Z1452⟩,⟨(R Z2185 u108 108),(R Z5790 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3226 126),Z6340,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4504 u120 120),Z7100,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1759 u102 102) u114 114),Z5261,(R Z7826 u108 108),(R (R Z1759 u102 102) u114 114)⟩,⟨(R Z2369 u62 62),(R Z5983 u68 68),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨Z3452,Z6520,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,Z6669,(R u1 Z91 1)⟩,⟨(R u86 Z1107 86),(R (R Z4770 u72 72) u90 90),Z7264,(R u86 Z1107 86)⟩,⟨(R Z1945 u54 54),(R Z5536 u90 90),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2670,Z6120,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z6808 u68 68),(R u65 Z440 65)⟩,⟨Z1304,(R (R (R Z4873 u72 72) u102 102) u120 120),(R Z7613 u108 108),Z1304⟩,⟨Z2108,(R Z5717 u102 102),Z2108,Z2108⟩,⟨Z3071,Z6231,Z3071,Z3071⟩⟩,⟨⟨Z693,(R Z4244 u120 120),(R Z6977 u108 108),Z693⟩,⟨Z1501,(R Z5158 u102 102),(R Z7726 u108 108),Z1501⟩,⟨(R Z2240 u108 108),(R (R Z5811 u102 102) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3257 127),(R Z6430 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z886 u22 22),(R Z4544 u120 120),Z7124,(R Z886 u22 22)⟩,⟨Z1799,Z5288,Z1799,Z1799⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6006 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,Z6547,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3725,Z6699,(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R Z4807 u72 72),Z7291,(R Z1176 u88 88)⟩,⟨Z2016,(R Z5566 u90 90),Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R Z6151 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4008 u72 72),(R Z6836 u68 68),(R u76 Z486 76)⟩,⟨Z1371,(R (R Z4898 u72 72) u120 120),Z7646,Z1371⟩,⟨Z2137,(R Z5744 u120 120),Z2137,Z2137⟩,⟨Z3108,Z6264,Z3108,Z3108⟩⟩,⟨⟨Z721,(R Z4358 u120 120),(R Z7004 u108 108),Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5185,Z7751,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2267 u12 12),Z5843,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3297 127),Z6466,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z951,(R Z4600 u102 102),Z7154,Z951⟩,⟨Z1826,(R Z5419 u90 90),Z1826,Z1826⟩,⟨Z2495,Z6032,Z2495,Z2495⟩,⟨Z3557,Z6576,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z6612 u108 108),(R u65 Z24 65)⟩,⟨(R u24 Z982 24),(R Z4664 u120 120),(R Z7222 u108 108),(R u24 Z982 24)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5462,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2538 113),Z6067,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3764,(R Z6740 u68 68),(R u86 Z290 86)⟩,⟨Z1236,(R (R Z4835 u72 72) u120 120),Z7427,Z1236⟩,⟨Z2042,(R Z5623 u102 102),Z2042,Z2042⟩,⟨(R u113 Z2958 113),Z6190,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4130,(R Z6873 u68 68),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1425,(R Z5105 u90 90),(R Z7681 u108 108),Z1425⟩,⟨Z2167,Z5772,Z2167,Z2167⟩,⟨(R u126 Z3209 126),Z6314,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z752 79),Z4456,Z7046,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5232 u90 90) u120 120),Z7795,(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2347,(R Z5960 u68 68),Z2347,Z2347⟩,⟨Z3375,Z6503,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,Z6644,(R u1 Z42 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4716,Z7249,(R (R Z1021 u68 68) u88 88)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5518 u90 90) u120 120),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u113 Z2632 113),Z6091,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3849,(R Z6760 u68 68),(R u24 Z369 24)⟩,⟨Z1292,(R Z4860 u72 72),(R Z7583 u108 108),Z1292⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z5676 u102 102),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3024 63),Z6211,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4194,Z6910,(R u79 Z658 79)⟩,⟨Z1467,Z5144,Z7706,Z1467⟩,⟨Z2189,(R Z5796 u102 102),Z2189,Z2189⟩,⟨(R u63 Z3238 63),Z6402,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4518 u102 102),Z7106,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1765,Z5266,(R Z7833 u108 108),Z1765⟩,⟨(R u126 Z2377 126),(R Z5990 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3460,Z6530,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R Z6674 u108 108),(R u65 Z127 65)⟩,⟨(R u86 Z1119 86),(R Z4777 u72 72),Z7271,(R u86 Z1119 86)⟩,⟨Z1989,(R Z5540 u90 90),Z1989,Z1989⟩,⟨Z2682,Z6130,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z449 65),(R Z3980 u72 72),(R Z6817 u68 68),(R u65 Z449 65)⟩,⟨Z1308,(R Z4879 u72 72),(R Z7626 u108 108),Z1308⟩,⟨Z2115,(R Z5721 u102 102),Z2115,Z2115⟩,⟨Z3086,Z6242,Z3086,Z3086⟩⟩,⟨⟨Z704,Z4318,Z6986,Z704⟩,⟨(R (R Z1525 u22 22) u62 62),(R (R Z5162 u102 102) u120 120),Z7733,(R (R Z1525 u22 22) u62 62)⟩,⟨Z2245,Z5819,Z2245,Z2245⟩,⟨(R u127 Z3261 127),Z6440,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u86 Z902 86),Z4560,Z7131,(R u86 Z902 86)⟩,⟨Z1813,(R Z5295 u120 120),Z1813,Z1813⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6011 u68 68) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3506,Z6555,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3730,Z6708,(R u65 Z225 65)⟩,⟨Z1181,(R Z4811 u72 72),Z7340,Z1181⟩,⟨Z2025,(R Z5573 u90 90),Z2025,Z2025⟩,⟨(R (R Z2855 u117 117) u120 120),Z6158,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4016 u72 72) u102 102),(R Z6842 u68 68),(R u76 Z500 76)⟩,⟨Z1389,Z5061,Z7651,Z1389⟩,⟨Z2141,(R Z5753 u102 102),Z2141,Z2141⟩,⟨(R Z3118 u108 108),Z6272,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4372 u90 90),Z7010,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5211,Z7758,(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2304,(R Z5854 u120 120),Z2304,Z2304⟩,⟨Z3319,(R Z6474 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z963,(R (R Z4610 u102 102) u120 120),Z7162,Z963⟩,⟨Z1830,(R (R Z5428 u90 90) u120 120),Z1830,Z1830⟩,⟨Z2504,Z6038,Z2504,Z2504⟩,⟨Z3572,(R Z6583 u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,Z6591,(R u1 Z5 1)⟩,⟨Z969,Z4628,Z7176,Z969⟩,⟨Z1835,Z5443,Z1835,Z1835⟩,⟨(R u49 Z2514 49),Z6051,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R Z6721 u68 68),(R u65 Z237 65)⟩,⟨(R u24 Z1191 24),(R (R (R Z4817 u72 72) u90 90) u102 102),Z7359,(R u24 Z1191 24)⟩,⟨Z2031,Z5598,Z2031,Z2031⟩,⟨(R u49 Z2920 49),Z6168,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4026 u72 72),(R (R Z6851 u68 68) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1395,Z5068,(R Z7662 u108 108),Z1395⟩,⟨Z2146,(R (R Z5758 u102 102) u120 120),Z2146,Z2146⟩,⟨(R Z3123 u108 108),Z6282,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4392 u90 90),Z7019,(R u15 Z741 15)⟩,⟨Z1629,(R Z5219 u120 120),Z7767,Z1629⟩,⟨Z2327,Z5864,Z2327,Z2327⟩,⟨Z3326,Z6482,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z6626,(R u65 Z30 65)⟩,⟨(R u24 Z987 24),(R Z4682 u120 120),Z7231,(R u24 Z987 24)⟩,⟨Z1874,(R (R Z5478 u102 102) u120 120),Z1874,Z1874⟩,⟨(R u49 Z2549 49),Z6075,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,(R Z6747 u68 68),(R u15 Z315 15)⟩,⟨Z1274,(R Z4842 u72 72),Z7470,Z1274⟩,⟨Z2047,Z5648,Z2047,Z2047⟩,⟨(R Z2987 u62 62),Z6196,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4152,(R Z6882 u68 68),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u76 Z1430 76),(R Z5111 u90 90),(R Z7692 u108 108),(R u76 Z1430 76)⟩,⟨Z2172,Z5779,Z2172,Z2172⟩,⟨(R u126 Z3216 126),Z6324,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z758,Z4472,Z7052,Z758⟩,⟨Z1723,Z5248,Z7807,Z1723⟩,⟨Z2353,(R Z5968 u68 68),Z2353,Z2353⟩,⟨Z3403,Z6511,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z6655 u108 108),(R u65 Z67 65)⟩,⟨(R Z1046 u22 22),(R Z4756 u72 72),Z7254,(R Z1046 u22 22)⟩,⟨Z1929,(R Z5526 u90 90),Z1929,Z1929⟩,⟨Z2645,Z6102,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R Z6769 u68 68),(R u1 Z415 1)⟩,⟨Z1297,(R (R Z4865 u72 72) u120 120),Z7591,Z1297⟩,⟨Z2084,(R Z5708 u102 102),Z2084,Z2084⟩,⟨(R u127 Z3050 127),Z6218,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z679,Z4222,Z6916,Z679⟩,⟨Z1490,Z5150,Z7714,Z1490⟩,⟨Z2212,(R Z5802 u102 102),Z2212,Z2212⟩,⟨(R u127 Z3250 127),Z6412,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4528,(R Z7113 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1787,(R Z5277 u102 102),Z1787,Z1787⟩,⟨Z2387,(R Z5996 u68 68),Z2387,Z2387⟩,⟨Z3488,Z6536,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3704,(R Z6680 u108 108),(R Z162 u12 12)⟩,⟨Z1129,(R (R Z4799 u72 72) u90 90),(R Z7278 u108 108),Z1129⟩,⟨Z2004,(R (R Z5552 u90 90) u102 102),Z2004,Z2004⟩,⟨(R (R Z2696 u114 114) u120 120),Z6140,(R (R Z2696 u114 114) u120 120),(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨Z478,(R (R Z3994 u72 72) u90 90),(R Z6826 u68 68),Z478⟩,⟨Z1355,(R Z4887 u72 72),Z7636,Z1355⟩,⟨Z2128,Z5732,Z2128,Z2128⟩,⟨Z3094,Z6252,Z3094,Z3094⟩⟩,⟨⟨Z714,Z4332,Z6994,Z714⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5172,Z7740,(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2254,Z5826,Z2254,Z2254⟩,⟨(R u63 Z3272 63),Z6454,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z938,Z4576,Z7137,Z938⟩,⟨Z1819,Z5301,Z1819,Z1819⟩,⟨Z2467,(R Z6019 u68 68),Z2467,Z2467⟩,⟨Z3525,Z6566,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z6600,(R u1 Z15 1)⟩,⟨Z974,(R Z4638 u120 120),Z7185,Z974⟩,⟨Z1845,(R Z5451 u120 120),Z1845,Z1845⟩,⟨(R u49 Z2518 49),Z6058,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z247,Z3756,(R Z6731 u68 68),Z247⟩,⟨(R u24 Z1201 24),(R (R Z4822 u72 72) u90 90),Z7380,(R u24 Z1201 24)⟩,⟨Z2035,Z5604,Z2035,Z2035⟩,⟨(R u113 Z2943 113),Z6174,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4034 u72 72),(R Z6862 u68 68),(R u79 Z550 79)⟩,⟨Z1403,(R Z5088 u90 90),Z7670,Z1403⟩,⟨Z2150,Z5764,Z2150,Z2150⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6291,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4408 u90 90),(R Z7027 u108 108),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),(R Z5224 u90 90),Z7779,(R Z1656 u88 88)⟩,⟨Z2338,Z5914,Z2338,Z2338⟩,⟨Z3352,Z6492,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z6632,Z35⟩,⟨Z998,Z4694,Z7238,Z998⟩,⟨Z1893,(R Z5503 u120 120),Z1893,Z1893⟩,⟨(R u49 Z2597 49),Z6080,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3828,(R Z6752 u68 68),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),(R Z4852 u72 72),Z7571,(R Z1283 u90 90)⟩,⟨Z2051,Z5658,Z2051,Z2051⟩,⟨(R Z2991 u62 62),Z6202,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,Z6895,(R u15 Z634 15)⟩,⟨(R u76 Z1440 76),Z5133,Z7697,(R u76 Z1440 76)⟩,⟨Z2182,Z5784,Z2182,Z2182⟩,⟨(R u126 (R u118 Z3221 118) 126),(R Z6330 u108 108),(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u15 Z766 15),Z4492,Z7095,(R u15 Z766 15)⟩,⟨Z1736,Z5256,Z7819,Z1736⟩,⟨Z2361,(R Z5979 u68 68),Z2361,Z2361⟩,⟨Z3418,(R Z6516 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,Z6662,(R u65 Z71 65)⟩,⟨(R u86 Z1057 86),(R Z4761 u72 72),Z7259,(R u86 Z1057 86)⟩,⟨Z1937,(R (R Z5533 u90 90) u102 102),Z1937,Z1937⟩,⟨Z2665,Z6110,Z2665,Z2665⟩⟩,⟨⟨Z429,Z3875,(R Z6778 u68 68),Z429⟩,⟨Z1301,(R (R Z4870 u72 72) u102 102),Z7604,Z1301⟩,⟨Z2104,Z5713,Z2104,Z2104⟩,⟨(R u127 Z3061 127),Z6223,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,Z4238,Z6970,Z690⟩,⟨Z1497,(R Z5154 u120 120),Z7722,Z1497⟩,⟨(R Z2236 u108 108),(R Z5807 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3254 127),Z6422,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4538,Z7121,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,(R Z5281 u102 102),Z1796,Z1796⟩,⟨Z2401,(R Z6002 u68 68),Z2401,Z2401⟩,⟨Z3495,Z6543,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3719,Z6691,(R Z166 u12 12)⟩,⟨Z1168,(R Z4803 u72 72),(R Z7284 u108 108),Z1168⟩,⟨Z2010,(R (R (R Z5556 u90 90) u102 102) u120 120),Z2010,Z2010⟩,⟨(R u63 Z2814 63),Z6147,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4000 u72 72),(R Z6832 u68 68),(R Z483 u12 12)⟩,⟨Z1366,(R Z4892 u72 72),Z7642,Z1366⟩,⟨Z2134,Z5739,Z2134,Z2134⟩,⟨Z3099,Z6258,Z3099,Z3099⟩⟩,⟨⟨Z718,Z4352,Z6998,Z718⟩,⟨(R u126 Z1542 126),Z5178,Z7744,(R u126 Z1542 126)⟩,⟨(R Z2264 u12 12),Z5833,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6460,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z948,(R Z4593 u102 102),Z7146,Z948⟩,⟨Z1823,Z5308,Z1823,Z1823⟩,⟨Z2478,(R Z6028 u68 68),Z2478,Z2478⟩,⟨Z3551,Z6572,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z6608,(R u65 Z21 65)⟩,⟨Z978,Z4656,Z7218,Z978⟩,⟨(R Z1865 u108 108),Z5458,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2532 113),Z6063,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3761,(R Z6737 u68 68),(R Z270 u22 22)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4828 u72 72),(R Z7391 u108 108),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2039,Z5615,Z2039,Z2039⟩,⟨(R u113 Z2953 113),Z6184,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4039 u72 72) u120 120),(R Z6868 u68 68),(R u79 Z557 79)⟩,⟨Z1412,(R Z5099 u120 120),Z7677,Z1412⟩,⟨Z2154,Z5769,Z2154,Z2154⟩,⟨(R u127 Z3163 127),Z6310,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4436 u102 102),Z7042,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5229 u90 90),(R Z7787 u108 108),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2343,(R Z5955 u68 68),Z2343,Z2343⟩,⟨Z3359,Z6498,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z6639,(R u1 Z39 1)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4704,Z7244,(R (R Z1017 u68 68) u88 88)⟩,⟨Z1912,(R (R Z5512 u90 90) u102 102),Z1912,Z1912⟩,⟨(R u113 Z2622 113),Z6087,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3843,(R Z6756 u68 68),(R u24 Z356 24)⟩,⟨Z1289,(R (R Z4856 u72 72) u120 120),Z7578,Z1289⟩,⟨Z2061,(R Z5669 u120 120),Z2061,Z2061⟩,⟨(R u126 Z3003 126),Z6207,(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4178 u120 120),Z6907,(R u79 Z648 79)⟩,⟨Z1453,(R Z5139 u102 102),Z7702,Z1453⟩,⟨(R Z2186 u108 108),(R Z5791 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3232 63),Z6346,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4508,Z7101,(R u79 Z787 79)⟩,⟨(R Z1760 u102 102),Z5262,Z7827,(R Z1760 u102 102)⟩,⟨Z2370,(R Z5986 u68 68),Z2370,Z2370⟩,⟨Z3454,Z6522,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,Z6670,(R u1 Z92 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R Z4773 u72 72),Z7266,(R u118 (R u86 Z1109 86) 118)⟩,⟨Z1946,(R Z5537 u90 90),Z1946,Z1946⟩,⟨Z2671,Z6122,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R Z6809 u68 68),(R u65 Z441 65)⟩,⟨Z1305,(R (R Z4874 u72 72) u102 102),Z7614,Z1305⟩,⟨Z2109,(R Z5718 u102 102),Z2109,Z2109⟩,⟨Z3082,Z6232,Z3082,Z3082⟩⟩,⟨⟨Z694,Z4248,Z6978,Z694⟩,⟨Z1503,(R Z5159 u102 102),Z7727,Z1503⟩,⟨Z2241,(R Z5812 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3258 127),Z6434,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4546,Z7127,(R Z887 u22 22)⟩,⟨Z1800,(R Z5289 u120 120),Z1800,Z1800⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6007 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3501,Z6548,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3726,Z6700,(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),(R Z4808 u72 72),Z7325,(R Z1177 u88 88)⟩,⟨Z2019,(R Z5567 u90 90),Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R Z6152 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4010 u72 72),(R Z6838 u68 68),(R u76 Z489 76)⟩,⟨Z1376,(R Z4899 u72 72),(R Z7647 u108 108),Z1376⟩,⟨Z2138,(R Z5747 u120 120),Z2138,Z2138⟩,⟨Z3110,Z6266,Z3110,Z3110⟩⟩,⟨⟨Z722,(R Z4360 u120 120),Z7006,Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5190 u120 120),Z7753,(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨(R u127 Z3300 127),Z6467,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z952,(R Z4604 u102 102),Z7157,Z952⟩,⟨Z1827,(R Z5420 u90 90),Z1827,Z1827⟩,⟨(R Z2501 u108 108),Z6034,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3561,Z6578,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z6615,(R u65 Z25 65)⟩,⟨(R u24 Z983 24),Z4668,Z7223,(R u24 Z983 24)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5470 u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z6068,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3765,(R Z6741 u68 68),(R (R Z295 u72 72) u102 102)⟩,⟨Z1247,(R Z4836 u72 72),(R Z7429 u108 108),Z1247⟩,⟨Z2043,Z5636,Z2043,Z2043⟩,⟨Z2961,Z6191,Z2961,Z2961⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4136 u90 90),(R (R Z6874 u68 68) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u76 Z1426 76),(R (R Z5106 u90 90) u102 102),Z7688,(R u76 Z1426 76)⟩,⟨Z2168,Z5774,Z2168,Z2168⟩,⟨(R u126 (R u118 Z3211 118) 126),Z6316,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4458 u120 120),Z7047,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5236,(R Z7798 u108 108),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2348,(R Z5962 u68 68),Z2348,Z2348⟩,⟨Z3376,Z6504,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,Z6650,(R u1 Z43 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4724 u120 120),Z7250,(R (R Z1022 u68 68) u88 88)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5521 u90 90),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u113 Z2633 113),Z6092,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3854,(R Z6761 u68 68),(R u24 Z372 24)⟩,⟨Z1293,(R Z4861 u72 72),Z7584,Z1293⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R Z5677 u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3025 63),Z6212,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4200 u90 90),Z6911,(R u79 Z659 79)⟩,⟨Z1468,(R Z5145 u120 120),(R Z7707 u108 108),Z1468⟩,⟨Z2191,(R Z5797 u102 102),Z2191,Z2191⟩,⟨(R u63 Z3241 63),Z6407,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4520 u102 102),Z7107,(R u79 Z794 79)⟩,⟨Z1770,(R Z5268 u102 102),(R Z7836 u108 108),Z1770⟩,⟨Z2378,(R Z5991 u68 68),Z2378,Z2378⟩,⟨Z3462,Z6531,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R Z6675 u108 108),(R u65 Z128 65)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R Z4778 u72 72),(R Z7273 u108 108),(R u118 (R u86 Z1120 86) 118)⟩,⟨Z1990,(R (R Z5542 u90 90) u102 102),Z1990,Z1990⟩,⟨Z2683,Z6131,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z450 65),(R Z3982 u72 72),(R Z6819 u68 68),(R u65 Z450 65)⟩,⟨Z1309,(R (R Z4880 u72 72) u120 120),Z7629,Z1309⟩,⟨Z2116,(R (R Z5722 u102 102) u120 120),Z2116,Z2116⟩,⟨Z3087,Z6244,Z3087,Z3087⟩⟩,⟨⟨Z706,Z4322,(R Z6987 u108 108),Z706⟩,⟨(R (R Z1526 u22 22) u62 62),(R Z5163 u102 102),Z7734,(R (R Z1526 u22 22) u62 62)⟩,⟨Z2247,Z5821,Z2247,Z2247⟩,⟨(R u127 Z3263 127),Z6446,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4564,(R Z7132 u108 108),(R (R Z914 u90 90) u114 114)⟩,⟨Z1814,Z5296,Z1814,Z1814⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6012 u68 68) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3517,Z6556,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3732,(R Z6713 u68 68),(R u65 Z226 65)⟩,⟨(R u24 Z1187 24),(R (R Z4813 u72 72) u90 90),Z7346,(R u24 Z1187 24)⟩,⟨Z2027,(R (R Z5574 u90 90) u120 120),Z2027,Z2027⟩,⟨(R u24 Z2866 24),Z6159,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4018 u72 72),(R (R Z6843 u68 68) u108 108),(R Z510 u90 90)⟩,⟨Z1390,Z5062,Z7653,Z1390⟩,⟨Z2142,(R Z5754 u102 102),Z2142,Z2142⟩,⟨Z3119,(R Z6274 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z731 15),(R Z4376 u90 90),(R Z7011 u108 108),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5212,(R Z7759 u108 108),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2317,Z5855,Z2317,Z2317⟩,⟨Z3320,(R Z6475 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z964,(R (R Z4612 u102 102) u120 120),(R Z7163 u108 108),Z964⟩,⟨Z1831,Z5431,Z1831,Z1831⟩,⟨(R Z2505 u108 108),Z6039,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3574,(R Z6584 u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z6592,(R u1 Z8 1)⟩,⟨Z970,Z4630,Z7177,Z970⟩,⟨Z1836,Z5444,Z1836,Z1836⟩,⟨(R u49 Z2515 49),Z6052,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3742,(R (R Z6726 u68 68) u108 108),(R u65 Z238 65)⟩,⟨(R u24 Z1192 24),(R (R Z4818 u72 72) u90 90),Z7363,(R u24 Z1192 24)⟩,⟨Z2032,(R Z5599 u102 102),Z2032,Z2032⟩,⟨(R u49 Z2921 49),Z6170,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4028 u72 72),(R Z6853 u68 68),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1396,Z5069,Z7667,Z1396⟩,⟨Z2147,(R Z5759 u102 102),Z2147,Z2147⟩,⟨Z3124,Z6283,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z742 79),(R Z4395 u90 90),Z7021,(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),Z5220,(R Z7771 u108 108),(R Z1653 u88 88)⟩,⟨Z2328,Z5883,Z2328,Z2328⟩,⟨Z3327,Z6483,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z6627,(R u65 Z31 65)⟩,⟨(R u24 Z988 24),(R Z4684 u120 120),(R Z7233 u108 108),(R u24 Z988 24)⟩,⟨Z1885,(R Z5491 u120 120),Z1885,Z1885⟩,⟨(R u49 Z2550 49),Z6076,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3799,(R Z6748 u68 68),(R u15 Z318 15)⟩,⟨Z1277,(R (R Z4846 u72 72) u120 120),Z7473,Z1277⟩,⟨Z2048,Z5653,Z2048,Z2048⟩,⟨(R Z2988 u62 62),Z6198,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z618,(R Z4156 u102 102),Z6884,Z618⟩,⟨(R u76 Z1437 76),(R (R Z5112 u90 90) u120 120),Z7693,(R u76 Z1437 76)⟩,⟨Z2179,(R Z5780 u120 120),Z2179,Z2179⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6326,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u15 Z760 15),Z4476,Z7065,(R u15 Z760 15)⟩,⟨Z1733,Z5251,(R Z7808 u108 108),Z1733⟩,⟨Z2355,(R Z5970 u68 68),Z2355,Z2355⟩,⟨Z3412,Z6512,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z6656 u108 108),(R u65 Z68 65)⟩,⟨(R Z1048 u22 22),(R Z4757 u72 72),Z7256,(R Z1048 u22 22)⟩,⟨Z1931,(R Z5528 u90 90),Z1931,Z1931⟩,⟨Z2647,Z6103,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z421 1),Z3864,(R Z6772 u68 68),(R u1 Z421 1)⟩,⟨Z1298,(R Z4866 u72 72),(R Z7592 u108 108),Z1298⟩,⟨Z2087,Z5709,Z2087,Z2087⟩,⟨(R u127 Z3051 127),Z6219,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z686,Z4224,Z6925,Z686⟩,⟨Z1494,Z5151,Z7715,Z1494⟩,⟨Z2214,(R Z5803 u102 102),Z2214,Z2214⟩,⟨(R u127 Z3251 127),Z6414,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4530,Z7117,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1788,(R Z5278 u102 102),Z1788,Z1788⟩,⟨(R u126 Z2390 126),(R Z5998 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,Z6538,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3706,(R Z6686 u108 108),(R Z163 u12 12)⟩,⟨(R u24 Z1130 24),(R Z4800 u72 72),Z7279,(R u24 Z1130 24)⟩,⟨Z2006,(R (R Z5553 u90 90) u102 102),Z2006,Z2006⟩,⟨(R (R Z2699 u114 114) u120 120),Z6142,(R (R Z2699 u114 114) u120 120),(R (R Z2699 u114 114) u120 120)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z3995 u72 72) u90 90),(R Z6828 u68 68),(R Z480 u12 12)⟩,⟨Z1356,(R Z4889 u72 72),Z7637,Z1356⟩,⟨Z2130,(R Z5735 u120 120),Z2130,Z2130⟩,⟨Z3095,Z6254,Z3095,Z3095⟩⟩,⟨⟨Z715,(R Z4336 u102 102),Z6995,Z715⟩,⟨(R u126 Z1536 126),Z5173,Z7741,(R u126 Z1536 126)⟩,⟨Z2256,Z5828,Z2256,Z2256⟩,⟨(R u63 Z3273 63),Z6455,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z939,(R Z4580 u120 120),(R Z7140 u108 108),Z939⟩,⟨Z1820,Z5303,Z1820,Z1820⟩,⟨Z2475,(R Z6020 u68 68),Z2475,Z2475⟩,⟨Z3536,Z6567,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z6602,(R u1 Z18 1)⟩,⟨(R u24 Z975 24),(R Z4640 u120 120),Z7215,(R u24 Z975 24)⟩,⟨Z1847,Z5454,Z1847,Z1847⟩,⟨(R u49 Z2520 49),Z6059,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z249,Z3758,(R Z6732 u68 68),Z249⟩,⟨(R u24 Z1202 24),(R (R (R Z4823 u72 72) u90 90) u120 120),Z7382,(R u24 Z1202 24)⟩,⟨Z2036,(R Z5605 u120 120),Z2036,Z2036⟩,⟨(R u113 Z2946 113),Z6175,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4036 u72 72),(R (R Z6864 u68 68) u108 108),(R u79 Z551 79)⟩,⟨Z1405,Z5090,Z7672,Z1405⟩,⟨Z2151,(R Z5765 u120 120),Z2151,Z2151⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6292,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4412 u90 90) u120 120),(R Z7030 u108 108),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),(R Z5225 u90 90),Z7781,(R Z1657 u88 88)⟩,⟨Z2339,Z5915,Z2339,Z2339⟩,⟨Z3353,Z6494,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z6635 u108 108),(R u1 Z36 1)⟩,⟨Z1000,Z4696,Z7240,Z1000⟩,⟨Z1894,(R Z5506 u120 120),Z1894,Z1894⟩,⟨(R u49 Z2598 49),(R Z6082 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R Z6753 u68 68),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R Z4853 u72 72),(R Z7573 u108 108),(R Z1285 u90 90)⟩,⟨Z2052,Z5659,Z2052,Z2052⟩,⟨(R u126 Z2992 126),Z6203,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4172,(R Z6896 u108 108),(R u79 Z645 79)⟩,⟨(R Z1442 u90 90),Z5134,Z7698,(R Z1442 u90 90)⟩,⟨(R Z2183 u108 108),(R Z5786 u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3222 126),(R Z6332 u108 108),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z767 15),Z4500,Z7096,(R u15 Z767 15)⟩,⟨Z1737,Z5258,(R Z7823 u108 108),Z1737⟩,⟨Z2363,(R Z5980 u68 68),Z2363,Z2363⟩,⟨Z3420,Z6518,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3684,Z6663,(R Z87 u68 68)⟩,⟨Z1063,(R (R Z4765 u72 72) u120 120),(R Z7260 u108 108),Z1063⟩,⟨Z1939,(R Z5534 u90 90),Z1939,Z1939⟩,⟨Z2666,Z6112,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R (R Z6788 u68 68) u108 108),(R u65 Z434 65)⟩,⟨Z1302,(R (R Z4871 u72 72) u102 102),Z7605,Z1302⟩,⟨Z2105,(R Z5714 u120 120),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z6224,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,Z4240,Z6972,Z691⟩,⟨Z1499,Z5155,(R Z7723 u108 108),Z1499⟩,⟨(R Z2237 u108 108),(R (R Z5808 u102 102) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3255 127),Z6426,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,Z4540,Z7122,Z864⟩,⟨Z1797,(R (R Z5282 u102 102) u120 120),Z1797,Z1797⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6003 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3496,Z6544,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3722,Z6692,(R Z167 u12 12)⟩,⟨Z1171,(R (R Z4804 u72 72) u102 102),(R Z7286 u108 108),Z1171⟩,⟨Z2013,(R Z5562 u90 90),Z2013,Z2013⟩,⟨(R u63 Z2815 63),Z6148,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z484,(R Z4002 u72 72),(R (R Z6834 u68 68) u108 108),Z484⟩,⟨Z1367,(R Z4894 u72 72),Z7643,Z1367⟩,⟨Z2135,(R Z5740 u120 120),Z2135,Z2135⟩,⟨Z3101,Z6260,Z3101,Z3101⟩⟩,⟨⟨Z719,Z4354,Z7000,Z719⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5179,(R Z7749 u108 108),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R Z2265 u12 12),Z5838,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6463,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z949,(R Z4596 u102 102),Z7151,Z949⟩,⟨Z1824,(R Z5310 u120 120),Z1824,Z1824⟩,⟨Z2479,Z6030,Z2479,Z2479⟩,⟨Z3553,Z6574,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z6610 u108 108),(R u65 Z22 65)⟩,⟨Z980,Z4658,Z7220,Z980⟩,⟨(R (R Z1866 u68 68) u108 108),Z5460,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2533 113),Z6064,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3762,(R Z6738 u68 68),(R Z272 u22 22)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R Z4829 u72 72) u102 102),Z7416,(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2040,(R Z5621 u102 102),Z2040,Z2040⟩,⟨(R u113 Z2955 113),Z6186,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4040 u72 72) u120 120),(R (R Z6869 u68 68) u108 108),(R u76 Z594 76)⟩,⟨Z1416,(R Z5103 u90 90),(R Z7678 u108 108),Z1416⟩,⟨Z2155,Z5770,Z2155,Z2155⟩,⟨(R u127 Z3166 127),Z6311,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4444,Z7043,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5230 u90 90),(R Z7788 u108 108),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2344,(R Z5956 u68 68),Z2344,Z2344⟩,⟨Z3372,Z6499,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z6640,(R u1 Z40 1)⟩,⟨(R Z1018 u88 88),(R Z4710 u120 120),Z7247,(R Z1018 u88 88)⟩,⟨(R (R Z1918 u102 102) u117 117),(R Z5514 u90 90),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u113 Z2623 113),Z6088,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3847,(R Z6757 u68 68),(R u24 Z365 24)⟩,⟨Z1290,(R Z4857 u72 72),Z7580,Z1290⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5673 u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R (R Z3015 u90 90) u114 114),Z6208,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4180 u120 120),Z6908,(R u79 Z656 79)⟩,⟨Z1464,Z5141,Z7704,Z1464⟩,⟨Z2187,(R Z5792 u102 102),Z2187,Z2187⟩,⟨(R u63 Z3233 63),Z6347,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4514,(R Z7102 u108 108),(R u79 Z788 79)⟩,⟨(R (R Z1761 u102 102) u114 114),Z5264,Z7829,(R (R Z1761 u102 102) u114 114)⟩,⟨(R Z2371 u62 62),(R Z5987 u68 68),(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨Z3456,Z6523,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,Z6671,(R u1 Z104 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z4774 u72 72),(R Z7267 u108 108),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z1977,(R Z5538 u90 90),Z1977,Z1977⟩,⟨Z2673,Z6127,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R (R Z6813 u68 68) u108 108),(R u65 Z446 65)⟩,⟨Z1306,(R Z4876 u72 72),Z7617,Z1306⟩,⟨Z2110,(R Z5719 u102 102),Z2110,Z2110⟩,⟨Z3083,Z6234,Z3083,Z3083⟩⟩,⟨⟨Z695,(R Z4314 u90 90),Z6983,Z695⟩,⟨Z1506,(R Z5160 u102 102),Z7729,Z1506⟩,⟨Z2243,(R (R Z5814 u102 102) u120 120),Z2243,Z2243⟩,⟨(R u127 Z3259 127),Z6436,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z888,(R Z4554 u102 102),Z7128,Z888⟩,⟨Z1808,Z5292,Z1808,Z1808⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6008 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3503,(R Z6551 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3727,Z6706,(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R Z4809 u72 72),Z7331,(R Z1179 u88 88)⟩,⟨Z2022,(R Z5568 u90 90),Z2022,Z2022⟩,⟨(R u127 Z2850 127),Z6155,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4012 u72 72),(R Z6839 u68 68),(R u76 Z496 76)⟩,⟨Z1382,(R (R Z4901 u72 72) u120 120),Z7648,Z1382⟩,⟨Z2139,Z5748,Z2139,Z2139⟩,⟨Z3112,Z6270,Z3112,Z3112⟩⟩,⟨⟨Z723,Z4362,Z7008,Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5208 u90 90),(R Z7754 u108 108),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2300,Z5848,Z2300,Z2300⟩,⟨Z3317,Z6470,Z3317,Z3317⟩⟩,⟨⟨Z960,(R Z4606 u102 102),(R Z7158 u108 108),Z960⟩,⟨Z1828,(R Z5424 u90 90),Z1828,Z1828⟩,⟨(R Z2502 u108 108),Z6035,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3564,Z6579,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z6616,(R u65 Z27 65)⟩,⟨Z984,Z4676,Z7224,Z984⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5474 u102 102),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2543 49),Z6071,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z300,Z3769,(R (R Z6743 u68 68) u108 108),Z300⟩,⟨Z1248,(R Z4838 u72 72),Z7437,Z1248⟩,⟨Z2044,Z5639,Z2044,Z2044⟩,⟨Z2965,Z6192,Z2965,Z2965⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4146,(R (R Z6875 u68 68) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1427,(R Z5108 u90 90),Z7689,Z1427⟩,⟨Z2169,Z5775,Z2169,Z2169⟩,⟨(R u126 (R u118 Z3212 118) 126),Z6320,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4460 u120 120),(R Z7048 u108 108),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5244 u120 120),Z7799,(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2349,(R Z5963 u68 68),Z2349,Z2349⟩,⟨Z3378,Z6506,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z6651,(R u1 Z44 1)⟩,⟨Z1023,(R Z4751 u72 72),Z7251,Z1023⟩,⟨Z1925,(R Z5522 u90 90),Z1925,Z1925⟩,⟨(R u113 Z2634 113),Z6098,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z375,Z3858,(R Z6763 u68 68),Z375⟩,⟨Z1294,(R Z4862 u72 72),Z7585,Z1294⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5678 u102 102),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u63 Z3037 63),(R Z6214 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4210,(R Z6912 u108 108),(R u79 Z660 79)⟩,⟨Z1470,Z5146,Z7711,Z1470⟩,⟨Z2193,(R Z5798 u102 102),Z2193,Z2193⟩,⟨(R u63 Z3247 63),Z6408,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4522,Z7109,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,Z5273,Z7839,Z1783⟩,⟨(R u126 Z2380 126),(R Z5992 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3463,Z6532,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R Z6676 u108 108),(R u65 Z129 65)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R Z4780 u72 72),Z7274,(R u118 (R u86 Z1121 86) 118)⟩,⟨Z1998,(R Z5545 u90 90),Z1998,Z1998⟩,⟨Z2693,Z6132,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z452 65),(R Z3984 u72 72),(R Z6820 u68 68),(R u65 Z452 65)⟩,⟨Z1311,(R Z4883 u72 72),Z7631,Z1311⟩,⟨Z2119,(R Z5723 u102 102),Z2119,Z2119⟩,⟨Z3091,Z6246,Z3091,Z3091⟩⟩,⟨⟨Z708,Z4326,Z6991,Z708⟩,⟨(R u86 Z1528 86),Z5167,Z7735,(R u86 Z1528 86)⟩,⟨Z2248,Z5823,Z2248,Z2248⟩,⟨(R u63 Z3269 63),Z6447,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z917,Z4568,Z7133,Z917⟩,⟨Z1815,Z5298,Z1815,Z1815⟩,⟨Z2454,(R Z6015 u68 68),Z2454,Z2454⟩,⟨Z3519,Z6558,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3733,(R Z6714 u68 68),(R u65 Z227 65)⟩,⟨(R u24 Z1188 24),(R (R Z4814 u72 72) u90 90),Z7350,(R u24 Z1188 24)⟩,⟨Z2028,(R Z5577 u90 90),Z2028,Z2028⟩,⟨(R u24 Z2878 24),Z6160,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z512,(R Z4020 u72 72),(R Z6845 u68 68),Z512⟩,⟨Z1392,Z5063,(R Z7655 u108 108),Z1392⟩,⟨Z2143,(R Z5755 u102 102),Z2143,Z2143⟩,⟨(R Z3120 u108 108),(R Z6276 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4378 u90 90),Z7012,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5213 u102 102),(R Z7760 u108 108),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2318,(R Z5857 u120 120),Z2318,Z2318⟩,⟨Z3323,(R Z6476 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z965,(R Z4616 u102 102),(R Z7166 u108 108),Z965⟩,⟨Z1832,Z5432,Z1832,Z1832⟩,⟨(R u49 Z2509 49),Z6040,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3575,Z6587,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36825 ok36825)
