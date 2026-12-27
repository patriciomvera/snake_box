import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s17878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080962874132037672) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 8117333094534983532580) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 139103053766861) (lf 3490121)) (node (node (lf 11476770955) (lf 98962489540660) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 9002920928561263624234) (lf 64325255864357) (lf 64325255864357)) (lf 66527500738601) (lf 878287698908119056)) (node (node (lf 1220629) (lf 112158239883340) (lf 1220629) (lf 1220629)) (lf 140750441873568) (lf 2023543) (lf 107214464008244)) (node (node (lf 10478164982626875817996) (lf 101164465455116) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 120960037978252) (lf 8657969217) (lf 702640709391581200))) (node (node (node (lf 872488965) (lf 105558888153128) (lf 872488965) (lf 872488965)) (node (lf 1053944579064422562) (lf 7305793448880598712356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1925349) (lf 3473751)) (node (node (lf 112709673787531) (lf 9298140896832749518900) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 1507384) (lf 1499191) (lf 1499191)) (lf 16040943787) (lf 878297595318222876)) (node (node (lf 1482901) (lf 6125057697579801018376) (lf 1482901) (lf 1482901)) (lf 11953940561512599404548) (lf 8389615707) (lf 878307492936286266)) (node (node (lf 221207) (lf 115458116829196) (lf 221207) (lf 221207)) (lf 1089990970752647314) (lf 3408145) (lf 9297969740255699828752))) (node (node (node (lf 2617319431) (lf 1080977167783411752) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 8117513238520078680100) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 958565) (lf 3309923)) (node (node (lf 5301739535) (lf 1080966172667084858) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136309) (lf 1622086) (lf 66524279136309) (lf 66524279136309)) (lf 16175194347) (lf 98959536488483)) (node (node (lf 1237129) (lf 93467615510536) (lf 1237129) (lf 1237129)) (lf 1477220814650114056) (lf 8658067573) (lf 112163272884296)) (node (node (lf 6510092321) (lf 101165002326036) (lf 6510092321) (lf 6510092321)) (lf 1540295949585891398) (lf 3309861) (lf 1134992876326158364))) (node (node (node (lf 40133315338247) (lf 810743596881182766) (lf 40133315338247) (lf 40133315338247)) (node (lf 102816619602099) (lf 108862791794726) (lf 102816619602099) (lf 102816619602099)) (lf 7449927719) (lf 3408249)) (node (node (lf 1224996691971768328) (lf 1135019264605519944) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1414197357163397146) (lf 8117513256112264724548) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 16846332147) (lf 878300895061114926)) (node (node (lf 6107127819) (lf 120955406614536) (lf 6107127819) (lf 6107127819)) (lf 5167996997) (lf 1720445434587955310) (lf 1135020368882270286)) (node (node (lf 6778429477) (lf 127553281785876) (lf 6778429477) (lf 6778429477)) (lf 1126020317460381850) (lf 3350935) (lf 7600977378459460927516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100060390408232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 7305712384087305895972) (lf 22542605918217) (lf 22542605918217)) (lf 14832738461) (lf 3293515)) (node (node (lf 11476885643) (lf 918833285802065972) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740181) (lf 101167015591986) (lf 101716973740181) (lf 101716973740181)) (lf 66527500509225) (lf 878304191582781456)) (node (node (lf 10182836931262867980292) (lf 6272523563778688778248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 614467) (lf 7986667575) (lf 98966986227764)) (node (node (lf 88521223348365) (lf 111060070252556) (lf 88521223348365) (lf 88521223348365)) (lf 130855776895174) (lf 17248952513) (lf 810727101253877776))) (node (node (node (lf 4630618117) (lf 1135012667535654952) (lf 4630618117) (lf 4630618117)) (node (lf 352293) (lf 8560172045895129923620) (lf 352293) (lf 352293)) (lf 1925351) (lf 3490139)) (node (node (lf 112710479126669) (lf 1080962874669400116) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107957911) (lf 107764488110136) (lf 101717107957911) (lf 101717107957911)) (lf 1126030764498567338) (lf 878307490923020316)) (node (node (lf 5838659603) (lf 90169080578056) (lf 5838659603) (lf 5838659603)) (lf 47834058006599) (lf 16980599027) (lf 1080971125435793466)) (node (node (lf 1319067) (lf 7231862348601457147924) (lf 1319067) (lf 1319067)) (lf 1728661) (lf 3178773) (lf 1080943082922901520))) (node (node (node (lf 9597689991) (lf 119853210615848) (lf 9597689991) (lf 9597689991)) (node (lf 16174817425) (lf 8560054953404329705510) (lf 16174817425) (lf 16174817425)) (lf 7852564517) (lf 3244397)) (node (node (lf 11745239183) (lf 1080969471201968192) (lf 11745239183) (lf 11745239183)) (node (lf 35737953542185) (lf 1720402) (lf 35737953542185) (lf 35737953542185)) (lf 16040943823) (lf 107214597963816)) (node (node (lf 1319061) (lf 101164197019656) (lf 1319061) (lf 1319061)) (lf 50033081294923) (lf 141304224719069) (lf 131954482479176)) (node (node (lf 1319057) (lf 1212436) (lf 1319057) (lf 1319057)) (lf 51133398278219) (lf 3440943) (lf 810733701276532764))) (node (node (node (lf 9740205152082650513412) (lf 1080959575597318190) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8929061901273753084066) (lf 97867943788586) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 15638257863) (lf 3506553)) (node (node (lf 10805715085) (lf 1135020364117164104) (lf 10805715085) (lf 10805715085)) (node (lf 102816283967642) (lf 9002920943954426413126) (lf 102816283967642) (lf 102816283967642)) (lf 16309182643) (lf 107214061240366)) (node (node (lf 12550643867) (lf 6125057699778824273932) (lf 12550643867) (lf 12550643867)) (lf 6241755205) (lf 2056439) (lf 13087211606)) (node (node (lf 125355399856260) (lf 9003056024455457079316) (lf 125355399856260) (lf 125355399856260)) (lf 53332555816989) (lf 3506497) (lf 918820093944234012)))) (node (node (node (node (lf 1597573) (lf 1080963973643681832) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 101166076067876) (lf 57727112241161) (lf 57727112241161)) (lf 193522637217884) (lf 3440975)) (node (node (lf 42332338626571) (lf 9298077846437966217268) (lf 42332338626571) (lf 42332338626571)) (node (lf 101716973625493) (lf 134152364916786) (lf 101716973625493) (lf 101716973625493)) (lf 131957033582820) (lf 927848735286345744)) (node (node (lf 1220755) (lf 6567707497755597504520) (lf 1220755) (lf 1220755)) (lf 1663171) (lf 66528306077753) (lf 918841538581725238)) (node (node (lf 8117288054694580748428) (lf 134149814779916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1071970524325265550) (lf 3285391) (lf 1080943082922639376))) (node (node (node (lf 9463472261) (lf 131948912115752) (lf 9463472261) (lf 9463472261)) (node (lf 1360112928808026126) (lf 8560181053094384680996) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 1990891) (lf 3408225)) (node (node (lf 918813498284261508) (lf 7527136373262611120182) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 828762948696850582) (lf 127555697705016) (lf 828762948696850582) (lf 828762948696850582)) (lf 925773) (lf 927848736091652124)) (node (node (lf 1237127) (lf 8560027915313891016712) (lf 1237127) (lf 1237127)) (lf 113263053914246) (lf 16846315739) (lf 918841539252813888)) (node (node (lf 1269903) (lf 8560027921910960783380) (lf 1269903) (lf 1269903)) (lf 2007261) (lf 3391773) (lf 819740897712603164))) (node (node (node (lf 11208351879) (lf 131948912312360) (lf 11208351879) (lf 11208351879)) (node (lf 131954281660560) (lf 8560118003799113007142) (lf 131954281660560) (lf 131954281660560)) (lf 15638241445) (lf 3457393)) (node (node (lf 11745222791) (lf 918839885153534016) (lf 11745222791) (lf 11745222791)) (node (lf 11511056563710617616424) (lf 134155183489116) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 1657395039200723048) (lf 13086933032)) (node (node (lf 12416458889) (lf 1114120) (lf 12416458889) (lf 12416458889)) (lf 120410416455883) (lf 140754468946140) (lf 112163273048140)) (node (node (lf 352291) (lf 8560172037099036901396) (lf 352291) (lf 352291)) (lf 138003542139083) (lf 3424567) (lf 864776895194464284))) (node (node (node (lf 9731907717) (lf 819754096281436212) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 8560118005998136262698) (lf 1482805) (lf 1482805)) (lf 16577781959) (lf 3391869)) (node (node (lf 5570207763) (lf 1080983764853276744) (lf 5570207763) (lf 5570207763)) (node (lf 1126002723126591642) (lf 120959835799626) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 13724936101522781798452) (lf 107214061436974)) (node (node (lf 12550627467) (lf 90169349013516) (lf 12550627467) (lf 12550627467)) (lf 112713566560397) (lf 8658067577) (lf 119859854639194)) (node (node (lf 30239724216359) (lf 7305658340891777351716) (lf 30239724216359) (lf 30239724216359)) (lf 68725987057741) (lf 3195205) (lf 95665565057064)))) (node (node (node (node (lf 1204363) (lf 1080966172666970152) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 115459727441956) (lf 57728185999369) (lf 57728185999369)) (lf 193522637217824) (lf 3227987)) (node (node (lf 5167521805) (lf 9298086853637220974644) (lf 5167521805) (lf 5167521805)) (node (lf 1098979476296319124) (lf 127555295051826) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 909419) (lf 1080971122617221136)) (node (node (lf 12147990677) (lf 81372987424776) (lf 12147990677) (lf 12147990677)) (lf 42336097181701) (lf 13872496543863466164280) (lf 107214598307894)) (node (node (lf 990879889489035404) (lf 108861046964236) (lf 990879889489035404) (lf 990879889489035404)) (lf 12470512451469747699730) (lf 3211529) (lf 7527082309176361648144))) (node (node (node (lf 11074117765) (lf 112156629106728) (lf 11074117765) (lf 11074117765)) (node (lf 11745452175) (lf 115459727441956) (lf 11745452175) (lf 11745452175)) (lf 1876069) (lf 3514795)) (node (node (lf 1171471) (lf 100063611781174) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 1605700) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7584211023) (lf 1080971123422527516)) (node (node (lf 10134659209) (lf 91268592222216) (lf 10134659209) (lf 10134659209)) (lf 40136939708425) (lf 16846119099) (lf 107215269396544)) (node (node (lf 4362346525) (lf 7231925398996240449556) (lf 4362346525) (lf 4362346525)) (lf 2007189) (lf 3522847) (lf 981870486713860124))) (node (node (node (lf 13356032135) (lf 1135039055815114792) (lf 13356032135) (lf 13356032135)) (node (lf 30240126951443) (lf 127554489745446) (lf 30240126951443) (lf 30240126951443)) (lf 1892455) (lf 3277173)) (node (node (lf 10035172900632860393480) (lf 112155958018120) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12953526453) (lf 111063828348996) (lf 12953526453) (lf 12953526453)) (lf 7852679251) (lf 131954482479144)) (node (node (lf 828750302433935496) (lf 7305793433487435923464) (lf 828750302433935496) (lf 828750302433935496)) (lf 8634004080183119200394) (lf 1056887) (lf 981897981551394894)) (node (node (lf 1400995) (lf 8560181044298291658772) (lf 1400995) (lf 1400995)) (lf 1126020867820241098) (lf 3391803) (lf 85768350007324))) (node (node (node (lf 5033287691) (lf 7527136372163099492404) (lf 5033287691) (lf 5033287691)) (node (lf 29140480991253) (lf 120957688315946) (lf 29140480991253) (lf 29140480991253)) (lf 66527500755017) (lf 3408255)) (node (node (lf 12013756563) (lf 138546787385416) (lf 12013756563) (lf 12013756563)) (node (lf 175930450911264) (lf 127558113624156) (lf 175930450911264) (lf 175930450911264)) (lf 16980549861) (lf 878304193998700596)) (node (node (lf 1286173) (lf 91268860657676) (lf 1286173) (lf 1286173)) (lf 990904631520952460) (lf 8658034801) (lf 138551552344160)) (node (node (lf 127005875364007) (lf 7305676355290286866468) (lf 127005875364007) (lf 127005875364007)) (lf 12839492372788972978204) (lf 3293511) (lf 918833285130780712))))) (node (node (node (node (node (lf 155653) (lf 98964099989544) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 8560054952304818077732) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 121510733389981) (lf 3162443)) (node (node (lf 13624254603) (lf 1080962874132201524) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 127554758180906) (lf 64325255864341) (lf 64325255864341)) (lf 66528037642313) (lf 107212047712272)) (node (node (lf 29139004465157) (lf 1080976068808933452) (lf 29139004465157) (lf 29139004465157)) (lf 1597507) (lf 8121147479) (lf 981891933230809140)) (node (node (lf 86322065875085) (lf 101164465455116) (lf 86322065875085) (lf 86322065875085)) (lf 1504245711217672206) (lf 8657838145) (lf 6641530507245635469328))) (node (node (node (lf 1409359877) (lf 105559559241768) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 7453367401470543560740) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1990885) (lf 3490135)) (node (node (lf 112710479093899) (lf 1080962874132398132) (lf 112710479093899) (lf 112710479093899)) (node (lf 11437512781245968695318) (lf 120958627840056) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 16846250187) (lf 878300893853155356)) (node (node (lf 10537312389) (lf 6272631650169745866760) (lf 10537312389) (lf 10537312389)) (lf 15369609413) (lf 8389615675) (lf 107214866546746)) (node (node (lf 221199) (lf 120955675049996) (lf 221199) (lf 221199)) (lf 1810643) (lf 3457297) (lf 864770298124697616))) (node (node (node (lf 4764803079) (lf 113257751363624) (lf 4764803079) (lf 4764803079)) (node (lf 12953444497) (lf 9003056033251550101540) (lf 12953444497) (lf 12953444497)) (lf 827461) (lf 3178857)) (node (node (lf 5301985295) (lf 8855419042361449857082) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558569) (lf 127556637229126) (lf 35737953558569) (lf 35737953558569)) (lf 16175194343) (lf 98966985670696)) (node (node (lf 1515671) (lf 8560054936911655288840) (lf 1515671) (lf 1515671)) (lf 1477237857281687560) (lf 8389566557) (lf 13086933064)) (node (node (lf 1319069) (lf 101165002326036) (lf 1319069) (lf 1319069)) (lf 1540295949585891350) (lf 3326245) (lf 7527055294175667142684))) (node (node (node (lf 40133315338245) (lf 810743598491795502) (lf 40133315338245) (lf 40133315338245)) (node (lf 100617462112403) (lf 127554489745446) (lf 100617462112403) (lf 100617462112403)) (lf 6912794663) (lf 3424633)) (node (node (lf 9731956877) (lf 113256140750920) (lf 9731956877) (lf 9731956877)) (node (lf 102816351084699) (lf 9003002007648207601732) (lf 102816351084699) (lf 102816351084699)) (lf 16443662515) (lf 878301994572759086)) (node (node (lf 6107389979) (lf 127552476479496) (lf 6107389979) (lf 6107389979)) (lf 6241755211) (lf 2105595) (lf 119859854393430)) (node (node (lf 88255274414891845003001860) (lf 134150351650836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1810525) (lf 3375425) (lf 918820091662532636)))) (node (node (node (node (lf 1106053) (lf 918834384642424872) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 97867541135396) (lf 57727112241189) (lf 57727112241189)) (lf 16980353181) (lf 3391821)) (node (node (lf 13624369291) (lf 8043699249423435006004) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025331) (lf 107764085456946) (lf 134702591025331) (lf 134702591025331)) (lf 108807456308923179341512744) (lf 878307490117713936)) (node (node (lf 1243022086335799300) (lf 7305541231908302716936) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 680003) (lf 16577880247) (lf 107214464286772)) (node (node (lf 121506840682637) (lf 1146892) (lf 121506840682637) (lf 121506840682637)) (lf 113813011087502) (lf 141304157569216) (lf 819734300642836496))) (node (node (node (lf 2483200005) (lf 112155286896680) (lf 2483200005) (lf 2483200005)) (node (lf 352269) (lf 9002893903664964468772) (lf 352269) (lf 352269)) (lf 1990887) (lf 3244381)) (node (node (lf 112710479093893) (lf 9298239976024551850036) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669491) (lf 108863999754296) (lf 135802102669491) (lf 135802102669491)) (lf 8389484621) (lf 107212853280796)) (node (node (lf 5838659591) (lf 7231862342004387381256) (lf 5838659591) (lf 5838659591)) (lf 47833655336967) (lf 16980599019) (lf 107214866939962)) (node (node (lf 1319063) (lf 7305649324896429572116) (lf 1319063) (lf 1319063)) (lf 16443400389) (lf 3277077) (lf 79172890853392))) (node (node (node (lf 10134560903) (lf 1080983764853276712) (lf 10134560903) (lf 10134560903)) (node (lf 12886327440) (lf 97867675353126) (lf 12886327440) (lf 12886327440)) (lf 6778560549) (lf 3285391)) (node (node (lf 13892722831) (lf 105561169920064) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023605) (lf 1802332) (lf 66524816023605) (lf 66524816023605)) (lf 16040911055) (lf 13086818344)) (node (node (lf 12416360585) (lf 101164197019656) (lf 12416360585) (lf 12416360585)) (lf 58829979623499) (lf 1153060609606975708) (lf 13087211592)) (node (node (lf 1581217) (lf 120956211920916) (lf 1581217) (lf 1581217)) (lf 67626072694859) (lf 3506479) (lf 810733702887145500))) (node (node (node (lf 9740205152083120300038) (lf 7084369478396991160372) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8929043885775664726162) (lf 7748434245155675324458) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15638257831) (lf 3539321)) (node (node (lf 10805715081) (lf 131948912230472) (lf 10805715081) (lf 10805715081)) (node (lf 137451504287914) (lf 115462009143366) (lf 137451504287914) (lf 137451504287914)) (lf 2007157) (lf 918841538044854318)) (node (node (lf 14698127515) (lf 7231862344203410636812) (lf 14698127515) (lf 14698127515)) (lf 5167947789) (lf 2056431) (lf 138551552344150)) (node (node (lf 1026919682161262724) (lf 6272640672762163413028) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 68725718605901) (lf 3522881) (lf 9298077833243826683932)))) (node (node (node (node (lf 1138823) (lf 100063611633704) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 8560118002699601379364) (lf 31338833158153) (lf 31338833158153)) (lf 193520556802080) (lf 3457359)) (node (node (lf 1140957189) (lf 927840485727911988) (lf 1140957189) (lf 1140957189)) (node (lf 134702591025317) (lf 8117450195821876772914) (lf 134702591025317) (lf 134702591025317)) (lf 15638249700) (lf 107212048089104)) (node (node (lf 10537312403) (lf 81372987424776) (lf 10537312403) (lf 10537312403)) (lf 1728707) (lf 13872528070710259515496) (lf 927848737836482614)) (node (node (lf 990879889489084564) (lf 7453367388276404027404) (lf 990879889489084564) (lf 990879889489084564)) (lf 1728595) (lf 3293443) (lf 79172890591248))) (node (node (node (lf 11074084997) (lf 8053653544) (lf 11074084997) (lf 11074084997)) (node (lf 1360147563759878158) (lf 9002902910864219226148) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 1925315) (lf 3440993)) (node (node (lf 918820095555379338) (lf 864791192066850870) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107986675685277862) (lf 134152767569976) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1024077) (lf 107212853395484)) (node (node (lf 1499287) (lf 9002749773083725561864) (lf 1499287) (lf 1499287)) (lf 1035941177349128326) (lf 16846315707) (lf 927848738507571264)) (node (node (lf 1237135) (lf 91269397528596) (lf 1237135) (lf 1237135)) (lf 1810581) (lf 3473693) (lf 864776894657396764))) (node (node (node (lf 13355835527) (lf 8053850152) (lf 13355835527) (lf 13355835527)) (node (lf 16107700368) (lf 107763280150566) (lf 16107700368) (lf 16107700368)) (lf 16443547813) (lf 3482023)) (node (node (lf 13892706439) (lf 1080969471202164800) (lf 13892706439) (lf 13892706439)) (node (lf 106115288719541) (lf 134155988795496) (lf 106115288719541) (lf 106115288719541)) (lf 16175194345) (lf 119859854393384)) (node (node (lf 1319049) (lf 120955406614536) (lf 1319049) (lf 1319049)) (lf 120410282221707) (lf 139105000128732) (lf 1080976073842098252)) (node (node (lf 417827) (lf 9002893894868871446548) (lf 417827) (lf 417827)) (lf 121510733373595) (lf 3506487) (lf 7527136358968959959068))) (node (node (node (lf 79174032212100) (lf 837768494790950964) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339638579237) (lf 9002839863767970807850) (lf 31339638579237) (lf 31339638579237)) (lf 16577781927) (lf 3416479)) (node (node (lf 12013707411) (lf 1135026961187029064) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 127556905664586) (lf 1581121) (lf 1581121)) (lf 16980549875) (lf 107214061633582)) (node (node (lf 14698111115) (lf 8560027917512914272268) (lf 14698111115) (lf 14698111115)) (lf 121509793849485) (lf 8658067569) (lf 1135026965952036954)) (node (node (lf 88859811084653856798556166) (lf 91270471270436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53332555702301) (lf 3227973) (lf 819754091852234792)))) (node (node (node (node (lf 1597579) (lf 102262634922024) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 120957285662756) (lf 1400875) (lf 1400875)) (lf 876647) (lf 3277139)) (node (node (lf 5167620109) (lf 98962489655348) (lf 5167620109) (lf 5167620109)) (node (lf 9002839869819446395028) (lf 134152364916786) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 876619) (lf 107212048367632)) (node (node (lf 1286293) (lf 8117233999950018412552) (lf 1286293) (lf 1286293)) (lf 11953832472922519257092) (lf 13872528070710259417144) (lf 1080971125167358006)) (node (node (lf 270363) (lf 8560181039900245147660) (lf 270363) (lf 270363)) (lf 12470512453668770955282) (lf 3293449) (lf 810727104206766096))) (node (node (node (lf 13221601413) (lf 1080976068271767592) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 120957285662756) (lf 16040452267) (lf 16040452267)) (lf 860261) (lf 3539297)) (node (node (lf 1140973579) (lf 1135007169977581622) (lf 1140973579) (lf 1140973579)) (node (lf 1515577) (lf 120959433146436) (lf 1515577) (lf 1515577)) (lf 7584210991) (lf 107212853674012)) (node (node (lf 12416376981) (lf 8560036922513145774088) (lf 12416376981) (lf 12416376981)) (lf 57729259986953) (lf 9298289549712696230074) (lf 1080971125838446656)) (node (node (lf 6509830173) (lf 7305712375291212873748) (lf 6509830173) (lf 6509830173)) (lf 16443285653) (lf 3178789) (lf 85768349745180))) (node (node (node (lf 7305658333200028598407) (lf 138546787581992) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 63225610018867) (lf 134151559610406) (lf 63225610018867) (lf 63225610018867)) (lf 7449944167) (lf 3309941)) (node (node (lf 1224988445433233416) (lf 112156629106760) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105565532897460) (lf 8117477227315245695044) (lf 105565532897460) (lf 105565532897460)) (lf 7852679219) (lf 10939727912)) (node (node (lf 1269787) (lf 107761266884616) (lf 1269787) (lf 1269787)) (lf 8634058123378647646346) (lf 1056879) (lf 113262784675918)) (node (node (lf 1466531) (lf 9002902902068126203924) (lf 1466531) (lf 1466531)) (lf 990912328639266970) (lf 3440955) (lf 1080949679992668188))) (node (node (node (lf 5033517067) (lf 864790092555223092) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412517) (lf 134151828045866) (lf 64324987412517) (lf 64324987412517)) (lf 66527500754985) (lf 3441023)) (node (node (lf 14161240211) (lf 131949449314376) (lf 14161240211) (lf 14161240211)) (node (lf 1441222253865271328) (lf 134155183489116) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 139104664461493) (lf 107214463893556)) (node (node (lf 51129237020685) (lf 8560036924712169029644) (lf 51129237020685) (lf 51129237020685)) (lf 112713499443340) (lf 8658034785) (lf 131954482544752)) (node (node (lf 127005338427527) (lf 7453250307880231714852) (lf 127005338427527) (lf 127005338427527)) (lf 14832853197) (lf 3375433) (lf 98961818288168))))) (node (node (node (node (node (lf 155659) (lf 1135006070465789992) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 97867541135396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139103053766813) (lf 3244363)) (node (node (lf 11476787339) (lf 1135006070465953844) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 9002956957358282653738) (lf 64324987297813) (lf 64324987297813)) (lf 66528037642281) (lf 878300893047848976)) (node (node (lf 1243022086335799314) (lf 131949449314400) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 565315) (lf 8121147447) (lf 107214464090164)) (node (node (lf 121506572230805) (lf 9002839847275296391180) (lf 121506572230805) (lf 121506572230805)) (lf 1504262753983479822) (lf 17249050865) (lf 702640711539064848))) (node (node (node (lf 2483101701) (lf 1080969471201902632) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578863022218) (lf 107763145932836) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1876163) (lf 3359067)) (node (node (lf 86321394720901) (lf 98964100350004) (lf 86321394720901) (lf 86321394720901)) (node (lf 11437512781245968597014) (lf 127555697705016) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 16846250155) (lf 878301993364799516)) (node (node (lf 12147990677) (lf 6567779555349635563528) (lf 12147990677) (lf 12147990677)) (lf 1026932878448541828) (lf 8255266907) (lf 927848738104918074)) (node (node (lf 188431) (lf 127552744914956) (lf 188431) (lf 188431)) (lf 1728709) (lf 3490065) (lf 864770299735310352))) (node (node (node (lf 4764852231) (lf 1135020364117164072) (lf 4764852231) (lf 4764852231)) (node (lf 16174817455) (lf 93469628776486) (lf 16174817455) (lf 16174817455)) (lf 827429) (lf 3211625)) (node (node (lf 9731956875) (lf 918839882200711232) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023607) (lf 1654858) (lf 66524816023607) (lf 66524816023607)) (lf 16175194319) (lf 98960543219752)) (node (node (lf 10805747849) (lf 97865662087176) (lf 10805747849) (lf 10805747849)) (lf 1477237857281671176) (lf 14020102025499227619420) (lf 119859854393416)) (node (node (lf 10805813393) (lf 8117396136133673811988) (lf 10805813393) (lf 10805813393)) (lf 1540295949585793046) (lf 3162407) (lf 7527082315773431414812))) (node (node (node (lf 40134926016521) (lf 9297969756748374245422) (lf 40134926016521) (lf 40134926016521)) (node (lf 133603213615283) (lf 97867943788586) (lf 133603213615283) (lf 133603213615283)) (lf 16040927463) (lf 3449251)) (node (node (lf 9731956873) (lf 1080977167783411784) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109995) (lf 111063962566726) (lf 138001260109995) (lf 138001260109995)) (lf 16577880243) (lf 878304193596047406)) (node (node (lf 10537361555) (lf 134149546344456) (lf 10537361555) (lf 10537361555)) (lf 51132458688525) (lf 2105591) (lf 13087014998)) (node (node (lf 98967120789636) (lf 8560280123490093989908) (lf 98967120789636) (lf 98967120789636)) (lf 53332555817037) (lf 3440961) (lf 918820092333621276)))) (node (node (node (node (lf 1138821) (lf 100061329932328) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 8560090981101837107236) (lf 31338833174537) (lf 31338833174537)) (lf 139103053652125) (lf 3359055)) (node (node (lf 13624500363) (lf 918833286473154612) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573477) (lf 1458226) (lf 134702322573477) (lf 134702322573477)) (lf 131957033582820) (lf 107212047974416)) (node (node (lf 10537312403) (lf 76974940848136) (lf 10537312403) (lf 10537312403)) (lf 1614019) (lf 16577781943) (lf 1135014320561684532)) (node (node (lf 121506572181645) (lf 120955675049996) (lf 121506572181645) (lf 121506572181645)) (lf 130855776895118) (lf 3162371) (lf 864770297587630096))) (node (node (node (lf 4630683653) (lf 113254932742184) (lf 4630683653) (lf 4630683653)) (node (lf 303117) (lf 108862657576996) (lf 303117) (lf 303117)) (lf 1892547) (lf 3318163)) (node (node (lf 702640716170477700) (lf 1135006070466347060) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669479) (lf 8560181064089500958776) (lf 135802102669479) (lf 135802102669479)) (lf 925797) (lf 918820090991108124)) (node (node (lf 5838921751) (lf 7305649318299359805448) (lf 5838921751) (lf 5838921751)) (lf 98531217785703672605851654) (lf 16980599003) (lf 1135014320964337722)) (node (node (lf 1319055) (lf 90169885884436) (lf 1319055) (lf 1319055)) (lf 16443400341) (lf 3293461) (lf 1134986279256653840))) (node (node (node (lf 11208302727) (lf 119854821228584) (lf 11208302727) (lf 11208302727)) (node (lf 16107700398) (lf 101166210285606) (lf 16107700398) (lf 16107700398)) (lf 16443580645) (lf 3375473)) (node (node (lf 11745222795) (lf 1135012667535720512) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119913) (lf 1900648) (lf 66524279119913) (lf 66524279119913)) (lf 16040714415) (lf 112163272884264)) (node (node (lf 1220745) (lf 8560117987306438590472) (lf 1220745) (lf 1220745)) (lf 50032947060747) (lf 140754468946164) (lf 138551552344136)) (node (node (lf 303139) (lf 7305793440084505690132) (lf 303139) (lf 303139)) (lf 12765696388745191374874) (lf 3162419) (lf 9297969746852769595420))) (node (node (node (lf 9740205152083120300036) (lf 819754093060210740) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8929061900174174208146) (lf 8117369126630537445418) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 16040911047) (lf 3187075)) (node (node (lf 720655664502898824) (lf 138546787303496) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 137451504287898) (lf 127556637229126) (lf 137451504287898) (lf 137451504287898)) (lf 68727597867061) (lf 107214061355054)) (node (node (lf 12550627475) (lf 7305649320498383061004) (lf 12550627475) (lf 12550627475)) (lf 6241755149) (lf 2023663) (lf 119859854442586)) (node (node (lf 1026919682161262724) (lf 6789149506826970382372) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 51133398229021) (lf 3547567) (lf 1080949680529866780)))) (node (node (node (node (lf 1204359) (lf 1135007169977434152) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 108862657576996) (lf 57728185999397) (lf 57728185999397)) (lf 1585337444088905760) (lf 3490127)) (node (node (lf 1946296333) (lf 8855364995867386429492) (lf 1946296333) (lf 1946296333)) (node (lf 134702322458773) (lf 9002893911361545863218) (lf 134702322458773) (lf 134702322458773)) (lf 16108036326) (lf 981891930814890000)) (node (node (lf 12147925139) (lf 7231790284410349322248) (lf 12147925139) (lf 12147925139)) (lf 1613893) (lf 113643749955258445950943288) (lf 107214598225974)) (node (node (lf 990879889489084556) (lf 107761535320076) (lf 990879889489084556) (lf 990879889489084556)) (lf 63228026216531) (lf 3318163) (lf 1134986279256391696))) (node (node (node (lf 13221568645) (lf 138546787188776) (lf 13221568645) (lf 13221568645)) (node (lf 1360147563759845390) (lf 111061680865316) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 1990851) (lf 3473761)) (node (node (lf 918820095354028164) (lf 918834384642572342) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1107986675685277846) (lf 108864805060676) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 13429788193594113032268) (lf 981891931620196380)) (node (node (lf 12282159251) (lf 6789149491433807593480) (lf 12282159251) (lf 12282159251)) (lf 126457193447558) (lf 16846250203) (lf 107215269314624)) (node (node (lf 87971266216078) (lf 8117315071340380995604) (lf 87971266216078) (lf 87971266216078)) (lf 2007237) (lf 3490077) (lf 85766739132444))) (node (node (node (lf 11208417415) (lf 138546787385384) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 1359910) (lf 1466419) (lf 1466419)) (lf 15369543845) (lf 3506545)) (node (node (lf 13892968591) (lf 1080969471739166784) (lf 13892968591) (lf 13892968591)) (node (lf 12416639157) (lf 7453376426261984362564) (lf 12416639157) (lf 12416639157)) (lf 17248952553) (lf 10939531304)) (node (node (lf 1515681) (lf 127552476479496) (lf 1515681) (lf 1515681)) (lf 8634058124478226456770) (lf 140754468896988) (lf 112163273244748)) (node (node (lf 1351843) (lf 7453376399873705295892) (lf 1351843) (lf 1351843)) (lf 120410684874907) (lf 3326265) (lf 918820090991411228))) (node (node (node (lf 1138699) (lf 9297996781644673400884) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 107763548586026) (lf 31339638579221) (lf 31339638579221)) (lf 15503777959) (lf 3359103)) (node (node (lf 12013723795) (lf 131948912312392) (lf 12013723795) (lf 12013723795)) (node (lf 175930450911288) (lf 120960372670546) (lf 175930450911288) (lf 175930450911288)) (lf 139104664576181) (lf 1135014320159031342)) (node (node (lf 14698373275) (lf 6272640659568023879692) (lf 14698373275) (lf 14698373275)) (lf 121509793800333) (lf 8658067553) (lf 131954482479200)) (node (node (lf 88859811120682653817520134) (lf 8560036937906308562980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 68725987057693) (lf 3293509) (lf 864790088797028392)))) (node (node (node (node (lf 1597587) (lf 105557948629032) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 127554355527716) (lf 3959808043) (lf 3959808043)) (lf 106994141370981130044981282) (lf 3359063)) (node (node (lf 81000833945388945089052676) (lf 981883681256456244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098977826827436180) (lf 9003056040948131495986) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 876587) (lf 1135014318145765392)) (node (node (lf 12147925125) (lf 8559955857719852957704) (lf 12147925125) (lf 12147925125)) (lf 97926681079912863791333380) (lf 13872528070710125199416) (lf 107214598504502)) (node (node (lf 270359) (lf 111060070252556) (lf 270359) (lf 270359)) (lf 16309248211) (lf 3326221) (lf 8855247882485865283600))) (node (node (node (lf 11074183301) (lf 112158239719464) (lf 11074183301) (lf 11074183301)) (node (lf 11745419407) (lf 127554355527716) (lf 11745419407) (lf 11745419407)) (lf 7047258181) (lf 3162467)) (node (node (lf 1140973575) (lf 918834387595395126) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558581) (lf 127556503011396) (lf 35737953558581) (lf 35737953558581)) (lf 7449960495) (lf 1135014318951071772)) (node (node (lf 1237141) (lf 6789167505832317108232) (lf 1237141) (lf 1237141)) (lf 57729259970569) (lf 2072701) (lf 107215269593152)) (node (node (lf 4362346513) (lf 97866467393556) (lf 4362346513) (lf 4362346513)) (lf 1098999269451923604) (lf 3227941) (lf 1080949679992406044))) (node (node (node (lf 1122313) (lf 810743595270570030) (lf 1122313) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 107763280150566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7047274567) (lf 3252619)) (node (node (lf 1224996691971784716) (lf 1080976068271767624) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1531963) (lf 120959433146436) (lf 1531963) (lf 1531963)) (lf 7718199347) (lf 13087211560)) (node (node (lf 3959660571) (lf 108860778528776) (lf 3959660571) (lf 3959660571)) (lf 8634058124478159274122) (lf 1007735) (lf 1080977173353726030)) (node (node (lf 1351717) (lf 115458653700116) (lf 1351717) (lf 1351717)) (lf 1126020867820241050) (lf 3506491) (lf 85769960620060))) (node (node (node (lf 9597722763) (lf 918833285130944564) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 107763548586026) (lf 64324987412501) (lf 64324987412501)) (lf 62129454227497) (lf 3473791)) (node (node (lf 14161436819) (lf 1135039055815114824) (lf 14161436819) (lf 14161436819)) (node (lf 12953526433) (lf 134155988795496) (lf 12953526433) (lf 12953526433)) (lf 16980549813) (lf 918841538447507508)) (node (node (lf 10477894764999764770828) (lf 7305676342096147333132) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 120960038027404) (lf 8658034753) (lf 1135039060579942512)) (node (node (lf 819750800901554310) (lf 93469494558756) (lf 819750800901554310) (lf 819750800901554310)) (lf 16980353243) (lf 3424585) (lf 981883680853491752))))) (node (node (node (node (node (lf 286739) (lf 864791188308672552) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 7231925407792333471780) (lf 31338833174565) (lf 31338833174565)) (lf 16980353229) (lf 3260747)) (node (node (lf 13624270987) (lf 7600977391653600460852) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 9003001993354556440618) (lf 101716973740197) (lf 101716973740197)) (lf 62129453998121) (lf 878301992559493136)) (node (node (lf 1243022085866012676) (lf 6051162634893771505672) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 581699) (lf 7986798647) (lf 1080971125033140276)) (node (node (lf 121506572230797) (lf 107761535320076) (lf 121506572230797) (lf 121506572230797)) (lf 1504262753983447054) (lf 17249050817) (lf 7526974222785304559632))) (node (node (node (lf 4630585349) (lf 105561169854504) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 8117450188125295378468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1876131) (lf 3391835)) (node (node (lf 112709673787525) (lf 1135006070466150452) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957927) (lf 134152767569976) (lf 101717107957927) (lf 101717107957927)) (lf 15772246187) (lf 878304192388087836)) (node (node (lf 1237015) (lf 6789140484234552836104) (lf 1237015) (lf 1237015)) (lf 1630279) (lf 8255135803) (lf 107214866743354)) (node (node (lf 1288047087359016974) (lf 134149814779916) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 2007251) (lf 3522833) (lf 79171280240656))) (node (node (node (lf 4765048839) (lf 131948912230440) (lf 4765048839) (lf 4765048839)) (node (lf 16174669969) (lf 93469628776486) (lf 16174669969) (lf 16174669969)) (lf 7852564549) (lf 3309929)) (node (node (lf 9731956871) (lf 105559559307328) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136297) (lf 120959835799626) (lf 66524279136297) (lf 66524279136297)) (lf 16175194287) (lf 107214463729704)) (node (node (lf 12416458901) (lf 9002812823478508863496) (lf 12416458901) (lf 12416458901)) (lf 1663051) (lf 139105067245789) (lf 13087014984)) (node (node (lf 12953329821) (lf 107762072190996) (lf 12953329821) (lf 12953329821)) (lf 1794139) (lf 3359023) (lf 8043591149838238384156))) (node (node (node (lf 79791760605864921497911300) (lf 918829986596061230) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6863008549520194945170) (lf 7453286339975785627690) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16577798375) (lf 3473785)) (node (node (lf 9731940489) (lf 113257751363656) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109979) (lf 7748542346939895201862) (lf 138001260109979) (lf 138001260109979)) (lf 16846315699) (lf 878307492130979886)) (node (node (lf 10537361547) (lf 81373255860236) (lf 10537361547) (lf 10537361547)) (lf 5167996941) (lf 2105583) (lf 131954482479190)) (node (node (lf 125356406513826) (lf 9003001981259928535060) (lf 125356406513826) (lf 125356406513826)) (lf 68725987057755) (lf 3473729) (lf 8855355975473992138780)))) (node (node (node (node (lf 1204357) (lf 100062001020968) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 101166076067876) (lf 57728185999399) (lf 57728185999399)) (lf 1135028616763637916) (lf 3408207)) (node (node (lf 1155085) (lf 918833288083767348) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 120958225186866) (lf 134702322573461) (lf 134702322573461)) (lf 131957033582820) (lf 918841536031588368)) (node (node (lf 12147925139) (lf 6051198663690790535176) (lf 12147925139) (lf 12147925139)) (lf 1630403) (lf 135805928259766) (lf 107214598111286)) (node (node (lf 720662262378037388) (lf 127552744914956) (lf 720662262378037388) (lf 720662262378037388)) (lf 130855776862350) (lf 3219847) (lf 79169669365776))) (node (node (node (lf 4630814725) (lf 6443040808) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 8117459195324550135844) (lf 1433647) (lf 1433647)) (lf 1892515) (lf 3375457)) (node (node (lf 7526974222789667537028) (lf 864791188845625398) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100617327796375) (lf 111063023042616) (lf 100617327796375) (lf 100617327796375)) (lf 1024113) (lf 918841536836894748)) (node (node (lf 1237139) (lf 90169080578056) (lf 1237139) (lf 1237139)) (lf 126457663250626) (lf 16980598971) (lf 918839888039215168)) (node (node (lf 1269911) (lf 8117306064141126238228) (lf 1269911) (lf 1269911)) (lf 1810629) (lf 3326229) (lf 810733698323644444))) (node (node (node (lf 13355786375) (lf 1135026961187029032) (lf 13355786375) (lf 13355786375)) (node (lf 16107552912) (lf 101166210285606) (lf 16107552912) (lf 16107552912)) (lf 15638241477) (lf 3441009)) (node (node (lf 13892706443) (lf 918839883542921280) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023593) (lf 1998964) (lf 66524816023593) (lf 66524816023593)) (lf 1974385) (lf 113262784528424)) (node (node (lf 1515669) (lf 107761266884616) (lf 1515669) (lf 1515669)) (lf 99740291233316286277107722) (lf 1153060609606975708) (lf 927853686511222860)) (node (node (lf 319523) (lf 8117450179329202356244) (lf 319523) (lf 319523)) (lf 12765696388745191309338) (lf 3359031) (lf 7527091322972686172188))) (node (node (node (lf 9731907719) (lf 7527091336166825705524) (lf 9731907719) (lf 9731907719)) (node (lf 8929061901273685835922) (lf 101166478721066) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16040911015) (lf 3219847)) (node (node (lf 3422724115) (lf 119853210615880) (lf 3422724115) (lf 3422724115)) (node (lf 137451504222362) (lf 134153707094086) (lf 137451504222362) (lf 137451504222362)) (lf 13724918087124272316468) (lf 981891932828155950)) (node (node (lf 14698111123) (lf 7453223273088327909388) (lf 14698111123) (lf 14698111123)) (lf 12249052438445024641036) (lf 140754267586798) (lf 1080983770423492698)) (node (node (lf 1368103) (lf 91270471270436) (lf 1368103) (lf 1368103)) (lf 68725718605853) (lf 3178821) (lf 95662343831592)))) (node (node (node (node (lf 1597575) (lf 102259413696552) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1343524) (lf 57727112224777) (lf 57727112224777)) (lf 1585337444088905760) (lf 3162451)) (node (node (lf 42333143965709) (lf 927840487338524724) (lf 42333143965709) (lf 42333143965709)) (node (lf 828761849185206420) (lf 9002902918560800620594) (lf 828761849185206420) (lf 828761849185206420)) (lf 16108036324) (lf 107212048171024)) (node (node (lf 10537312389) (lf 7305577260705321746440) (lf 10537312389) (lf 10537312389)) (lf 55530505183301) (lf 13872528070710259515448) (lf 981891933365026870)) (node (node (lf 990878240020267148) (lf 8117450174931155845132) (lf 990878240020267148) (lf 990878240020267148)) (lf 50033618214931) (lf 3350935) (lf 810727102596153360))) (node (node (node (lf 10000375941) (lf 981896874993221672) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 8117477209723059650596) (lf 11745452199) (lf 11745452199)) (lf 8929278100447367282850) (lf 3490145)) (node (node (lf 918820095555379332) (lf 1080963973643829302) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1107986675685179542) (lf 111063828348996) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1957999) (lf 107212853477404)) (node (node (lf 12282159239) (lf 91268592222216) (lf 12282159239) (lf 12282159239)) (lf 57729259987013) (lf 16846250171) (lf 981891934036115520)) (node (node (lf 2214830097) (lf 93468420816916) (lf 2214830097) (lf 2214830097)) (lf 1613973) (lf 3522845) (lf 918820090991149084))) (node (node (node (lf 13355901063) (lf 131949449314344) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 120957419880486) (lf 32439284441139) (lf 32439284441139)) (lf 1099005867796758692) (lf 3539313)) (node (node (lf 1187857) (lf 927853678659469384) (lf 1187857) (lf 1187857)) (node (lf 12953526455) (lf 108864805060676) (lf 12953526455) (lf 12953526455)) (lf 140753663541480) (lf 13087014952)) (node (node (lf 1515657) (lf 134149546344456) (lf 1515657) (lf 1515657)) (lf 8043708269824413548682) (lf 1056891) (lf 1135019269370642508)) (node (node (lf 1368227) (lf 8117459186528457113620) (lf 1368227) (lf 1368227)) (lf 138003407790235) (lf 3359035) (lf 981870486714122268))) (node (node (node (lf 5033271307) (lf 864790089333997620) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864371) (lf 1392682) (lf 64325255864371) (lf 64325255864371)) (lf 1908841) (lf 3383707)) (node (node (lf 14161207443) (lf 8053850184) (lf 14161207443) (lf 14161207443)) (node (lf 1441222253865271328) (lf 127557442535506) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 16443662517) (lf 878301994975412276)) (node (node (lf 8043618171440365453450) (lf 7305658327697637818380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 120960038027460) (lf 8658067521) (lf 13087211616)) (node (node (lf 100617059360903) (lf 93469494558756) (lf 100617059360903) (lf 100617059360903)) (lf 68725718491165) (lf 3342661) (lf 98960878764072)))) (node (node (node (node (lf 7158066364012550996100) (lf 918839882200645672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 134151425392676) (lf 837765199679471754) (lf 837765199679471754)) (lf 1892581) (lf 3424599)) (node (node (lf 86321394720907) (lf 981883682867068980) (lf 86321394720907) (lf 86321394720907)) (node (lf 1098979476296204436) (lf 107764488110136) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16040943819) (lf 107212853018652)) (node (node (lf 1220741) (lf 9002677715489687502856) (lf 1220741) (lf 1220741)) (lf 11953940559313576148996) (lf 2056315) (lf 1135014320695902262)) (node (node (lf 270351) (lf 8117477196528920117260) (lf 270351) (lf 270351)) (lf 14698569875) (lf 3375377) (lf 810727105817378832))) (node (node (node (lf 13221798021) (lf 1135019264605519912) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 134151425392676) (lf 16040452263) (lf 16040452263)) (lf 7047258149) (lf 3260771)) (node (node (lf 3154255887) (lf 918836583665827898) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813353) (lf 134153572876356) (lf 31339772813353) (lf 31339772813353)) (lf 7449731119) (lf 107214061027368)) (node (node (lf 12416376969) (lf 93467615510536) (lf 12416376969) (lf 12416376969)) (lf 1477237857281687620) (lf 8389615733) (lf 1135014321366990912)) (node (node (lf 6509830161) (lf 8560090972305744085012) (lf 6509830161) (lf 6509830161)) (lf 47834326425623) (lf 3260709) (lf 85769960357916))) (node (node (node (lf 22541129293831) (lf 7527082325669036064814) (lf 22541129293831) (lf 22541129293831)) (node (lf 92487031319405306755432466) (lf 8117450189224807006246) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7047274535) (lf 3375481)) (node (node (lf 1224996691971784712) (lf 112158239719496) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1414197357163462682) (lf 127556503011396) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 16577896691) (lf 138551552344104)) (node (node (lf 6107144219) (lf 115457848393736) (lf 6107144219) (lf 6107144219)) (lf 1679437) (lf 974959) (lf 113262784872526)) (node (node (lf 3557105701) (lf 120956211920916) (lf 3557105701) (lf 3557105701)) (lf 1126020867820175514) (lf 3522875) (lf 1134992876326420508))) (node (node (node (lf 10403029131) (lf 98961818452020) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 108863060230186) (lf 31339638464533) (lf 31339638464533)) (lf 66527500738633) (lf 3506559)) (node (node (lf 7748434236364146507923) (lf 138546787582024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559289) (lf 9003002015344788996178) (lf 17248559289) (lf 17248559289)) (lf 1135041812513980596) (lf 927848737702264884)) (node (node (lf 10478164982626875818004) (lf 93467883945996) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 990904631520952460) (lf 8657969249) (lf 138551552344184)) (node (node (lf 1035927981531652258) (lf 7748398213060121411620) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14832853149) (lf 3457353) (lf 98962489376808))))))
set_option maxRecDepth 524288 in
private def p17878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ede0c08bb58b62105233fc0330cfd2ece09b863508312ec6194834296a719dc0394b4d8c6e19525a2c60d0b3d2cd62438b4a8b4f037c2d384d08b6704dc2d943cd8a420f32581c6590c6117d62fa85928cff1144583467d8c7a18ba33dc16b113d19e60df80991606105233bc049009606d2339c0090b2519c65a981808cdf092425788a88caf2c0c58045a78b4e195a336c4c5071d1996051801e8cbb131426b46538066182231cc57507ea10522efc2e10bbe18ea0c4c037031118b65a38b448c530c145a641cd839a19ba2f6c02d166917560ec85d483eb073c0fa41f3839e07ca0f1c1cd03c5097e0e9825e863b0c1418e4399805a0c6a185c30b07310cb6183832c834f17b40d345eb8bda17aa2efc5ed0bbd169e2f685a68b6b18e42da46158c721852300c6390c51169631c85a48bc318e430045c38bc2170a2cec5e10b39002631680088ca3194c32846138ca6184a2ffc6530bfd187e332861e8bfb19942fe46598ce619c2313c6730c4d182e339860a8bb319cc2ec463d8cee18f2312c6770c49187633b861c8c1b19dc30645d78cee175a2e7c6770b9d192e32586588c57197431546058cba18122dcc66d0b711636336858c8c2f19b430b45618cfa158233ac6790ac1190633f85608c7f19ec2b0463d8cea158220ec63f083916e631e841c8b27190420e41a78b72069a004c593001116362c68008869f0c241a7439b86160e6a5d2c1d917492e6e0e08b9a96ff15ac5bf4b5f85b22dc20f2c1d503c92c060df841689d3160c58040d181a22d7a1abc31106ad03f627480fc96930c445a44b2b860a2caa58dc1d516352b661888ad896430c345904a91880a2a42586c03d1619079e0ea81e6843f076410f422383b2088a110c1d904410c96186832486bb0c441ae435586220d52101c1d7040507fe0eb81fe840b075c102422583b20892133c1db04cd09ae0ed826a87430c4c1d041fd83ae07f219ac30f066909be0ed826e84d3076c134426d83b609b2113c1d9044d0cce1878332865f0c3c1974331861e0cc21acc31106b10d6e188835a900f13144034273862209ca4cfc1d9133d0a56229829483d707540f5419983b606625abc0ef04ba2d5c0844baf805a0c7a5d6c0f117112eae21584fe8c4718e431145d18cca17425d4c169031d2e9e0778b88974b08e40428222974716b432d4ba182e62c72066c0d1019a007a18fc305063d2e7e008842503d12e76216801704012e6e2c184148a9f14b4202854e973305cc06281b48b6f06ec31d817f0bda16da5cbc1c1167d2e560e48158972714bc1754b9188d6124a5c7c4c3098210da5c6c13305612e2e31986638cca198a5b1c45516c52e26182802d020e2d9418f4b3f8b06105459f82f8970f00dc58c4b85835206bc0ac4b8396f62e060e181af03252dfe2b3855096fb11cc237856e84bb074c12e4b7b838605625bcc52f05d92dde2c383008c8f01a42cdc6470c5a166a5bac133056d2dce187846906652dc60e5830096df02fc11a4b6d8a5e0bba5b5c1690329267e253808d0449265e2b884ed0a89264e4c9899f06c2265a4cfc3631327267c1b4899283db07540f645f58c5a17d20f5c455007e07aa5b4c45309fd16b631685ac96cf1354269856e83cb00e40f241ed807207b25b2c5f70b5f17842d74b63807e07a25b0c429085614ea409c47510252d7e2b581fb04812d762c3855096b712ec05f823296b315d40e082f896ab15dc17b44178afe105a14ac1d5052a2d525abc5a90b9b19b42e64b55807a07aa07ec0fd074116662cc85f0969b009c18e4a6983a2074c534435782d6059c1ab45e38bc6171e33b85c68b6318c4294c6730b6102de2958529086d02ce059800d016d08060eb820095b3020c1ac481383ae204a4cec99d169a2b624cec36106d626725a9c1a301b92d4629684050aa12d3e0af83ce969b0d9c1b08994969712ec268455581aa15525a4c08306b52d1e1b4836d13292d164d1836b15b92d0e0e08b419602105c59fc5e90c6f18e431b4b3d88a22cee01c81e89673149c0b182de966f14dc260856e833313a407e826a832f065c0d48198966b09f407781088cdf10fc0f145998cde1662599c52f0add2cc62c2854a965f00c407380b086430c141904189815a060c0c481b48c9319743244b2d884e10841114139828a04e40da4b2b888e00b41904b2981e20422593c30b09b203c41cd4b2582122c8e2df85ab8c9616aa590c03b06492c7e28d85cf0cee197a58ec52d07b92c6e22881e6963302040564b178622129c04683588bab020411b82228b8b17542e24555899a0e322a9c5530ac6155258ac057003d2c4e09982d502b117e631685f8962308dc12746438ac2134433a86770c99180e33686028c37114c58345d58cda190a2cbc5970ba916462c8861a8c8b11540f4458f8b1e1912587c021004e261a586c1d505220792585c45103d118260ea81e48b2b165430441e983aa07a2584c66d0b892c1e0ea81ec960b140c1e24b0381c2168e31a81378ca6168a09ac137026a007a553c131025e007a548c52d116705ac1ee481380b2080a403c351071909de13b82cb057a0b24409427784ee22cc15f882684ef0b04166880684e7059c0b5835a80ab015413b8a1f04e62a4213bc2770502281202aca0f151209ec553405180a201540da431b860a0c6a580c1c105ed) (ReplayFast.packedGroup 6 0x142409682a4989f0fd40c04c478ba2176a2b0c6510ac1311609a801f04c60ad2620c1bb02be0fa45db44978376125a61cc5030a2d2b6e4c9836706d62b6a07bc0fb01ee06d2461c5230a42230a619c2d902b130ae0b481b4983705a4177466f844613243374c0d899a03541c742a3825a0a8a447c271111e01525e2c1c117892fc629381630bae0b825f4c16916f117760d88ba505dd125e0ae852707d20b842ee8180892b125420f84969793025c5e44be181822f260db8bb38c722dae2d180dc9687044408f801e967f06fc581cbb301bd22b601880ac9153068417048a58c2618d244fc2571671223e079826690f71054581854490e70c4c18883da90e305a40c94665881206bc098812f17b2302c33242a38a120a8a0b9c35302e60f7a308cc0d0c21218e0b781b490070f7c0d8838c8bbb16d42ee47cb8082117c33945f1806e02b22c7c58f0be11c264a98a570412286a337c4a70719153e2948180846308c433781c50e1221ec43180a901ce223c43888a5113e22a42c2880303ca1f2c2a7858312c231145a14863846219bc0e2889f1152091c43187cb16d6065443981671831227e384887b114a07042678be117891f2e3e58871915a2294384887b0f3f070460d4709846219bc12488a90f3e02a438447cb881619be3e5866f111e229411881bb186621ec1248870912f114c0f3466f8f9608c433788a50376225c43d8b3f07c60fa444f852d1872154c05380a101ce13e45838951142e08a453b8bc9046e200c1048a549793088c10f84a717e1225e3e582310cde22940dd85870492090c454880310c615fc3cf80e703ca254450b82171696195431b8c408f3f08c4121898b045a08ac50b8a770e1718240f3800d165919be45687cb0cde06ec452466f8f96311c118863b0bd62fa4337887a8e1312c444746718c3e18ca118c8a5046221ec2c1879f077706fc5e44231912e19c411888a5038e161c5658c4f0ce21c240b483bb014608c40f2889718a2285a384c671038e225c0c987090e1619c461583bb0156028c55381e5142e062411c822914ed31461148b5d14ee31362958224985708c42c38671038e225c1dd808f114a1e7c4318c2b189a313e447854f87ca153c44f4c4d8776218c44b82310ce2028c5ae852b0a5e088c6098872912f0eec047879f0ce208c445283e3081a3134615888f112e21ea1ddc3bb13152f6e2c2855087771e7c04c888f0ce22f6c43d8c4d032e0eec1184c4d914a1e7c0df83e3167d2f6e5ed8c250ce1306610f8c13843a29da5edc79f0ce208c445283e3081a223c04c8c2b112f218c1228871896222a2118c8ad046221ec3cf81bd18362292118c231114919ee4b1892f041624e2118c231011e22b43cf81bf0aea19ec454824510c602fc5ed467b895e22b2118c8ad114a19c40e3879f037e15d433d84150c5e171c25788a90b1209141808863100602fc61582d710e207c411582308ce31e7c3e581b70ce222b444b88a90b0a306443d8c131149312e4cf83769827304c59f4c19914a19c44568c4b016630642b5840716b9306633888ad112e22a42c2879f0f9602546098c18912f1e7c3e58095099e313443d82510b02262c0598897114931364528671115a161c3cf87cb18262f02625c7cb0f3e312604a898a8ce31e7c3e58095036e19c443d84af1152091443180bf01ba04dc31a8c478c722292622c21314750eee2a983bb0701310e31386309883304c20a4c3f85f2060461bc5b50bd1225e3cf81b7179a2cfc06083e9186e225a61ec0c101b930ee20383809873262c59f83e302f6154c1c083bb139119c63cf81b717d217a42da85a5182e0374338886301820fdc1f78897111e30de5eb889e986b170c18f4c3387e62cfa618c451092530be0b28167003d0abe0da82af048130b6313860e8b4f121c03285a6985706fc05f80dd0b3e04dc2e38635082a156c2ba8233115a086c10e8873185305a45b64c2782ca044c0c94c258236065a611c5650ad215422a7c16b15220eb62a783ad0325308629785509837160c60d4c1f86920e1625f838489cb13942b74c1d897e08ca60dcbc716b119ee1f183e70cf606525a2cb4501b930660db824510c6200c05f80dd0b3e04dc2e386350c721054456855b04662dbc10d821d03e221cc438852f16da0bac0d48b77055615ba60bc0bf01b930562ba841498270f8c1f485510a5a227a608c5ff0c69303e08b810d003d303630f83c497bf05ac5ef4c0b8156048c0c84b5b812a2d6a604c1b11639170e2e185f696b702fc10e80dd16b6301e2e3859e980b06cc0ac4c038a4e0d241e74c01826a0ada5ffc0c3070d2ff61fa8bc097f706e41fa8b3e97f314e41f04bc1837602545808bc10c6a068c09b80dc97ef0ca45fac509025a0f125f9c13305692f3617c8bcd01b92fc60ba83de92ff08b44bf45b3830216cc06e4bef89e6152a5f6c04d04012fae26384d697d315dc17c4be788ea0cd25f2c1b101d92f8e29083ce97c317a431b887b038222a42c0841897bf0d441ef4bc183762f025eec0c117b72ecc06e4bd98386046c0c84bd786a215525eac35117a705d429c83de97a306ec20a4bcf8372160417c4bcd8b4a17a25e5c1c10b062f2617c8bc78bd218dc20c4bc58b060be25e1c4f90a952f0658085b103012efe2268492977b19442684bbb82ba06025dcc0830169)) (q (ReplayFast.packedGroup 6 0x6ec28b439d873a0d441ec4d278812065a159c1d703b60aca692c4a10cad145e1fa84ed0a2e1052670c4cb19c133e6008801b016915660968cf8857b0af45e3451d94620ce451445198a3a156428c4cd1813633422aec16b0321145e31986310cc6196428b855d132d34860dd8d209a47026c6204d21882618c404d8529195d347e0428222985b300c6168c1e870f030c09683290a120e1a555cab115560cdc5544d1d81e22c9268dc40d0aa134662bd84189a2f0cec4d24a4395060cf453e49bf87e6025c4d149ab8c2226ac19d890e8b6316c468949bd825a0f0a2dbc5b7082926c62bd88568c2326fc4d88611148524ce4de8a3f135a09f4505490f921e24ca506c90d134a0cf44ca461184fa0a1450643878c220e1a68ac3f50b21344e0dd8bba960b0ca458246618cb21982688c57f083126ee2bf8410936326fc4d849ab937626aa2e8c5d10549343e0d2838694430cf419d8a2098db00bc19040678086019c6364ce581f206d266bc0cb00fe020c6728d0307152c7e213842519ad28ce01781e2941315ec0df84190b4603624a3cb1f18a1247e2e782a4921f0774487891f04f2251a27dc56b0ace13ea4d5ca33135609f45044d0d8af633d2685c4af09622382684c0590401171625784b1107d07ce22f81f30b8a122a683c4ed11f524ce48789329a0b0bdc640851a9a07015c19a4d018ae213b428b4c9b8016326a5e3c1c1178d3046608841899ff008c4954cfd838233d267dc1bb19e933e619483c499ef101c20580b2978f160c2cdcbc709d1019e2cd80668cfb149c33e40f781ee0e8267acca5083128de282851a944728dc5138363144528de1b08369146d0a26144818e8b331664314496f971610624b5c37315b118fe31f851a86cf25bc511836712d525be1b5836112dd33ce04080b099e30bbc60d8171016933be41d84b310b133b64cf837a84bf136c077825e8b1f163c18e425d81de097266ac0130445073601581cc989f06ec627466583561992563c1bb158d32be1f48cd4887f10fc6574ceb81ce22b25d7c43d175d30ce0e58c32983f030c60f4c0382c6300a605c40918152f0e2038bc28c7306ec31c4bdf88062f7a674c033161519b6065866c96bf161c5af4a6188ba117c5304aed80760dc45dc4ad7889a2e4254ec46508ce15ba488c46b12212a6e2278c62952f10544528386891b10b4212848c93d306bc0d5819093b7127c1ae495b80a606d24acc95912b62bb419d8ade92b733a44ad495993b633a44ac49db95da2b5a4dec9bd04f20a1454d49bd93c609ec4de49bb937609ec13c89da937726ec1428a96937f27a454e8285137d27a613d827913d12bb619e833915d933a64b1833712b9339e272826c99cb032c0da4ac787d2105255dcabb06d20d845634abb95760d8c55b4ce393be28ec1428afa99c3132421b4c3f8376160c61f4cdf818212e41c34cdd810208925ccc5670ad6152a431c1c91732218c62b4cdb838e0c0266cc4b91931335e553815899ab057c669c1bb030133460dc8bba999f15ec61c4ccd8bd613a2665c02b050a329a12ec4db04b92ebe19b8bae98fb03c463e4cc9851609aa5c4c0ef04f22e22663c4e309fd2c960158b2503c53316229829303cd330e2298293160d33062bd8c40996300c40268cb0997f020411b821e800f126c0034cbd8032003c0564cbb88a632d265cc2a705b532de2048190996b00cc0f44cb3806232c60738072995f085c0f14cad802a080a325c64b03c52d062f98b3f8c9212d232bc0810445181e0df86568b2b00e4591403d807a07a20f9c45f008208440f945918382160c5a0439b86f6103a1b2c0c1167d001e1e4830906ca181c2ca85910b26001c1cd4cab807a1822147c4e301e60a3c1364ca98a2618fe331863e994f13645d18b28994b2e2c28d4045808a1632651c88d0f8a0fa44454ca188620e82642cc850bed327e04684a706b93276271826c9937004c05641ed88a607b2083c10717472e8c2784c1d818630725dec4fd0a9503f607e83bc85f72ef417d4c998afe2c0464bcb4d09a12ef65de85e681fb0c4c07e4c95850a078a63ac53902ea0bba5f3c05917cd2cce2c28b328b1f163c2454be583522f92492c22d125d244611b820086cb01dc1b28c74921f244413d827d121d244648882851249324e2188224992315b426b4c8f8a5a0f62646c4290401322e253835a82ab05540a181b4991305ac1f04c878a5e1532642c5af020d13ee27d854c990706e461f4c818bd619aa63fc57d05f531f61e4839a98f7003c00c80b098f3004c0584c77801e006405a4c7587920d3a639c06718e3166c2454c6f88aa2cea636c45d091531ae0f185c3063931a6013831f0b32019a1efc3a307bd17e62fc8592986b00bc61a81e298cf129c0468226839b03bc13c81cc98cb013c19a4c63806a0c92630c44f16412c8e22981e884d3138c13441cd820e2c8c0e64c5f8056041c59181e28c97192c2df44ef89b613ba62ec5a318a5186e019861a979b148c31e4ab3837a2f32272c4e709c9270e4e18ab3050a284262dc5030a250e1606183848c43021c03e837a8c270304310861d0c2618bc1c3855b18a52c560da80f716290f760ba853907b921ee2ba887a98b30314063801e98af01c4037801e85bf148c16f4c558a1a0ae2578c3e506922bc261ec1bf1879314e0df841898a3) (ReplayFast.packedGroup 6 0x29e41148a1a95b70c341888adb06fe1d426c3c583077530e6262838890e705ac4394c07987a301c60e4b39838604640c9417f82ba06ec2bd8ac70c6618bc31886630bae14a459c817f04ea09f461c4d85838e064a6c1c1c3185515760e1855c98cb0b2c5e34aaf9a2a1ed2238c47118c90676282819c87c312241f04a1380e2284a4e9c08b06b924ae49589d286c30d845574a29888a110c21d8a28990f161c6434a95952a269268cc02d0639311e014878d887a117c2c7478b8f1a0b143c54c35889630d2539c0cb1af121ae163886a945706fc68c49d393a628aa4c2c1cb1a110a8e539898484af095c44f8c470545346e0068b0a991b128c1e8835a98d7023425382228bcf02442c645e58a0631aa2eac5871a350e7e21584230925067e272826e82df05bc1cf83da81c308dc64685d481b7036c0cf80e080d715e42f285e70cc61944035851a98870f941a483cf882a310c1e74d818a5e2d7266ac1ff03fa10a466a4a73845629ca4c8c1c7143e18240f281e71b0200344c8842102d208941158a7a9b032c340f2818e969b10342a948a9843e02160428b4c854b22a415244e9859e13a264bc57f192e35c25adc1b716b51cbe398872f003d2a561b58ade93a707744958a9504f2274a67acc2f031d247e01f845588aa0c921c3c4bf070d06762bd8489058e07c451b8cf50cbe067448f4047839e011a325c4490c9613c26bfc3f5037621ea6bec469065d32060ba853905d9145664085149af713146974bf982ea2fe26bcc4c5071935de065838e9aeb08dc45c4c8b807202b25a4c083165d2c9601a8b149443020c0584a0789360d3a338cd110ce20f124dcc033009a01ca4d4c08d191524c602c8930925726a4142827b137114764958a210a3924c623a8332925724c44958337125926a64d4827d140d14de2148421092514c61428b2489c311ac10144df89c2137c2b74181836e02540c0439d8a620e72091cb490a6e129c17741138226048c0664d73864e30326b8c57f18a501b62bc8c530c6618d433186510a2601ae2af84d0800301b4000806a9adf111c2f684db174535b6238856e981f045c08680cd036a059c6074d69890620026b1c35d06f934a625d8d2885f306f417c4d298af234a2684c13302b1332e188830d06ed31ae241851a97ff046c0c94b6980e60124027838e80a70cd4029838c962b013c0394aeb85b2336a30ac40b0aa5172e2b5856309ad166e2bc8d62870b13f42a9410b8afa07042cd4105983a0e1430a85ca8007042c001810494a321541f787ba94272a9c43149fd8892332a146c28d16d1234e2bc88d293eb12fc5ff443f804a10fa45cc4751a1122be1878b149017202c45c88af11a122e616182cf117922be16388b09013202445c82c7059e22ba45cc8b90586232a4f6c8f511e20fa43ed49eb93060dac554497f8af610524bdc13f036925d62c1882692d3295450b820b15992536225802f18d524ee57b8aeb0676257a404c81d10660b144044923924608a44bf492393fa25c2483c9071276248c4f5480b907a207c162880a927708b449d492384562482483c923120d24ee1048974924708ac1168922926b0724076480f9046203c1628852924f07040dd87b28ce725cc104897a808f011c339492192e608444b444fb954e2e52106c20d09f624c4490820f124d13ee27d8215040e24ea27dc4fb1299083649a8219041a084c4fa4935926a27b41088a12926b085c1048a5088df11bc10044fb841624d2278c4d909e113d62b585670a9a13ec27a8b8e9acf359c6b44d358ad634d26b5cd6b0432298e1068a629ad72ac41088a4e9acf35ac6b3892e9ad7083410989f29ad3293c5088209129535965588a4f0422252a33dcd650cf5359e103893894932aa44a5833d1561280e40e8bc7105d240e2448487120527ae5018211042e27aa501ca03041229226b2cd650422085c4f94d65947a08245314a4394862502484c951159a0cf455c4907921208a448349fd845627f24bac22912e9078e22281e2927b24f41148926931f263c1168a1c9a6b159c69a4d639a22120c64b4d29890613425c9c35107152de65c98d2916f135860d581b301d9357e28183c092df15ec4b78cce8a970ff42a54bb782d62f624c9c1bf176d0db64c9836d15b52ede04b83f3176d35766408d009ab7011c0fa4d59824a065a6abc1251a4d0bde16582f6951327045448279141d35560e084189aa715ec2818cf49aa304645bd4d4f8c7a14fc2894d3f84c234fc1764d4d8a0a0b146a44cfd837e343267dc57d19f933962bd8cfa982306e46a44bef8ad6159c5f74195832a0ecc0c7428982d20a2417640f581ea33921f0cc1106850f7e1ef83e08a3314643084d4b81960e2a469c57b0afa234a6a4c57d1a09016e063805a9a8f11b41974b9989f22e6261bc1b905ee30dc0be4b6989c62da26a2c07f00fa06d26a1c03b0159343e28183291a1e0f12250c4a104452d3604481b493772d344dd4d2d954e34b400f4d4184aa2ce269fc1af056934f60058013016934ee0068222989f0fc420a451989d6146233ec67d158d222e1f883e711152ed61fa8bb5189d34e625784b1112134de01c8b189a6b13f42a64d3387c60ef2698c1f118a1229619488a5083134be2328490914b22945ff42f783720bda696c10f02b134ae16585909a5305c411145178ae2))) (q (q (ReplayFast.packedGroup 6 0x3344398840e8e7b33e456d473b85a6098414c460f8aea06ec0af8bb5011e183a39cc5030d6519ce0b48d84857f024c0e580470de61b7415f86730e390afe15f8d308e6f0ddc3a84735861a0c3c07389588197032c1c84733890a190a398cbf90e4d1cbe25c84bb0e5b1d6c6c686f08e53048416c82968e431c84204840b0ead1c8635784070d791c6602386f28e270b5c1798047173a2e322a2c5210aee1512373c09519051aa612380728d33112c51940799b3635c2022c07900891a363bc83eb0ed91a2e00d8cea8c8315d45da46278da20ca4367460f861a0c441bd4599897612e43af8d8d0de501a62cc80688b67118c6ad45a5812a305a144c6df0d8e1b2436e82518582145a082c01b0866088c614409384a2024c39f801d002e006c18680110622155c08282890e5d155e18783111a950416049873f020a1cdc23ec3fd15e10416399873901261cfc02386e707ca0d2460f8c2d0c1e183439086270c5e0e6c3548c29043604121cdcb4f0aae2b1a128c04704a2024c39f80170022007400d839b06061cba1cdc39b0e721a2c0df80470dce0c441898099182e301c2cf821d0c1a1c8460f8d8e84b706fc06e409381261ce412d86a907c60f9c6cb439b815e1cca049c25b0d52024c204847c81271ce42ba80470dce024c04785a507361a2a2d2c25b0d5202a423ec4b30e610e6e05f81bf06db2dac20a425b8e72096c39e85710e6a0c4418981bb07ea105431786370c822f346c8425b808e1b9c1878311096e12fc1c48732815f0c3c1888c38808f02bc02382430e7e096c123804686cf26242d286bc815f011c12180af00360c34008831106061cc405a899c86070c341888289880e0dda057c047048e011c12180af0e7e096e257873a815f011c12182470e7602bc258873084b30ffc43940af861a0c44054840d06fd024e186831106fe0db43984047886a00742128011015e1a341cd85b305421c4c13582450e32011c5838707003610cc00884af04b21c32023c047086a0a8400e826b084a0044583801b0866024c12ccbe9081a0894058892281271a6436c404783be1d7400b82a1085a080c2128011160e10d400e826b05120f8c6c68303061a0c3c188840906ce1d3c3a98751018212e40df857f152e32644b88a61141628d44f9847d012601dc12d82590936011a38cc2450512363435886b9018212e434f86b7037e15fc2d386aa8e2709141508b5f0e52071c21a801d05b204645cf875d052e36540c745b3815e1a341cd85b305120f8c6c6876f0e5a1c4c122871d0e361c6425c86c9090a32623b7cb5f0b651cb6057839b0e5a02bc169868d003610cc66d85650ac62e7c69f822512461d7600d8011081202c22d9c5b30eb91d9e15682028ebb0a241f18d8d048a1d743be87070eea1dec36c81bf09da0b343b3475d895e1d843bc877f19b21b7a396c2450e531ae425786bc8b6716cc35281cb0ce70b5c5bb45b380360c340088311081a26fc058899d05ae1c421cdc0af0d1a19cc122839a8b430c44189872317f21d121cdc289012a05e400d8011015a06dc1f18d8d06220c4c1cd875d018203742d0852903022eec0af872917f21dba1cdc289012a06dc1f18d8d073612bc3b0872d018205742d94699895e1b7a1cdc31306222fe40bc830d06220e6a339c0af0d1a0a241f182450d2205e400d8011015a2e7c6c6831106260254339875d0eea30f42d085291a261ca45fc8caf0edd19ce04a8d8d0ce61b3c34c86d68ce7025400b842d05ae123410186730c0e1ddc242898e8ce7248410b86728d3330f42d18b008d23161c5b842898d2e0a24122869885130a2434081bb07c615fc20a86310a521dcc344831306222fe434a815f07c61a44669477387c6344c348c09b0d1e12bc203869c8d0f06a418042899b1a1a441f18435003a006c00883110626071c3b986870d3615ec28282450d3212e4665862f0c7a147c6528c890d121a540b4852105da1a74135840d137e02c41444ccb8af61042652c3110626147c2938c890d291dce34d81c70ee61a141698b77048a1a7425786988ee71a4c281857b0d060b341228699090a3294208468d815e1dcc122868d002e1094186842d00220c3c039849112b11dce0578773003600446658d9d1b3e065a6d0cda10eee15fc3bd4da18af215ec3ba4d9f8772154a28ecb9f061a0c3c11886dd0e96077c28e4d9d803600441228d9d1997332c0584d9d861a0c441bf836d0eae12bc3a94d9582d209ba4dfc1c716ed1dce057801b002202b44df45a58b4a1de23b3c7750ef625bc3b345a587d21dca06fc5a501bd2bc61888313191d26fe186831106fe0db436686af048a1d4c5cf8095095e1d5c1c286fd03be25c24c4c98907de0fd43b649898d6e0f9c35a40af815e1ce239ac5030e6902be4c48737015e26fc2ba83fd0e7d26fe3458d8d0e6602bc1f181bf137e366c20a49bf8d16365404c8730931336343998d950e620d24345801b00220c440588099131102be6c687331b2a1a2c398801b00220c44578873710e61aa405789be9b2b0c441868d9506ed366e31a81371879366609283bc9b2f21cc39b4d958812006c1868011062202b41bd4379815a0de266cc48519b1364e09b86351ae136362668d8c9b231c842908d8f97f21cda309c3290c262fda6c6c30f062203541c84d8b861e0c4426283909b13) (ReplayFast.packedGroup 6 0xb7c0b187030d461be437082510cf9058e2bd850305861ad435386a102c6149c10e82e10bb219d425b84bf01961ac216fc11b08161cd40cb42c38af606ec161817f0dde0be42ab875882ff0fa40bf42c383761b9417c85570e49089e21a801d08662de45bb82d704d504162bd847d061a1d1408286ab1a4631043a0808f1875041612c86fb003610cc18683130236102c1de84eb0586011c08286e90e46089c60942c383820b2c4b742a38c5e1834319861f05bd09662bd847d061a0c4c27e825916be048469a8093077a07046aa83e3080e18cc317861f0c1a032c15182c31a421ac4355834905bf2c1419481a507050b0e065857b0392140c3a287590652156438b8b1300ba0f8436942a3819615ec0e485030e9e1d0419485590e222c4c02e83e10d99032e1878311019509ee18186fc84b3102c186831309fa36620cdc3110626066c151827b0792096213dca8504f629aa151ca8104f6299a12cca6d04f62a1a0cdc311062627fc4fd83b30792280202ac19b00aa1c343bf8435084a13fc12c82cd0dbd09663b58503061a0c4c3bc874d0af60a8c16f851b0d7a096433442a389121b7a12cc637023634cc2084251861e12ec25f87070cda1bfa0caca7b0452287a02ac25902ae09640ca819b061a0c4402a82510d160dea128c01b061a004418880b5133a1bf43a887550d5e0944388405580aa024c0e58047173a0a265ba8565060109660ca80550126011c0cd8435084a13fc0088b0706ce0b0c15183b3051210940088b0706220c4c5ce851d16ea08342b486c70dae0f6427682588513005c2168205041a0a22161c367084a00445838435003a005c216830f05760b5c0a7820504d6147416189ab0e8e145c35542c38cf61b1a0cac0550126011c0cd8435084a13fc0088b07003a046c1b3819505460b5c135851d05861c1437d86e10d8e067437b42c3884a0044583830f135613b4308890f0d96085c4c842a38126011c21a801d002e10b41878985040a09ac10682c2832b024c21a8425033613fc08d830d06260ef42048157032a0a8a1b3c425085a124a0cac409039610d400e801b0e2609b4597816903290a8e00d8433008e088c1868311165e267437e87550e2213b416082a285871b1c4d586ca85131a7c14486d684b31b4c34f85211afd01562bb819b086a109427f8011160e0074188831305862fe412c826d06ce015415d82f50bd216d41dd83e307f62e5c3a887310d6d0eee1868313029e0ef21b3c70517f61a8a161c435084a066c27f830d06260b0c1f1836702360ef2161cb970eee1c143b6873d059613b42a286611a0109562ba83ba8337066c3a6819b0efe1dac28185130af61b7c0908425085a122424982c30d7a06ec16f82cf008e024c37a81cb04aa155c3b082f9897e229216fc50319c90b0e36f84890ed6140c2bd82c305be146c0498ccd0cd50b0e36f82bb059e0b1c02380930e3e2e74575856516e9095636f8489002e004434e807319fa2c4c163871e8337144c0908425085a15d40cd81c304b2095436886dd0da6140c29083e709260b0c365872d05f218bc20842f98d961b4400b80110c1a18742ab86cf0c4e343c4fa84b90d7e1aa436c42c38d9615d400b8011061e0c4403986831626314c364862f0c76184c31e85eb0d9e12dc17c8391012606cc619425584b2048412a87690ee20f9c3a585750a3e024c5cd862f0c6a183432884d10ef616440e1801700220c3c15d82c30e3a3424039866d0ebe0ca44fa86a90de51346243859909a1147e1798aeb0b1215c44dd877a84ab09642ba8425085a095424484930a3e0aec16782c7008e024c5ce8aeb0aca16245ba871b0dc61c5438b8b4b0976140c29085608a3f0c34187851f02ae256228fc30d061e2aaa16fc30d061e0b64555425584b215d416f82550382011c0498aeb0b121d0c3a286e90e92140c29084bb0e650b7e15d82cf058e011c0498b9d15d615945ba870e84ab1d0c12c857502420c34189874507ce10543198663199e13ac1de840909661d020cdc5130a3e1aac34f86bb0e721acc2ba8121084a0c3421683130912124c2d38047012616845ce82d90c9e195432686630c6e175c62d851b09d60b1c1de86a507c62e3439d897f04aa1a9c0cd82de8b4f12240e082cf1aa5168634f80170022011c04986a1173a0b645a586b9049201cc5cf820c8ae31d2c38c8b350ef5147e18681210626144c28f83bd07ea15d40dd84150c66198c5cf85a1081e183c36985710ee116861868313077a006c219831117f20fec1128cf9124515c63b187450a06122428d82bb053d147e1fa857503761054319866306220c4c27583b110f6147c291852107b216843b187710da6122462d45138a261d943bc87470d6e1ddc39e8571084a10b436b849309121a343ba872f0b4e1a5c396805d0aae1d6c5d885fb0bfe199c6a7472d861a0c3c4ac45a78e5e06dc39685a68d1b1d1c186830f12b21d1c36b8489002e0044187831102ae01cc539875b06522ab416782490125144e3bb8121061a0c4c12c8753077a13ac3a385130c03122436b45138ef215c43b685210eae1dd40e188710e4e1cf418683110a261cdc33486010eda1a34601875b1b1606c459c47578e7a1cbc2418ca88ea710243a884b30ef11cfe2c48cda8e7b140c3b2472d818202fc396473186be05e418883130e7a)) (q (ReplayFast.packedGroup 6 0x3ac00886430ced187630e8229045a25f2321c44f0c9e190c23385f88c9f134c69746438c86135424a46438092039c0088013153615bc321837d0c9b128c1ae46438ade0f5c1be404982ae14dc2278493092a134c26a8011009a012c024801315362a745b8824b048208946c18539115a358a320c52d02ed0d4e26c8c7c80230ebc54d80cb0bf210bc21480e703920df4072801106ba022c0a081b480230d4c008462781160df230ec96d045627e2309c3f507ce1f5a0b6c17102da007a2ffc44f1af600d42ff460f83e20b1c4a3460d835a30121f0c133036904762bd81bf00ca0f82087c10f023a0332300c1c9019206d22ffcd7716d117ee16a8d50833b09840ce45f9889e124a2fac0cd0481132611b8c6a86af06c41ab827309920e3a225c44b1711097613e825c808f17b45b280468a47148c6bf45e9838e2ea22f2cd0b11ba12cc47e45df84ee1fcc11882c50fe9176e02b833288c7118c2dc45d98846123a2e1c37518c1169622385a48b6f0a1c0f245b5803208922d3c00b0401169613e8ba6873300b464283988b4332841ae459987ce1ee22c0c27d1add15c624184870f7d1586595802d190910de34c844b0b8631b20e0c1c10a0610da2acc0e7006231e40394557907e0f9c41b454b802601ca2a2c2cf0f6d14f616687b68a13147444842b5801631e20d5c50913790676169819d1a7e0ad42b181aa8a4f05444bd451f889a331a28ec88b111a0fac44e4519812a2eca0c0c5290301015e02b895a8a2f15fc5e84513812a2aca27dc587177913d6219819089a30d6c2518550880b29941148a04875b071c2c3816b152210141d640d381a6007a25dc4070aa512e604f80a5065112de1ff816b05d9123645c855512610cb62fc832c88fb0f744b58bf888e314841f3863d0c5e3052236c46d1ad910de1658d5d16a900460088a12886b004467a41138022044a219c011185d10b60088c0e884b0044600441b802213ea208c01109e90f360088d2c8797004467043bb8022218a1cec01118ad0e5e0088c5887070044622437980222d0a1b3c0110cc90d260088b8e816f004405b4135802204d2194c011154d007e008801e863f004421b431787c627a2189c3e9187d0c460dd864080ab0b3c02a430f8af21792186c52d0a950c0e16b898485f70fec1ce40cd80220a8c06642f9837616da11acbc50bc608d217bc16b07fe2f62176c1c317fd0b86522822913dd0b7e49f822912510b0e2c284d6857f121456642a383aa076413dca770452285a12cc4010aa106ae0d5830084a31624180422783b60754090829a840b0d444014055890a01520cec5690aca1a1c176419b80222f940528c2e82ff15ec51b4055838212e402a410788362d02082c8f90fb20fbc47740df97ce11c45ba40cb806a01ca057c98b01272b2c0bd89c880d306ec0dc81b70f4901562c082fa808f111c18f401d804e01a200bc3c303420f32008c01100aa11f43b887770e96005c02380930de6072c5af8367003a1a6c16f82270d761cac0dd815f07d2149c10e85df082500760088017008e1bcc05f80550eee06fc0498b5f04621d2c3b486dd057e019406f85d2802f00445e587768023005c0088055015e007434981bf145618d409b80cb02160b2c0bf87008197011c04986ed05ae26fc2d286b2803b02bc008801700aa1b4400e82cf021500760e48435003a011c0498b5f0e26089c13640af8022005c3a187150a0a1b44244819d058e1bb467d8046803710f45d7845d0be9005e3b2801180aa11f4187831100221db400b8303015e1d443ad834915ca0ca43a3401780aa00443ba872f1b4211f43b6850306220c4c3a3848d09062bcc57b83cb0c850046065805500360c340088311020a101c1bc8055002e06fc13d84eb12de0aec4df8d87012504162bd801718a618ec2f58635026e032c02a847d00360044058819b020a30940834105837e025460b81050dd6348c377410780aa066c083857b002e314c31a8137037e1a8c12886ae833715ec00b8c530c6a04dc0df805508fa14f41f1840b02fe066c102872104a3319404c8047182e1a82102c1bf012a34ac60b804719821bba0cdc6fd0e063484351417f8af6314c31d85eb16be2f1404940178af6032c02a847d0d2a005c20584070d02348c34740178196015423e8695020e1a1400b868107d205fc6958689008e024c0e58226802f032c02a81070d0a10940088b07002e10b4632804701260d9c4df82d702ae081433d868282c70aec6674107861a0c4c27e8121077904165e28046819704143a3810500aa11f43b681630a7a0c3418783110626066c128870509fa048469a83bd0196101c3ad875106520d245738ae913aa2b541ca8397005a0c5c08342518596140c35b86011821066e0b181050392015423e8435003a109400d84330022011c0498b5f06ce2c1c11182270e0a1adc3b686f104da1c9c0af8527043a0b842ed866304b209441dc83b30335096616686d684a3180428c4163820a01543a3836705bd041602a857b04b204140b18d550c66198c1288c650d4609ec2758c5b09121b1a13dc30d0626046c20583bc84a315ec6aa863b0bd611f412882f70e0509462bd8d5507d234ac12886e11b1a1bfc151834904f509460e0857b061e094417c86ff0cda166c38341638af60724281805508fa011c0498367044e) (ReplayFast.packedGroup 6 0x844918247003631ac53981c917ca03b42ed842917490086491801b009e091c6358a730661006e56084cf02e2091c01484d70042039c0338acd1676114c0f28b6312b2349406b895116c62ae421e821915422c3400d406782e200a426b82470042349425a84cf02e20084073802909ae091c692837d01ae0772010c09d02e200a426b866d0492091c26780d701d6019c5b180770c3a1284009846f027210ec010896d12ee16744854021887608b4496802113e104e64cd822d146101de2678171048e0924336802909ae02740338b6300ee11bc00984a1124501de2678171048e0924336802909ae02740338b6301d6035c03b8665134a25c42d3890c80ef08b433d828c80cf03ac0f88139062e03ac0f8856b00ce07bc69a807680cf04e406b8067134a265448685f312f1019e06b822b00cd008601082f080cf25045878a83148e08440334139843631ac385837b133a34d409c41f1924603ac63584a106f62674009882b08de19ea075c9590dee1ba2061c02f08be07c204ec171048e00a426b82490dea02745b1892301ca03ac2b68c6b0942030c044897a813b05c412382490cda027437a86e5043631ac1bd899d0273236c09c88d6813b05c4123802909ae130404e41f18416054204ecd350ca60394379892280532b042678171048e092433685850052039c2f1869301ae02745b181dd85be285c114844503b907465418229147902762678171048e092433685850052039c04e85e303a20794586829300370a1c1838ab914ee2b344e48acf14d2006c54641d1899e05c412382490cda161401480e70d26178c04e81d101ae28a450b822903bb169c54141d1860e0b7c0f28b0d05260a1c4a7893f122625544ab81d1128902762f1869301ae02744a881dd16c628f4508843b08ba086400041dd8d26178c06b895103e207722f9c211087907c60218aa1167610e455c8acd043231a20eec69301ae027451e8a1103e2289204ec229088a07742d38a71042602720eec22903ba24f44a182150139178e34986a10bc6285410d895d1586085c04e45e38bc61a8450b45e381ae11144a88acd0b4f009437e459d804a0bc204ec82d0fde2074417809d10690df61be84b594fe08a4516437d86fa08a437d82de86fb0b7c19d8a8285e30844340428d925e28f4010806680530a3401440678876019a146cb63046b08d44c540c396c6030c3704235845a285a061c809006a2dd45f6841f06f900a60b88247049219b42b185850dea00a403bcbe500ee030a0f8c219087907be0f38609083e169a061c37b133a237c43388c511b6238441588d7018612fc09c821b0456087411a88bf03de07c41788907116a0984146887d09da269a18bc999045629fa014c171099e091c12485850dea1be401441d183a2006e24e801a8273219c46288e1013b30742f18b5880532b34014807798d61b92014c43b01ca03ac06b837b133a00a465a842106f626743728223011206d436886d302720c5a014c971144a28d4014831d093601dc2f785f70be6180c2ce8649069e027425a83c702f20fbc2078a3a8dfb085c03343d386ba0f4c1c046f9845a262a37ac6f90dea2564374cb630dd224bc37dc33b14791bd6072869f16c6248c63586f48de71bcc11146f983ba248c37b80e518d61bd434f46f783ba08b437b437d86fa0c9237bc6e91a2e243237ac6f3044610841be8c628de7022433e46f186d22e5a377c37118c11bae508822914dd05c60b88b3d0dd609ea376ca7d04522892375c53702e2091c32b46e9945a08b44cc417182e21b964c5822b14ed1b8e252856e8dc32844116898282e3091c29b8d1f126a091c29b8221044605c468f867c83230ebc0c846df903a2f2c417405780ae0cc236ec8f9179623322efc5df04620b3c43546d9902a20a4162885a8daf0edc14f46d391b623843ea83f50da3236c5cb88c48d9f119c28746cd89be139414e400198e20002253c8d911c221f446288df0382236a141c4a705060a044f1450b8a160ae2365c0890449029e2bc851a8143029c050841a822b045400f46c99a8a02d2363c05706691afe02881fc8d7b20c425788348d77207441a8aaf105d1ae65be82028d6f15bc5be850b04051ad6156856e8d6700e467946a788521a9a358cc0d193d11b623683328d5f1abc4e8891d06722762357c6af067a0cdc48b46af922a0cec4e6450b8a1a142c18f46ab844a10c413744a3894615ba354cbf10c5d1a9e218850e8d4b108466e46a38af215ec47a46119256243c19e86108d43195c2108b3a821f06b40d9810f02b10df61d7837c8d3f2ae4566833715811a765d18108887b009c21e80668d2725443498acc8d37026c04c87848d2f02543e84695827a05240da469386762b02347cb1713391a3603f80ac8037136c00d447388e61d9a09ac203086604d40da468b83621a260d681928d0f062c0c381b4894f0a0c4d6447d8102129c4cf847d06b914c607885308d0b0a1461a44f789ee0a7a32ac655159d1a0e560895106722ae22c7c3291b05054621e858e827f054409f8d448d03010422f8c728cfb05040a981b48cef35140584675886606d2335c0e901c606d2332c445087625ca07fc1b1036603fa330c2c504610a0e13f8283147d183e224802b19291416282860e8cab0a144e4464389ca09aa024cb7508ce124a008c3af0092)))) (q (q (q (ReplayFast.packedGroup 6 0x45401e86f2829301dc350880f00d214640d183108233207441a882f04aa1e3a08ac115007a00a45ba82511212202208ac03d0002133c0598a4906be359418e410f83860a8c37d40f38dfa354201ec4d304a200f408a80f308a22c6c12584930092043c234852310162a82079c119022a00f40a4825109aa134c15e82f1171a2dd40798ce70ad2119c1d983b9166218b425389230d060b8c36342f189a609440a4803d022a046415e83b30c5a16f215ecb851a121834349838f12461b841ce82bc823309440a4803d022a04842698b8516261834349838f12461b841ce880a822b00f400080b3023604542698149167a00f41288b851a121834349838f1ace1a0400d8360822b000415184d309aa052459e803d016609446a883df023204c408a86fe845f177c0c9411585e2337408a83b110e100f60a482a30df608bc2698149007a094437a837b124631ac4cf82390dc2006c5c682e307c11bd611784d304a2000438086f50c1a1a0237ac5f101061bd2380c14904a200045c38d0900362a82117c4d3007a0a8c11783671aa100f659e8451161600f4249800d0a6e1834234838f069108be11785df070108be0a4825109a608bc37fc24b021f043c120422f800213542698b8716260bc411745bd857a1b82114c229136d0f4659f85bc8293052458d8235029209440e1800119362a8400d82150092107c19a86828293134c12884d5035a092c12081490a6e08bc55086ff08a22c2c0248493001a11a454e838f0a460f4440546ff853e0a5c2268bbf009211a454e852305ca33b4405422f967a337414f829705ca08ba37ec0ab01460ca237dc11b06ce056237ccd450be11bde27e8b30845f2a745df41f3849608bc54f8949154a0cf40f946978d2e1e8a29dc2e50a751bd61d983768dc71b8c66e433388da0dec26b865d0666004c4ed46dd8a861b72236c5cb12b2197423646f3899e29244f58d6515622aa45278c4713051ace2bd836483e72a7c22181f2863b2a944a48a9f149a009c3c641f3954a25240f98a4c83330ea41d3829f0331054635980390be9041e18e810702a1177e1d983b1053d0d862ef8b1706c116661fa85988c8f283c4a68a9e8917191c24544f389e613e418f4215842a20743fb82cb1065014e0298d7c8dd3214c41182cb0ffd0d861b08aa88da71e3c04a87b48a77129429d426b81ea09aa128c1cb04a11b460fb824a8313076401b808106520622350c78b0f251a4e23486c6842b085446582cd10ed04560408115053d1a3e54e831e899b026c04c878081ab133406a8240862f1ed43c7882f106a2f8441642218f4e02543ec421f846e19bc125819d04420c5c10f46818482092a324c6490be119be11b8cd48cdb3034127466581ea09ba330c2e302ed195604080b48c93020c1bb4115806e045230ecb7704a5184e66f80c1168917fe04084a1847612822e2c095195d12462348490881f03d413643cb8b8a33ba126c3cb071103de20780f70779092e126824a87a30e041bd83d10c9917ee4658485119117ce46d85911189178e54682791391177e40f8bc71071176e32a8a168b4f169c129424d800209322ecc9a90aa9169e5f5824a8b3b107c5d5453386ee0e3c4e9445388a614ca2b8c7f5178e1ffa2a5c2310a961fdc24288828a9712246b4446f88de240c41d84831079128e1ad849f893e128a29cc3f30fbd114e244845311a914ce22988248a4730341ce451f906a205c41785230f69143e4d48c8118cd139e21585d8898315c43f684890f7912d61e5838e88df20ac46f848511b9114e2438483104d10f63f384850fd101161838044886b0a8c21a442d838610b2023c02d008d09962998264884b17fc008441189c633221efc1330bf50e6e145851e8273139c09c438387d20e6a0f9c21103e50ace159838287a70a8c208439d86be1a3a1bec2d516e90a0e14189c286bb0f4c1bd434986f60d74199c3fb07010cc6006854a862f10a4009820085d70acc21242bd85d60af4437866110f10af618b88bd057a234218bc2cb058222c2175c901111a0b2c467426584ca0baa17ac1b91a9a3524281880c85e310c425286cf0add0b264b08add067a2be2133c0f504cd0b1652a8a170412254210ac2c9059e08c2109c2c5042a28741098954842b085410c8928858b2a9450782171291081e1038a6312a9081e10c820f126d07be0f78a0f13de083c50e41ef83de08541038a58851b15f417a427780522dd2124c3e101160e72123cb9917de0d22105c4290862143c59b4191838a2f940c841f1867624ba082c1050c261f7c1f488f283df29341058aa482db05b433e41dd87ca0fcc3dc419b8546066c0c9417191b623144708d150fa900861f8802082730b9c07cc0f904dd03ae29c83de81af35845ca409d87da0fa446d406790920fb43dd402187ee1eea00dc2770bbd0006010817101ce019c0f28247003600e45918b631172133c484800116c6027456682110432296c5298a4d161a0a1c4d985a5149502765b18955126e255c4a7820f12922c3414389130b4a2512000cb3b08722d8c06b890912a22b340008a5480cf019c13d400188be000203bc7bf0f620b143d940678042038c123801b0102195c3378429065d008601086e48053159464840218042006c1238c6b14e600a4199800b00262cb40f44029883e10a469d81e88043) (ReplayFast.packedGroup 6 0x2e1463b8d3d092a015c01c859503d20f3414c841f0846020466b826f16da03aa02bcd3d18ee177c27b8297053e09bc0cc84fd07ba048c117805712b21792035c0e505b2000424a82bb00d62b32072c0e519560a8c072811f02220e5c1dc83b3027a053c062801f0392000424a89090d9206d40768b7701e6084c3fb40f383ae0a040ba810481db0d7c24a814f00360c741dc814f0579039606281e50546031400f81c90002125407680a1121203945bb85e481cb125407240ed81da0b6c0a180c503920004121866b05fe03cc07cc54b04621fdc42e886d10fe1a8c28240f381f203cc08b893281f312542ed867b04c605da076c01f0002125448440e584261b7a063c0ed065a2b7a062c265054603e40d980c5018e0de40728b9481f324d415180f9051a09940008495029a007c0b68cbb053209241bd899d08de2b320b6c9350546050407c83bb03920a340a68265052e05fc49140f9851a24d403882a300de05b4132814d0cfa0a6c27b80f9052d0a6e65d8cb50532108c07c428d926a01c4304823484ef20bc17a88f681af035c132c15704c903565f3824101aa351a132c26505b2112a035c0ed00d5015624a895900a9099611a844b048603ee38586e4819303ec06440f383fe03cc2ce4263836203d4208422783ee315414640c981160f542d0401f803e089c04f80a9014a046c06481c91642039c58f42278392032400f819100e201bc08d83af054613d20c8c11b03220ebc4f4401f85ca039c17280e5003e247c13180c9076a048414d8c63084e0724113867d01ea0994491426385ca039400f82e518c6109c48f800107da03241da83af076e089c141854b04ee2be200fc2e50646007c03881e88493098c124422782820eea0bfc3e101ea099200fc3b705ca05041d7807100de03241da81c901ca06d40bf8227053603d4313801e82ff00041f68001050605fa172c2e500761914172803b039203240c881af00022bb41d783b7074a12541ed82a3065202840408acd042611bc0338d8885cb07240648d6103230edc0ac40c98322039c0c8807100de032408d81c908690646064811b0392064405482e503b612e41d78b210846038c0b2cd830326059420782d504dd0b9606481910152046c1da83af123e12dc14e89330aa604c456541918192046c0c8428d865e016a07fc059065e351c214822501fd09de13b8361194503260a780c884cb022433041cd87ba267c112853507b1032606483b5000212540f585db02ff152c566417793922b3450b81cd151903b61728bc7073901ae50180ed10a6208c428828d090601aa076c927178e114a064c001092a0b5416c83a502ae050c1d782bb076a2d8c14e817f0cf60a8c0e4824b0cde08fc064860101da03d409c807f00762bb400f83d9016a12a40fd81770646099418f417f800205fa229c821104e114c6a9444b8392112c076439d88a617ea172c2f5073a0b9217ac489090a23d20bfc6df02fe0bd4469897488970324125417f8dbe0bd44938bc708a605fc41342f590a61eec411885109060bd21f6c44f07d910b6300824a87db124421243a18bc6285a1cec48711ed0d861b083ed113905fe20c8d530c662034331817e84e7059c13986a7094503de55f8a8b04fa271a075c0eb01ed0e2e32480b2865b28f454c844b13c10c5e18b83bc84eb09d45054131865a04c21b0c2770f910cb6284851d07ca2282010c0210f820fcc42a40ff848203fc2fa428185022a8a043c087096909e64e58a1b04f22a3a0ebc88f050504d60eb8134838b0c1c196419b838a066a124c1c904910d5e04184d0866721341f48852863b084c3234317832605940b583a082f72704551817b13010bc65af825280ef01dc2b742e78bb20352172c905178e2352140ca1b05022b4215ecaa1159e0a0450b427799460f941f987c6845f0e341c584cb0669032e02680ca840f033c1c7405591b6237446f88c51056015446b41fd8b5e000a0f9c38f06ae1a220cfc9c9159e09f4546418590b6214c1fa87be81a70aa415581850add033e06780d280cf077403340fd81fa0a720c2c1b505ce103a0a8c21712a104c628e88a6825f05ac1ed411783fe1afc09c8b7c822b046c5bd410f83ee04cc2168b7a81e707fc5be852f03fe07f435f8b7d002600543204077894a0b942da819e807b01dc01e89bf040d00f603b811b00ee070c684810f022a006c03b803d01e62dec098858908d9045603b80f3038600f408b8ba9022a267c521822b1419045603b80f3038600f408a411780ee03cc0e18b8516f604c401e82a3045e00e41e68083022b04544ac410f84ee03ce03b811b00ee2e0c079825100ee070c125810f1a122022087c10d022e0614066869481e7043c079825107c627ac2f9410f821e01da079c25100ee070c0c68d0903e60004151801b01e6202c5bd812f007a169c125856702a2083425986d883e7094401e84cf03e501de128807684ef00f452440eb98ea2c5c0ba80ea8083010422f848a80ef01dc103c24b0b0a00f45f54115970a18346bc805680ef094418b8077057a045401e800104ee283410384cc84ef09dc4054221837e14620a4c697172e088203bc31d057a045401e802916ea0c5c178800100ee1a8436c809502910c5e01e802916ea0c7415e88090002162432e86d3062d0c7615e803d040d0bc62c48332857b)) (q (ReplayFast.packedGroup 6 0x21ea087c21903a1037606e85f107660edc04183770165037e65a803c81bb04940f240d9883e0802069c2530496131c12040c7805a04245b2832081773374365818e814b08e41254091812221541f5883881230f942ab400380061fda031c4d90389018627280d2808b32741414017895e216a001c7ff002e2014205804502f2018400185ab0b7e1fe413380c703d60e941da8a410c1e2bfa00bc04502f2018400185ab0b7e1fe400f8789037e099c2098635026e18bc31286330c3e046c11887fb0a060f0c00b81a50ffa0ffc2ae80c7011e07941d280d9014a2902022c23100c209940788179000616a430b804504e60c2a022c7f9003e1e24133806104ca1b143608045025606840d2857b01e205e400185ad0cb616a40df84130c6a04dc31786250c66198c03183190b1a02441a680d917c60cf40e48c5a80c70efc09385030af6104c31986630bfa0cfc1a0847f00ba037c278816302290116281857b00c203c41c98179000616a43fc801f0f1206fc13384130c6a04dc318860b0c66187c31d86c50d820f14195826b15221ff405d80990cf20dbc06e8063008902ee18c858d017605840d340df882618cc30f862f0c4a005c1ca85210bfa06841df83cf08e20cfc1a5845b0b71031e0bc8061000616ac2df85a90ff2007c3c487ff037e099c20986330c3e046c0e180df018e0e9c13e8ae0818f1fec1188179000616ac2df85a90b9a2c2408d81c3003e1b0c1de8ae30726183c0d58d5f144e1fcc2d9825d14be2a4c15389b9021e031a06fc7fb0462140c00f8789037e104c31986630c3e1b1436083190d32037c09483bc81bf15ec3fd84eb18b6333c19b82bb17ea1fcc68480df0c3628ba030c7f9003e1e243ff81bf04ce104c31986630c3e046c03082310ff613ac1d883b50af6316c66789cf066e0cf415d89d717ea246c06f87f280c3046c00f87890ffe08c43fd857b1456140c319861f0cc601840c882bb02ae146c23b86af064e2fd43f982d70ae1064603087f9003e1e243ff8231145618cc30f87fb0a0615ec133819100ba19e20c8c11b038604546848b85024e0f1419386af092a078c01e40618ff2007c3c487ff046228ac31986630c3e17f42bd82670ff6046c0e1831503d60ebc4d789e700c22714288834513ca0174630819080c3140c15d81570a36246c23c833b087e01845fa89d70b762f9c58481f5136909f608d87f904ce09f41d883b5139d09f627583930ff2007c3c481bf04ce104c31986630c5e05e436286c1000603c42d4861704d62a4411887fd0af609cc1858c5b0a0611e423f85b90a4a126431e4273872a1fea135c7f909662012094c39307860f040d2812902560ce42f38a0884cf0f94132c4b70ff9045e2b4856516fa045a131c5650556190a12fc251049d09262be82cf1a0908be05f82278af60194581420d96c600f2026c04d006a01ca103c495172200f20ffc4d3040d01ce00f807283ef11440f9c469092507a6592842483c7014427041d983e62b620ebc5490a8e137c34740fd81fa21f200ac2a3001e005463d84f481af06c40b480d681a7034c13541c9805a111c65341b380662c520cdc01f04a5066626d80ef0d3905fe0bf857f136105fe428857910a505de07f856e82eb000424a416d8b46036a0b2c369086d056e0ec8329019b089411180cd1b0505463d580950fb904f613e825e824708dc10f870a824310340cb411f801e00540394117855a07fa088c99f06fd03fe252822281fb21bc4438889070e217a07cc55f1a1903d61ba855281e7259457e833b15dd03b651f822d134d03ae4d1822d1475039615480550369038e272853b0add035e3658240818f34245c286be818b0ccc3df408b9716029a037c391011601bc2b740a989821ed43ee84850fb5029601281e2813f2f2c47a407181160d62037c3d706b501ae5e587d080b7022407a82e30d55015e11f86b480ab02241718c93081d007e00f807100de015c08d81c901ce10d200fc057018a027c05281c90236007c02a81d50972106c0f48cc303ca108c16c8317030e10b202ac057018a027c052811b00aa0a8c20d4055818a038c00f80570236027c05480a5039200040a181550d0e360c0b5819b00b60b5416c80fd04960e9c13184fd0b1609cc2aa80ff1576015202dc1c900ae046c06280a9003e038c0a1868702aa05ac0cd805b05ae0bfc1398d830486099c000849500d6256407c85e3147a288c237406b902601aa02dc143018a038c02b80a90392046c16d824b03ee016c1738227065e10ac0b240c580ae046c06b4057818a039c02b40a1959a054450b40578002125415180570392031c088811f072e0f8409980c51a8a0de409081e5011e007c05082d701aa01644ac8b770426000435e40d585ae0a22050c15b0242040412581f712120854050814f0419031e062805703922c4c0f28d0905760c0c00f800101aa32e45f38959018e280a06ac0e500ae0c0c1258133018a19ac07181c91626079468482bb1a8a007c06a89590cf6280a06ac33501aa10a462a82e30449039602b8303049604cc06280e303922c4c0f28d090576007c0fb8d3d00b6035407289090cf61aea072c4070266154c6118377074e0ae423e835102fd015e06280e700ad028640e882f0f6a160c61b406b8cf605da02bc2a3018a007c0e4800101ca048403580a10c1a) (ReplayFast.packedGroup 6 0xebc1db83a5123e0ed409a80eb000e04344d2400781da110426c822d147a248c6ba808d13e628d422f8006811b02340e689a8826b247c1d289a1045a28e2086c967134e25c402482171219031e22781f280a72d8c36b40258076031a008c0110dde113c6bd8053021900462e18011167a04d456782711596285c4a88543004a192c1d28ac88357150c5654135967a04ac096c44f17220b12086cd7b071102a612f824a80b311d402c8134814f048c3724063800203740f285950531004e00580130da20baa02fc0a70fd21edc3f1850300021e1c02f87d301521f5202fc0a700021624117847700be19740fb405f8fd21edc117848108f6122423b80a7048a1f0c00087e50f0e07fc3f185030d5a017c10882130f9e04b4628810d0ba6173c25f84bd0c46197c0d58bf500c6333a109c05d0b12072c16b830303a6084a117c0a700021e1c3f281bf0fd207fc6a987e2814f1fa43db843d0fce07fc3f18503014e19a431b801f0f0e35c43f241ff8faa08bc3e981ff0fd108be2a287e883ff1f9400f8787045e1f9c0ff853d0f8908be0df82450f6e08bc3e141ff96be12bc3f5417b910a12bc441416d82da28aa0b0c3f1109104e62bd816082131114307854307a1038e5658acf1592285c024c02b0c1e17042d685bb0c2e0a143258b2707de2ca200dc39f089a006c27f8157074e2efc0a98ad70092119c2618001023e0ee41d88109052e09bc1ee84d50272038c5a9803112450426019844d076a2b5c1d883b9177e006c1cf84ff04d2055c128846908ce000408f805d05462cf40ff862d070204240bd81f684d3054c23384b710e2012e5b08b668037055c2268ad700922efc29b83b90762000427e85850cfe2a74348801b04d2065c025824a84d3000437086eb03b7020445641c9876a00f209ec4f9050216142058c21027a0e14134413d88160a042c28c21051e1a2c5c084e303b6308c0e4826d027a070c207413d851604f415b42818816094c136c4e3038e161c1808d810516309c136427d9b26036a139cc210dc501460288202829304cc039406980d205245cb88cd0f4618e411086310346153a035c0010252041403588f90f4e1f6446388db012a15dc55980b90182201c471406b820a04a4000806b07ea1eb446688e1012a160c55980b90182201c47440cd91f21e9c3ec88c70aee144c0d186e6809700c46598331023e012c06880cd19350186030893284bb113426f831e83c711a45df41398d9e04e42b7410d83c62dba00ac1c3003e043400a41bd8062061c5a940a9837a02a20dcc57d0a2a06e2102c4c5040909264138bc710a508a61af81570452156412e89eb06be08a412e855904922a54107836b12f109261af822904ba1564124425d80661152124ca5d041e2a52114c15703dd07e603e807f0cf907de3c387e90fc21acc3f241f582be0c4a0eac5850a5a2a72027c04f1965074e65580090601044666e8110833302543ed4177803e093a09ec1f9049504261be880a81f3166c24180f880e7070c33a4035806a01ca077c29d00120a62063c371144102d648882370026045c0bb40a98912092203dc0950f79011e05480950da609740a840438012079201fc0090ca5008e58d800985262b3c5b1827103ea09cc0048ab901de0dac2b04009801209cc0ea815703ea00fc0fb8ab90d061692004cb6304e607d40ab800912121692004c1f502ae07541398281008e05e4004844109b6261c55e804300722ee424e81f50502008c13980ef03a62adc03d848d14a500264ac80088087261c13e8a748013110426d802301de074c2d28987157a002413e849d14e900264c38ab500720c1c021845d0b26002403a80b4808f0754063849d008e247c55c407b861201ec3e54047888209cc26d81f50502074c18285ed008e16a419e85b908b230c456640c784e607d414082710576031c22081f50502008c13980ef04e2066408485430b52173409e82dd050e0a2411483af13190a261d78a78850f261c1148a74818f110426d802301de074c18285810bda011c5ab80c70a8214fc2d485ab0b5a0cf425585cd083a196c09e850709de18fc28d84610cbe173c2eb82a48503055c4a8427d80721952139c287151907560ea829304e62b4c1398271050e07d40ea8b6315720d7c54c80ef0ac109ce0ab895116c62ae413e827284d70cf4135427d83ea0cf414385a5151909ce1498ace84d708443c64267890a20d20eac1f708a22cec5b182d903aa14dc0aa86210692303412541d59a3606c422881d5085610c41ae838f098a123a0eac4510362075425a835d0852124a0dcc1b918fd099609f8b2e84c70b640cd425d890a1ea2114c6a5167500fe228803f0649088e4cf8c6b19021ac2039c04f00e50806183846283eb0a444e441f196c624220f5c4af108907a611489ac83c717442e441c9816e15420e2c2a7082103560e580d48313007c0c441ad8ada098a0b7c1b10a65041e21d810680a711a402940cf82d60ffc1518bdf06a215ac097816f019e0e440e182a3181622bc05183a9196d033e0d68c0b019d026e0dd83f3013616c420b41a78346264a042c0850445021e1ad808706a906862bc857311fd064651e81f11459063e10e849682c70094015891882c3317412d412b82ea07a2094c12907ee0fc43ec41298a7223e2093c3b70766046c1c541158a22))) (q (q (ReplayFast.packedGroup 6 0x2fdc1938c0d1081026e0ce8bf31a82206203dc7bd002e214400188590aea007c3c8880100f6071c04d82bb0582204408d8d0900ba05b4629808f0c6217a417b86591186212c1f389968137005c0018859100213b400f879110a206fc4b7884680f7000c42c8801002e214441281c1108d014e1fa809a800705fc00b8851003e1e44629862f0bae000c41d840701d6200403d811b038621c440c80ed104a014c08540ed937e0eb416b884b113e204203dc01f002e21444188003107603ac40084070f2205fc6298635026e18c42948495037e1ef463288250396161c03d85c5027205b461e884b0172068c02e88410a5a0d4417d817d17aa2f0c6478101081e079c1d283a70c2103ae00f82f08007007c1af800310a205fc3c880eb0f7a025c07683fd1a46212a076c0b3134503ae001840b159502be203838480a70b2c00b4021827e22b200ac08f00ba05b2001c02102360f8c01080530006019c2c3835f032e0d5c0038aba8007007c01080530496094c263858506be0f8c08d81c3002a21c400180eb16723564272826f02ce2cbc1ef400387c6014c01081c3023621c41af80150496094c263858519ce04c40014067838e05ac5ff405380420d7c25b805280430084076814102760f8c033814704a61614411852d0daa1bdc1238b31002e1ba42b784eb015d03b61f1813b00ce03b41af81470166161c18683ab168d03b61af814701da2e8405981cd0292225c49141498b0e0c320a3c001096221420a0c7bb02770f8c1f981dd0a5a2f6c25887bc826b15d40d38bc88233007c0a3813b0df103be59e80e3053d034e0cf85b70bb502b60d58ace81470b8437682091299018e1b18a06809f138c33240038742000a009c0010072004c058807d19e60ad40f2800900c61cfc1518b3b01a6107c0a48202802702b459d8423083e000406e81e50b2a03bc5b184c700c6028c004873f167a00e401485cb009e00f410f8c1b002632b4137401380260aca027cb3b08422d8c01c81c316a6013c0de80d982d605ba056c06303ca002439f824a80c7079400480390002326c056868d00fa018c1228b3b16c6036433e803c80c7079459e806307a60b0a031cb6300720004056807d19361a3458c81e500122cf40318b3b0496034c20f84c704060abc0a9890902322b34550821912a1044e0df8226804f009c13540e7839e080200cc00d0031016e0d8805a80ab06c402a406f836201ba062c44d03ad016e0d4805a80ab06a402a40b784c20ac2049c66501dd005e42980b70126061442d87bf002e215c00087930137088431c81a3030218c200bc0170127024c073817f10ae02dc3df81bb01360f8c20c863b1b0217ac5e788268137039c42b80b70f7e007c5e087928127206c0738857016e1efc049809b1079024e0b08407016e1efc40d80e710ae024c062852d02e604d43c98b5b0fe2044c0738857016e1efc04a8078826b206c1218c190fe1024e05b87bf02ba039c0bf88570a2e0be431881010a52024c689411397ae210a076c52d07fa13ea073c0010f26039c05b87bf01663122073c0010f2602dc3df80950376039c4218c3d026e18d407680c5082503b62c2852d04b1039e00087930b0a131432e80e7048a1fc429b8113109a14b40764113816e1efc04a81bb182e04dc31a859f0c4a063c1c1881b068e14bc2ee838c81db100410240e78f2602dc3df8095104e092c0fa8bd7109902de0768857028202dc413816301cd03b605b84cf0335039e3cf885a816f02dc41e81350962215a05bc0b7026a215a05bc01f095e216c2068c23137e161c26781c7049e039c0b38169016e04840e9892304760894295856e816f093c2068c230db602ac0c1843301da08fc0fd856f016e13e45a640e78db6064c08980e682c726fc0b0cbcb104d050615d8249026b00043c98135107a06fc2c482450fe2026405f8c170b3e04dc2e386350282216c5a8884d07ca10542ad823304360874614881a828315d4627413580021e4c09a8d87104d04d636d83670386046c2048673048a206c3f888a9182504c644b8552824b161c6438c4d0a99017e0cb805e821b02046a140f38282054c11c867d18561b2c21084a50119006600c80810be903c6205811b0d1503b6129858718462dfc0cb868b04e60902075c4fd024a03ba074c4d304b9039e09d8147036902be280802908ee06e202fc0af00bd038e00d84948197007c4dc40c793922a2413f8274812311a4681402d84961cfc64d402b805a00ac67f408d953a124a029c091106e05844274007800e055c0464007876a023402983b716c60af4063817918c2001c1d780e71642032c30a83a5087210840f780e3026222cc097856b03b1038e51d89df1a3a2bd2063c0b301ce0232030c27100c20a0a046c3b5076e0ebc1d2803518c202340bc8b210872247c4b08af513be2be451d8afb042e14c2046cb210842001c1da83b7075e0e9401a855302f2247c630803b0d162e04063800101d217946158cdd0119031e0bc8cf30cee02340e386dd0329023649d819101e6150c4fe81e8806b007c0594007806a001c48f8a16800f001c06383af076e0e941da891f011a27744af8af7042e038a046cacf123e2c8421c808d02c6150c075891913c2085c2ed864a81d701244fe867b02f22bb4246408d95f2338c4b089df042e03c462f4007818e) (ReplayFast.packedGroup 6 0x1eb2018c01f0f3900be00f87aa805b007c3cc4029803e1e0a013c01f0f290096074884f0b322122002c0330c120004138803302a6007c5a981b319d20534065819b16be00941148b630d3e00640d080271572110c01489e11a322eb42f785f715ee180c0fe80c907460e645798af906ee001404e80628053006400f805d04ee121407687aa804f007c0d9866c804b33a400f81b303362d7c5b1869f0d79008600f878f0f6a014c4174019804a009c01487db13da006400f82630f52220c0cc898d0136010c65e8021139209e450d8ce312a6040c0f081df00360714566804114ad00660cd869100521f6c47e88f50aea00944788c4103320062014c02711ea0094478802911ba0f9456540298336071c01382a3005223f46c085d5169a14ac279852b02360d9c0bb80f11a4e02ec06880ab00e500a647a82a3003e1ea40df819b038e009c01288f10a420f9c08d83670ce62304014802d1106355c16c88fb154603bc08a8acc805b23d401288f107ce1484683887a8053066c01288f102b20c0c61988eb057622dc12b8882804f007c01288f1004e23f429088f50aea0f8c3d481bf005223740178c43079e23941a3855510d202fc016402f91ea06fc0d1802d81320332014c02511e210243ed815f11ea1ea401388fd03320c42013c40711ba102c3ed801f0f52025c059898a804b009447a802711fa006446e8135096e1f6a012c8f5004e23f42ba8019037e00944728bdd003223d401388fd00a61f6c04780fc804b009c47e801911ea033c0124027813e232429683fd16b9009602987da8033007c3d44013846e045c0714011808a031a000c019159a00a401280130002006c13d807b0102034c013831500960044026837501ea02b44024027804a0004009807b004e00a400d80d304f6135426980b5005a08e450b8ab900362b3c16289c90d0a059421b868315960d7c0488687016500b6009853700bd009e009827b00520094000812b04ca008401380850495009e0188081054608e4293858f030e312a012c0270026006411a827b159a094400084d5049602940c48025000200f45c285c305da0432013c0290026006413d8acd046e00040168910804b03cc0ed4019807e004c0628013007e08d4000802f157200940268027014e131c267801900960d7c1ba89c9158a2b2c24d8109076a2b3a017c477002608d40008315005e01c4484402f804e00bc23b803f098e0b0c1228013099e02dc11b8a5512d2030c2598086814f0004009807a810f041c42a86f1105101c60188b150d3d00fe05b8477005202040434027942e004e0098026805308d4013c027000202a400480fb004f08d4053898b046a2d8c55c8101005200fc1b584cf14aa009c0384069814e08d2014c23501fe262c5b184c705860914000810b005201a41158a6f0246037c01e842100660cc408f815a82172d8c000869f03660834091822b1485040611a8acd01ff008c2288b63014e037a07ec403176d00a64048215057600a405bc27b00261b92014c1330002087c5ba80b70a1a00a429b85f9044a0cc401e40ed86ca239a075c3fb17a503a61e38a510b320fa43e040e78906121c00b407b84f601ec11a407180e22432071c08101c503961b88006818b08dc13d407785fe0bf403b823905a60392026cab9009a0312071c5ff049603fc17f856e818b2d8c0508b630259028e4a88219159902366b58d651272083c4b1404d9572055c0958b63009a07ba043c24b0b12128426b407180e200fc4a8407182ae2492037c145003e052c30e406b831a0a5a02fc27b0cae08d2025c03b016100ae0418c8a8037038c22683b5040e2efc00d802b0a6e12541d8804b0736078c1118376809711942338b33022100ae151802b085610c403584e68057012c22684ff04e20e9c1dc83b501c6006c22681e3040e2e441cd800906be1a0c015404b8762006c1da838106ee020c071801b089a12543278207010a0234125402b939200ac16f86ed05c21014051831b088627dc50c8a150bde127426e80e6803705d400d8bbf08ca10bc29b83b10772065c59e8b8100be11ac1da844d00de2b641d3812f0096167409e83a10a162aec17680d701f9012e5df83b107722e0427e84671b06012c24a405f8762017a037cbbf085e10ac1d881e3089a12d402fc3b90d15006e5df84650a6e0ec4235846703c60ed4275805f0b3a125400d84d5018a0aec1cd800900e230e4606806f0a1e0ba439480870d06147c0948708810f1a0c0b84071977e017c2ce8495018a002429b8071162e2b644914071876203a202fcbbf085e14dc21583b103c60ed422683b9074e017c12684b51812021a02fc53700be01c458e808680bf2aec059805e81d302cc07440c5977e11ac075408d854614dc2c2844d00d603140f1808d03aa0ddc606864c81270b4c04940eb80360722074c3b50772267402f40cd8aea0fc41b6409b82360462035c4d501d101a603580cd00d216443e84051847a0f84028408585ae072c04d81430b120914009808504f5026e16c809b048a03ea04dc24505ae072c2c4814312460216454820b010901ee08d8b868007214400f879100062164029800310b2214400f879100f60954412407b80f60b6400f879110a220c400188590aea314c31785d70c66187c03d87bd049e336c2b284b7108e212c04d881117ea)) (q (ReplayFast.packedGroup 6 0x2b3405180188007001c05680d5015a001411c800302aa0b640a7808900aa00541d08015015a2d8c44b8125015600ca001c0ad04721a4400881cb0dc2027c0018023009e007a008cb63002200ca002c14d047219f40d781a902ae0014003802300b60adc2b283010159004600289088017004c0ab80cb001607c40084013802e032c003808d000a07ba006c35f012202da005c00b001a004600380cb0cf6005a005c00d0066002c1f18011000e02b40598b5d05da2dfc29580d68023000402e88f7005e025c13e400d8066032c0028007015a005c0468043001233143728609001a0492005c0cb159a11dc47b8007002e19ec017800100ba01bc303808f008e048404c400780d2001c005801304f5001e0568003197e0074056809f0016008c2718cb10036001c514800305e61bb437581e900420d7c16f89090c5217dc2cb801104e207f40bc808704de0a8408782d08023000c64e8011010d008e14b80c700290086056801d0016156401a81c7013e000c30680b506060044027806a803b002c05680b3013e000c11f823d003e0bfc17e8024801702b40e58b3b083e02cc0568039013a2d8c005801d00a2061c031401d86ee011401a807f1b09002e005802116c602b4059823f047a008c0418373013a00e459d802b003a10840e3805901b10096030809300290086264827a8017008426480ad016608fc11e800b198a0bfc4918083006a02142398057004a128a005c0b3047a02b401084c9004e001414a8b23001600a418182028053008426480ad016608f4013823f164600342148475071e0d62013c923169200d404f80030022071c14b83df009d00860108023010600e4022402389921b92010c021010600d404280e50196115c01180ad05fe11cc059849f094608fc0528025991a019a011c0210106011401b801e80431324491401d805636140564011838e027c00181e5002a007c00883b1184d000e04f8003167600e40f2841f033a007403d807100e6018c10182ef00fa15ac12080b2803b000c02180390ce6336c2b1840900a5000e059801d000619cc20480a70196021413d80e10cf6033a001c003017e032c0504003806a000c5eb80bf01960074003855506e6008401282c88007008c193801d011e00a40018027095e1f02013c003005a12bc013402d800606dc30981ea8053008c03d893116e602fc33d4023817e007400386830065007e141829f00290076297801f16b900560598015000600740648015004600c406082310226000200ec231002a000c0188023000235cc08e4015802a08c4011802d007a00fc0b6802d0046005401e803f015202f41188041005212c4256801d007500fe118803f008306fc2428040807700f4016803b007f02543d7403b8076262a01ec029096221f4016801500462d342758231019a01b2016c03f005300541188023009600b401481bb007a03e2016c4b1009600b400a823109062d342068c230236006c0cb8b7f03da0744056858704e5012e01180150462120c0df8041811600f615d8691015900562578023008234e400a80d10236070c01e80411ae218d409b80b901b500f669c8041011e08ac0cb8ba907c6100c43a8b010d52228200ac015095e1f3200ac023012a2ff401e88a107d2181c05c8014807b00f40118bfd06a2012c0758874809700f40118bfd16b62f5c432403d80462ff404a8078804702b4062804d00460aec3484023807a03143ff804b00460afc118404d895e229a025c0c50ffe012c056827b046a017c040867b095e006c09288a6807b012c4a5803d0ffe0194440404b84620314440848300ba226c18786690cce17843288343176234a41938893181a2182024c489003100ee55c8007876a2b3c63783b7062a01340038375007601246c48a3b13be012c0bc80b1074a2bd2024c9c9062a013403a83a500922b2203ac00706e20d7c51a854309360e9451c835307921864302862b069e0fe403a809a80f3030c02088a700f22262019c033095e000205cc04100ca2012019c8f9002b005447f88bb01a623fc0198001037e02e200ac033000223fc0df80150173099c04540158066000447f8a2b0c7617ac15d8835090a0b34274806d110a2334275801501ba1f7c08d83df000a0a7a00ac3e300660b6405c811b032e005405a40b9806606fc00087df020a04a404a88e111da02ec0548327017203045c988e881bb00cc5e0800081a70b1c41a401981ce000a000c001003101be000806e8007000400140d1800205ea023c001008d033e00083ca819b00042a5405f8002017a065c0010929032600088948063000401840c58002228a061c001115502fe0fc8cea81271b34049405780ae0902045cc971a22157c04540bb8a0619c40d280a8816f00d44c5405380a633c205ac11b170502ce00081768163112429840a78316029a056c001033502ae07b8acd067a2542054cd9304b5026646f8099005d00860108834813705e404d405780ae1ae200fc01f19ed00ae00f802a814f007c0de40a585461ada023c01f008d027e00f8126813b007c06e409b803e350a04bc01f02a1024600f869a810f007c65e4085803e0ad203dc01f193501ce00f8c8a80e3007c69b4063803e1a3202fc01f1621014e00f8cf28097007c58c4045803e02c2020c01f0f4100fe00f8796807b007c3cd4033803e) (ReplayFast.packedGroup 2 0x59800b000201240658acc800302b40658001000600cc4df800d1056001425d827b015e225a001c0ad0576032c003800304f5001e0048043198a2c3430480150dca067c007823b035a01da000c00b01960afc000400580060aec00280ad0d2200ca002c003000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17878 : (runProg 6 (evenMask 217) (s17878,get4 s17878 0) p17878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h76 h84 h86 h88 h94 h104 h106 h108 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u54 := (R (R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104) u118 118)
  have good : Claims4 f s17878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5232 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),Z7198,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2382,Z3658⟩,⟨⟨(R u65 Z226 65),(R (R Z5547 u100 100) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1303,Z7467,Z1303,Z1303⟩,Z2662,Z3980⟩,⟨⟨Z459,(R (R Z5812 u112 112) u124 124),Z459,Z459⟩,(R (R Z1655 u94 94) u95 95),Z3018,(R Z4400 u107 107)⟩,⟨⟨(R Z695 u30 30),(R (R Z6971 u30 30) u94 94),(R Z695 u30 30),(R Z695 u30 30)⟩,(R (R Z1976 u104 104) u118 118),(R u63 Z3273 63),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5262 u84 84) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1071 u86 86),Z7248,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u113 Z2526 113),Z3721⟩,⟨⟨Z277,Z5580,Z277,Z277⟩,⟨Z1341,(R (R (R (R Z7636 u30 30) u40 40) u94 94) u104 104),Z1341,Z1341⟩,(R u113 Z2739 113),Z4132⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z6748,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R Z1737 u42 42),(R u63 Z3127 63),Z4472⟩,⟨⟨(R u15 Z731 15),(R (R Z7016 u40 40) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2135 u107 107),Z3393,Z4825⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5289 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1181 u95 95),Z7279,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u54 (R u49 Z2546 49) 54),Z3773⟩,⟨⟨(R u15 Z309 15),(R Z5669 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1398,(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),Z1398,Z1398⟩,(R u127 Z2834 127),(R Z4197 u84 84)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z6786 u40 40) u104 104),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R (R Z1840 u40 40) u44 44),(R u54 Z3188 54),(R Z4556 u100 100)⟩,⟨⟨(R u15 Z768 15),(R (R Z7107 u30 30) u94 94),(R u15 Z768 15),(R u15 Z768 15)⟩,(R (R Z2210 u44 44) u47 47),Z3495,(R Z5072 u84 84)⟩⟩,⟨⟨⟨Z148,(R Z5427 u112 112),Z148,Z148⟩,⟨Z1262,(R (R Z7363 u40 40) u104 104),Z1262,Z1262⟩,(R u49 Z2607 49),Z3859⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5760 u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1471 u30 30) u31 31),Z7755,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,(R u113 Z2943 113),Z4316⟩,⟨⟨(R u15 Z633 15),(R (R Z6865 u40 40) u104 104),(R u15 Z633 15),(R u15 Z633 15)⟩,(R u54 Z1930 54),(R u63 (R (R Z3247 u31 31) u47 47) 63),Z4648⟩,⟨⟨(R u22 Z882 22),(R (R Z7155 u40 40) u104 104),(R u22 Z882 22),(R u22 Z882 22)⟩,(R Z2347 u111 111),Z3613,Z5157⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5237 u84 84) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z7218,Z973,Z973⟩,(R u106 Z2392 106),Z3668⟩,⟨⟨(R u65 Z237 65),(R Z5553 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1317,(R (R Z7567 u30 30) u94 94),Z1317,Z1317⟩,Z2667,Z4004⟩,⟨⟨(R Z484 u42 42),Z6716,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3037 63),(R Z4414 u124 124)⟩,⟨⟨Z708,(R (R Z6984 u30 30) u94 94),Z708,Z708⟩,(R (R Z2024 u104 104) u111 111),(R u127 Z3299 127),(R Z4770 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5267 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u54 (R u22 Z1083 22) 54),Z7254,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,(R u113 Z2530 113),Z3739⟩,⟨⟨Z288,(R Z5584 u124 124),Z288,Z288⟩,⟨Z1370,(R (R Z7645 u40 40) u104 104),Z1370,Z1370⟩,(R Z2750 u118 118),Z4148⟩,⟨⟨(R u15 Z525 15),(R (R Z6753 u30 30) u94 94),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1770,(R u127 Z3151 127),Z4504⟩,⟨⟨(R u79 Z742 79),Z7043,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u108 (R u106 Z2166 106) 108),Z3412,(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5303 u84 84) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1228 88),Z7304,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u49 Z2550 49),Z3813⟩,⟨⟨(R u79 Z334 79),(R Z5714 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1405,(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),Z1405,Z1405⟩,(R u127 Z2846 127),(R Z4204 u84 84)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z6818 u30 30) u94 94),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,Z1873,Z3215,(R Z4580 u100 100)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R (R Z7121 u30 30) u40 40) u94 94) u104 104),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2300,Z3539,(R Z5111 u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5470 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1283,(R (R Z7416 u40 40) u104 104),Z1283,Z1283⟩,(R u113 Z2623 113),Z3863⟩,⟨⟨(R u88 Z393 88),(R Z5767 u100 100),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1494 u94 94) u95 95),Z7775,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u113 Z2958 113),(R Z4332 u100 100)⟩,⟨⟨(R u79 Z647 79),Z6901,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u54 Z1941 54),(R u127 Z3253 127),(R (R Z4688 u107 107) u124 124)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z7171,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2352,Z3618,(R Z5163 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5244 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R (R Z7231 u40 40) u104 104),Z980,Z980⟩,(R (R (R Z2475 u40 40) u44 44) u47 47),Z3683⟩,⟨⟨Z251,Z5558,Z251,Z251⟩,⟨Z1328,(R (R Z7587 u30 30) u94 94),Z1328,Z1328⟩,(R (R Z2696 u84 84) u100 100),Z4020⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z6735,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u113 (R u65 Z1704 65) 113),Z3086,Z4436⟩,⟨⟨Z719,(R (R Z6991 u30 30) u94 94),Z719,Z719⟩,(R Z2029 u111 111),Z3324,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5274 u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1150 u24 24) u31 31),Z7262,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,(R u113 Z2534 113),Z3759⟩,⟨⟨(R Z296 u86 86),Z5599,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1388 u95 95),(R (R Z7670 u40 40) u104 104),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u54 (R u22 Z2769 22) 54),Z4160⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6761,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R (R Z1813 u100 100) u107 107),(R u127 Z3162 127),Z4520⟩,⟨⟨(R u79 Z748 79),Z7050,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 (R u106 Z2174 106) 108),Z3452,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5307 u84 84) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z7340,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u113 Z2571 113),Z3829⟩,⟨⟨(R u79 Z343 79),(R Z5723 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1415 u12 12),(R (R Z7729 u30 30) u94 94),(R Z1415 u12 12),(R Z1415 u12 12)⟩,(R (R Z2884 u24 24) u40 40),(R (R Z4232 u84 84) u107 107)⟩,⟨⟨(R u76 Z608 76),(R (R (R (R Z6832 u30 30) u40 40) u94 94) u104 104),(R u76 Z608 76),(R u76 Z608 76)⟩,Z1899,(R (R Z3227 u94 94) u118 118),(R Z4608 u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7134,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2329,Z3575,(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5519 u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1288,Z7431,Z1288,Z1288⟩,(R u113 Z2634 113),Z3874⟩,⟨⟨(R u1 Z415 1),(R Z5780 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1499 u95 95),(R (R Z7799 u40 40) u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R Z2990 u42 42),(R Z4356 u112 112)⟩,⟨⟨(R u79 Z658 79),(R (R Z6910 u40 40) u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1957,(R u63 Z3265 63),(R Z4704 u124 124)⟩,⟨⟨Z922,Z7179,Z922,Z922⟩,Z2362,Z3633,(R (R Z5220 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5255 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R (R Z7242 u30 30) u94 94),Z990,Z990⟩,(R (R (R Z2479 u40 40) u44 44) u47 47),Z3701⟩,⟨⟨(R u22 Z263 22),Z5565,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1337 u94 94),(R (R Z7615 u40 40) u104 104),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u54 (R u49 Z2701 49) 54),Z4040⟩,⟨⟨(R u76 Z497 76),(R (R Z6741 u40 40) u104 104),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1725,(R Z3095 u44 44),(R Z4456 u112 112)⟩,⟨⟨(R Z723 u94 94),(R (R Z7002 u40 40) u104 104),(R Z723 u94 94),(R Z723 u94 94)⟩,(R Z2107 u42 42),Z3352,Z4817⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5281 u84 84) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1158 88),(R (R Z7272 u40 40) u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2541,Z3763⟩,⟨⟨Z300,(R (R Z5615 u100 100) u124 124),Z300,Z300⟩,⟨(R Z1393 u95 95),(R (R (R (R Z7690 u30 30) u40 40) u94 94) u104 104),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u63 Z2814 63),Z4180⟩,⟨⟨(R u76 Z593 76),(R (R Z6772 u40 40) u104 104),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1822,(R u127 Z3166 127),(R Z4540 u112 112)⟩,⟨⟨(R u15 Z761 15),Z7097,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u108 (R u106 Z2178 106) 108),Z3467,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5311 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1238,(R (R Z7350 u30 30) u94 94),Z1238,Z1238⟩,Z2594,Z3847⟩,⟨⟨(R Z375 u40 40),(R (R Z5755 u100 100) u107 107),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u76 Z1432 76),(R (R Z7741 u40 40) u104 104),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u49 Z2920 49),(R Z4244 u84 84)⟩,⟨⟨(R u76 Z612 76),Z6839,(R u76 Z612 76),(R u76 Z612 76)⟩,Z1920,(R u63 Z3233 63),Z4632⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7142,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2342 u111 111),Z3591,(R (R Z5153 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5533,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1296,(R (R Z7440 u30 30) u94 94),Z1296,Z1296⟩,Z2655,Z3882⟩,⟨⟨(R u65 Z449 65),(R (R Z5785 u100 100) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R Z7827 u40 40) u104 104),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,(R u106 Z3008 106),Z4376⟩,⟨⟨Z671,(R (R Z6925 u40 40) u104 104),Z671,Z671⟩,(R Z1972 u104 104),(R u63 Z3269 63),(R Z4720 u112 112)⟩,⟨⟨Z961,Z7193,Z961,Z961⟩,(R Z2373 u42 42),Z3649,(R Z5226 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5233 u84 84) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z7199,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2383,Z3661⟩,⟨⟨(R u65 Z227 65),(R Z5548 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R (R Z7471 u40 40) u104 104),Z1304,Z1304⟩,Z2664,(R Z3984 u84 84)⟩,⟨⟨Z476,(R Z5814 u124 124),Z476,Z476⟩,Z1659,(R u63 Z3024 63),Z4404⟩,⟨⟨Z702,(R (R Z6975 u40 40) u104 104),Z702,Z702⟩,(R (R Z1999 u40 40) u47 47),(R u63 Z3274 63),Z4754⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5264 u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),Z7249,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u113 Z2527 113),Z3722⟩,⟨⟨Z282,(R Z5581 u112 112),Z282,Z282⟩,⟨(R Z1364 u31 31),(R (R Z7639 u30 30) u94 94),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u113 Z2743 113),Z4136⟩,⟨⟨(R u106 Z503 106),Z6749,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u106 Z1755 106),(R u63 Z3128 63),(R Z4476 u100 100)⟩,⟨⟨(R u15 Z732 15),(R (R Z7018 u40 40) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u108 (R u106 Z2163 106) 108),Z3395,(R Z4849 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5290 u84 84) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),Z7291,(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u54 (R u49 Z2547 49) 54),Z3793⟩,⟨⟨(R u15 Z320 15),Z5699,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1399,(R (R Z7702 u30 30) u94 94),Z1399,Z1399⟩,(R u127 Z2837 127),(R Z4198 u84 84)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z6790,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,(R (R Z1843 u40 40) u44 44),(R u54 Z3194 54),(R (R Z4568 u100 100) u107 107)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z7111 u40 40) u104 104),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,(R (R Z2212 u44 44) u47 47),Z3496,Z5093⟩⟩,⟨⟨⟨Z154,(R Z5429 u124 124),Z154,Z154⟩,⟨Z1264,(R (R Z7380 u40 40) u104 104),Z1264,Z1264⟩,(R u49 Z2610 49),Z3860⟩,⟨⟨(R u88 Z382 88),(R (R Z5764 u100 100) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1490,Z7765,Z1490,Z1490⟩,(R u113 Z2947 113),Z4320⟩,⟨⟨(R u15 Z634 15),(R (R Z6866 u40 40) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u54 Z1932 54),(R u127 Z3248 127),(R Z4676 u107 107)⟩,⟨⟨Z888,(R (R Z7157 u40 40) u104 104),Z888,Z888⟩,Z2348,Z3614,(R Z5159 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5238 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,(R (R Z7220 u40 40) u104 104),Z974,Z974⟩,(R u106 Z2393 106),Z3672⟩,⟨⟨(R u65 Z238 65),Z5554,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1318,(R (R Z7578 u30 30) u94 94),Z1318,Z1318⟩,Z2670,Z4008⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z6722,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3057 127),(R Z4416 u124 124)⟩,⟨⟨Z712,(R (R (R (R Z6985 u30 30) u40 40) u94 94) u104 104),Z712,Z712⟩,(R (R Z2025 u104 104) u111 111),(R (R Z3316 u112 112) u124 124),(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5268 u84 84) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 (R u22 Z1086 22) 54),Z7256,(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,(R u113 Z2531 113),Z3745⟩,⟨⟨Z291,Z5585,Z291,Z291⟩,⟨Z1371,(R (R Z7653 u40 40) u104 104),Z1371,Z1371⟩,(R u54 Z2761 54),(R Z4152 u100 100)⟩,⟨⟨(R u15 Z530 15),Z6754,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1774,(R u127 Z3152 127),(R Z4508 u124 124)⟩,⟨⟨(R u79 Z743 79),Z7044,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u106 Z2170 106),Z3417,(R (R Z4866 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5304 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z7321 u30 30) u94 94),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R u49 Z2551 49),Z3823⟩,⟨⟨(R u79 Z335 79),(R (R Z5715 u100 100) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1407,(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),Z1407,Z1407⟩,(R u127 Z2849 127),(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R u76 Z605 76),(R (R Z6822 u40 40) u104 104),(R u76 Z605 76),(R u76 Z605 76)⟩,Z1879,(R Z3224 u118 118),(R (R Z4584 u100 100) u124 124)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z7124 u30 30) u94 94),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2312,Z3542,(R Z5113 u124 124)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5510,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1285,Z7417,Z1285,Z1285⟩,(R u113 Z2624 113),Z3864⟩,⟨⟨(R u88 Z396 88),(R (R Z5776 u100 100) u107 107),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z7776 u40 40) u104 104),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,Z2965,Z4336⟩,⟨⟨(R u79 Z648 79),Z6907,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u54 Z1943 54),(R u127 Z3254 127),(R Z4692 u107 107)⟩,⟨⟨(R Z914 u84 84),Z7173,(R Z914 u84 84),(R Z914 u84 84)⟩,Z2356,Z3619,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5245 u84 84) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z7235,Z984,Z984⟩,(R (R (R Z2476 u40 40) u44 44) u47 47),Z3684⟩,⟨⟨(R u22 Z259 22),(R Z5562 u112 112),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1329,Z7593,Z1329,Z1329⟩,(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z4028 u107 107)⟩,⟨⟨(R u106 Z492 106),(R (R Z6737 u30 30) u94 94),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u113 (R u65 Z1705 65) 113),(R Z3092 u44 44),Z4440⟩,⟨⟨(R Z720 u94 94),Z6993,(R Z720 u94 94),(R Z720 u94 94)⟩,Z2083,Z3325,(R (R Z4782 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5275 u84 84) u100 100) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z7264,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R u113 Z2535 113),Z3760⟩,⟨⟨(R Z297 u86 86),(R Z5606 u124 124),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1389 u95 95),(R (R Z7672 u40 40) u104 104),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u54 (R u22 Z2773 22) 54),(R Z4168 u107 107)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6763,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R Z1814 u100 100),(R u127 Z3163 127),Z4524⟩,⟨⟨(R u79 Z751 79),(R (R Z7057 u30 30) u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u108 (R u106 Z2175 106) 108),Z3455,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z7343 u30 30) u94 94),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R u113 Z2576 113),Z3830⟩,⟨⟨(R u79 Z344 79),(R Z5747 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1421,(R (R Z7731 u30 30) u94 94),Z1421,Z1421⟩,(R u88 Z2892 88),(R Z4236 u84 84)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z6835 u30 30) u94 94),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,Z1906,(R (R Z3228 u94 94) u118 118),Z4612⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7136,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2330,Z3578,Z5139⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5530 u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1290,Z7433,Z1290,Z1290⟩,(R u113 Z2635 113),Z3875⟩,⟨⟨(R u65 Z440 65),(R Z5782 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,(R (R Z7800 u40 40) u104 104),Z1606,Z1606⟩,(R u106 Z2997 106),(R Z4364 u124 124)⟩,⟨⟨(R u79 Z659 79),Z6914,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1959,(R u63 Z3266 63),Z4708⟩,⟨⟨Z940,(R (R Z7181 u40 40) u104 104),Z940,Z940⟩,Z2363,Z3635,(R Z5222 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5256 u84 84) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z7244 u30 30) u94 94),Z1023,Z1023⟩,(R u49 Z2514 49),Z3703⟩,⟨⟨(R u22 Z267 22),(R (R Z5573 u107 107) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1338,(R (R Z7617 u40 40) u104 104),Z1338,Z1338⟩,(R u54 (R u49 Z2706 49) 54),(R Z4044 u124 124)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z6744,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R Z1734 u42 42),(R Z3096 u44 44),Z4460⟩,⟨⟨(R u15 Z726 15),Z7006,(R u15 Z726 15),(R u15 Z726 15)⟩,(R Z2108 u42 42),Z3357,(R Z4822 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5282 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1159 88),(R (R Z7274 u40 40) u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u54 (R u49 Z2542 49) 54),Z3764⟩,⟨⟨(R u15 Z302 15),(R Z5616 u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1394,(R (R Z7693 u30 30) u94 94),Z1394,Z1394⟩,(R u63 Z2815 63),(R Z4184 u124 124)⟩,⟨⟨(R u76 Z594 76),Z6776,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1828,Z3175,Z4544⟩,⟨⟨(R u15 Z762 15),Z7098,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u106 Z2182 106),Z3488,(R (R Z5069 u84 84) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z5312 u84 84) u124 124),Z139,Z139⟩,⟨Z1239,(R (R Z7352 u30 30) u94 94),Z1239,Z1239⟩,(R u49 Z2595 49),Z3848⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5757 u100 100) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1442 u84 84) u124 124),Z7744,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,(R u49 Z2921 49),(R (R Z4246 u84 84) u124 124)⟩,⟨⟨Z618,(R (R Z6841 u40 40) u104 104),Z618,Z618⟩,Z1922,(R u63 Z3234 63),(R Z4636 u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7144,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2343 u111 111),Z3593,(R Z5154 u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5540 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1297,(R (R Z7443 u30 30) u94 94),Z1297,Z1297⟩,Z2656,Z3883⟩,⟨⟨(R u65 Z450 65),(R (R Z5786 u100 100) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z7829 u40 40) u104 104),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,Z3009,(R Z4384 u100 100)⟩,⟨⟨Z689,Z6929,Z689,Z689⟩,(R (R Z1973 u104 104) u118 118),(R u63 Z3270 63),(R Z4724 u124 124)⟩,⟨⟨Z962,Z7194,Z962,Z962⟩,(R u106 Z2379 106),Z3652,(R (R Z5229 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5234 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R (R Z7216 u30 30) u94 94),Z969,Z969⟩,Z2384,Z3665⟩,⟨⟨(R u65 Z232 65),(R Z5550 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1308,Z7478,Z1308,Z1308⟩,Z2665,Z3996⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z5869 u112 112) u124 124),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,(R u49 (R u1 Z1669 1) 49),(R u63 Z3025 63),(R Z4408 u112 112)⟩,⟨⟨Z704,Z6981,Z704,Z704⟩,(R (R Z2001 u40 40) u47 47),(R u127 Z3292 127),(R Z4758 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5265 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u86 86),(R (R Z7250 u40 40) u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u113 Z2528 113),Z3733⟩,⟨⟨Z284,(R (R Z5582 u112 112) u124 124),Z284,Z284⟩,⟨(R Z1366 u31 31),(R (R Z7640 u30 30) u94 94),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u113 Z2744 113),Z4140⟩,⟨⟨(R u106 Z504 106),Z6751,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1761 u100 100),(R u63 Z3138 63),Z4484⟩,⟨⟨(R u15 Z735 15),(R (R Z7019 u40 40) u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u108 (R u106 Z2164 106) 108),Z3397,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5291 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1217 88),(R (R Z7296 u30 30) u94 94),(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u54 (R u49 Z2548 49) 54),Z3794⟩,⟨⟨(R u79 Z328 79),(R Z5708 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1401,(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),Z1401,Z1401⟩,(R u127 Z2840 127),(R Z4199 u84 84)⟩,⟨⟨(R u76 Z602 76),(R (R Z6807 u30 30) u94 94),(R u76 Z602 76),(R u76 Z602 76)⟩,(R (R Z1844 u40 40) u44 44),(R Z3200 u30 30),(R Z4572 u100 100)⟩,⟨⟨(R u79 Z786 79),Z7114,(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z2214 u44 44) u47 47),Z3498,Z5106⟩⟩,⟨⟨⟨Z160,Z5430,Z160,Z160⟩,⟨Z1268,(R (R Z7412 u30 30) u94 94),Z1268,Z1268⟩,(R u113 Z2621 113),Z3861⟩,⟨⟨(R u88 Z385 88),(R Z5765 u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1491,(R (R Z7769 u40 40) u104 104),Z1491,Z1491⟩,(R u113 Z2953 113),Z4324⟩,⟨⟨(R u79 Z645 79),(R (R Z6868 u40 40) u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1933,(R u127 Z3249 127),(R (R Z4680 u107 107) u112 112)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z7167,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,Z2350,Z3616,(R Z5161 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5241 u84 84) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,Z7224,Z978,Z978⟩,Z2394,Z3680⟩,⟨⟨(R u65 Z239 65),(R Z5555 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1323,(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),Z1323,Z1323⟩,(R (R Z2694 u100 100) u124 124),(R Z4012 u100 100)⟩,⟨⟨(R u76 Z486 76),(R (R Z6724 u40 40) u104 104),(R u76 Z486 76),(R u76 Z486 76)⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3062 127),Z4420⟩,⟨⟨Z715,(R (R Z6988 u30 30) u94 94),Z715,Z715⟩,(R (R Z2027 u104 104) u111 111),Z3317,(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5269 u84 84) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R (R Z7258 u40 40) u104 104),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,(R u113 Z2532 113),Z3756⟩,⟨⟨(R Z294 u86 86),(R Z5586 u124 124),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1376,Z7657,Z1376,Z1376⟩,(R u54 (R u22 Z2766 22) 54),Z4153⟩,⟨⟨(R u15 Z531 15),Z6755,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1788,(R u127 Z3153 127),Z4512⟩,⟨⟨(R u79 Z744 79),(R (R Z7046 u40 40) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u106 Z2172 106),Z3418,(R Z4867 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5305 u84 84) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z7332 u30 30) u94 94),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R u113 Z2569 113),Z3826⟩,⟨⟨(R u79 Z340 79),(R Z5716 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1409,(R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104),Z1409,Z1409⟩,(R u127 Z2852 127),(R Z4220 u84 84)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z6826,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1880,(R (R Z3225 u94 94) u118 118),(R Z4588 u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7128,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2318 u47 47),Z3553,Z5114⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5511 u100 100),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1286,Z7419,Z1286,Z1286⟩,(R u113 Z2632 113),Z3866⟩,⟨⟨(R Z401 u104 104),(R (R Z5778 u100 100) u107 107),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z7779 u40 40) u104 104),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,Z2978,(R Z4348 u107 107)⟩,⟨⟨(R u79 Z656 79),Z6908,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u54 Z1944 54),(R u127 Z3257 127),(R Z4696 u112 112)⟩,⟨⟨(R Z915 u86 86),Z7176,(R Z915 u86 86),(R Z915 u86 86)⟩,Z2357,Z3620,(R Z5190 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5246 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R Z7239 u30 30) u94 94),Z985,Z985⟩,(R (R Z2477 u44 44) u47 47),Z3686⟩,⟨⟨(R u22 Z261 22),Z5563,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1334,Z7596,Z1334,Z1334⟩,(R (R (R Z2698 u84 84) u100 100) u124 124),Z4032⟩,⟨⟨(R u106 Z495 106),Z6738,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1712,Z3093,(R Z4448 u107 107)⟩,⟨⟨(R Z721 u94 94),(R (R Z6994 u40 40) u104 104),(R Z721 u94 94),(R Z721 u94 94)⟩,Z2095,Z3326,(R Z4783 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5276 u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z7265 u40 40) u104 104),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R u113 Z2537 113),Z3761⟩,⟨⟨(R Z298 u86 86),(R Z5608 u100 100),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1390 u95 95),(R (R Z7688 u30 30) u94 94),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u54 Z2774 54),Z4172⟩,⟨⟨(R u79 Z550 79),Z6767,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1815 u100 100) u107 107),(R u127 Z3164 127),(R Z4532 u107 107)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z7064,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R u108 (R u106 Z2176 106) 108),Z3456,(R (R Z5063 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5309 u84 84) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R (R (R (R Z7346 u30 30) u40 40) u94 94) u104 104),Z1235,Z1235⟩,(R u113 Z2577 113),Z3831⟩,⟨⟨(R u79 Z346 79),(R Z5750 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1423 76),Z7733,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u88 Z2903 88),(R (R Z4238 u84 84) u112 112)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z6836 u30 30) u94 94),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,Z1918,(R (R Z3229 u94 94) u118 118),(R Z4616 u124 124)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7137,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2339,Z3587,(R Z5148 u100 100)⟩⟩,⟨⟨⟨Z194,Z5531,Z194,Z194⟩,⟨Z1291,(R (R Z7434 u30 30) u94 94),Z1291,Z1291⟩,(R u113 Z2636 113),Z3880⟩,⟨⟨(R u65 Z446 65),(R (R Z5783 u100 100) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R Z7819 u40 40) u104 104),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,Z2998,Z4368⟩,⟨⟨(R u79 Z660 79),Z6917,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1968,(R u63 Z3267 63),(R Z4712 u112 112)⟩,⟨⟨Z941,Z7185,Z941,Z941⟩,Z2364,Z3639,(R Z5224 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5258 u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1025 22),(R (R Z7245 u30 30) u94 94),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u49 Z2524 49),Z3716⟩,⟨⟨Z269,(R Z5577 u112 112),Z269,Z269⟩,⟨(R Z1339 u94 94),Z7631,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u54 (R u49 Z2707 49) 54),Z4048⟩,⟨⟨(R u76 Z499 76),Z6745,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1735,(R Z3097 u44 44),(R Z4464 u124 124)⟩,⟨⟨(R u15 Z727 15),(R (R Z7009 u40 40) u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u106 Z2115 106),Z3380,Z4823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5283 u84 84) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1161 88),(R (R Z7275 u40 40) u104 104),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u49 Z2544 49),Z3765⟩,⟨⟨(R u15 Z305 15),(R Z5623 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1395,(R (R Z7694 u30 30) u94 94),Z1395,Z1395⟩,(R u63 Z2821 63),Z4188⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z6781,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1834,Z3177,(R Z4548 u124 124)⟩,⟨⟨(R u15 Z766 15),(R (R Z7100 u40 40) u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u106 Z2187 106),Z3491,(R Z5070 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5421 u100 100),Z141,Z141⟩,⟨Z1259,(R (R Z7355 u40 40) u104 104),Z1259,Z1259⟩,(R u49 Z2597 49),Z3854⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5758 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1447,(R (R Z7750 u40 40) u104 104),Z1447,Z1447⟩,(R u49 Z2932 49),(R (R Z4248 u84 84) u124 124)⟩,⟨⟨(R u15 Z621 15),(R (R Z6849 u40 40) u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1923,(R u63 Z3237 63),Z4640⟩,⟨⟨Z864,(R (R Z7152 u40 40) u104 104),Z864,Z864⟩,(R Z2344 u111 111),Z3595,(R (R Z5155 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5542 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1298,(R (R Z7446 u40 40) u104 104),Z1298,Z1298⟩,Z2660,Z3884⟩,⟨⟨(R u65 Z452 65),(R Z5787 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 Z1649 88),(R (R Z7831 u40 40) u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u106 Z3010 106),Z4388⟩,⟨⟨(R Z692 u30 30),Z6937,(R Z692 u30 30),(R Z692 u30 30)⟩,(R (R Z1974 u104 104) u118 118),(R u63 Z3271 63),Z4728⟩,⟨⟨(R Z964 u84 84),(R (R Z7195 u40 40) u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u106 Z2380 106),Z3654,(R Z5230 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5236 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z7217,Z972,Z972⟩,(R u106 Z2391 106),Z3666⟩,⟨⟨(R u65 Z233 65),Z5551,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,Z7485,Z1316,Z1316⟩,Z2666,Z4000⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z6714,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,(R u49 (R u1 Z1675 1) 49),(R u63 Z3036 63),Z4412⟩,⟨⟨Z706,(R (R Z6982 u30 30) u94 94),Z706,Z706⟩,(R (R Z2002 u40 40) u47 47),(R u127 Z3294 127),Z4759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5266 u84 84) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,Z7253,Z1075,Z1075⟩,(R u113 Z2529 113),Z3735⟩,⟨⟨Z286,(R Z5583 u112 112),Z286,Z286⟩,⟨Z1369,(R (R Z7642 u30 30) u94 94),Z1369,Z1369⟩,(R u113 Z2745 113),Z4144⟩,⟨⟨Z512,Z6752,Z512,Z512⟩,Z1765,(R u63 Z3140 63),(R Z4500 u112 112)⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z7021 u40 40) u104 104),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,(R u108 (R u106 Z2165 106) 108),Z3399,(R (R Z4864 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5300 u84 84) u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R (R Z7300 u40 40) u104 104),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u49 Z2549 49),Z3799⟩,⟨⟨(R u79 Z331 79),(R (R Z5713 u100 100) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1403,(R (R Z7708 u30 30) u94 94),Z1403,Z1403⟩,(R u127 Z2841 127),(R Z4200 u84 84)⟩,⟨⟨(R u76 Z603 76),Z6817,(R u76 Z603 76),(R u76 Z603 76)⟩,Z1871,Z3209,(R (R Z4576 u100 100) u112 112)⟩,⟨⟨(R u79 Z787 79),(R (R Z7118 u30 30) u94 94),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2295,Z3536,Z5110⟩⟩,⟨⟨⟨Z164,(R Z5464 u100 100),Z164,Z164⟩,⟨Z1282,Z7415,Z1282,Z1282⟩,(R u113 Z2622 113),Z3862⟩,⟨⟨(R u88 Z391 88),(R (R Z5766 u100 100) u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1492,Z7770,Z1492,Z1492⟩,(R u113 Z2956 113),Z4328⟩,⟨⟨(R u79 Z646 79),(R (R Z6894 u40 40) u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u54 Z1934 54),(R u127 Z3250 127),(R Z4684 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z7169,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,Z2351,Z3617,Z5162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5243 u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R Z7227 u30 30) u94 94),Z979,Z979⟩,(R Z2398 u112 112),Z3682⟩,⟨⟨Z247,(R Z5557 u124 124),Z247,Z247⟩,⟨Z1324,(R (R Z7584 u30 30) u94 94),Z1324,Z1324⟩,(R (R Z2695 u84 84) u124 124),Z4016⟩,⟨⟨(R u76 Z488 76),Z6731,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z3068 u107 107) u124 124),(R Z4432 u100 100)⟩,⟨⟨(R Z718 u94 94),(R (R Z6989 u30 30) u94 94),(R Z718 u94 94),(R Z718 u94 94)⟩,(R (R Z2028 u104 104) u111 111),Z3320,(R (R Z4774 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5273 u84 84) u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z7261,Z1129,Z1129⟩,(R u113 Z2533 113),Z3758⟩,⟨⟨Z295,(R Z5598 u100 100),Z295,Z295⟩,⟨Z1381,(R (R Z7660 u40 40) u104 104),Z1381,Z1381⟩,(R u54 (R u22 Z2768 22) 54),Z4156⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z6757 u40 40) u104 104),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R (R Z1812 u100 100) u107 107),(R u127 Z3154 127),Z4518⟩,⟨⟨(R u79 Z747 79),Z7049,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 (R u106 Z2173 106) 108),Z3420,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5306 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z7336 u40 40) u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u113 Z2570 113),Z3828⟩,⟨⟨(R u79 Z341 79),(R Z5721 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1412,(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),Z1412,Z1412⟩,Z2859,(R Z4224 u84 84)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z6829 u30 30) u94 94),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,Z1896,(R Z3226 u94 94),Z4592⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7133,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2319 u47 47),Z3572,Z5118⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5512,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1287,(R (R Z7427 u40 40) u104 104),Z1287,Z1287⟩,(R u113 Z2633 113),Z3868⟩,⟨⟨(R u1 Z414 1),(R (R Z5779 u100 100) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z7781 u40 40) u104 104),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R Z2989 u42 42),Z4352⟩,⟨⟨(R u79 Z657 79),Z6909,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1946 u40 40),(R u127 (R (R Z3263 u95 95) u111 111) 127),Z4700⟩,⟨⟨Z917,(R (R Z7177 u30 30) u94 94),Z917,Z917⟩,Z2358,Z3632,(R (R Z5212 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5248 u84 84) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R (R (R (R Z7241 u30 30) u40 40) u94 94) u104 104),Z986,Z986⟩,(R (R Z2478 u40 40) u47 47),Z3697⟩,⟨⟨Z262,(R Z5564 u124 124),Z262,Z262⟩,⟨(R Z1335 u94 94),Z7604,(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),(R Z4036 u112 112)⟩,⟨⟨(R u76 Z496 76),Z6739,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1724,(R Z3094 u44 44),Z4452⟩,⟨⟨(R Z722 u94 94),Z6997,(R Z722 u94 94),(R Z722 u94 94)⟩,Z2096,Z3328,(R Z4816 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5280 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1156 88),Z7268,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2540 113),Z3762⟩,⟨⟨(R Z299 u86 86),(R Z5614 u100 100),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1392 u95 95),(R (R Z7689 u30 30) u94 94),(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2806,(R Z4176 u112 112)⟩,⟨⟨(R u79 Z555 79),(R (R Z6768 u30 30) u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1821,(R u127 Z3165 127),Z4536⟩,⟨⟨(R u15 Z760 15),(R (R Z7075 u40 40) u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u108 (R u106 Z2177 106) 108),Z3458,(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5310 u84 84) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,(R (R Z7349 u30 30) u94 94),Z1236,Z1236⟩,(R Z2593 u118 118),Z3832⟩,⟨⟨Z353,(R Z5753 u100 100),Z353,Z353⟩,⟨(R u76 Z1426 76),(R (R Z7734 u40 40) u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2906 u104 104) u118 118),(R (R Z4240 u84 84) u112 112)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z6838 u30 30) u94 94),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,Z1919,(R u63 Z3232 63),Z4620⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7141,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2341,Z3589,(R Z5152 u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5532 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1292,(R (R (R (R Z7437 u30 30) u40 40) u94 94) u104 104),Z1292,Z1292⟩,Z2647,Z3881⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5784 u100 100) u112 112) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1629 u30 30) u31 31),(R (R Z7820 u40 40) u104 104),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,(R u106 Z3001 106),Z4372⟩,⟨⟨Z669,Z6923,Z669,Z669⟩,(R (R Z1971 u104 104) u118 118),(R u63 Z3268 63),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z960,(R (R Z7191 u30 30) u94 94),Z960,Z960⟩,Z2368,Z3641,(R (R Z5225 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5259 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R (R Z7247 u30 30) u94 94),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u113 Z2525 113),Z3719⟩,⟨⟨Z275,(R Z5579 u124 124),Z275,Z275⟩,⟨(R Z1340 u94 94),(R (R Z7633 u30 30) u94 94),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u113 Z2738 113),(R Z4124 u84 84)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z6747,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R Z1736 u42 42),Z3124,Z4468⟩,⟨⟨(R u15 Z728 15),Z7012,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u106 Z2116 106),Z3392,(R Z4824 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5284 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1162 88),(R (R Z7277 u40 40) u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u49 Z2545 49),Z3771⟩,⟨⟨(R u15 Z308 15),(R Z5663 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1396,(R (R Z7696 u30 30) u94 94),Z1396,Z1396⟩,(R u63 Z2826 63),(R Z4196 u84 84)⟩,⟨⟨(R u76 Z599 76),(R (R Z6782 u30 30) u94 94),(R u76 Z599 76),(R u76 Z599 76)⟩,(R (R Z1839 u40 40) u44 44),(R u54 Z3182 54),Z4552⟩,⟨⟨(R u15 Z767 15),Z7104,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2204,Z3493,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨Z147,Z5422,Z147,Z147⟩,⟨Z1260,Z7358,Z1260,Z1260⟩,(R u49 Z2598 49),Z3858⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5759 u100 100) u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z7751 u40 40) u104 104),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,(R u113 Z2940 113),(R Z4252 u84 84)⟩,⟨⟨(R u15 Z622 15),(R (R Z6863 u40 40) u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1924,(R u63 Z3241 63),(R Z4644 u124 124)⟩,⟨⟨(R u22 Z875 22),(R (R Z7154 u40 40) u104 104),(R u22 Z875 22),(R u22 Z875 22)⟩,(R Z2345 u111 111),Z3596,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5545 u100 100) u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1302,(R (R Z7454 u40 40) u104 104),Z1302,Z1302⟩,Z2661,Z3885⟩,⟨⟨Z455,(R (R Z5788 u100 100) u124 124),Z455,Z455⟩,⟨(R u88 Z1650 88),Z7839,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R Z3013 u124 124),Z4392⟩,⟨⟨(R Z694 u30 30),(R (R Z6939 u40 40) u104 104),(R Z694 u30 30),(R Z694 u30 30)⟩,(R Z1975 u118 118),(R u63 Z3272 63),(R Z4732 u124 124)⟩,⟨⟨(R Z965 u84 84),Z7196,(R Z965 u84 84),(R Z965 u84 84)⟩,(R u106 Z2381 106),Z3656,(R (R Z5231 u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17878 ok17878)
