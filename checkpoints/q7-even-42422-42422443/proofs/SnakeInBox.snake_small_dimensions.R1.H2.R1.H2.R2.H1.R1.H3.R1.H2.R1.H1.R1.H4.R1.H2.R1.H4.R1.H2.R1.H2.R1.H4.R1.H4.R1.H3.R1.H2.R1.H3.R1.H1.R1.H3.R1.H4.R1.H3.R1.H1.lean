import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s31287 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342663) (lf 134152364916786) (lf 90119)) (node (lf 1035927981061849222) (lf 8855401004873196158992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135158341) (lf 1117002666804412488) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 882786895388639244) (lf 16577896691) (lf 16577896691))) (node (node (lf 109960827576452) (lf 3506553) (lf 13288439878) (lf 109960827576452)) (node (lf 134702591025301) (lf 900815587817930792) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003542139091) (lf 1564684) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710125199448) (lf 747678904554389524) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 85771907383428) (lf 138546787147816) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581247) (lf 1135039055815114792) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942040) (lf 1098986074036666436) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105595) (lf 9003056024455457079316) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 1080987066810892384) (lf 270359) (lf 270359)) (node (lf 119310502125705) (lf 1135006070466052148) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 74769609555976) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 8117369124431514189862) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 1098987173078532166) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 7084333436405832597532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 9150593980134220103758) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867061) (lf 294924) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 105564055560256) (lf 118761349382226) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 864791188308672552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321755) (lf 1004418175557320724) (lf 6510321755) (lf 6510321755)) (node (lf 136904835801273) (lf 8560036929110215540756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14429905047) (lf 864790088998453300) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 8265042160611307880494) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 14496292952) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 891810587452260388) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 900799095143464976) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 9298059833138968330294) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080992019110461640) (lf 9127149576) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195173) (lf 115459861659686) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 8117459212916736180292) (lf 2617319431)) (node (lf 32439150206995) (lf 8264961085922410414108) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798001593970114710) (lf 9150593984532266614870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513076) (lf 134152767569932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035172900632860393480) (lf 1116982327450206224) (lf 9002984000946279481426) (lf 10035172900632860393480)) (node (lf 11585104751532957909034) (lf 1135012667535654952) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820701) (lf 1004411579695415334) (lf 6241820701) (lf 6241820701)) (node (lf 16980598971) (lf 1098979474081218580) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 963872585778118714) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 9298167915131978907694) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 122610311331932) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 13153894436) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813393) (lf 9297942718657935556624) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339946054) (lf 8265042170506912530496) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 107761266884616) (lf 1957999) (lf 1957999)) (node (lf 3457327) (lf 1044942872669356074) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133315338247) (lf 3408241) (lf 9002956971651933814852) (lf 40133315338247)) (node (lf 8929061901273685835922) (lf 927827290783072284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901705) (lf 1004411577682149384) (lf 8120901705) (lf 8120901705)) (node (lf 16577880279) (lf 14093533196) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 95668450738216) (lf 12013707411) (lf 12013707411)) (node (lf 16980074653) (lf 119852807913512) (lf 16980074653) (lf 16980074653)) (node (lf 778327) (lf 107764958822468) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 115458653700116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237020685) (lf 981897979403911246) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964805) (lf 9298023803242437673012) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 74774038544392) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 884772) (lf 3178765) (lf 3178765))) (node (node (lf 10773348927599102173218) (lf 864770298930003984) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 102158438002440724053245970) (lf 8265105220901695832128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 9127690248) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473723) (lf 7748515314347014651954) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3359055) (lf 9002983983354093436978) (lf 548883)) (node (lf 57727112241161) (lf 783712100156768284) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672078421) (lf 9150548940839411433544) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 972858889278226444) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 3375485) (lf 1098987168515063878) (lf 5033271307)) (node (lf 30239992635415) (lf 1008901980485435432) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139035) (lf 127556167467020) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456473) (lf 9932406804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 98966516703364) (lf 864786796906020910) (lf 98966516703364) (lf 98966516703364)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 14966898758) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105535) (lf 909818389160312868) (lf 2105535) (lf 2105535))) (node (node (lf 516123) (lf 1135039058432458864) (lf 516123) (lf 516123)) (node (lf 128106595131529) (lf 9298122882434240004148) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 972852292208590856) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375389) (lf 12349390886) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 14497022040) (lf 2483101701)) (node (lf 131403384938639) (lf 9150368772665060474908) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 1080981565829988436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187077582389332) (lf 882796790993436684) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301723143) (lf 783715955024183312) (lf 134154512400466) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 900822184887795752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 105015306240036) (lf 68725718605909) (lf 68725718605909)) (node (lf 9187586568371679461560) (lf 828760197903564820) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214764553) (lf 1080962877555081268) (lf 2214764553) (lf 2214764553)) (node (lf 1663171) (lf 927837186387722286) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 15570821224) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 990889780730806308) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 1080943082922639376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 8265105215404137693238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 7453286321284087955464) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 11140956198) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79187223900077411688054791) (lf 3162467) (lf 8117477227315245695044) (lf 79187223900077411688054791)) (node (lf 92487031319405306755432466) (lf 864776895999770652) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287348809) (lf 9150666047623862812768) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135043461982748852) (lf 945863679390810124) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1224996691971784712) (lf 783715955829489692) (lf 990910672525819992) (lf 1224996691971784712)) (node (lf 16845856947) (lf 981894675969933352) (lf 16845856947) (lf 16845856947)) (node (lf 123709890977949) (lf 1004421475300212774) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 7969876226739257507860) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 1135009371618508858) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 8264961099116549947444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 666607512983797768) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 1098986069003108388) (lf 3187075) (lf 3187075))) (node (node (lf 15101075617) (lf 810727103401459728) (lf 15101075617) (lf 15101075617)) (node (lf 113813078204559) (lf 927847081992372288) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 882780301003620360) (lf 7584210991) (lf 7584210991)) (node (lf 3277107) (lf 14093533226) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2751602697) (lf 3506545) (lf 9002983993249698086980) (lf 2751602697)) (node (lf 64324987412501) (lf 1008892084881096732) (lf 64324987412501) (lf 64324987412501)) (node (lf 136903762043081) (lf 945860934235734024) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577650871) (lf 884748) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 105557411561507) (lf 12013756563) (lf 12013756563)) (node (lf 1581213) (lf 138546787287080) (lf 1581213) (lf 1581213)) (node (lf 1827031) (lf 1827000) (lf 1827031) (lf 1827031)) (node (lf 17249050869) (lf 9932996628) (lf 17249050869) (lf 17249050869))) (node (node (lf 10478164982626875817996) (lf 119857706909780) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933166964745) (lf 8855337974269622157364) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 666607514460258312) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 1098993765584617508) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 8855301925681393827856) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 8855419045659984740416) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657386792662171752) (lf 8117540244724680163336) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3408193) (lf 108863597101106) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 891820490707484740) (lf 1204357)) (node (lf 1333122667058069512) (lf 85767544438812) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 64327403610133) (lf 9298167929425630068808) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 1098959680723648524) (lf 16309182643) (lf 16309182643))) (node (node (lf 111061010333835) (lf 3506557) (lf 127556905664586) (lf 111061010333835)) (node (lf 11437512784544503480342) (lf 864790088797028392) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003407790235) (lf 122605478952980) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283609) (lf 81371108507668) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 450583) (lf 981880387217866798) (lf 450583) (lf 450583)) (node (lf 1441222253865320480) (lf 8264961095818015064110) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 942183) (lf 1099000917913403462) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 990883183660941348) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 7084252365015470014480) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 9150593965840568942644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205353373736) (lf 747672307753074696) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490077) (lf 107763280150566) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 16376070260) (lf 2483200005)) (node (lf 1974447) (lf 7600869292068403839004) (lf 1974447) (lf 1974447)) (node (lf 135804250415303) (lf 1135026961187029076) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676543674628493180980) (lf 101167015542796) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892722831) (lf 864780748316999696) (lf 134154915053656) (lf 13892722831)) (node (lf 136902151184565) (lf 900825483422728232) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718605853) (lf 778276) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615731) (lf 7969795161945964691476) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330573015638220111880) (lf 864791194952532022) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 97926681115941660810297348) (lf 1008901980485746734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1826924) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 108863999754276) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 6715398548333900709904) (lf 4362346525) (lf 4362346525)) (node (lf 7315628107) (lf 8855301948771138011194) (lf 7315628107) (lf 7315628107)) (node (lf 16040943819) (lf 8117369107938839773192) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 972868786225610790) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 118760409858116) (lf 13355786375)) (node (lf 133602945179827) (lf 8855301932278463594524) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287332425) (lf 107764958093380) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147479) (lf 107759387836428) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170760) (lf 927831143905607708) (lf 9003056064037875679324) (lf 87970662170760)) (node (lf 1581243) (lf 1135017065582231592) (lf 1581243) (lf 1581243)) (node (lf 123160135155868) (lf 122608700391466) (lf 123160135155868) (lf 123160135155868)) (node (lf 68727732084845) (lf 9002893894868871446548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111123) (lf 963875884313002048) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 7379562419573154644020) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 101164196659208) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 1098987168514752548) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 9150395787665754980368) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 9150512907644345892928) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 8560181037701221892104) (lf 16175194343) (lf 16175194343)) (node (lf 3359031) (lf 16375513130) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 1044942872938086468) (lf 79791760605864921497911300)) (node (lf 12416622771) (lf 8265105201110486532124) (lf 12416622771) (lf 12416622771)) (node (lf 136354006221000) (lf 122605478772748) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440295513) (lf 1044953867785797644) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1946329107) (lf 5637472291) (lf 1946329107) (lf 1946329107)) (node (lf 2072757) (lf 1135024762163740712) (lf 2072757) (lf 2072757)) (node (lf 12986944728738600517664) (lf 13154115652) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056891) (lf 8560235087493820203028) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 131952334995540) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259970569) (lf 8855364995867386429492) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 7453151213295266594824) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 1098999263142838308) (lf 3522833) (lf 3522833))) (node (node (lf 56628003266567) (lf 8855337954478412857360) (lf 56628003266567) (lf 56628003266567)) (node (lf 8929206034056095482002) (lf 9298167925027583557696) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194345) (lf 990866692060708872) (lf 16175194345) (lf 16175194345)) (node (lf 3522881) (lf 7969903264829696196658) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 1044942878038360132) (lf 1335431)) (node (lf 1433647) (lf 1080949679992406044) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1008919572671791182) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 12348325900) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1946296333) (lf 3441023) (lf 9002983996548232970314) (lf 1946296333)) (node (lf 101717107859607) (lf 1008905279020367912) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 1004413777510744084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 7231871355800711905300) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159251) (lf 1135002774548742190) (lf 12282159251) (lf 12282159251)) (node (lf 12953526433) (lf 864786791604420654) (lf 12953526433) (lf 12953526433)) (node (lf 106994141370981130044981282) (lf 1044957722653294666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 344100) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 783705503087001616) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 9298276004821570879540) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 7969741112153366380552) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473695) (lf 108862791794726) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1099005864776204392) (lf 13221568645)) (node (lf 16174817425) (lf 8855247889082935050268) (lf 16174817425) (lf 16174817425)) (node (lf 9076798002144061571270) (lf 1117024657037197396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028069) (lf 1098976173398310924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 981874338628845584) (lf 15570141288) (lf 13892706439)) (node (lf 136352328261814) (lf 981890277923356712) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389402717) (lf 14966161444) (lf 8389402717) (lf 8389402717)) (node (lf 8255135803) (lf 945857086750343188) (lf 8255135803) (lf 8255135803))) (node (node (lf 1261056276323008520) (lf 1135007172595253302) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1026930679425286276) (lf 8855401021365870575662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 122609640243282) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 127555697704996) (lf 17249050817) (lf 17249050817))) (node (node (lf 794657) (lf 7895990169053459496976) (lf 794657) (lf 794657)) (node (lf 6241689613) (lf 1080966172667183162) (lf 6241689613) (lf 6241689613)) (node (lf 8389501035) (lf 12349145096) (lf 8389501035) (lf 8389501035)) (node (lf 3260715) (lf 1098969576329019430) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 134153572876356) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 8265042150715703230492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120901717) (lf 105012487602184) (lf 8120901717) (lf 8120901717)) (node (lf 16712130803) (lf 13556596748) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570256915) (lf 1008895937198424092) (lf 5570256915) (lf 5570256915)) (node (lf 12550840477) (lf 1080977167783411752) (lf 12550840477) (lf 12550840477)) (node (lf 138553499295900) (lf 1004411580500721714) (lf 138553499295900) (lf 138553499295900)) (node (lf 14020102025499227619436) (lf 7969903248337021779988) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8043618171440365453450) (lf 1116998271643877440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 8043645206227906461748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 9126903816) (lf 7449927719) (lf 7449927719)) (node (lf 3408135) (lf 14093533220) (lf 3408135) (lf 3408135))) (node (node (lf 1466531) (lf 7084387473004291375120) (lf 1466531) (lf 1466531)) (node (lf 50033618231379) (lf 1008911876090396736) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 115457848393736) (lf 16040943791) (lf 16040943791)) (node (lf 3506487) (lf 1044936280565940274) (lf 3506487) (lf 3506487)))) (node (node (node (lf 900799099506311300) (lf 3375481) (lf 115462009143366) (lf 900799099506311300)) (node (lf 16443154611) (lf 9298167905236374257692) (lf 16443154611) (lf 16443154611)) (node (lf 104576584825608357357961290) (lf 107764957872140) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070710259515496) (lf 120953527566348) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5704687637) (lf 123156241842216) (lf 5704687637) (lf 5704687637)) (node (lf 532543) (lf 1080987063388209192) (lf 532543) (lf 532543)) (node (lf 141302345474265) (lf 1044942878508122180) (lf 141302345474265) (lf 141302345474265)) (node (lf 1007727) (lf 972858890620960788) (lf 1007727) (lf 1007727))) (node (node (lf 14832378013) (lf 1117010366271782998) (lf 14832378013) (lf 14832378013)) (node (lf 119310502125765) (lf 981883680853753908) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500754985) (lf 8117233999950018412552) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293461) (lf 882796790993469478) (lf 3293461) (lf 3293461))) (node (node (lf 127005875364007) (lf 1008885487811330064) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972369429) (lf 9298086864632337252424) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 1098953083654602760) (lf 7852679251) (lf 7852679251)) (node (lf 3162439) (lf 118759201898546) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3424585) (lf 8560235103986494619698) (lf 155655)) (node (lf 8486322024707295297670) (lf 9150548910053085855760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734814781461) (lf 1135017065582329928) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 909808493555515404) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 3539321) (lf 134153707094086) (lf 1138699)) (node (lf 16443154581) (lf 927837185984806952) (lf 16443154581) (lf 16443154581)) (node (lf 121510733439131) (lf 778252) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554793) (lf 101165002162196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 98966516703378) (lf 810743601377476654) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564859) (lf 1135043453861691432) (lf 1564859) (lf 1564859)) (node (lf 1013431976714764448) (lf 1099000917779185732) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105591) (lf 91262283989028) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 1117015863829921888) (lf 270351) (lf 270351)) (node (lf 128106595147913) (lf 8265105214304626065460) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 801715503818375176) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473689) (lf 801732000385220646) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1089541) (lf 3359063) (lf 13557497930) (lf 1089541)) (node (lf 11745419407) (lf 783712102706954268) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254343) (lf 9298167932724164952142) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305913909) (lf 127550328438796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301739535) (lf 734172510832263184) (lf 120960372670546) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 1008906378532012072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 122605479493652) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 747678909252026388) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 963870385950048390) (lf 98961684070435) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 8855337970971087274030) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 14967046232) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 909824986230177828) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 79170474672144) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 963870381587464246) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117020816129425608) (lf 1044909887320309768) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227941) (lf 118758396592166) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 8560181070686570725444) (lf 4764803079)) (node (lf 63225878454323) (lf 7084387479601361141788) (lf 63225878454323) (lf 63225878454323)) (node (lf 1777753) (lf 9150666042126304673878) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863540) (lf 891820483057057804) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 9003002015344788996178) (lf 10035172900632860393480)) (node (lf 11585104751532957909018) (lf 927851479636181032) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 12819152934) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315739) (lf 7453367392674450538516) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644171) (lf 1008908582051905594) (lf 3959644171) (lf 3959644171)) (node (lf 56630687883271) (lf 9150666020136072118318) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564517) (lf 127556167499880) (lf 7852564517) (lf 7852564517)) (node (lf 17248821441) (lf 945863679390810148) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329821) (lf 6862999522521609830416) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339945998) (lf 8855337980866691924032) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 7969876220142187741192) (lf 7584211051) (lf 7584211051)) (node (lf 3506479) (lf 13288128554) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2751537159) (lf 3441009) (lf 8117540277710028996676) (lf 2751537159)) (node (lf 1482805) (lf 8265069172313467502620) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584173128) (lf 909832137216704520) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16577880247) (lf 14496235532) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 98966985670696) (lf 14161191059) (lf 14161191059)) (node (lf 1581237) (lf 123151745450024) (lf 1581237) (lf 1581237)) (node (lf 778319) (lf 122608835559494) (lf 778319) (lf 778319)) (node (lf 16980599029) (lf 118757188632596) (lf 16980599029) (lf 16980599029))) (node (node (lf 10477894764999764770828) (lf 1080977171206242382) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57729259987013) (lf 900818887158333492) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1098953083653816328) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 16375513124) (lf 3244301) (lf 3244301))) (node (node (lf 10773348921001831055364) (lf 7896071233846752313360) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020455122562727954) (lf 8855401031261475225664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 134149546344456) (lf 1974385) (lf 1974385)) (node (lf 3506491) (lf 882803390747803698) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 1044932977333436466) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 810733698323644444) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133264076821) (lf 8855419050058031251528) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 990873288056143884) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033287691) (lf 3391869) (lf 115462277578826) (lf 5033287691)) (node (lf 65424633258023) (lf 1116988373152940072) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 127558314950668) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 945837291111481364) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 927837191689322542) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 8855247898978539700270) (lf 175926223028256) (lf 175926223028256)) (node (lf 843877) (lf 1004418178912763974) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 11140382756) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1135043456478969976) (lf 188431) (lf 188431)) (node (lf 128107668906121) (lf 8265123228703135580212) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 1044909887320260616) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391773) (lf 1044936279760633894) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 14765457500) (lf 4630585349)) (node (lf 1071961176664227982) (lf 9297942725255005323292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038389123694614) (lf 1117010363385823316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 112434676557187077582389300) (lf 11140382732) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301985295) (lf 810737552788455440) (lf 120960775323736) (lf 5301985295)) (node (lf 106115288719541) (lf 102260219002920) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398294557) (lf 107764957872164) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302006923448) (lf 7231925398996240449556) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5972860937) (lf 1116991671687872547) (lf 5972860937) (lf 5972860937)) (node (lf 1728707) (lf 9298086850338686091310) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 15570108511) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 1044932977064558628) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 1116971880478474256) (lf 1318945) (lf 1318945)) (node (lf 6241738821) (lf 8855446061760190873654) (lf 6241738821) (lf 6241738821)) (node (lf 7315742795) (lf 97865662087176) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 134151559610406) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 909834884116725828) (lf 9597689991)) (node (lf 92487031319406406267060242) (lf 7896071240443822080028) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6510288983) (lf 9298240000213807661152) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 972885277557686284) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971768328) (lf 810737553593761820) (lf 1044953868054364248) (lf 1224996691971768328)) (node (lf 16845856923) (lf 1008916274136809512) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766813) (lf 122606687453222) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 8117450179329202356244) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 927847087293972544) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 7084387492795500675124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 74769206706184) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 909835981346619428) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453062800) (lf 8043591143241168617488) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 131405532717199) (lf 8043708263219759530048) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449927727) (lf 9002893888271801679880) (lf 7449927727) (lf 7449927727)) (node (lf 3309875) (lf 14496235562) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4899086345) (lf 3539313) (lf 8560280149878373056580) (lf 4899086345)) (node (lf 64324987297813) (lf 1080949679992766492) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930377) (lf 990896930509520904) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 16375513100) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 105564055535656) (lf 14161240211) (lf 14161240211)) (node (lf 2072769) (lf 1008923970718318632) (lf 2072769) (lf 2072769)) (node (lf 1827023) (lf 1004411581708681284) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 134150351650836) (lf 17249050845) (lf 17249050845))) (node (node (lf 10478164980977407000588) (lf 123151745450019) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259986953) (lf 9150485879449511854132) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 6567707497755597504520) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 1044953867785797668) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 9150449830861283524624) (lf 30239724216359) (lf 30239724216359)) (node (lf 981902380672499858) (lf 9150566950839874437184) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200723052) (lf 8560262102494514708488) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440961) (lf 8117459203021131530290) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 13154844740) (lf 1335429)) (node (lf 58827831894059) (lf 963856087935942684) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 9150666034429723279432) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 91262015537164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957195) (lf 3539325) (lf 13556875338) (lf 1140957195)) (node (lf 101717107957927) (lf 900818886352863272) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 1004400583371014164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283577) (lf 1098959680723779604) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 712727) (lf 1008901984982138926) (lf 712727) (lf 712727)) (node (lf 1581241) (lf 837765193840148526) (lf 1581241) (lf 1581241)) (node (lf 942187) (lf 13556768842) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 91266713174052) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 7379400270195359711248) (lf 1319063) (lf 1319063)) (node (lf 8560262138234951729288) (lf 9298167918430513791028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 828753600028393480) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 7748515307749944885286) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 972892980581695570) (lf 4630683653)) (node (lf 1581201) (lf 810733700471226396) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 1080987063388209236) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187076642734132) (lf 882803388063301644) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222795) (lf 927831143100301328) (lf 127558113624156) (lf 11745222795)) (node (lf 105565532897460) (lf 927847081589604392) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321749) (lf 1826852) (lf 6510321749) (lf 6510321749)) (node (lf 8389615707) (lf 8560090972305744085012) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261056276323024916) (lf 100066497560630) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 125907571875973) (lf 1080959575597416494) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 16376127604) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 111063023042596) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830173) (lf 7379481334988652527632) (lf 6509830173) (lf 6509830173)) (node (lf 6241738765) (lf 9150449853951027707962) (lf 6241738765) (lf 6241738765)) (node (lf 16846250187) (lf 9002812823478508863496) (lf 16846250187) (lf 16846250187)) (node (lf 3424553) (lf 9003001991155533185062) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 120959433146436) (lf 11208351879)) (node (lf 133603213615283) (lf 9150449837458353291292) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526963769429) (lf 122608834625599) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 1098986069003108364) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 89620667334684) (lf 1098999263142969436) (lf 1204243)) (node (lf 12953542813) (lf 113255335444520) (lf 12953542813) (lf 12953542813)) (node (lf 1135030266232520860) (lf 14966161450) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889558125) (lf 108861583835156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627467) (lf 981890282822516800) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 7600923348458071916596) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 882780298318807048) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 13556596772) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 9297969740255699828752) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 9298086860234290741312) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 891787500258377736) (lf 16175194319) (lf 16175194319)) (node (lf 3408183) (lf 1099005860212703274) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110510650499207) (lf 3342709) (lf 9003056050843736145988) (lf 110510650499207)) (node (lf 101716973740181) (lf 8265123215508996046876) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354476007624) (lf 12818087948) (lf 136354476007624) (lf 136354476007624)) (node (lf 70926621122665) (lf 118754504278028) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1946329093) (lf 10939433000) (lf 1946329093) (lf 1946329093)) (node (lf 16980025501) (lf 1080983764853276712) (lf 16980025501) (lf 16980025501)) (node (lf 106390194929471084095537184) (lf 14966882372) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056887) (lf 945837292856688660) (lf 1056887) (lf 1056887))) (node (node (lf 14832345243) (lf 131948912214083) (lf 14832345243) (lf 14832345243)) (node (lf 57730333745161) (lf 9150512901047276126260) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 81372987424776) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 127550597431332) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 9298059812248247402512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51133264076883) (lf 9150666030031676768320) (lf 51133264076883) (lf 51133264076883)) (node (lf 17248952553) (lf 9003001974662858768392) (lf 17248952553) (lf 17248952553)) (node (lf 3547567) (lf 8560199075189475590194) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3293523) (lf 1098986073566904388) (lf 1204363)) (node (lf 25841409253391) (lf 1116978477548240924) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 1080977167783460942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 107756703219724) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 990902975944425546) (lf 9887580933094851559428)) (node (lf 135802102669479) (lf 1080962874132037672) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 12819005460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185305) (lf 91269397528596) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429642899) (lf 819754099167117364) (lf 14429642899) (lf 14429642899)) (node (lf 17248559265) (lf 8265006131814288850990) (lf 17248559265) (lf 17248559265)) (node (lf 1892581) (lf 14093639762) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 127550328487972) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 810727101253877776) (lf 1269911) (lf 1269911)) (node (lf 6107553867) (lf 8265006136212335362102) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803273) (lf 747672312182259720) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490079) (lf 9002902911963730853926) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 134152767570028) (lf 13221666949)) (node (lf 131954281660560) (lf 9150395794262824747036) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191327264458147414166) (lf 1135039055815114836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028021) (lf 1507340) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 1008895936393117712) (lf 134155988795496) (lf 13892968591)) (node (lf 136352328261812) (lf 1008911876090232872) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510321693) (lf 1004400584578973734) (lf 6510321693) (lf 6510321693)) (node (lf 16980599027) (lf 972878684514615316) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 864793393975787578) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 9298122879135705120814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 1099000918718709842) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 12348915748) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 8264925050528321617936) (lf 4362346513) (lf 4362346513)) (node (lf 7315431437) (lf 9150666026733141884986) (lf 7315431437) (lf 7315431437)) (node (lf 68727060930661) (lf 1044936277747367944) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309867) (lf 1507370) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 7969939303522319876164) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 8855337961075482624028) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526963769417) (lf 860285394489851912) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 990902974870536204) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 1080953531236483100) (lf 5570453523) (lf 5570453523)) (node (lf 16980074677) (lf 1117005965339246632) (lf 16980074677) (lf 16980074677)) (node (lf 1826911) (lf 1004418177570586674) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619420) (lf 8560199058696801173524) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 8265006135112823734324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 972852292208394248) (lf 7986798631) (lf 7986798631)) (node (lf 3178761) (lf 14496235556) (lf 3178761) (lf 3178761))) (node (node (lf 29139809902597) (lf 837748701165731856) (lf 29139809902597) (lf 29139809902597)) (node (lf 63227757748243) (lf 1080969471202066496) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040911055) (lf 118756383326216) (lf 16040911055) (lf 16040911055)) (node (lf 3359035) (lf 101167016017970) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900799099506311300) (lf 3408249) (lf 118760544075846) (lf 900799099506311300)) (node (lf 134702322573461) (lf 9150666010240467468316) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961242) (lf 122608700391436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515480) (lf 127550597431308) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 46732801187861) (lf 131952334995496) (lf 46732801187861) (lf 46732801187861)) (node (lf 516155) (lf 1117015860944044072) (lf 516155) (lf 516155)) (node (lf 123709890961569) (lf 1044957722250641476) (lf 123709890961569) (lf 123709890961569)) (node (lf 974959) (lf 9002983966861419020308) (lf 974959) (lf 974959))) (node (node (lf 14832345237) (lf 1135024764781297750) (lf 14832345237) (lf 14832345237)) (node (lf 128106595147973) (lf 1008905279020630068) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273269289) (lf 8559955857719852957704) (lf 57731273269289) (lf 57731273269289)) (node (lf 3326229) (lf 11140415526) (lf 3326229) (lf 3326229))) (node (node (lf 819750800901554310) (lf 1080943082922999824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132995625029) (lf 963880277192114248) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 81366276538380) (lf 7852679219) (lf 7852679219)) (node (lf 3211591) (lf 120958225186866) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 8117540267814424346674) (lf 155659)) (node (lf 22542605918217) (lf 9150593946049359642640) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158293) (lf 8265105225299742343240) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 9932275724) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 3187075) (lf 8560262136579375169606) (lf 1812045835)) (node (lf 1098979476296319124) (lf 95663149137960) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139083) (lf 1826828) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554777) (lf 882786895388770324) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 98966046916740) (lf 819750800632234030) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564855) (lf 7084360467899201519662) (lf 1564855) (lf 1564855)) (node (lf 9445746397716005191840) (lf 13289119814) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105583) (lf 801731996492808228) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1135030262339436640) (lf 221207) (lf 221207)) (node (lf 128107668906181) (lf 8855401024664405458996) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 101164196855816) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490073) (lf 9002812839971183280166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3408215) (lf 1098989372101787722) (lf 872488965)) (node (lf 16040452263) (lf 8264925057125391384604) (lf 16040452263) (lf 16040452263)) (node (lf 103366625961301253300994070) (lf 981902372551442516) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300533) (lf 7248052236) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5301723147) (lf 89619861667856) (lf 127557442535506) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 1080963973643681832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 1099000914557960212) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 9002758786880050085908) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1543675913) (lf 963869287243235380) (lf 1543675913) (lf 1543675913)) (node (lf 1614019) (lf 9150485876150976970798) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 14764728412) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 11945787428) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 963849490866176016) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 1008906378532257846) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117024664621465800) (lf 1098953083654062088) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3260709) (lf 120957419880486) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 891820485607211076) (lf 4764852231)) (node (lf 32439284424723) (lf 7379562406379015110684) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426882133) (lf 9298276023513268551766) (lf 66526426882133) (lf 66526426882133)) (node (lf 1117027414004498612) (lf 909834881834975244) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224988445433233416) (lf 89620666974236) (lf 9003056058540317540434) (lf 1224988445433233416)) (node (lf 11585104751532957843482) (lf 109956800512040) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369885) (lf 14966636582) (lf 8389369885) (lf 8389369885)) (node (lf 16846315707) (lf 107762072190996) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 9298239972726016966702) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 127558314983528) (lf 6778560549) (lf 6778560549)) (node (lf 9482761497348356702400) (lf 1044942872669356068) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15100813469) (lf 7084360451406527102992) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339913230) (lf 9150485886046581620800) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 8117450172732132589576) (lf 7584211047) (lf 7584211047)) (node (lf 3522863) (lf 1098987168514752554) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4899020807) (lf 3457393) (lf 8560262135479863541828) (lf 4899020807)) (node (lf 29140480991253) (lf 963856087936303132) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509769) (lf 9127583752) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 14764703756) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 100066497314856) (lf 12013723795) (lf 12013723795)) (node (lf 12953493661) (lf 131948912214056) (lf 12953493661) (lf 12953493661)) (node (lf 1843423) (lf 122609103994954) (lf 1843423) (lf 1843423)) (node (lf 16980599005) (lf 120956211920916) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127537679366701088780) (lf 1135020366734786638) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 8043681235024925491252) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 666607514057605128) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 972892974139195428) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414891845003001860) (lf 8043645186436697161744) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438020456222074355730) (lf 9150548936441364922432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856946281) (lf 8117513223126915891208) (lf 62129856946281) (lf 62129856946281)) (node (lf 3350935) (lf 9002893911361545863218) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 9003056040948131495986) (lf 1106053)) (node (lf 1333088032240467976) (lf 864776894657396764) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 64327403610181) (lf 8855446071655795523656) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 1044916484389896204) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 3416479) (lf 118760812511306) (lf 13624270987)) (node (lf 65424633159703) (lf 1135002771930857512) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 14966161420) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775325369) (lf 972858889278357524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 188435) (lf 95668451049518) (lf 188435) (lf 188435)) (node (lf 175930450911294) (lf 9150395804158429397038) (lf 175930450911294) (lf 175930450911294)) (node (lf 942181) (lf 1004421477447696454) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 945847186716147748) (lf 2056431) (lf 2056431))) (node (node (lf 516119) (lf 702640709391581200) (lf 516119) (lf 516119)) (node (lf 1044953874296258756) (lf 9150566944242804670516) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751456828358694338600) (lf 74774038741000) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440925) (lf 101166210711590) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 15570763880) (lf 1409392645)) (node (lf 1581231) (lf 7084360458003596869660) (lf 1581231) (lf 1581231)) (node (lf 119311441748167) (lf 1008926169741606996) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582258228) (lf 1044926379994693644) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9731956875) (lf 819744752043212816) (lf 127557845188696) (lf 9731956875)) (node (lf 136901614297269) (lf 1080966172666970152) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369947) (lf 122608700391460) (lf 8389369947) (lf 8389369947)) (node (lf 9445854496202495295672) (lf 7305712375291212873748) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5972959241) (lf 1116991671687995444) (lf 5972959241) (lf 5972959241)) (node (lf 1613893) (lf 963865983540953134) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1564780) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 97863783039012) (lf 8657969249) (lf 8657969249))) (node (node (lf 270365) (lf 1134986279256391696) (lf 270365) (lf 270365)) (node (lf 7315480645) (lf 864793388674187322) (lf 7315480645) (lf 7315480645)) (node (lf 7315742763) (lf 7748434226463977652232) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 9002956955159259398182) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 9002920942854914785348) (lf 10134560903)) (node (lf 102816619602099) (lf 8043645193033766928412) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973401673) (lf 9298276037806919712880) (lf 5973401673) (lf 5973401673)) (node (lf 8121147507) (lf 990899676335603724) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956873) (lf 819744752848519196) (lf 1098997064119713880) (lf 9731956873)) (node (lf 138001260109979) (lf 1080973869248479272) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 1099000915765919782) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298289549712696230074) (lf 8560172037099036901396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 105558753935395) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 8264979113515059462196) (lf 118211393167559) (lf 118211393167559)) (node (lf 134155989721284) (lf 747672307484426248) (lf 134155989721284) (lf 134155989721284)) (node (lf 3219847) (lf 13288128548) (lf 3219847) (lf 3219847))) (node (node (lf 1335331) (lf 8264952072126085890064) (lf 1335331) (lf 1335331)) (node (lf 1071978770998051014) (lf 8265069192104676802624) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 108860778528776) (lf 7449731119) (lf 7449731119)) (node (lf 3326259) (lf 14764703786) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40134926016521) (lf 3178869) (lf 990899677409542212) (lf 40134926016521)) (node (lf 1387172460461703188) (lf 1116978477548601372) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123159866687688) (lf 105012488142856) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440393833) (lf 1098993765584617484) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 105557613084712) (lf 14161436819) (lf 14161436819)) (node (lf 16980123805) (lf 1080981565829988392) (lf 16980123805) (lf 16980123805)) (node (lf 1843297) (lf 13153894463) (lf 1843297) (lf 1843297)) (node (lf 16980549853) (lf 7969939277134040809492) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875768844) (lf 123156241842260) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57730333745221) (lf 9298059832039456702516) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 828743704423596040) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 118754504278052) (lf 3457297) (lf 3457297))) (node (node (lf 56628003282983) (lf 9298023783451228373008) (lf 56628003282983) (lf 56628003282983)) (node (lf 1089988771729391762) (lf 8855446067257749012544) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200723048) (lf 972852293551194120) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473729) (lf 9002902918560800620594) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 945863686236028996) (lf 1138823)) (node (lf 10994736874783047434250) (lf 981870486713860124) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 9298239987019668127816) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 2818867212) (lf 2007157) (lf 2007157))) (node (node (lf 1946263563) (lf 3359103) (lf 134153975529546) (lf 1946263563)) (node (lf 101717107957911) (lf 98961684070440) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 882810540257738772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238745) (lf 747678904822841364) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838659591) (lf 1080959579020197934) (lf 5838659591) (lf 5838659591)) (node (lf 17248559289) (lf 7379562416274619760686) (lf 17248559289) (lf 17248559289)) (node (lf 942147) (lf 14966931530) (lf 942147) (lf 942147)) (node (lf 2023615) (lf 1098969576328445988) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 702640712344371216) (lf 1319055) (lf 1319055)) (node (lf 1044953874296258696) (lf 9150666023434607001652) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835915977) (lf 7231871349203642138632) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 882796793678037030) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 1098993770148298834) (lf 4630814725)) (node (lf 1974465) (lf 7896017197248293535772) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 1117015860944044116) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 11945787404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 89619862028304) (lf 14764834908) (lf 13892706443)) (node (lf 1116998273120780468) (lf 105558753935400) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725987057749) (lf 127556167467044) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 882806691967041556) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261056275651919880) (lf 1008906383028650038) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 125357748953282) (lf 1116988373153251374) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852597349) (lf 16375513183) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 1507364) (lf 17249050865) (lf 17249050865))) (node (node (lf 270353) (lf 7600842263873569800208) (lf 270353) (lf 270353)) (node (lf 7315480589) (lf 8855337977568157040698) (lf 7315480589) (lf 7315480589)) (node (lf 68727060930667) (lf 882806691161735176) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457321) (lf 1044926380263669798) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 127556503011396) (lf 13355835527)) (node (lf 102816619585683) (lf 9298023790048298139676) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288981) (lf 122604673597448) (lf 6510288981) (lf 6510288981)) (node (lf 7986667575) (lf 13288128524) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 963859940924637212) (lf 1099005860212736104) (lf 3422724115)) (node (lf 16980123835) (lf 963883575726948392) (lf 16980123835) (lf 16980123835)) (node (lf 1135030266232520860) (lf 882810542271004722) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 9002902902068126203924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 1008911880586788928) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 864790090139303988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 891787497707765768) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 972888576092618788) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 7084369458605781860368) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 963875879145603136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 111059801817096) (lf 16175194287) (lf 16175194287)) (node (lf 3424567) (lf 882806693980307506) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 1098986069003436100) (lf 110510650499205)) (node (lf 134702591025331) (lf 9298140883638609985564) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 14965571596) (lf 1794139) (lf 1794139)) (node (lf 66528306077785) (lf 1098997064119549964) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3557007381) (lf 117658683621416) (lf 3557007381) (lf 3557007381)) (node (lf 2072733) (lf 1117012562409111592) (lf 2072733) (lf 2072733)) (node (lf 12987084341976450695200) (lf 945863686705791044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 9002956945263654748180) (lf 1056879) (lf 1056879))) (node (node (lf 10805813397) (lf 1008923975214694486) (lf 10805813397) (lf 10805813397)) (node (lf 12101532535098123534344) (lf 9298086853637220974644) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642343) (lf 7748299118475156291592) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 1099005860212703268) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120682653817520134) (lf 927820693713305616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972369477) (lf 9298239982621621616704) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753663541480) (lf 1044909887589253128) (lf 140753663541480) (lf 140753663541480)) (node (lf 3293509) (lf 9002920932959310135346) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3342675) (lf 13289062470) (lf 1335435)) (node (lf 61026049810471) (lf 1134992876326158364) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400518164) (lf 1117005965339295822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329415221) (lf 108856349065228) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140973579) (lf 3539327) (lf 1044946171472969802) (lf 1140973579)) (node (lf 100617327796375) (lf 1116991671687872552) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 9932890132) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 7748380189865518874644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 864790088797028387) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 9150449847353957941294) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 14966997074) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 101167015542820) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 837748699420753936) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 900819986669961270) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063176) (lf 9002758780282980319240) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522847) (lf 111061815083046) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3408225) (lf 108864805060676) (lf 1105927)) (node (lf 1466419) (lf 9297969746852769595420) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1135043453861691476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205941) (lf 118759604551692) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 16375513196) (lf 1187857)) (node (lf 1531963) (lf 1080969471201902632) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 122607895887910) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 1044936278552674324) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378251) (lf 900822190994817082) (lf 1946378251) (lf 1946378251)) (node (lf 125357547602052) (lf 8855446057362144362542) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693637) (lf 1004423677678944344) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 134152767569956) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830161) (lf 8855220860888101011472) (lf 6509830161) (lf 6509830161)) (node (lf 7315628045) (lf 900825484228100160) (lf 7315628045) (lf 7315628045)) (node (lf 8389533805) (lf 1098979473275912200) (lf 8389533805) (lf 8389533805)) (node (lf 3326251) (lf 127555697705002) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3285391) (lf 8117513256112264724548) (lf 1122313)) (node (lf 8929043885775664726162) (lf 9150485866255372320796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288969) (lf 882810539452432392) (lf 6510288969) (lf 6510288969)) (node (lf 16712130775) (lf 111057922768908) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1116982328255512604) (lf 10134659219) (lf 10134659219)) (node (lf 1532061) (lf 1135020364117164072) (lf 1532061) (lf 1532061)) (node (lf 794719) (lf 105015306715186) (lf 794719) (lf 794719)) (node (lf 14020102025499227553884) (lf 909808495837659156) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 15944730714125) (lf 109956800512035) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 8855301945472603127860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 990866690986311688) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 14764703780) (lf 3211529) (lf 3211529))) (node (node (lf 55528894308389) (lf 7379562399781945344016) (lf 55528894308389) (lf 55528894308389)) (node (lf 102158438020456222141603906) (lf 1116998268757901376) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 120955406614536) (lf 16040911023) (lf 16040911023)) (node (lf 3391803) (lf 1098979476094484530) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109960357789828) (lf 3424633) (lf 120959567364166) (lf 109960357789828)) (node (lf 12416622741) (lf 810743593928343592) (lf 12416622741) (lf 12416622741)) (node (lf 104576584825608357357895706) (lf 122608834625548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164312) (lf 1099005860212703244) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840616371454885892) (lf 136350381572136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516151) (lf 1135030259721961512) (lf 516151) (lf 516151)) (node (lf 141302345474209) (lf 107764958199876) (lf 141302345474209) (lf 141302345474209)) (node (lf 909375) (lf 9003001981259928535060) (lf 909375) (lf 909375))) (node (node (lf 990879889489084564) (lf 1008926174237950042) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 110514274869385) (lf 1080962874132299828) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738601) (lf 666607518889443336) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375385) (lf 1044926379994726438) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981531652258) (lf 1116971880478834704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327672045651) (lf 1008916274136907848) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 747678904554258444) (lf 7986896947) (lf 7986896947)) (node (lf 3260743) (lf 127555295051826) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286739) (lf 3539273) (lf 972875383295377458) (lf 286739)) (node (lf 57727112241189) (lf 9150666003643397701648) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133264076869) (lf 8855401035659521736776) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662515) (lf 945837291111350284) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 3219847) (lf 1044943972449714246) (lf 2885787659)) (node (lf 1499191) (lf 981880382318559272) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 122610042732556) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554745) (lf 891794094777729044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810733704834072708) (lf 837765199141748782) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 810743596075876398) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 13288333382) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 101166210138148) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1117024659922944112) (lf 221199) (lf 221199)) (node (lf 119310502109321) (lf 9150548929844295155764) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 9127100424) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522841) (lf 882806693175001126) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 14094368850) (lf 1409359877)) (node (lf 16040452239) (lf 8855220867485170778140) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151126) (lf 1008923970718318676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 801731996492808204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154239495) (lf 79169333821456) (lf 14093746258) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 864793387331960872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 122606686879780) (lf 6241869909) (lf 6241869909)) (node (lf 9445854497302812229816) (lf 9932455956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5972877333) (lf 1008905283517022260) (lf 5972877333) (lf 5972877333)) (node (lf 1630403) (lf 9298059828740921819182) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 14967079004) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 972875381952888868) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 1008885487810969616) (lf 1564815) (lf 1564815)) (node (lf 1053962173196812426) (lf 1080963973643927606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117024664621449416) (lf 828760197098258440) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309861) (lf 127554489745446) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 111063828348996) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 7600923335263932383260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973401685) (lf 9298167939321234718810) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 13153894412) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224996691971784716) (lf 85766403588124) (lf 8560280160873489334360) (lf 1224996691971784716)) (node (lf 12550824091) (lf 963880277192015912) (lf 12550824091) (lf 12550824091)) (node (lf 139103322218715) (lf 1004418176765280294) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250203) (lf 7748515297854340235284) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 1116994973108994106) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 9298276001523035996206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 134155384815724) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 107759387836452) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 7379508356586416799760) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 9298059838636526469184) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 8560172030501967134728) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 13556596778) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1140924421) (lf 3482023) (lf 972885278900027460) (lf 1140924421)) (node (lf 64324987412517) (lf 981870486714220572) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930391) (lf 14966390792) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 15570108428) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 102265520603176) (lf 14161207443) (lf 14161207443)) (node (lf 16980123829) (lf 136347495596072) (lf 16980123829) (lf 16980123829)) (node (lf 1827035) (lf 1507423) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 127553281785876) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875818004) (lf 117658683621460) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57730333745223) (lf 8265042163909842763828) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 6124985639985762959368) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 1044950569250865188) (lf 3375377) (lf 3375377))) (node (node (lf 10773348927598900822020) (lf 8265006115321614434320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 133605361377491) (lf 9298122889031309770816) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242088) (lf 9002956938666584981512) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375425) (lf 7453376416366379712562) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1098976173398786098) (lf 1138821)) (node (lf 1333122667058085896) (lf 900805692213231644) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 48933972254741) (lf 9150593976835685220424) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 81371108376588) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 3441021) (lf 120959835799626) (lf 13624369291)) (node (lf 11437512784544503578646) (lf 837768490630152232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138003407855771) (lf 122605478903828) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283625) (lf 1044916484390027284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 188423) (lf 963865988708352046) (lf 188423) (lf 188423)) (node (lf 1441222253865320480) (lf 819750795330633774) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 876647) (lf 122608834936902) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 972868784883023908) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 6641530507245635469328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 972888033719779464) (lf 8855446060660679245876) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807751488355205487591464) (lf 1098953083654012936) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473693) (lf 1098979475289178150) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 1507436) (lf 2483134469)) (node (lf 1433745) (lf 7379508363183486566428) (lf 1433745) (lf 1433745)) (node (lf 135804250415315) (lf 1080983764853276756) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434528969722038816768052) (lf 1098969576328445964) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 14496399448) (lf 9731956871)) (node (lf 136902151184567) (lf 1116994970222805032) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 122608834625572) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 97866467393556) (lf 2056315) (lf 2056315))) (node (node (lf 1261025489326342152) (lf 837769597188259894) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 5704851525) (lf 981880382318870574) (lf 5704851525) (lf 5704851525)) (node (lf 8929278100447367282850) (lf 884831) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 107764488110116) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 6641611572038928285712) (lf 2214830097) (lf 2214830097)) (node (lf 5033730061) (lf 8265006138411358617658) (lf 5033730061) (lf 5033730061)) (node (lf 7449960491) (lf 7969795155348894924808) (lf 7449960491) (lf 7449960491)) (node (lf 3309863) (lf 8560262118987189125158) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 115461874925636) (lf 11208302727)) (node (lf 100617462112403) (lf 8265006121918684200988) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120901719) (lf 122606687084582) (lf 8120901719) (lf 8120901719)) (node (lf 8121147495) (lf 1044942872669356044) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 864780749122306076) (lf 1044956067077619804) (lf 10805715081)) (node (lf 1126004372998078618) (lf 1117002666804314152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553499295962) (lf 107764957872170) (lf 138553499295962) (lf 138553499295962)) (node (lf 2072701) (lf 882786898073387028) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 105564055699520) (lf 12550627475) (lf 12550627475)) (node (lf 113812943986823) (lf 9150422829054728552500) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 801715503818178568) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 108858899480612) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 8855247882485865283600) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 8855365002464456196160) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 7969885227341442498568) (lf 16175194347) (lf 16175194347)) (node (lf 3424565) (lf 15570108458) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899282953) (lf 3277173) (lf 9003002007648207601732) (lf 4899282953)) (node (lf 1387172460461588500) (lf 1134992876326518812) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136354476007638) (lf 122604674187272) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440393817) (lf 990910671452045324) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1220629) (lf 113260637044776) (lf 1220629) (lf 1220629)) (node (lf 1482909) (lf 1117010363385823272) (lf 1482909) (lf 1482909)) (node (lf 12987084341976450695256) (lf 13154902084) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1153060609606975708) (lf 8117513229723985657876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361557) (lf 123151745450051) (lf 10537361557) (lf 10537361557)) (node (lf 48933166948361) (lf 927840484922605620) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 7231790284410349322248) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 1098997064119549988) (lf 3490065) (lf 3490065))) (node (node (lf 30239724199943) (lf 900799095949033488) (lf 30239724199943) (lf 30239724199943)) (node (lf 1089990970752647314) (lf 9150593972437638709312) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200706664) (lf 8560280116893024223240) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3506497) (lf 111062620389426) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 972885284000301124) (lf 1204359)) (node (lf 10994736881380117200906) (lf 1008892084880736284) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 9298276015816687157320) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 97859890610188) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140957189) (lf 3383707) (lf 8117540281008563880010) (lf 1140957189)) (node (lf 135802102669491) (lf 963869282075574312) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1004410478975811604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 6567788569145960087572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 1116988376039227438) (lf 5838921751) (lf 5838921751)) (node (lf 2105537) (lf 7600923345159537033262) (lf 2105537) (lf 2105537)) (node (lf 942115) (lf 1004423676739420234) (lf 942115) (lf 942115)) (node (lf 1958111) (lf 12348375076) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 8264843985735028801552) (lf 1564833) (lf 1564833)) (node (lf 1044953874296242312) (lf 9298239976024551850036) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803301) (lf 91268592222216) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 9002893904764476096550) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 127555697737832) (lf 10000343173)) (node (lf 1974417) (lf 8264952078723155656732) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 1135030259721961556) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 1044932977064558604) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 963859940119330832) (lf 134155183489116) (lf 11745222791)) (node (lf 136351858475188) (lf 963875879145439272) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555767837) (lf 12818677796) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255266875) (lf 12349243412) (lf 8255266875) (lf 8255266875))) (node (node (lf 1261056276323024904) (lf 1080963977066709046) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 109964384813188) (lf 1135002771931168814) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047258181) (lf 16376389748) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 120958627840036) (lf 17249050849) (lf 17249050849))) (node (node (lf 532513) (lf 783705505637187600) (lf 532513) (lf 532513)) (node (lf 7315628101) (lf 1008908577555513402) (lf 7315628101) (lf 7315628101)) (node (lf 7584194667) (lf 891813890416492552) (lf 7584194667) (lf 7584194667)) (node (lf 3162411) (lf 9003056034351061729318) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 13154222148) (lf 11208417415)) (node (lf 133603213631667) (lf 900805693018800156) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973385289) (lf 1004393985495842824) (lf 5973385289) (lf 5973385289)) (node (lf 113038991888536552793096246) (lf 1044943972181000204) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5570207763) (lf 981874339434151964) (lf 5570207763) (lf 5570207763)) (node (lf 1532085) (lf 1008919572671741992) (lf 1532085) (lf 1532085)) (node (lf 138553297944732) (lf 891817741525762098) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658419804) (lf 111060607123476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 1080969474624847936) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 7896071253637961613364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 909801896485683208) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 111057922768932) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 819734302656217104) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 981890277923520576) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 8560199052099731406856) (lf 16040943823) (lf 16040943823)) (node (lf 3473719) (lf 12349489202) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79174032212100) (lf 3277175) (lf 111063962566726) (lf 79174032212100)) (node (lf 12148170901) (lf 8855446047466539712540) (lf 12148170901) (lf 12148170901)) (node (lf 51133398278219) (lf 122606686879756) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 1044956066809085964) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5704491029) (lf 119857706909736) (lf 5704491029) (lf 5704491029)) (node (lf 1135012671697354908) (lf 1135026961187029032) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 12987084341976450662432) (lf 1004418178778546244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007735) (lf 8117540251321749930004) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 1080981569252753494) (lf 121506840682645) (lf 121506840682645)) (node (lf 12101532535098123517960) (lf 963869282075836468) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500755017) (lf 7969660047360073564168) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277077) (lf 134148204101668) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120685952352403462) (lf 963849490866536464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 64327403610195) (lf 9298276011418640646208) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986913395) (lf 9003056017858387312648) (lf 7986913395) (lf 7986913395)) (node (lf 3342661) (lf 115460666966066) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1044943977549987910) (lf 1335443)) (node (lf 61026049810447) (lf 6641611578635998052380) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 1135020364117213262) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 111055640756236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973575) (lf 100066497421366) (lf 1098989367538319434) (lf 1140973575)) (node (lf 135801968418983) (lf 1135006070465789992) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 14966489108) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956054201) (lf 8117315071340380995604) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429642887) (lf 864790095440904244) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 900815588623450158) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 14497079384) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 882803388063301668) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 864770297587630096) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 8855337975369133785142) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465828) (lf 882780298319052808) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178789) (lf 9002920926362240368678) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 7969885260326791331908) (lf 1006706695)) (node (lf 32439284441139) (lf 819740899725983772) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061472918) (lf 8855446079352376918102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982863588) (lf 127555697704972) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 18143082815497) (lf 1080943082922860560) (lf 972892975481421906) (lf 18143082815497)) (node (lf 32439015923739) (lf 1116998268757737512) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 1004410480183771174) (lf 8389369941) (lf 8389369941)) (node (lf 16980599003) (lf 101165002752020) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 927843788759089210) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 9150593962542034059310) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 122610042896472) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 909834881834975268) (lf 17249018049) (lf 17249018049))) (node (node (lf 6510092321) (lf 9150368766067990708240) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 8043681241621995257920) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 7305793433487435923464) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359023) (lf 13153894442) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1140924423) (lf 3375473) (lf 945863681135755332) (lf 1140924423)) (node (lf 8929061900174174208146) (lf 9298059818845317169180) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120967257) (lf 891817738707189768) (lf 8120967257) (lf 8120967257)) (node (lf 16712130743) (lf 1098989367538040844) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1134996726765027356) (lf 10403094675) (lf 10403094675)) (node (lf 2072763) (lf 117653516222504) (lf 2072763) (lf 2072763)) (node (lf 778331) (lf 122607492759602) (lf 778331) (lf 778331)) (node (lf 14020102025498824900700) (lf 9002920916466635718676) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 18143888187405) (lf 1080973872671359048) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 9150449850652492824628) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1044909887320064008) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 15570108452) (lf 3293449) (lf 3293449))) (node (node (lf 10773132748219717271556) (lf 7600923328666862616592) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 102157552558725185994768402) (lf 1135012667535818816) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 127552476479496) (lf 16040714415) (lf 16040714415)) (node (lf 3440955) (lf 107764085456946) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109960827576454) (lf 3449251) (lf 127556637229126) (lf 109960827576454)) (node (lf 16443187381) (lf 864786790262095912) (lf 16443187381) (lf 16443187381)) (node (lf 121510733439179) (lf 516108) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259417176) (lf 134148204101644) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 810733704834072708) (lf 138549404860456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516143) (lf 1117024657037197352) (lf 516143) (lf 516143)) (node (lf 141302345441441) (lf 122608700719172) (lf 141302345441441) (lf 141302345441441)) (node (lf 115457138689183988937637950) (lf 1044916484659019796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 1080983768276009050) (lf 270363) (lf 270363)) (node (lf 128107668906183) (lf 1116991671688134708) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 9002677715489687502856) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408153) (lf 97867675353126) (lf 3408153) (lf 3408153))) (node (node (lf 1035923583015338118) (lf 1134986279256752144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995624981) (lf 1080973869248577608) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 101165002031116) (lf 7718199347) (lf 7718199347)) (node (lf 3293511) (lf 11946262578) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p31287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6e193835a888313a4220443f89d210fa21ec4e908790a8618282a0854b0c14152426183b2098212dc1d904b5097e0ec825e86bb0c9c1ae4359864e0d621aac32706a90d5e1938356874b0ca41d243a786520e9a1f7c32b07dd10e62748438887713a421d450589ca141224dc4e70935125e2738496892b139c24a449989ce1262281c4e50a05140627285008a0f139428351cb864e472a8cbc32b232d44662749118a26707648995121860a44828eec03b21ed476e51d8b990c862dfc04080f70c363a4a8ecc5470c81475e0bd8080a3ab04cc8e9c83f0f0321fc3c051d196fe12d45c841ff8ade07fa3d9c87f0f6520ae422882a8fab21fc3ea5101a202091a3fac62f06621fd443851a79f26469a8e7c56d0aca1a928e6c04f00b60e4a114c71b045206a28e5c05b0ade0d7205bc0b701660082198c31d0661416e26e873109e53bb63988455096e03dc8d8915b23893b2676483f7082210347634ec99dda10142008ec89ddb3bb420c905a87db0cac1f651c98822103474c4f93a3923a7420c8f92a39310142008e98a38f12dc8d251c58362470e09f8166a383101482e51bf82aa02b40d451bd8e52114c25b91b1237706cc42381670f271fcc3c951a5837e46928dcc1450d720f6423d44f789ba13da19dc039067546de2b285a2a36b17442e7852ea36720fc43ec87f10f946c626e81b3096e13ca8d7c5650b3d46b602791ab806e01da72fc3ad0776397a834ced120d20fe4830506f9dfa41bc20190c2a3531c0c38586ee87db18441f651a79d4a3eb42018f9687db03b41f651a589ba1cc4279913906211ef63f287bca347038c1f751a1a32a46628cfc0370202467600b8076a33713a4272846ea333013c100519789ce13a41f451958ada15a438d424783aa091a8c9c32b01c60fb28c8c32b07d91d7e41c875ea10b00dc03e5065864e0dfc2b18358a07f075c2b281fc9cf302841104e5d8a3207d43ab88509cb71c7c31086da9ca317742ec852e9c9b074c04382168a131d042844e3d9c7a41941b5903e9c7b0dc41b290849bff38f40958dfe9c8b2e545c6917f17310eae72283ab1c9a0eb473c43ab9c8a396c1d58e509cb70ec4722ce5d1cb60edc722518f8e161c04355518d8e421b6a8c5c3030c06181c167506d87660ebc83647f590721fd23bcc8390ef146262f985f10e3537ce37686428ef71f943bd4de7876e0ee46b04de59bca105c1ff8de69bcb37942028df2a30f148c29286cca1c315bc870518581f6059a8c1c70f0e1a1c2c0fc82a9034608aa1e8c4e501620f428c0c7430a0d45fe39086b30b7a12b436e85eb22fb222c4468860861f1c94187517b89ba1cb427a51798a7e16b40e9808703ce08548bbc7b70f3d45d635e87330e3545ce19384eb09d20d728b7c74322dd45c6345869d0e351f1e44287c6a2df13940e48508a2db02c4068516b9f0e08147975169a2d2150c29f9074a2d33d1c29d8f48a2cf03b41f8428f85fa0a3a86bc2f921ad4596193805501760d720ffc1d700b608940ff5163852643828b0d0510776398a8afc7e70f7f225c3df41a7832e069c068515d89ba13d40b2915b907a4566446878aa20b441440446bd8d7a1aec29751578b6217828aac1d703fd43860eb90e0a08f424c82b9149208d424e84983af075a39a2849d093077639628a9c5b3074a0e8400e86c30a5d45461028f60a29f37046f083ad1ba945360c380c6a297050423e5149876a0eb472351478b9217b28a2c5c903d60882883c4eb0176441a8a1cdc1228337841dd8d58a27f44fc82b83b91cd144fe1db83bd1c8d44f673290b50776414a89dc4dd037e435c27a91398fde210e4228842a26f1ae40a282c2a26b139c18186cb0e350ce601d8338a2671844076825ca26314e40f2512f8aba011c1a5512d840a221e0f1875d80e21e84443875ca257056c894c4750d5b1b3c26b46a98d5a1c0c35451279046225c3be51258416078a891c6d5082e18c20f0c1cf03c1079e0e7802f03cd216e43a885aa24319a409082a4a23f073c0f3511d880a035c07e511b8a8609ac0f351198cd2048421e511781fa1e943bbc85d0eed4456341868f0e35444e0898651026e19fc888c785108a2202084c38b00fd040e17e81110ca60a4433f87d1112e21e2040c1090022040a03fc081001a01fa887c4e50a111a26344869b0e35443688480fea2170c941c2833aa213037c06e81a8a2031f1c442886c8f57163488087aaa20f177c1e84337864a0cda86fc1d904f6437a3d8c4eb07a11d5e3ab87b08fff20e43ff5105912e217a3fcc32506791d263a487f8a2071fe4880c88510a543de19290f68f6f22143db50ff84fa206287ec01b020d206618982ba8ea31d4440c48558aaa0d223a6c74d10a943ee2c685110c511f263a887c88ff71d343fd50f9864a0cea3d6c8870f5943de2a5833ca1eb00a40128e20a1e7038408350f1910a1eaa877c5570b1943b60dc84dd00d213d4875c0cb21d321043b6c8670ed9439e08d811f0041439608e81190041438e05080c8a1c3016c100431185f20c42324c27301c20972321c6490a3e190a86fc0e10c0e09726e7c36306e20db46e750dd85260ad20f1c1cf03c5101e1fa84071ddd37ee86d90dd004a00a46fd50dda1b635940178d48a1b7009c01680311a95436686c8e730772432286cc3bb076e39ba86bc1bf061d) (ReplayFast.packedGroup 6 0xbac15d8f36a42344f45c8820d093a484290ac16922b613d2908c2eb16be0be639882f8a40b1fc4435513d94762a7489e849d240a2744034905b00fe141c0e482bb1b09416e034849d035a46fc0e48b5f06161fac3c085010886119482d5205893a47460e38506a27b28ec54e913d16d601bc90889d1035a47443c780992409484654e820d038e141c0379210a4270bac5af5211835a131c5bf8b8d01ee115c0a0813902ce483e8ac877ea27b28ec0d6820d153a11ec4e88069227a07245af830b0fde1e448e8c1ad16fe03dc04c816ca27b28ec2838b7f01ee11ec4e881ad098e2e3404c814102d21e343c787810eda443c0608443031604c223dc1ad038e443c283844308ca131c5bf8b87171a03dc089814107b2059c3c68789104e20c421386f708f508365cc820d227a4742906d1ff09ed44f6106849d227a482e0e28506a1af1e143f7492b897e2dfa228c45116fd08361068b9912562e4439181b908ba13cc42387f12416435c5af492ba27a2e649058b5f05761c940db830f0fde1fa43f2885d1255482e174913ca4130f6423d52078b8e17b2902c76d0195480e27a91ff908621a289ec819041a44f48ff520190121d9a8ffca3b035a2e645af830f0fd61ecc54e806f06be08446c2858300fe08dc5ca513d841a0d7c89e91fd846601fa8fdc5cd044147de0d791f6a3f303248ae85eca3ef02640b480cb23eb1db43c7514b8d6611ea82dc13702262e1a106d14b16be416c10651f38dba47c642e883ca3db47948edd0e9019108368ed820d22962d7c82dcb6b153a47ac5c88b9922621c940db83110fde210c82d51eb97321c940db83110fde1f943f58781038a46fc496844308ca2dfc5c38113026e017403489d10a0e13248b68b8d16e61acc1ec839b08f124b60e2910e92572e6479b84c902f638645c68e830c862dfc3598f3d0dba10141da8478841b2e648a58b5f0e4a20645b58a3b05ee0af48f6820d23d62e42106c1b1153a071c4e8806906221fac3d9820d0422155c496892b1e763c5c70c853323df16b472687bd0f3547b651d8b9903621c9418887eb0f0247ac5c8910f088611945bf8b8701ee044c09951eb8e4a06c418887ef108612f482dd05b23d311545bf514b85d2452a025c04b009a06a28dfc49d0a0d46e63a98798a1d743ac8f251a1831e213a8c0c0c70bd645763b8886aa29720648a551538ba60f4a8a5ca3b01022dfc07b8e82a27f061c0b4513d94762a740408b7f01ee3594034823313a144ee2a087f4a26312d45bf512d8ba617d2891c34d087d446e3598866a227028c06450fb827a1d1a871c8650bd541b6076861104bd41a60068017020d08a618382289cf314d487d489d83ae468244dc1b322b92266014912c912f113c88948959d9241a2446c53b22450be617c913a911744fc89e488589ce46fa43fc4df237121de1da906c867b0ca419e487585fe39e2437c4e523010c3e17c830e90cf137c8a54855863e2152422c031223520e60e79130906b0ca48a941df839e077a10bc1d3042d08560e982148fe706ec87144f589ba13d21a2c31f06890d2e18f834a85230bf414841f583a207d20f9c1d103e507de0e881f684430bfc11042c185f60b020f2c1cf03c9092e0ea824a84930754124430d85f20c32185c2f906150f8619183e0868f0c7c1a34349863e0d221eec32307b90f9619183e487bf0c8c1ef447d89be11f21e1c4e3078511e626f84788f2b1fcc3ca47f18fe61fc23e2c7f30f891e1e3f987868ee31fcc3b8418f908a063a3c8c8450f21204642288108fcb211441a476f908a1dba3c2c8450f09002e3f2800a8f531f943d447cd8fca1f323a9c8390ea51d9641c8764903720e440d486590ce2192407c867101d201643388048f83219c3e047b590ce1ed23e7c87f0f9d209e43f8826900721fc401485d911a222a419c88d1065207e446881e8fbb22343ee484b912e212a3aac8970ea920c644b88309047225c4114809912e20223edc8970fb51f4644b87d08caf217432b485190ba21ba3b1c8750ec51e76442879c8e8f22143a34815910a205237fc89d0dfd213e44d86fe909b226437f484b912a1bfa32bc8770cad146642685189093212c28c479d909214623cdc8510a311e664278518831f1e6c0c747978f32063a3cac79d031d1d663cb818e8eab1e540c740498eb20122005c75500151d4e3a9800a8e9f1d3c005474b8e96002a3a3c74700151e2e0d984dd09ea20f4446878b027e059c44586b50db620ec44b87db04d20b0a8f3c03b0ff10b0e17d82c2858b0bec162447b89be11ea213c4e1084d10ae270842a884b1384212442989c210a21e0c4e307810f1627183c487c70c8c1f144f389ba13ca277c4dd09dd13c626e84f0880f103c203505b837e416a19dc325067514262728508a333075c8cc51a38656468a8b1c56f22c547960de917aa3c71cc486b51678c22459a8f0c53f03cd44de17d9136a25f0c7c8974339864a0ce28efc549221508ae183822a87ab13ac1ea449389ce124a19ac32506690ea619483a887470ca41d143a186520e82324c1d90c910f3e27583ce879b13ac1e643d389d60f4a151c30505450a9e18282a685530c1415443e986560fa2167c303059d08060eb820083fb075c0fe420383ae080a12cc1d904b109760ec825c87e30cac1f843eb86560faa0fdc1d703f5)) (q (ReplayFast.packedGroup 6 0x11548d252c78bbe02ec1e9529d822e4a72884c17522114b1601d8104a5870b14960c7dd0fd1492e35c8b7ea1c7050425591848b4f13142de87210366492c8718a9c8b4b169428d85a693a306bc3b7879113a14afe04c81af249643a687480c68f2f1e5c0634127837a137406487670eda1d54420812709ed4af60d780f500d649b409c52bb808207d295cc06b026d4ade07a81ad02cd4ad60d9924aa5671acc36e529fa53e059a8c6c4b523194ac601b8078a55f046415052ad8226063a955c23f05854a9625a81b925494aa60708258a54f048421f518da31a47c48f252a588aa13cc8f886da953b1c8c54e529d8caa0a3a91cd29d026d203691c880ca5471e5440952a182a206a2900d20101914a7e3c887e28f2704fc35a879302d14a763c08758a1c7210437c90e28f1712f43c5529b8e9a212294cc1e9041d4a5e3a987baa52b07149225293806e0412948c03700960082947c04b00ed4a368f884f2a51700e419b52698f021fac18851b18366115407b926923614a268848104a50f14742948644a49f493c1e152859bbe361c1038d96a507151c3225281906620f293fc1b524fb01a4064527b862205a493cc7910fdd49de05180c6a4eb1fdc19844cd8e6e1332939c399220d0436087810d048e1f243a74147828e05240105271822204da3cbc76d0f2d202e419880aa4df160c03691f8a4db4894064526b89ee49a68e98138a4cf152c3225265873620241e152638cc21c6a930c39b24bf17341e1525d8c161c6a92dc58d24b31d343d052578bf61e7292ac7ef108613da929c05100f1494605085c92301493e90080c6a49b1c44115524b897a1c8c27a5249908221943b6883b0f7e02842e4914710ea08240645247827e1ad416252458e82141a921c54b21f1195e32b8518a4831c9491fc3110dba48f642e87e8a477213491cc827085148de03580c8a46b06f4035845d245f13dc8e9813697231cbc5c852258f021daa90dc1871731484e0f287f78f521fda905c7bf0ecd47d635c839b08f947ce18890d7026d47ae05583c4a3d31db406351bf8caa453608b8428a263171c90d505b81460f141b585ec9c8b02845ccc3111e6e031a5c8d233147748142f546f58b7a1c8426281410d660e6c36e86f508f91e4e36e847b8f26224a106c20d05ea083423d8b91242628ea5afc16923ea031a106cb9908f62e44898820d16be11ec5c891e923492dfe0a2847c96d71594586c04f22a92a768f984f4841b08d410649d1a29a05a223dc20d153a416c11b89d108f646fc5b5447b841a1d04586905b153a2d7c266847a961b08343a08a9d1732416c5af87251c8a0714887844323d62dfc5b5832f2416274403681bb06221fac3f788030ede0ddc3f98573161a17542fa520b846e08328dfc06d057601fc6dc513f8aca4552722ce4520b70ba451d820d0e820724283849d153a416c4e88099035e48bc5bf876901ee45640b6505b847208325cac113026d11ee51d81b108f6274404c830b20b601a43f7876f0f222e52722c20d16be2e643928a3b03620c443f787910ede131454e823713a202640348b95a27e03025c6d20f02612e1e0a684988e7315bc1ad45ef833a034223cc6b308f908361068479172217bc39c920a9257082c6f045ef862e1d1223cc20d0e3a2e5439b874317322d7c2de847913a206ec18887e90fda217443285eb0df224ac36e4479953a2e54106871d0e0a1cdc3a185ef16be2e642de847916d6160c2f4886b16e71fc45a7c1b7246111e65cc847905762dfc25f902a88f32e545cc85bd099239142e38b7301621ec41e98399069a2e1c24e84c9171a2dfc35983d90dba11e437ac7e5112117be5af8b990b7a28ec26292330fd248943f64451867e0e3a176c1570d96126216ac0f702cd0b4e388843e841b083416a8b6b05a617bc51d82ed16be11442668b908bdf2a745ca8b6b0b060bac5af81b10e5e48cc3f787e70fda1dbc3ed88650bd2451c2f68b0d0df20b7c5a7813f058a45e411789d100da032a2f4c5ef0dea17a2169ca9d172a0b545b5858317321c842de85ef10d22184435884310ba1fc491a8a3b237e2e4425c84f50dba06fc35a8b5f05a62d3a8dfc2d516d62a745ca8583173216f439085ef10c2217443587f1246a28ec0e2872105ba2d3c35a91bf0db948d65ca8b990b7a1c8426286dd0d6a2d3c91982d116bd48ce0d8923085ab2e5416a8b9124662e649098a3b05da482e5af81bf2415484e0d984bb242548ce39685bd097248cc0dc84f4a46720f4420922590ba219491442d5972a2a7491282d5099a28ea16ac47b13a206bc04c922f0ed21db48ac87ed24622d7c16a81c9169e46fc89e52318e5e0c42917c069019511ee0e391bf08f548965ca8a9d17321c842de9225038a443c8df8b7f08ca47ac5c38b5f05a62d3c35a86dd11221f9443f8b8d245b13242835225972a2e642de8721153a28ec26281ad244a274404c8069019648ae3b4876f10ba21a4914c6dd244f1be42f55225973228ec5ca85bd01022dfc07b823305763afa911c6010c893cde3b787ee841b083417a8f36a41748842598b7e88a306fc39883110fde210c22884f6899b13349055213a4264886398921f8622487689c84f4a437028c1e152198eda032290bc5470b45484643285eca27b04fc0b44f37a27a2e4451d8f37096e2dfa79bd211041a) (ReplayFast.packedGroup 6 0x97270bc2870526384c70ac5572575375e131826b04ba389470c82870526384c70a81d10aae082402085ad1cb91f363e6826904d6385a3e6c5f901ae0c8c6eb82090416384c70b8e250402075414382471c2a1f1c3e685ad10da1e6c2bc862e9baf17e406b8ac506d6375c1f0841f06b639526ebc81d0f5220e47104089811239aa6d2c55506d61632044c089217903f607e81e4811302246f143df84c609946d983df04be367415e82071bae36921efc26304ba0a4c6de40898a3e1474298851b1ec6035c0118011001e003419181cf0416078c3cf87a7102a1d7c07e826304ca022402080431f360d6c20f83df08ea0e9c1da8f9e9f3740847f68fc51f353e7e8128ff51f3e3f16149825c81132054878874900460044007800d06461d1c0438089218e0974143937b06d63f141ad841f07c20f7c288847503ea0e9c7cf829320494dee0498070a18f003c0068ff5074e0e9423a83bf07be107c1ad8fed1db70dac42a40fd81fa019456243458a3a146c007800d1dce0d1486390ba98db073c011801104ca3b6c806903905263edc10280411fa631b40f150c781ae14c401185f926f6432c7b581cf04d60d1c42283e30f4e1e9423a877910a24474318888d02b61b3c26b90c6a6f714c49bd4347839e0d1a9bdcf5f26f317e406b81cf04d621143cf87a5102a21449a7c3e10c5e107c8bbc66b08e1375e2d681e322ee39321a2c34506b6107c06b812b1bad3b6e131826504ba40321a2c345025637421a2c0d708420d141b48dd79bee362c2fc81cf07ab0f841a3d34f10890d16210844307ae25745fd812b1bea37dc6c58d5f076a0d143d38844868b108421c843b0e22068c1a283a51db604ac6eb434590361ffc1df83d5068e0d141d380030a2211d41f252d38cd24b4a9bbc35506ba01441cb47ad8f5a1e829bac60526e711fc8d153718a8a00d488f536fa69219ea9b6c5430bf607949b5c24726d31f1c3cf536784fe1a646f95365836249ea9b1c0db0bfe0f8a427d353109d4d3634c8642a6931fc4441524f8e5619ec44191818fe20c426a1c72b062134a628e85290c7d3416292851f0b4533e62de9180860f0c1c180823a99df15542c541a7860e0c040d385f5047533760fe851b26be07ea66bc3070602069c11d4cc38c0a464262cccc3268e316265ac087199d1e663ff879898b34d3462c8cb50a7214dc6554cb599f2151465a4c59a69a3164661480f901e20a265bc0db0e8d32a60899049191344440994c7388fe0fa2636c087269531ae0068017020931a693a81e498b716dc3ce4c5986060c141838c591a52316c634801704c214940fe4c69860a0c1c0fd4c5ba6920c141838cd519ae32a466e81fb006a013c62d820b249d318e12d82590a4a005c1014c5998b233e46a183bb1911317e0838c5d85ea191a62ccc7318b24c1c62e4c5998b24c1c6364c5998be16b462c4c5f875a318c62f85ff18d1318e9838c6298d30c1418381fb03fa4c1c00a852318d20e9c23f83b718d5317e1d6831d196e075442487fb26920c1418381fb03fa4c1c01e80150a46317c63183a506c60efc42a4cb7a6920c14183854f0aaa080c0278c5e98b34c1c62c4c73996e082c6394cb7996e4d246824cb799de31ce6558cb7077631ca677ccef005234b4927c3bb075a078c2aa836b00861e7c3d387a10e921d7c3a6885500e2162c0da80a30bca493a9a6ccc3060a0c1c9a6851b03f94a6e94d858ca6c316b43ce535f801a43e29aec0110ff14d6e00687f8a69b4d3466153518a6a09a49a8535987c24d5e3a887fca4b714e492d8838a6ab150c13381e4a6a7138c055818ea6a317ec99a40fd8f3e1e9c3a38779012a03f29a7c81b0f4d4d3618283070ff200340fd534b8ea61e9a9a4c305060e15bc02d8202a68f0c14183903ea68b166c35153438a92479a9a0c55506894cfe028835aa67b0e142d2533b8a964ce601c87f8a66f0c7c0218752a66b19d4208862e8fb31f643c28132a667181431f5331870a0cd2997c385265b152419a532b81da184413051df8076477a994c85b0b7d4c9e2d68e4c8ec71d8c3d15313a6260792992c66b05694c8e1b5855500860d2a990c54b06754c7e2169192a63b10b41bf856306b54c6e2ff80db07c14c660718104a62f152c98ac38706754c4e317931190a21e92985c38926154c3e2fd862ea61b18bc43987a9223d4c2e2a4833aa6130c1418082b2a60f0c141839305809e07ea981c5c90bd54b7622792dca6030bec35a884aa5ff1cbc5ccc1bb17311fde3fb81e2a4bb183c92e52fd8d6a1b7297dceb7206209ac79a52f9813206bc0b4525f8156497a97bc18708f94bd639e86a6a5e706e4035926aa5e31cf497352ef9e6e0c4209ec095027a05a2976c13f25d71ad4161486f839221ba974c66705514b9e0e28504a5cb071c88752e38e624b860de84f6a5bf195408b8290a5bb044c32884268f2713143c951f18f521e6a36fd1f10dbd093e8728021049e0a9296dc1110ca60a4296cd0370cea40ea96bc44f08b2309a96ac57f1605481e2c09206a5a70484220522f837248ba84dc1b9026d4126328867a81d70eac43b90490776426a073c0eb01ce06a286cc4b90976128453a5063a1b2418a968c45d08aa3002967c4b9097612cc53751b18e5a46c2966c7290372117c91752cb836e0c3a91fc7250d6612b491f52c9896a))) (q (q (ReplayFast.packedGroup 6 0x31b467d80a91a320ed464540a989ce13ac1d183a1001e14743fc40a5814a02a43a34d5785ea0202699c6070c8d326e0d98c7d924613d263bc0d70bf246e2636cc8b077635124aec72f0b8e06ec438c8710621248e8ff85ec90e348443f64859a47a1b6a42ac31321b9211614982b28fbb13a427387dc903718148cb47dd81c60faa3ebc32b22cd1f4e13581e48f9b31f48e58c768f9701441ab477b898a02640d78721243649ea39cc05b0e711dde39d86aa8bdf06442f743438a6a4cd20f9c81b089e0f820f8c04703e504562b28f9a80931e7404381d30f6e393410a8323102a1d1c1f183e1022a029c0f88343226e1f7402447738ee6099c1348d648ee735ac1358d828eaf445c8f043d590361f2a04ac039007602546b943478e761a8c199c7110be903662358508812b001419a8039004603641c2837b1bc6035c2fc84051b0e073c04a8ded1ba610841ea40958a8609ac20285f901ae47843cf87a70f4a20543bc885107c20f8c88e888d0c6218bc23a815b0d9e113c04a40d98072008c06c8333068d1ab631484cb8b7a161a1a3c0391b0d0cce20285f901ae09ac2a183331bea47843cf87a70f4a20543bc885107c64474446863108ea056c3568dee8667150c13584050bf2035c19983471be20f943cf87a70f4a20543bc885107c64474895863087cb073c422434784d6073c0b0911d0eee1e9442243338a8609ac20285f901ae47841a387a70f4a0f841f1877910a2044c88e9335111a18c40af815d0da204dc3be8831076a11f206cc0391bc5022692c81e2800b00e401d8023001e00342a583330a92002c00284051bc600340078023000a02242028e6a811300340078023000a10147b1800d001e008c0028405217a00340078023000a101404480d9076a425206cc20b004614c40f1879f0e92147400783a5077e1d3c28e800f074a0e9c20283f907fe003428d84e7216e34cc85890832062121c242835b07920f1c219843103521c6c27d83e48113035c28f85310a360c8c86a8f751cfa37dc63691e10f3e073c06b8023064602247db80410e8e021c7e94089801a455410c91791fa500160028ee6810b0c8c06c80850e8d00166b98e0501123bac28e85310a36001474443e58d3e11ca002c0051dad0c6e267814d09b100161d383a50416078c3cf8749077e1d3c23a88150bf200141f2841f06b63b4a002c20b03c61e7c3a483bf0e9e0ff41fb800506363b4a1a2c4730cba11b218dc20b03c61e9c3b284e706b60f241e38c9b1dca3b8c2438485086610c40d4871b09f60d1405e831b099605e426c44cb89f6132c0e543458136056c26c873308e502261da8ee88017008c008800f001a0d1400580891c0a3ba428e85310a363a247758757076a3b5a3abc5f90416078c3cf88150e920e9c1d28475077e0f8c1ee8003083e0d6c76d8ed28b6f099c75740fd8b6e162a044c51f0a3a0c8c6be8d651afe35242fc808923c21e7c3db88151ada03f46b5936308ea0e9c1da8d7081fb09c412f82bd264e35a2044c1cf0a3e14c413182671ad635b412e825f05260af46b38d690aae47ba005c51d0a62146c0118011001e0034044800b1b0e17e406b8323039e09ac07e8d61068e0f841f1841f08ea0d6c1d38d551aae15542d584770a32357442887770c624474367815b09ad03f66f0826b0bf2035c9bc91e10f3e1e9c3d288150ef221441f1911d0c624cd4446847502b61b3c04ac4d71bd1002e2fc80d70a3e1474298851b0f9a002c04a826b041607943cf87a70f4a20543bc885107c20f8c095911d0c6218bc20f847502b60584367866b08e20e9c26b90c9076a425a04ac5f901ae1474298851b06463c940ea826901fa1de440d911d0ef6010c04a87528e9f15541b58043069103f643885f9266a18bc33580fd0ee6205470b40fd90e217e4317866d0cd63d8431886d1266a035c191911d02ba04946eb87511e4a1f2c0ea8247049203f42ab85190b5a3c6207ec7bb05221f4c3eb87dd0f820b142d680870a3208543a78551014e0882005c5310a3603f400582090eae3cec7cd8f128eaf08242fc80d70a3e147428d88590eae097c42a82931e69216628f851b04ba080442ac2711e0d1d5e104875710aa1eec40d83e107c6107c23a835b074e387242ac2bd264e248c1498f168eaf0dac02183b50eae0e9c1d28475077e0f8c9ab88548eaf3ccc1498f088017146c29880fd0bf2035c28f851d0646002c131825d04be1d5c400881d10b20f841f1841f08ea0d6c1d38e1d0aaa0dac02183490b1625741cd879b0b6e3d5a70ecf4f076a3d2a3abc2bd050e1ef43ab8e1512460a4c79d93271e2d248e15e8f13264e3c0a3bdc3e1083e0d6c7a6400b8a3614c407e85f901ae0c8c3bd886d10e221cc40a877907c2447420f8ac506b60dac0328f3104e2002a3bdc53101fa17e406b851d06464cd4317866b1c2e20743bd911d158a019400582711e69002e49180950015385e2fc80d71baf0f841f1841f08ea0e9c2388f6d076a3d5207ec0d70646073c135820b01f91f362fc80d706461f346eb8e17041607943cf87a70f4a20543bc885107c20f8c095911d0c6218bc20f847502b61b3c258866b09ae11c47374e17864617e46eb8e1d1c2e082470c8e131f370a4c1004e1d8bf2035c40e83e1083e0d6c70c82711c3a0dac5b14e178eae386470b8e5d84e2) (ReplayFast.packedGroup 6 0x478a84fc69908e53cfe329867e9c3f21f44314e1b9c3e3cfc1da8e1a9c3f0eec1d68e1ea0eb3d041dd8e209cff41d484f83af1cfd486e30b879ca42703543fb521190f219ea3abc02f0ead32a62278ca8a3eb06e49354f0183763c02651c53b194547be133936ca32f117497951738e464a92722c1bb1c892276983889c9ae303a46b84c4188b2310268bc1bd1a2d15ee29c857aa2cf00bc0f14c6184d231828a2c2ff26a544de22f92d0a25702ac9304145828a47d2892c1bd2441445e17f91449c2b082470a5101838a48b287ec1b1061d43ae2aa85571f31431e04385ad0429425e23f83a6a10b01441c09084a0b719a495350258abe158438d50218c0e09d4322500d8ca60a3a7fac4c925291b7e39685bd0dbe4ad27f6c14d092d3f4e0e285029f3f066c0c9817c9eab16c41d44f4f8ace0d627a5c05503513cce7988c1108ae30da798c45d08aa300a780c30b22be21d2737c10502f939367808e4d1cde0dac82a4e4d9c9a3702780cf011c9a36fa780ce6f20793b566d08d591bc245e46c345b78b6e099413590008b6f16dc7754ead9d5a099c1328ed49d5b3ab41358fec9d673c04806826b1d653c0613382651e0139be1b8836520fd39366ef83631b9935c60d0819f1ad7497412f4983836e04ca4bcc9790896260a6a3cd4701ee03d45aa4d47945a03e45244c4188aa111c6204d3f847e09b269ec5c701461fbc3f6876f1022219482d80c89a733b947ae826b216d34662eb852e9a2f028487491e499ef028c2e383c499d707243a1850499bf023c24383a699b31c1438686ee99a71ccc3514ccd89ce4a82664c4a123c933061fc8411081e33046814cc78366059a0b4c1b302d1321e0d8913c984b0fac40dc51f26b91fde2fd824683331fdc0cc8c871ad634f41de8d3e833306643e6cd6b1a4d06663e6857310360fcc210849d09d206640d08c2514ca05f407785a9190930961f9842109ca13a461284a5184d206e40d8d1c984b13a4273842107e63092662c27504b9330640d8cf6992700c488b81e48fef324c67443318fee0cc265fc82310f132f634c8cbb84fe2062650c01121f1318606a85fb22024d4262bc7ff0f4d314e27484eb197d313e0148e6e8f9b342427584e92396331226dc4050c5d00ce2b9854f0aae155426d8c571a321f342ab855509b6315c019854f198232841328c4f1a7232f226dc4db025631823fac29304ba005c7cd44db8aaa155c2b987cd0aaa155c3fa84db1999313e27484eb19751fd62aa8557189d136e019826b194100ce2aa85570a9e15cc66f8cc9006633ac68b8cc10fea315c26d87cc8feb0e1c2bbc0391a21136e2aa855719b233342a78cdf199200cc6758d171982334c3fa85530aa2142c28884e909b6139c0138ca10af61e7c3d287c7102a21442bb8d47198e314c1f54d4781ae10141f083e30c5e18c408986730d6648ea68bc4e909d60de41aa4cd98aaa155c66f8c4f9992324c669457b84160792019c5550aae15ec01984190806345c666403399a615542ab8cdf199200cc6668699189d314e00b8200989f466c6644577850e0a4c66c80d5048d00ce2bd80330aee32823fac4e909d6314c8e58c4e8aef142c28885768af715542ab8cdf1992334c28585110ae631c465087dd192600d46638ccd080215de2bb87f5066215e490945778a1614442bb857b2625338e98881e499bf1c4c22185730e0e338c3518cdf1ae134e60278f9a9a2f206c6634ce399be13942748ce31a172dec2258b7699c709fc6694cdf8aaa155c66f8ce31999337e2aa85570ae60fdc2088cdf198d338e2aa85570ae6206c66383f90f99337e3ee8c70997733648e58cba99a7155c2aa8cbc998f13a42758cc72396342a630c57319a631c262bc4e909d631848e58c5699a7155c2aa857301de1f362d487cc99970c4c1594cbd89d213ac67191cb19791f3627484eb0f99329e103820b18ad31a601a8c68994313a42758ca699271a648cd4c718b5231c23ebcca10fae324a65cc1bd21d532be0e9853326c1326693481328b53326466985a88b0f16d42c34ca38daa18a2648c623187516a62d48cb898df17e431745a9993231b46488d17194631bc2d487dd1a7131be27484eb0aae155465745a989ce13ac0e7853918de337c2d483a098df021c017853909ce13ac3b0879f03c6079c737820704c631bc6658037235a02f404d815b21fa0e8a66fc3230f6e1e7472685ff0bf20af466f827b1a8d226602088989a2f3264669c3bb015233ca668c3130475324664c8c9119a6139c27583a10a3a479c1dd8cd099cb036c1244c999a2e326469883b519c93c5e01b919d020933966728f0982f63b6e13e80809cdf14e48924d0f8a72078a657cd0f2396332a653c5570aaa329c8e58cae9ad713942738d6a993332641da8ca29c3b1394274846c9a2f345c1d98d149c2f1df409b4defa5460f0a6f4c811078533ae27484eb0aae155465fccbf239633aa686c7dd19ed332627484eb1992472c6864dd7806e3446027807c999b13a42758ccd239634426a0c0e104bd345e68b83b51a81360e8ff85ea83cf14e40f3427b8c0e038413d825e9ae335c427284e91acb35946154d7189ca13a46b04d6b8dda133a6b4c0470aba0d226b2c44b1869358622f92d6808b01143a34d45a3aa13ca68cc05122e533ee00883ea9917181c12f4c6d9a8a)) (q (ReplayFast.packedGroup 6 0x513e1b28e56a89b44e48f152158e5e179c825d205246121de0c981a301a10eae0de921481d70eac0758877077a0ee4825414591020512a25c62126924b2a6f4cde90fdd485604c84bb24294d269a4867ca73741b496941f5808e07d2824c1132736412216ac4c305a950ae227942aa89316f497e4b8789922e1a0b6c0f502d9511e26284af098230c2a22c1b7035a2642a21c1ad01ea4e72a20d02d0cea40c2a1fc1bf09ed50f642e86d6a43f1cc490f543b81da0fba9fdc4c70ddd4e0e9c1910ea26f06bc11f93fa986b44dc61a846108b22ff2672c5fb19c94e7611f929e8e2f1c6438b8711055206a49ce9306a51b12f4946539d8e321c5c072939ca873038c08054378ace0d72767c3af1d9d2a762de8a9c90ff2d5c5a58b5910fe2d52a1ac0b1079d50ce394872b17d9373e3958dce910f00a444353358e564cd2a18c459089e2fea615c44d08c2115c615542f9bb641441b2907aa7e7376c82883712159178628d85e0a7d34fcc9f4542d835a293aa15c11327e9505e395872f182505b6a0b927902d9178628e85e0a85316c41d2542780aa0d62a12d1ff1d5930d689b8c3508ae303a6adc3711ab5508e00d8100a843117c22c8bd8a83f12ec8d253ff81ee130c391845527fd507622c937c9c3f387c33e482b90561fba9fbc1130ca211649fb45dd81ee2a52195c4b727fd0c9e388812106564b4c1938e5103ae0764154432b8bb21774388832b27de39440eb82a8a6ef4ddc1c6541b83d64b7a6a2c7231a8910962018424a833157c2d0480d896e03dc22a81b500d613c48e9883d030a2032a0bc1b106214dbe29285290bc1396e0db872b08b20c3c25f936f0fd21bdc42e8e5a991306b46448310a6fb03dc0db84c3061e32263f587ef0f021e449be46538222194c6445415832610f2a09c13f228950460b38163281f0ecc92f540da6021f9a08ec2a5054604748aa5405a80a0aa29b7d2cb0c424dba23dc4c308f5502e233905aa81304fc8c2540788d64b926a2c1b908aa03e425a8d44a80b066c1675403869a10e2a00c1d703b20a8a9ffc1ad09e620fc41e878122b24df69be8132a7fb157c2cf53fb89864a7e976813f253d4fe6014875d189d34662ed8d18a3a712dc07b84f123a604c2779cef307ea3b3a9fac1b727e94fde07c862319114fd607a8c98a7e70cac1938438a7e315d43ce53ef83b20cac308852e9e4f09a479353ed80b20aa209cc0f902714fae07c85810e4e116409cc62302714fa6873843e8d031814322467d8d021bcc33e44ef8e4613ba9f3c61f0db5487e0df921e89df12e427753e58c461884574416982d213c29d6c43f275a10e29f1d19109354f8660b8c030c462db2895d0ad20a20d8c83d480b828a202c89553df81f228429eec0f901ee287a406d159198d045e0558117101911ee36d847b02cd4f6e0898f20a7b3189c10653d78c42187c54a528da51a4bf2406c3410caa203220ec4bf065e03e4313841d02654f563ea828ea7a740b480e83632025107620e881f0efd487639881b70972487496553d181ee05aa907d20f025d3226644867aa79f1ca427b53cd82f64f0a9e5c12105514f1e9e593c714714f2e07a80f716f94f2607b861f19514f1e07c8a6aa76f1c1438893b6a37746ec27a53c5855e1a92795c1b9036a269a759c72915fd3a1e7598e871e563dd29e1c5b71ec63a241348f2482d3456c0b4535182fe4d429e0cd591cce0dc47234f2b84d209ac79553bf8f5e07c29dec723096a13ca406c80d07894eee1ec8426a7734ee4609845718714ee6230845917fd4ede23586a2a24f449c09b53b5897a46929d9c11127363cfa9d8c46520b54ebe1978376a75b046c1f7414980360524737500d822240329d5c0f713054ea624c849302a2464290fc4bb243d4e9e86b89828853194421453a58e5a13da756c72d09dd3a1e7598e8e9c7b3ab47434dc39c7a370a9d1c55524b54e862258c28a70b4e146f0539f8e4a3c829cec0e903514e6e8888136a7331b44425539781aa4d2a9cac157029e0fba9c9c029189e0dac021875ca72304dc888867aa71f0484153538d88ce1aaa03cc01700f14e2e6f090b906d642029c4c45d25c14e1e6fa907106ca421a994d3290f454e1682b8365210107c62ae81f0a707064c21f53818326443a9bfd0131b724a9e1b2901c82071184081509da13a39ec1d790709b673a5c1338ea49aff03a4983488190661fa23c2c6a1254d1dce35085a4830303d4097417f8ee635fc1328db282d705ac0bf816c82731a044408785026b04e40c08134a37b03ec8de537d830a059a3c5c7230f153d3e9ab805b0bbe3d3a8f9c72b1e413d4602b82009e4306dc8f94e879ea23a1c1348f20a6f741b41544f579e8e38941d78f56a6f32bfc2278aeca6db2b9422a8af8a6c32fbc22a8bdca6bb055c167535780b645529a9c27f0d320aea951c05725454d463b98d8ea66b06dc6e7c311269219fa648c6211921370e6f58dcf1b854c4e02c843306b54c1e163825ea5e71c7c310867aa5af003c00a807ca5a3194c08891a0a54f1a642a6404d809e013415452a58e5206e422f84f68fff09a478247af8f5e1ffc89752a385320802950c3b5078549ee2278b94a45b06fc916526b889e44ba92ac1b724a947568ea84f6a4c30d04214525588be48b291dc0e104b941161b58371208948b63989221a4aa) (q (ReplayFast.packedGroup 6 0x448aaa9c38d26720e52aa8c2ef09b1553e2a3863eaa9b152c19a554b86f60cd2a76c7050e0653b20a8c1510041552621d843903461c441e95547838245b2a0ad4bb0cba5052aa2d1590fd20c42179c2f309a1550e0d184408d871b0c363852eaa8302c41e9553f811e0e9aa9ec711078e1102a9dc013003e0402a11c00f284554e6216847f212e14a41f45537845e4d5aa9ac73d0a0154ce39b92e4aa631cdc280552f8e7617d2a96c65d0d4554ae00b8100a84f0e1c03f525380720df492943c98792509a879c03b21e554a61be8336a683003c03b4c5798ae4d022bdc26b0af5137e232916e87bb137c27085f907b94d0627184e12681549e3a49322aa4b1d0489642478bfe091aa91c79f189d200640087a9189d1f0e05587c2aa43131c437551f8c6a18e468c551d860a197c38d4897836a01a444b551b8e5e5362a87c05b2a1d3aae2cb85930a5d3a16742826b04ce3aaaa8cc1b501ea02640b5878d0f1e1e043b69517825e54560c580c2aa2701ac4cd551180d2271aa87c56f06b13c7e332843e9d0b3a141348f1eaa1b148c28e85a2aa17497412d53bf88424efa9f0d3e127b22d8c3108c00a61b150c986550980d2283a9ecc61f27b1541e30686090e355416330871b0c1a1102a81c5650401180630186010e35540613f86971be50f562fd80db0fee0f541f054ff8d820b3aa7ec6b309521b5a8fdc0ab23f553ee37d867ea9f345643f4830aa4431cbc0df9220a9ef196c32c852ea9eb0c440c587eb0f024ae2a79c33f258d53c62e385eaa9d306eca7454ef8ca2113c33f54ed869a448c0d183d2a9d706ec03494e9a5de032286bc0692136435c8f154e78226194439583110fd61e04413887d13064b74202867a8853044c2278428a41b48348a352b9836a4ae2a72d0d72461538e2ca94e28d771afc35d870b08d2334c31c93ad06a21af2970c72d25c1538e2cc86bca9c31ccc37754df8df617b2a6ec65d087d536e39e846b0a0153662e480a124dd535e2a490f8a98f531c562456b8ad61c6a9f2d3e5041a2b9c3138b02a9ab15fc54d54d383ae08aa70fc57f1c3e50c2a68d24d0551533e0dd83109a7b06ec3978d3d062150c639394308f87173492f87c3044153360dd9348a99718141f44a3b8b8e28eaa64c35b00aa1ec2a63cae70afe2b92a62c03b066d530e3928859259553062d983a08207161408154bf8e1a1c042fa54578e4e515a9bdc12120b644649ab937aa97b165c2c986bc8f8720443e154bb8e7a443a51dc72f14760c32a5ccb7d16aa27244ae8b6ea697073c102804103bf4d2c0ef4c9b8e5a326aa5bc187078552d625b849f149952ce20c9274a963160c2f445378a8a14daa22c1b5288950ce3939432a3d717348f5457b805215eaa57c53f22cd501e39e9406a71f19a49c753578ade4d5a1efc02f07bd37be2718dee83e7035c0f94c5f8506317a086c1110219516ea1490469e9f516c9d245698ad23d3a7c7d02d1f12081c79a4d65a05e38ec1dd90129ac33e3c1038f3c9883004400b807c92f331046b08d6492eb25e422f844f12e952b62af85490b4152ae10794a98f661faaa53c5b107415296a52903d06ce4152a52c36d06c241faa51d0510772398aa50c013003201f2a4fcf5b1f46081c8565215836e4852a4ec34d20b5526e44a8ec9081e0fd477a53a1a74230caa4ccbd9149212945eb5497826e525686b830aa927013ca3e5475895e12ec6165465811e123624681589c93101472450d1873e13427d9cfb328ea3a4a7d9c40108323a2a7b8d0d11ee2081c7d94f7da8ca3df2a48d0a520f20dac6ec4ead838e45b26c1c72d1b063ab2a47c44b17c54e8622a93a0a4071cb490185eaa91b111c575548595620be456551518a720dac021875c991303dc6444d999bd636641038d889f6b3ea48a88de09f6337b47d882051ed9368e6d191791abd366e6cd8fb51ee608146fa4d9ba90a36341038d9aa90b082ca425205a40a48c2a45c06f026d35566aa83631abd52262c28583187148169029454a1870fe420590c29c5b388c1028e2ca37308147c74047808e46e26a6cd4d040e357a9b8ce230412384a93ad3710a8a00d493a548791ea112c47c54859e2608247b954839d6a3b042008eb8a90314e486a4f8b9e0e36146c9cd931b753c1e29e8f0704123ce229ec20b040a3e2a29bc53d0a6e3dcaa3fc5390a7e1514838547d8ad245526c9c2071b2551ee2ab9479840e496a015c02b227551dea3b8419080640d2a3bd01b080a4052a3ac4031ed151ce2fd86309b23368c1038d90a8e317e43184f439e863a142028f48a8df16049a44169836605a2602c447180951b66ed820b1eb531f63968c7ca8d70be460654699bb63d6c1028fa2a8cf3e2479a82051b71518615c827127954a16a309284a8cb11742308afaa8c718ec6694f7d959e2b142298aca9e373c6c104820b1e053c6e78d82051ef95186a30820904163c2aa30cf5f040a3e9a3aec0290eba0792a2fc3c722ad50ee308943aa8bb14fc0f24f998a7a45a2615c04300823e62604cc2b181150b60db942ca8b71cb44915421827e4d929b0d42126c150b60dc942ca6931cac9a48310a8b3039c1f54dcf8ca2373aa2bd3a50afe248aa18c57f0bd93026a188c01088e3022777ceef08023b2a663c141094a331aa2ac72f0bd5514e75691ffa3fe17a2a28c0e10201) (ReplayFast.packedGroup 6 0x1c6c24584ca849b093415d558982a60242ac3d0512162106477151bb836612948dd5585894212ec2598a669d0b12e42598ae890db3a144365523838e52eaa60c45f0222426a198c5450661523e30286469d633bec74682671d61114e54c845315294f3e22993cea8ff29ac5ed8c33276a30ea9ebc7330d554f3e22f8ae6a797441c3fe514da00a19d467e5127a91e2fb232ac6550226449c8a653738e7a24b2998c455187d3d1e30283ee9e8b1c4438286aa8a6f51fc29b8f470a663d12198c0350661483639f93d6a3971d34ab7517d82f6041a802ccd51ccd3fce32f82a89fdf197421e4fe788fe1352056c0b1015a0e920f9c3f903e531a62a28c689e9341b48904f29889e044c89384289e47174ca1b4005866e001419a4eaf8e7a119c9724e798b061cb422e920c9b5306f49e7480f8ca2113c08985c701460f0c407842699c31b5c8be85e6918f19a49e5486d99c23d2240bc47f2875200636482ce87b7010c19187490e8e0f6c99147fd918e472a005c3bb00163f7a2c3c5b3090a0e9a265d50707dd03f624294c08017002c40b8801063e002c1da83bd06be3fec7578fef23ce47749a185310a3e40047fe93731e4a15547fb81cf000e17e47fc83871b56082c62795230f421e743a680fc800f10842aa831f0cea0fdc2fc84cb000e000c1a587fd0e921fec42888531092161c3144801877a0ed40058817100214cc1af8ffb1d5e3fbc7f491e723ba0df41bc851f200236ac7fc8f25041619d4a5787a50f4221443a685910b7a39e41fb93731fed205ea628eae90033ff41bd8fe88d5b17e498644cb8bf2155429d84210cea0f8440b88150e9a21b4356400b876a0ef4005801100361fe428e84cb07ae561a265c4cb1fe2002c00887f90a92152c19b80d3099603bc22183791e4a3ff49e18fe91e464e4c04c8756801736a4265805d01de0ed41de8fe71fe6110c99788011e520cd4aa6833700163fda794c3bd076a132c6d48ff308862004997802d06f23c947fb8f291ff93fce2658ff182563fe27f5c54b0c8d3f9e6d484cb076a0ef47f388011ff23c8e265802d1e460cd499883791e4a3fdc794cfe9039e313c19180d700864e4c3cf80930e8d3c8e2a59001080a3fda400d1911e4610b44008ffb1b5a4cbc7f94f239fe236b48024801a322107c4008dad1fd63ca2400c8011e453f9e6d483b5077a0fe47fb8ffb1b5a3fba400c8011fcd3fae7f5880190024c8a6d4c4cb0a52147c3fc8335001e36a4ac255879ff63fbc84b8ff6ab0b0ed49988f251fde3fe462783a506f21e7c1df8fe90e921d3a998cffd26623fe26d4c12b099703bc1da83bd1b5256146d5835f261640cc01c837d1e4a3ff47fc8fe921ee14fc2aa93c32002478433a87a50f4221443a684cb0c6556166d5903300723fe487b8411200136c63028dad88fe0fba6d4c33525160cdc28e8db11b52003c00290971b594f9613193e49e6f3cdc0625251835e0264928539ba7364482ac1c51d0a52191a9c9c20b272556062a5835f066955fe2598b92aafb02f411d526389d2498a130d25d04c133e63908cf883071304a0440cb84464552062c0c50306032aa6fc7270fd61fb443e886529be19faabdc2fd02221e52abcc725028212c49b2557781464bfa900c0a3240233daabac663054e0aa412882baa50313d4940847ca58748cc09f92c2aae711ac8b755718dee0b0aa41c2090cfd51de24e886ea8931c84a24540d8a36149432351ffa3fe4792905c1eb0142172443a920b01914f5e157934b8cbe1aaa995c5c912471cb449192e0a61312041f45269a8ee520a081c1eb020545862ed933ea11b4f5c54f4cfd99fa39aa819c3872515405e328930110f253ba7f2d12108e13aee09a81b724d10c961929046848f036c1234d0181b647ba67ed059077642f266accd520a933d60db94e699c33a147f282651da133561dd90b8999f0eec7b04763805e447c3b1809a996b405c81984031d7532ae8b090ae992b081c5734c79a15e42341da8e6298a3148c28e859e9203149c290859e918f4464870430185de0aea145d05b26ae4e3a0f7c5490ac60dec2d140498602316462881d119564c2413182ef05e2333c63c8cfd196a00bc2d691e122f21e7c3d3821d0f6e1f1c10b95731a020124670827d192a03543fb828b03de07ac3a988c711da24040af830b0da65032024d5731a0232ac63c930904c633f48f0879f0a7e333c2d6802f196a31640e88303060a335499582772ae233d464a83230bf210149a58048aae74c2413f8ce0a6134c24670557181a60c0c182932b04b209dc67a80d7192955be2ab858aaadb0c0c182827304b1485e196888aa0bf1a5490b4ef39de63be48338403217d3bce779840f07f2417a08bc5cd022d55ae0e980870e8d011e0e88046a68300549a055698d2a11caab3c385236d338e2a18ce328e10f8e06b84050bf20f8aab2c7b70429496629c820b189e49646d25139a5c244e491844638cba10e2215c463022610aa6a7cd4f1ac6099c6a543558ac60d520aad5610a96140c28081910e7a4ccc0aa556389923f4aab0c737098e14020aac4970e0214020a8c15502a146068c086d8aa8711cc237834d2a85557e0e38502a47b1b6c91e8d42aabb0de4aa65543aa860f4aaadc0f516f5556630186051fd9555e3fc9046a303460444955558ac64cfa891c65d08d2))))) (q (q (q (ReplayFast.packedGroup 6 0xf7e463847084730f7c11c4329865235346a548a98e7a141a449c1a30455190600c801300ed0f7e1ef852b003a0e942908640911307145c384c92b4d216635a84ad07362dfa37ac5bd0db306ecad04145828a0b7c37a86d9013206bc42c896512c255e44a546f59166230c45c86f51145051644488b31172228c45888af095e56c40a2923091131b6404c81af10b225844a5893f095e1cbca1048598b8e028cabb80c712a649943b346d991a2235c46785c701460e6c0dd8de924611906009955687bf02ec2ef94d2861f03d4034813484730c3c11b86d9047224241ef88c91152026442c89190e4a190416b9421120d190648c88c90472190242cc23912120f7c46481b105be241ca7c8c868db30f7cae688c887bf0c3c36c891307be127494a46d987be0bd4449891887bf0b7448382f505de246448186b50472242439288890fd2217442c86da861f0f7c46482f5061d0f7e18782f1120603d411c89090362245439783110fce1f6c3f78791061e0b7c483813f238a1b6416186af07be12ec48946d98472242448181b1122a1cbc18887ef0f220c3c0ec81d7238a08fc24e89050db2244c39b83df0e160aa408581930a0a110c9fa46d983b2075c463890f047224240d889150e5e0c443f587812b490f7e11c89090362245439783110fde1e448e2849d061e0f7c39b86ee861f08e448c86d911920c3c320c9030c822444ad982f68c8308e4484814109625662187c9190db2232416b8907047224240d8830f0fde1e4409f86408db31b6448c4893896a243242cc62712191b6616e89070d6a08e448489150e5e16f448681b7061e1fa442e84bf0db90f7e48a83df1232185411c89090e5e216446482dd120e16f435a86d916e6224a42cc3df1232185411c890910b2244448b88e090b308e4484891507be246430a872f2b66241c35a95cf10b1245e44987f121f9242e29685210c8d23862589592911308e4965890887bf08e4484891507be0bd446481b105be0bc437686e9120e240c444891324661fbc3c895ab1219222611c89090362141447084430c2a08e4484801903ae004ca3789170d3211ac34a807d1f150f7e48a83df12262224481863b122e08e492a8908911306ac11c8909111223240e088a922721154486488983b20644a7f89070c2a08e448481d903ae57648f187eb0f021f3cad28d3f121e231c48243df8472071c11d423987be57541688907027e06b411c91590c830b5448642398efe08e44828111046622a447095d701ea574a11cc31303b2075c463890f01160a8c150864b0e22068c11c83df85d6246211cc917089e044cae882d1120e14b40ec801f003214840eb80130d9e1ad438f8239122a222436c85bb05c60ba411989030c8203fc03b88e112023cf48dc8ec11a9e0f7c6fb488989c20b4448382fb111e2224413884b0852171c19f890a8473574411c88a911c206d40349390abb303dc48655d7836a01a409755d1aba2575617488c892170f4c48555d1aba22464aea82e7120557560ad801f0026098c07a80ff062655c60ec8ea904ce3a0a147d571051d57460ad95d1121a18540ec86272a76240c1588284aba70b8c48155d1922e187c486520f835a483c8e155b382ae56caae7c4c312195736260890c8bb3176411555cb8372115427b5345a68a1aa432f82b2a4c30c94a5e9188878b0d044048823078a1bec930425584aa0b3aae4c5df2851571e2168738aa2f06d4a8b55c5837e56e62e38870997f53bc65f8428ab4b112cad255b78d0a1a4438d549b8aae14e4103858c91f723ec2de88fe9df71c4438286a2912b3b2444a949b1df550bea1795b92b6e0d846e655c38e6253a2ae0c4bd05f156fe19286c50d923aaa800d0a90bfe4002adec267261956ee6ee836920f956e66e095b786d20dbc81e55b5836606c40d789e6ab67076436582ceab6306c40d788b0ab5f06dc18548718e5e21c2ad6c1b729ca260a0c1c1b3030540461b59010a68b1cec9a24db79b6e0d8c6dd501f86ca0dc480f55ab896e5022971d44d25c5360e2de8d82ab53197c153504d8e4613ca73fc3d9084e06148a54e5f9cfe397c82683b51ca5124e24981912b4f1c04283484f89c6213a644c72b1911440e8818da4998f03d466351d58372475264dc5c9193556960898982a3b706f48ed485990b243f222dc5c908b552de40887e5073652dc23c40c38ece030aad1c58129dd213e2e6884ea87b50f441e53d58e7a14123efd3d50fbd41761fc905cab43171c902559f87e63b1aacec72529d1566e39785ecab334adc93c92caa41701a490546ad805e1ab268bc0991a2d446e1cd911aab2f197c3535595836205040b355938d661c9436d52c1a5824bb20d0c1a10e35022e32f82a2808b022c0225591839e14fc2d591f1223d3dae7d782051ed53c3e10582091e1d44ee133913aa1831c2c38086a683eb15740fa4efb9df6100c860480b8942202aa4dc443293543a60de90e909e90d162368345088147e639391f8ab1f1db442084f4a3f3028c2e3858123f14dc614d82009c5b112c9174329a6e2082c716432586520c92a2bc7270b02225a89ec099227911ee07d862708f5116e22d94569973026465c5041a0d637141b59040879b174c1e651cf8cbe0a8c8e7811cab1b18341f446538c3e1164329558ba98a05f27abc5bd2405386e70d8f568917) (ReplayFast.packedGroup 6 0x412337c64102c2011c2dd8ccb1fe6064c08581d703b2231c00f8013124a1d84082866e8ec3011c0b08313123e075c34b86930d321d848f98f0f1f5d1d86225910f124d16ee13188d704fa09fc33885bb0cad19060b0864104c609f413f866e8caf07640eb8e131c4e37f432b8e2e8ce307640eb8f131f063a8c7dc865781aa195c1f2466f808e07640eb8f0b1f5238ac7bf8e9b1f56478406a86578bf64daa320c81902c117f6089844f23e517de39a85f48b77246c17882ef127223342dd82370b7a24da2ddc099115901ee3b087650f6e1e9c03d421391560b8c4584161808e075c7c4407ba64e08fc8f04047808e0b5c03d8237047207ac023816104720bfc0ec81d705e20bbc17189391292237c461944512b6231c09f80a1061625ec4ba87ee82c301ec11a807b046e011c11c81eb05de058446b8931119a24bc5bf813f0fde1e4446b864082c3011c03d823704720bbc0f582ff03b2075c0b08931119e22c46a68959118e56c4050806912a2138491c4161847201ec11b872502c2230405094ea82c3011c03d823705de2dfc3f5887d0e4a07640eb8161118e16ec10988d48b771c94a0e89670427044c22786510cad0586023823905de07ac466941d126501ee03d80470472086417882ef05c60b5c11d8213047207b40f585bb04fe07640eb82b9118e17dc0b0898912f6262c2c081b7089e373a0b0c901113e075c0ec88c70bee1c9418687eb0fce1e0443e85fd0c961bdc154810b10ee01743f9865111aa250c0db866f025e19c473e816129851fce3ed823905fe251c46e81b7027e2dcc92345fd8e4a17f43f9489f9962081c69547f392ee261c089844f0caf520c79045fd8472172498089472b4625022fbc23912ae256c49d895912a21724393858109c2405a2ddc239039a19aca0388d7126a227c4988939119a24bc49b84dd23c61cc425e93b50d6a172422587e712d2530c96193010b5a16ec2fb8656842708e410c804705c608ec17782f103d6148429389110b3e25c446b8935127223342d38936821b17f4086407b8a42149c03d85a12942084a03dc0470a42149c03d82130b461fcc46bc1d903ae0ab404547f3808e08e40f582f105de0b8c16b8939119a24c449790fd027e1fbc3c8864185aa24ca03dc019002608dc03d421383ae4a12023c2390432075c023831304261fcc46b823b0c821d0415d8ff30326443c350928491af1fcc109804706260aec7f99407294221da3f9c1d703b2084c463804706261fcc4a8893f057625f44878ff30226064c0cd8955046e255c396887700ba04dc3c0883f09e6127448288d7119d24fe02383130fe6075c0ec8213118e255445881bd047202844a8890f00d2044c93681368fe7011c189893f0426075c0ec88c712fa0c2c3f7876f047235b403487f29adb22ec45b844b245924fe109804706260aec7f9893f021621dc02e91f2927f011c189897d06161fac3c0821305763fcc08581d703b2231c43b805d025e24fc49380f912d924fe225845512cd24f62c094de8427332c023c047047207ac10988ad123614b40ec801f00321484009807700d2369c6c2826704ca36f462f8d6c8427011c11c81eb122208cc4988237126e1cbc18687ed10ca08e42e485730bd9011e11c81ed0432076400c81d70a4e004c463808b054204746c8810b0e06084c11b823312023c1c7c5807d06be24fc49e91f3123e22844ac8951008e255a49fc44325ca24fa109c1d70026006403b9466808f16043938fbd1fb238fc79c8cbf0426021c0234d91847208640ec81d70a4e55b26c0cf1b1b2236028f9c1b7292d250e4bd939f12a124f64a0893b022647cc790893d0e62250aab6c2a1023a066c38582ceaaaf231c15c424b8bfe092a0d0c207234d067e0cf81a09fe707640eb8ff2a51b06cc94651d388aa474a09cc4590271552e39294cea23712b488d551b8e4a4bf2a3ac5c92b3539e60dc8e789b2706eca8d453d8a7a364aa15c72b28551126224811684ab053c12a543f8506475a984c731287d18363069308a82b1524aa553f988ce5052968c0e12ad902de1928219047202da17ec2fd25a1107622b841ca51b1c8c94651d3835a474a086c1d502190b560d682d482db06dc0b6515184164fe236fc4b90dbd430e26094749fc7082c8a84f7b8822430a121c1b121c507763958f3e83b73dec1028da0808f07740ed82430482011a719cfe3001638caa69c0b10f6151be3cb942183b2075c088811311ca231c47a53918f7e21d291cc44f022648e2956c0690181499611a82b8a273007c00981069f1b03ec45a4e6fa65e411a6f4c2190475353e10c957c9a9b24ec09f88ce990f1fbc1854b878fce1efc3f782ff014206ec43a828d031d2dfe39294cf21fa228a5b9c21b0ea9261615488e4927b24f4a03894692fb06dc0dc895492e308dc290852712e125d627092ac92e3167ca0385a092d306c4920496183b2075c157808a92a720448f5494b8b0217b249fc1d903ae231c0458974923312d445a491785ea261248ac13f0755244e1d883bd1cb124460eb8f8e921f25542258950921b17044384909814653a2483c2f9096e25c2482c4b7129d240e17c84b512e123867c69037040e3cea46bc01f002639ba468c8d712fa234446c48d791c2235c24f88d291c3129425b896891a312ac4b648c9836e21c245cc1bb2461)) (q (ReplayFast.packedGroup 6 0x22c639085bd260522be32e86a6803f08e410c8cd1003d22b6627879f0f4243c43a68e15050e22f200fc01f03b222b478e8f3b1c3209a4ab885210776479c79748ad84ce3f6c0058e30803f14b411c821903b23f7479e82651d8208ec131801f00260ba407f47e1889e4f6a296c7e1046a011c131852d0a42191405587e1114a23ac2e985270e7622b4392873111fe23e437694db0a02417c2fa48ad8e76098c47585d30c2a13aca6787eb0f9e22b447f86e305ea0b7ca8e88c511ce23cc47280fb1a7d22b6367890a91573bdc2038eca91131cb42f648818b7a4812258c4b111011f863f08239043223ba3f0c26312151f0602388f28f1706bc262913c89c706f4050872d102620243b8883b10be031c27a83bd26050a3625d8d16842717240de87ae8157222405582e9008e23120a2c5bd28a902ae11c878b0b92051445d88b3115e138c05588ab11861c841468721047217241848213116221e445b88ad047e4bb43f087c1222e229245bc1d903ae231c4b088b71182113c32892f2916307640eb87db26024bb411f88ad118e258445b865111810a3609f82390156138c0ec81d72b6222c418887ef0fce45143df930102160884325828d055222b2455c13f04720bac17895b1116222ac39783111f1a1fbc3c88811282122ee11c878b0bc6086445d88ef85d608ea45ed3250b1922ee3c5814511120b8c0d7804711ce238c47f813f0d6a1c8423d88f291131e2c11c85e31bd1163e08881130b1d05163c595b302b60b440a2478b8f1608d444488bb12360be402384bb1189222644488da91770ba444488bd117622c417c82f51232230a45ec8bd11de245c48182f512c9240e11c87311c8a478c3f78811281e0be2477c2f512b522f645e88db808e23e245ed21d12351e2e444878b11b622f41748956917b260417a890313111e2e44489810f162624175890712ad1e2e25e82f912ae0b8c16889290f162512444c889117a011c16f8911118a23bc47381af09c604fc04c823901420bfca3748bd917a244602388a4917b222449288bd05ae08e417f81d903ae011c48d891111ce231447781bb0e4a2dfc09f86b509c617343f787e7228a212c085864b170e2612492c2e3117b22f402388e2917b14b429086471179247e04c9578917b076489c93c291130bd4177890b111222f448f88aa917b0ba445e891a923f07649e692949237011c47548bd85ea22f4488c04711fd22f611c87251c8a533c3f787e91022217445e804711dd22f616e823924be011c47383b50766546a444c52b003a0bd417483a505ba22f44b189451312255caa587ef0fca222442c897e921f151c323490580b23d2a480c5990b2a09121e8cead07a22404a1a870507024b92480c0b11d5a0f448b083ce91bf02644e848dd897245ea46cc14702f9235e3a08e6f225923561cc924a91a7166c9a248d181720082467c18b026d22060a0914b110243f2466c14103664a02465c1bd23d922d621c905b0cc209723ccc79906910b2e16582f6914712b42e394b691431c842de92b2913f4e6ca87938e903f1c4438286a483bf073c0ef40c38146044c03583c501851ffe07c844702264e9c18547af89723d5a2c8c03b2631163e3d781f48a171644285858e8ad7159c2b546c38cfa106c40f887a864b0c943614151864a05420a3c325028d1f2619294e28d770c9435d47b9864a52f23b0c32529ed1af6192951e8ce30c94755466f864a3462127c325049d195e1928e508c830c94948462b864a46d22ddc32522e914be19286bc851f0c94872424b864a439a010c32500410916192852e839b12b42e385bd0e421acca5b88910dad05863f587e70faa1f6c147410782261cc4716404782c2092c143804704fe332a023c24b050e05841898047057101ee01883f0808f092c1438161008e16ec03d8ccb062608e41788107039a237c4698111036e4b2418588d90fd61f5496f829111aa1bec7578f011145073611c81b106161fac3ea92df022203dc14889670df63c0445a8eaf243e25b2083c8cf01ee253a03dc5bb0cd6092c0b08313008e07640e681d70c82041c13e8ea31d4a3a0474b8dfd1d2a478429d85fb005e01ec043879f0f4a1edc42893270c560ef412286d30cae228446787470222018c907465784960c343f587ef0f021e448e2809b0222575a083c641003e075c0098107123e232c7518e811bfa3a540d891e106161e7c3f787b70f224c9c1de91c48c83007c0098263020e227a2ddc16104960a1c1778cca849719040b0804703b2075c2dd8ccb118e3fcc085819304963c4c7c187f31d46099449287610ce10fc62fd95bc8497075c0b080470c8216ec00f801304960fc40828dfc87e3011c0eb81d91c4e384c32081610b76332c7f981930216231c07782650cae1d84492424b8c82058402385bb19963fcc0eb81d9118e0c4c29685210cde1ffc34986990fe6092c62e852d0a42191c7f981930336075c0ec88c70a5a007c37186ed2322125c28288d11f02099474f424b8326066c29681d9003e075c7828e8101aa233412582f70dc61bb48c884970a0a2344788424b83ae07647828f030a5a007c15e95b3264e0fc43dc8f0d0f92092a466c52d0a4231723ffc047003e004c3ff8105113d1ffe0ec81d70ffe3c541328f848fff07640eb826b0ffd227e0ec81d71b663a023f9c01f0026) (ReplayFast.packedGroup 6 0x37b48338371219535b6399893a9ad70ab414c8745038e06a26adc873040135367218e4f06d6354a69dc29b0e3534de0e582b9053206a2161d1330585105620a83fa9a630fec20c906e9a3b34745f84d27a4c619941224b839d622e0c7938f6e9a47106473a4d1d88962f9a2b8cd1d17aa112c5ec435186a215c268ec455088e2f8268ccb55170248745bd4d178d92091268ac403083239b2686c0e72321342e7008e110802381a375c6eb0e3534266ff8d509a073b3c76e4cff9c02383c1d68e0299e705e427d81ca8ccf15ac1ac46638cce198c1224ce98b661c6a66dc2651fb5330634386930e35048e00d812291df099c71a464991de192265fc68d0d3e1c6a366c60f0d990d8e9c390451b920d8c6e94cb39ce2356c725452f8ae214ba656c65f0d49329e2b69370994b1c2c38086a4993f048c0d4443388660d5a0a3c1470351325e0708020991f152ca474c8d991a03dc07c898e991b272407a8994990b321471285331c45321629c853f1cf51676645825b0232167263dc151092d31d615e906c8b3b56a415385610b391f4e2a180310fa531c636a8ce298db092c21d4c679eb642c41338ff884bb23bc12e4c5d839e074478544918922314a62ac5f12831314e2d983a8891f123c0cf4c05a9560c425c3c3250931241e18195bf0e35108621080d70bf24d644834b839d6209ac132900896ff3adc1328fd696e7039c01049d182a6053c010498ba94a44aa4c4c45d25c5261e2028de28657115407c8731065526161bc95c693031cdc263850492ff130c389497d816e08aa4bdc05700a606a21f0c4190062150c0f28ce30f3e1c7c40a8cbf07c125de07686111f8925d61b8820b18d10f862fc83e092e314d4877496d84d2484a4b4c01b020924ce21f94dd2445046e21e811b0209104e01b893287f725a41fd8ef508263b1a1fdc3fb07fa3b424b4ceef1df9259e22f87291e7e4444a6049658cbe4f124b1c5810cf925860d8818092b7028c2e3926e92b309aca594957874a0e8c2d98496920b197423486aa805700ac482495580564a3a2b5c02b0ad525460159260929f00acadb49498056542a245c02b0915132e01584ca928f00ac944468980561a22130c02b04c125160159458928700aca824941805635aa49fc02b2a0d18060158600927700aca8e493380564432494c02b20492466015918891df00ac92e489d80564422073c02b01cd19060158640809700ac0254229805608a2439c02b23291f76015889c8faf00ac8b845bb805616ea3e6c02b22291c6e015871a835300ac0d447138e3e4f9a383c1b12a8a4712121c1b129f2090a304c60915c6112c56f460988aa5232273c73d08ce54b2272c5250c122c34154402b805634c41dd8c8485e707ac3e140a988aa2e0a003c3670a6a001a015ccf300564c2c38387cd0e261f5c351892918da1f7469b8675041a02a469384e509ce0bcc26747dd99e6348c3ebd03300551576292851f0b4100ce2ae879c805732cc6338029005633a449487d718da00cc105919b1c3a0d7c335925a8faf1a848cd402b8056348a2d4c7a109d71d34677402b8056319a124c5ff049113a60a091ba805733a449d802b12310f5621083d488a30c4c15c41998a3e167a015c19908a200ac2fd85f909d604ac27484e70fad13ae3ee827319b511460cc8451050234da228c12b18e21a5c652402b8cd61c1c38986150d4600ac2d48451268624ca228c66b125200a4986402b8c2a13ac494893f005632b4014854308a106660cc869711dd114631788730f520794102845118a524fe660893f1a0632941fa87dd1a7524fe660840d07ee343464b48ef9a6e16a449484e509d2342a2d4c3f70822327c3ee8d1c833319ac27589290e0e1c4c63686a300660664477893f025616a249fc02924b524ee275893b09ca13a422a8c04927713942748bfd08962fea275c35f06e60da463684eb1a1124e63358818926f44fc11891ae926b149432249338256323a494c2630152349c8eb8929193d24c610281e2925f166c4bc49298f9a34dc1358cb28f9b02a43e6492787ea24961b78330923f03848be45a98b5231d248dc26323ad246627284e912f1245e8e68200922315942d044eb89d213ac1aa490b8d2e32ea483c421225d240e2a1826728e523de2bf8583143523be0f48ca704123152472c03128f1238e35082ba8763044c8ea40a9815234c41d88d14815302a44718cff077a31ea471c3b70772323246bc337066a003428d8358818706d406148c3898e4742460c7110e0a176c2eb88b50d4d22f63919234911f22443f2888f104e39fa45dc725098a22de04c816c916b18f431b8244914b115422f8b348a5b14b49e7845515cd14b657d845915c514ae9ab905a87c3035c20183e0858722d408d843a815712e42568b8a803b011c00e401f8b921eba00ec01d11c60bbc17882e305ae231447f88eb11ce43f409f87ef0f220b54479401d808e007c055801d0a560b0c11a891b05ea23fc90e88f9252a071426483a711ae1422270ce191c82099c71842c3808e007c29682351236229446281bb06161fbc3f387db0586239cad982df11ee247c47f42c38f2206ec11c80a1008e231413182ff03b2075c15e813f05ee0b0c47288c711ea13840c7810b055246a424e918511e50b0e09f8239014208fc16180990de22e62459c26b1d51))) (q (q (ReplayFast.packedGroup 6 0x32ec13e82711c86369c08c8cab200a33f48239115229a0fac7138895192907fe69b91a907060e04028823b0cca0aec15c8cbb05de0bc48dd8ca7053207fc111854d003a222c2b784d7064a1c6c27e81a90906121c8be4d379a6e08bc8ce4d37a3520e0c69b82bb0572014411d91bb84e2231c8da822b03464ba48b251b58bbe50da69bc2bb0cca01440eb8ca726ae15bc0ff822f04464d047a58cbb05de0bc416b854d1a6e1d146988158a3630ccc6d351a9a3520e04284819305760ae41c1827104624d5c19982a8a35308c48cec3810cca466e15d82b904e214ac0bcc979195505ce0bc8173035146561e795410bae337a8c4d0e719bd461e0a8849a9d07197c7415185864a125a8c0c7150e121a8a8bed3cb26ad23ee18280e5255d231647d88c4a2eb097c9b7894081d3329c5869493230e1c6a072c0e501d145c688c838125a50d461a88fd9899634c6192871a87ff40e41338fd887f734c41fd841707fd45ae39e87370c85418639e934a9f030aec159873d0cbe1a8a79cc44b16593b0e163817305ed21b64368b829d7b3e048304d039d7a3ce41328fd899ff33fc68183b507763b0a7e2cfc5274145865c7844b1709054e15481531915451667483a0a27b2a449168a98a2732d8c5b38b69236228ba899c6e30c8d36b684b85291b593c362478f0ca0df2ff45fd844b20dd44ae106912b152616045b4512b8b0a535288bcce9074d16c62d885b30fae314288acf41199f333c7104db196c603d452b43a99b6211fc00d958307514446323936f0c0133a62d88ce8a21b50dc66050259e8e3fba7aad4292049314e6298f551275442607a8134a1df19bcaa050eb96f646945aa50e78b6216cc65f43eb88fe0faa083ca971532041c54850e5a93614e404450d996f62df49108b54a0df2ef47378bfaa0cf35b415950658dc63e727c1c93b1ab502a622380a892874edc39e86a91f3a24ec15942d385a6250a713ce0123920fc47134e01806a3802713ce2700163e0a7c0c5851f022fca830cf811579411637c9240a04b20d438d5017a8520e941d186c719814056a1490098b0e1c6a127c65f049d3f76291851d0b413f1622393309c0300bc0188e009f5f104403d4f9d8e161c043514f9987a61c4438686130cdd3e369b4896c833314940cc4f8794d2112c53248f791ee29ec2c28a189f0b19bc1e94f818b0615fc55f4f6b8fc22bb27abcc3917b61f846144f4b802246721d8c44b0761233625288cc911f12a44474045863e0112329c71f0ca511160db844489cb184427248a1895a228235dc7c90d753c163078f0498971c9c6254cc58c0e3312461c73711853d261c1955499c311fc28e83a70036147c1f7487383d221ca427c72119c1145e17f884e87b7145c1ed4c99836e3262222c44529cd3cfe3939206991311646444f3b8cd24dea127d401049d23962ab88e49c3b43ac2c54a799c3a12fc53c4eb9a59e387453443f587ea3ad41fc901487eb0fd42078eb89e5b404c75b841920613c9e0268e829e4304fc95b47fd97e212fc5ec42a5854a500414744159bfe0bda1ffc3ff082a418202dc05b20ca1ff278ec01522a93c6e79a833120253c4e308939520d93c4638f923c955740bc80983b7205503a607481a890172aac5708ad3150a202c5714f0fa1b20be2352c73b0d49387626084c5186d29065208a1714c6289470e8a7295431c948c044898912135221ec24b0879112655b8ab31542112453f4d31a0de34c48e083fa9e1b039c26544f58e4650f427a4f078cba4f5a693cd270e3538f63dc87d690db38f41b0886c9e0b0b2412d4f03811e0e8a77ec97b22a93bde164827112813bd63009282828f0704066807300ea051a6cccd991e1e3daa777c72b06193b7609188849da345ac6da4ecfa652447a45ac8b5103d3b2e0f481fd10e731644394ebfa6ae158c9f6835a9ba7231c9ab92d28ad715ac6e94eb18bf60c84ac849078e7617c434589069d571214267452b8a56231a3ffc1b70ffd373e047802084af04146e7425384a6095c1594ea986d6361a752cad1159612f450740d1838e034274fc15109293a5ea5a94989d2b066c048828e89a737fc2694e83860a0a3c01081a901d20aa2740c1512a7d2ea67408e6f17513a0608891f2993f012c64f4e7f897612cc5084cf596062b045748cf515e139d6300863e9287250c78f82448ccb00e4a9443518cca0d42738cf871e5e081c80c4e6f822647ca2fecab315b617f456a4e6d8d4609fc7a24e518e121c642fa43338e060cca725c2a7049a0aa2630ce911eee31847964e458a36149431f4e43a8c20aea720cf4d1eb60da46c343ad9f220eb47ce4e31874a411a716cf611c420ed47a94e25956248b45654e2396ce46945a84e1d87360bca563cacb08962b1a219c02b086606a2611cc2324be2d023ecc1110fb24b6a47fc98d00d6283a473c45f16f5198e33182a88d9303d410646c58d921b1448048c591ce23fc47c928d1189384e393867e98971ca438f8c4a8a8315042a28f991eed345e16786c51a2d383e38887050d4d381e8578de106de415a701c6c5059d37fe365935c824700540914ded927e46426f4cf492231259639f89649ba700ac1ad4dcf838205f2375c6e50dd536ce9d483e89aab3cf478e82691d0535366a68d5506e2513a6d3c2a70552364613882ba99b73cec66d8ebe9b0b) (ReplayFast.packedGroup 6 0x3e9c83f94750f824efa047ceff07f2023a003c05d0ffa0c8c33a85750b02001c0f085fd0f3e28ec8008caf1fa11ff6852867521511f0679f91471655023e86a908707aa402a03dc05d11b601ec7ab8447188501ee462807b0f820fe404747c1983a1ff461e407b80f61f0477884112189231656d8b030ffb16f451d407b80f62b9a003cf6318c2001c7a6407b8f823d9c77890c500f6400a3e0cf59040e3e82365c28706be0e3462883a108fe2254123d11519fa380493a8543223e1e7c3e386cb048e38ca365cfe112da3b1a27ec2ef05e208bc09182b9012201d403980cf019a0174475919b09b225e43fc90ab0a3a4b3c74087fd0352042c8f943cf97e639bc62141518d8a3e72091d4070cd609f4138809101120bc4177812302a211a42318fe721563b8c8588f5b1ff2105c03d415182460bbc17882d7055a501c13e82710122033c0668237011205441e795410bae1c44386861309fa0e1c3c28f85008e231227ec7050e2239b41c48901112a1f021e7c0cf01220ab41e7869f0d1a439c8a28edd07490f3e15682ef02460bc4a03805d09b242ac9678ba90ff905460739465193d048ea0382ef05e2024404484430246197423181512a8253b473683891fce222a179d0c314d1054604484430246118c17782f1045e0ab4a03866b04fa09c404883991fce05441e792cf05e50f3e20584091dd50bce5718ba516620bcc60c4151a16e3b947fd8faf1eb9048e22182ad280e09c403a8073019e033404486cb024655042eb87110e0a1c3473689010712184c27e8b728247501c36582ef285a0ab4117930505e219ac13e826301220e6403a8073019e033411b835f029e06a464f812301ce0e944ab85b1093a20040a8912706160be43f58bab167a30fc57c87d5283505460a885bd1a39054618582f90fde20442de8c22829f05447814091819a02241e7809105760acca0388eb029d1c5e234905a829f197c03a80cf019a08dc1178e95029e1c5c4798cd28e2f2dac3e487d726de1c5a475c05d03ae076402388eb118e5084a4391f2829f01d403980cf019a3a540a381a905ee053cac4802081230bbc04888f3870e411a048c08901220bc463c82b9019a01d403980cf0886416c4bc88851d2a06a40a884d72abd236e46d844f088e2f7246dcbe508b22f52442c04711fa113c47a409185de0242400cfa921723d844728ee8873f1044854424b9eca3a342028f6e8123501c066807500ba0e7c085819b01222004125804711d623e48f9845511e520061cf819b280e50b4156827d019a02241e78075019e327c0738801092a411c98583870ff231e47ce851b0ae21824a70919906161fbc3f2808f1e1e3dec5348c371832446c6164801a80e0bc426c439f81120e7c246c46929b90e7e156839f045e4c121cfc089019a01cc03a9407019e06a4156866b04fa09c41e7848d208e4c2c1c38efb18f208ac17886cb02a2008426a80e7073e38b2365c047290d123604480cd280e033c156866b04fa09c41e78885208e4c2c1c38efb18f208ac17884d51c5a25141cfc5710c123c3c520808f288e03cc7bd8f7107e23fea165c61f19e9095e7a983b51ec107fe2a190d4839741641338fde82a72d748b091f2811f3a6c77382071d11022633281ff0112023c9a08153069a405c8234153870607fc0448693011e072c17782b31e960b7464580510cca054c11d91b51982460c8b2822b053235b20e5c08f03fe022412b827f05663d2c3498383070219941a691190c0a0b2c0e590650c720c9c66041cb8d264464302827f0d0e0bdc1f78dff226a1b2c1498227192a072ca9a83a9208d0b2e1a693410706199411d945b0be9095e044827f056601440478f4b268207fc34986870cca0e0c1c08153047646d4660906505963bdc17b9183226a20049bb83a7220d054e79185f4811f07fc044838100a203340678075011e0acc0a9812122323fcc0d480e702a240920a9c22f00a2022406680cf02a6023c1598d3703fe01d434393570552066c08c825705ea4d5ca03849d091a3a0c74a84cf073e12148864153845e023c15981ff280e01d406780cd01121a1c028935711b6076414a81531d05236e332888b0dda134e26982f6891b011c46d88eb290e4692047c27f011307fc1c183810cca0d1c04782b30cbe022411d848d05ba250c090911920da389c154494387060e040ff8347011208ec24682dd1df6023c159865f0cca250c14c8e27844635b60b9888a928708ec7a588930552097c2929165045512361c1838103fe3bec7ce808f056635b44a18665086d022606780cd03fe0e041c18f9d1df6023c1598d6d0cbe199429b866b06be08bc9ab848d192a0bdc69b8cab200a33f488a8e271c02081c044949a9a6f076414a8146992b5014405c295058e06a2246c0cf011e01d40668946811f0e040ff83831df60d1c33282ad21c2023c11d82f105de08ac0ca94bb086f1364445408f83fe501c06780cd055a43841c083831f3a1994335822f05e20b5c13e827105de34dc1a6808f035210dc44a84d9092e32ac8028cfd222a3254405408f83363fbc073808f091a411a69bc66503fe09c413e83810706501c15690e10cd6329e655900519fa44543048c95840e389a27ec01b193e023e047904682a7006c0a981a883ff34dc1c081ff25ca1c0c11793572abe0e0c15d82b90cca)) (q (ReplayFast.packedGroup 6 0x13417a82df00e63ceca918cd30aba3d248c8825f112a039c4368b7b08ba4362039c04d000e01fc117873305be01ec159865f0042033c06682371882023c090807326ae10b41549175128254f4823408f800e01ec159865f00421e1402692d700fe1ccc16f82f5019e033462094a108da474446186e5128a023c0ac856b0c263e146299046811f0a540d482c702b1013603d82b3000e01fc11780cf019a0134047911902423cec27293950351023e003807f009a548c03d82b30cbe008421b800700fe0134a91807b0566197c010866b11160acc003807f019e0334620805d093a053c0b98299208e33f465383eb1d923d24048906e809b001c03d82b30cbe008403f80cf019a1a8434f804d0242119c0d4831b1115013622182b3000e01fc06780cd08da474402684d7029e1052026c00700fe47441598021045e033c066805d05ba13244a2814f009a03a49e180eb011e02a2075c05d152239bc54b408f8246023a010c07f019e033462092d7294200e419d80211a223c9c28f930700950246436809081cf44e45fd8bfd08962e0a054cb551cde2dda048cb7b08ba43aa03dc2f1000e01ec177807f2a464a2c21b40898b7a52c203dc2f1000e4a2c34f82ad00fe033c0668c4125ae0bbc03d80891116136423383d12312327a044c05125161f2c219866708ce122424880ea80f7001c03f80cf019a310404484d900f6119c8ca8c9e81134a2c445407b800e4a2c346869f25ae405482340738cbe048496981a91e263c34a4982a8800f001c65d800701121a6434b838d0a96554a003c00700e60aec03d873b0b36234c1c3934102a2411a03dc007047601cc15d8091261601ea048c073000e022411d92c705764d04054904680f73d2c0484073800e022403980e70572416c0909171070e01ec7a5823109ca0fbc823847f111501ee15c905b02120e1c2a6917127623d2c00e823b00f60bc43a2407b824219a403d82a9044a07e47ec407b8cd20a4c128832706a101ce03d81530be60e2c1c480e7000e0d7c08c8b6b02f2443c0c98073057255d414382631e96464444a8271048d05e60a9838b0712039c0bc415380f6039c003808905724d0400e8153007201dc147804f2361054e9a0838d208e05443a0846e82a317d48969428823308c403d4073a33e01cc94a408f9f663d0a03dc0e7000e022403d838918a208ec96393411c6101ee003823b01ce0ae47a59341003a01ec01c8077051e02dc02782b9011e08ea083c3f708223a2a047c27129a101ee08c8089000e08ec96380e705720a1c1318f4b26820d7c1c68443020e411c1d28529232209c417882ef011e176405b8023048e445467e900500f6469a047cf4b26820e9429491910a4608ec15c854d08860a6c1118f5509fe023a0a3c4f91a62135a08cc00701ce022408c838704764b1c9a089792aa614741d28c78820f08ec08382b88233039c044846f0719041e7a59341003a00dc8d68273051e02dca6840e781ce11ac083859b068d041e0448007055a039c11d81070e7a1a2c2ca92c7268216647aa8389208d041e23594bb032a1cf49db8f9d0fba08aa073c0e7000e4d042cd873b068e17d4896838728b5039e178800704763d2c073930b0121039e0448007268208ec96380a92aa203aa054c3a50a3a439c2d89552812300e41c38077016e3bec027822a80e700dc0bb817112a9001e044800705760acc38b80cd019e01cc03a8091000e0aec159940711d6197c335808906be02a4221838707161e144a390e71d0206a408c8299052a039c0a3810729c233642974147820e236417b40e79bfe039c1d0870d2a81041e02e849d07d64f0c400810721d641d4091c1a1200902a61178237019a033c03980750122001c15d82b3280e23ac32f80a919a60bd42cc85950f922dac2dd94e11d0643448ab40a9819a033c03980750122001c15d82b3280e23ac11b8123050e017417b8d37028e042c054815111b20f3c5c1849d02a616f45b091a51725054600382b30576501c47580cd019e01cc03a809102460bdc0a38119020902a600382b30576501c47580cd019e01cc03a809102460bdc0a381191a6e054417b817b278602a468c4151820a23620a7c2951d8606a2091c80b02a2039e16782551b9d001e048807500e6033c066808902460ae4003905b08ca04848b888eb0352039c6e740078122001c0a780cf019a039c1c383eb1115053e003838b070e110c17782f1024609f413882630122033c066835f011f0ae41439115200a33f41238e0107f6135c24381a905323e4c03dd47b040e0b2a003c091019e033427e955f000e039c1f540078246022411b80cd00ea0244131827104fa0ae427e955f25ca1c141e986cb26161c74178807300ba001c03d808f029e3dac55e414f846e011c0a78d6b293d0f3e8668ef91eda401c7c683e4811f42bc2de808f0b0242b2047cac10fc22bc203dc07b011e16f41e7408f97ee39bc622407ba19a3be47b68e73217e101435640078246022411b80cd00ea0244131827104fa0ae411784fd2abe4b9438283d30d964c2c38e82f1050e01cc1af8885029e35ac03d800726f217f43e0808f0ffa002c77390bb07aa41fa3fece0d1cfa395c71b83d587f20f523e0c6751ec6081c7d545fda14a19d47d682071ed1001e98587f911b614c418687ed10ca1ff4003808f0b7a) (q (ReplayFast.packedGroup 6 0x18a633a86289b8b17949cc4dbf836e06d44f34db795f216f457e4db5935216f44d6430595220be454c41a196d60682059c305228a0e8c14d80b28eeb1fec3ba4d9d9d460eec6fe42c3a0b60b0a181ce211cd609ac702425d86060972616cc37095a30b26cac957092936464e291a5139903fe0b780fe8a570a9438591868a1b1434295430185d20c026c7c873040535ae31b89009ac71c7c36b4b938e3e35b253ccd6316b503060dd92ef0181293675c92cf14f123e647c8b7b097e2e4a47cc4b311f11aae39e846b0d5522b652784a11499128e29c88ac815702ac2514c97a0fa37747ae9259216530c625084b91861311e25984a7097e311a026c4430099093e156824e8e031c046b540c3889a030a468c4ed11a11c7639e871c816702cc11541d983b2325a4afc01d046e257a456c20911591676303859c87c309ac1f04b5f835e2d7a3ccc31f0f3135b622790489ad71c3477b4d678b8617143ce44a389462dea1a7c34f016923f66ac820b1ccd067e2ef80bb033d231646288fd16f5239e24488e68fbb3c6c3ee903090db1c0c4364d63837a27126afd4412051047e08f913c997312ec65c4d51805e338a6a5c099146534de034922e9a6302644fd4d2d88d64dca04acd59012a3762083c1071ed20fe47494d2786d641f2691c22305511ec62358c610f6134766a58d4904d6358a68ccd19005b00b40188e209a333a240178e049a2b3a247ac84051ec519866ec8f5920f24964852411b8cc2046a636c0e318d9344685590b107fa4282685c2c705ed012e0ba816f009501e600880789a130a5c164871a816b02d41e941cb83963d02181c30304b13006a11943908791d165ff858118010d5e0ca910e862b0c543a2402b80560d5a669c50503265372662c40d081e3b7c1d78e10996701a48fc4ca78df2480a473c8e70419325604c8a089903286c04c89aa98c7369c15c4c61832a52ea62cc4f9201105c60b8828a91b30a4c63142f3ab0a23641794c5380d22a22625c969020a0a3c07082a8988b4fcc622836d06e63702622d05506de377a0cfc2cd033e06a261fc2071b2930f619f8cf692a7254c4344c239bee08147db4c098416081c6ce4be5840e359a468cc4b0e461cb462640b5816a23425d5d31102a52ea66f182051f552e0e85d905906e2378a5b9c23305752a0e2e485c7150505de0da920a82e305dc0b881a892d3003c4b44aef840a367a1efc3df05710c7618e8323209d0b360d482cd01512b1e5358a49132a1b645304a75946612bc5bc4a738d7e5632520d4df169d0d5e235846706ad28ee49f9192905720ac214497ba5aa2c024aac4c1097e28724a1c4bf0982129c53a490f83463e12251cb8109462de247ec4a116f123e625c8b8085e7561417948f5958a01a44f742d383d2438462c843f0e060b4a479c5810bd123ae2c0914691b3129c2608a7291a7053424a48c58966129c5c540ab815655fa455cd8f1eea082478a489581320312203c40714d922168fe800690f30ac4003486d8e161c4438a8d2690174b1c87083268c8319041d78ed908324262400cde71b920ef46a9449b864a126a3fed3e5211a08323f0cd0b1a2a392472947dda026100481347cb941a02644cf47c181424afa3c2c0e112811c7632e938c8d97181c045436386c635341de83bb20811ab665986ad1abe0db46a946ad86de0dcc72746978e3e4f22319c633203e36da33bc4c71581100e85384031dd1122e217848a82e705cc26c466787763712320cd231c1118ce80c90111b69023604683a68c5b21e433b45fda03236d41058f2e8adb08c49ab452f8aca4d6c8aa443b887640a2295cadf089e2b9a286c459088e2bba27fc93f07d113f67ea8f2f04ce406a272c00d06b50d56a648354892342bc73183bd2155122622c820c890f4ca40f1446d850637ca229c3b5204510ee6dc843382563ada20ac0991a11104e4398efc880f113c532411982323f5a1fdc3731b7d0f5637684d887a3354471f820b1c310f3e4138429067e0e521c6c5c71bdd0d461e980b9227d0d1e7dd91791c7509461288eb50822406a19dc92904890c9e2ef80bb04550b2e563845d089a2baa145c00d2a55095608e903e84a310342078ec0848f151c2cf40e78e2e039a0d0d357071d05e601d94d682b301a40da91f882a718cc286862c829f40b4091cdb904163cd208fc4530419046681882671e6904266de80eba3723cf2074c97b227d039e8708f5129b9033e3478683019d039688c90e1087210ec2b68f50819f16ec300890e819b0a2c0fd935703fa047c78f40a981ca097a003c007060a0acc13f8007060a0ae4024903326164602024c04919020eec6964073a616411a026c407009a102cacf404d880e41744554021978a16045e14007800e4a2c010804d0572001c03988c708e202466048caa80e7001c03f822f25ae4d5ca498b0d2a82148c718404d9b220086003807f019e033462092d729420084343804d00e600dc1408dd71e4e0aca03dcffd04ca3d7a039c021000e4c840038c4100fe03340678021009a1a64a918697045e01ec039808f8dda222a039c00718820acc2958cc300fe08dc02e8cab1e663f1430485bd200a160c779906e809b09d4662880b19150086003807f019e033462092d7294201ec010841302de1902010c07b0566197c003807f045e08dc620805d0042) (ReplayFast.packedGroup 6 0x124996819780921c64384819706f60df40d341978e3201243848307032e0e140d34197860e065c0d287151a3e10fc1ca892f19ad0c1e02483891ca201d418341978e1201240cb910f070a1c642fa838719ad03a69a380e884ab159412a4f779d1a3e3a6ebc04f1bae01d48d54f7588d20e52436c6071fd510f6436843c9ee7282c034898e87d710b41f54f71808615543cc43eb87d6006ca9c497b92f62b427b7c1b50372265a7b6d095217a0ed47354f6b86be22127b4c07500ed264ea84899280670c7c0194ec9a6ae44fc1c84e5d8b9208824a5c727129536b615695a88cf31bc433c4cb78aaa0d9c2c6453ba0fe14ec8ee8ee72aba42b487b80390256377a29dce67077a297485d8cb71dce00ec6d6805d20fe42cc8f394c519c20de47af90a5215a0fdc29d879f0f4a20544288e5c8a7714ec8b391e1029e4a1413182670fea002a72ec17b28a2002c9b19129120536b683f8ddf06fa531265bc3bd14ba36b472e8cb703e63d7a72ed0b3214a377c67093389b5b0ef452e8dad025641fc85990ad214a0de467083349b5b04ac65bc00520fe0de4856461199c21fe400780111b5907ce29f81f307c903b607682930c2239720f9c7a510a21e9c13585f903e6136a52eca5d1ccd1926968864898630c8c65b434f89563b2200cc019069d1c3e2598c30859b1c3c16648678e6e3da225ac4b510cd0976388825c8197014c0654dbf837236fa380c70f0e0133d6746807e828f051c26c4cc58a1a33d2067c547019d16762a3859c980354ec60042d383ae0b4a320ccc50c81312e3f98c4a8917122c6f644038776100a1a7c00d069d0b3630782cc86ab158c1aa40e788d2039a7b4c6bf27f5219e0dc845520990f0e0518141073605943c4880910620f0c37c88669d8f3b1c9664f678e4e1c8460b4ea99ebe3aa47a64f6587fa35d24b0c1b7292a25827abc0c922ba2222013c405004d3d4613590729e930dac6544f43846a001a654c20b008600a40f1888724b216a40da879f0e4e32a4a934e319ab238c47334e15833a06540be42818502427c04084cd269932de0ea8cb68f571cec353424f849e3f92104c2090f56385279fcf3f16c20bd45164f3f85e20bbc1718a549e7b115c9be4f3785860fb2799c9f905f22782586c49d2b262bca07fced3080a420a06fc0df01fd2bbe5778f7880eb39cc03a4207805e081c8724075961a01d4746835f1aca0e1c79a8f891f1e38ec816853922ce1e843a690f71abe526a797d02f08a7114c71d4b0d845e2c3428d93571d1a554c793c3871ac917762ee93df1415177607a85dc971b044c5c64f23835a504a78fc4bf28910006000803d042a08648aa4e498e161c0c4398e4884bb1c0c14b825c9e370e6c89891051e7d3c5639f82af2b2d136e2fc84da9e2701bc0db872f0b0630126d2d5bb21550ade15c82e7056d34061438d00804f009c135820b19c5203e6d28cef0e9e203c9914f0f8a920dec19c4f0d9d1a0e0c03f4f038d424cf277ec22d000d16a629c820b189e0dac2d44e399c72002c807433b8a8e1a5419d954e9df33cdc45c4ef7a71e4d5c9cd4ef39696492c5ac433b8dce1b84300833a890f14fc24344e5866a0cdc28d84e49de315244884edf8d32408275cc5c71d713b761358a329d6709f40be47f58a3e146c3fa4435846e00742f9854906f6158c49f824519d210d49af835a80bf017c3cc43579d660d5a5e5c15917953b6622e93089d93050490448bd873644c20c6c723117a06348cb4ec79082062c90c418d831606140c681269d87044c22692b89d8306dc2278651249d2206089844d2915213639085bd29e10d5e232834d29da0d5c1e948338b8e2202412cde3083235ca1ecc1b500d6118439594f529d10f160519113078a1d9a0c4c6510d660f6496e8825104e20cc426818922953ae605181b5169e48143f7876f10224a840634eb5a2064c8a759c34d0e0a1c4423293829d473a8c3968eb29d472be43938afa9d2b4c2c6b24e9388220fc2748c8c107a53a369858e8b9ce63592741d4010546181c1224e81aa9225e273ec313000d39ee70793fc9cef0bbc080443981ca493421c4e738466001a737d2c121f939b682594748c5f1e94428862f261e17e47fb4bab97561f4a72bd4a320c5394e26492e692931c6c14b89489ba30bdc6ff84d680a30144958436186de0d846e84e49853607f20b2c1af013205926f5c4731bd5390e8a7820b1c3538fe2c18c4c9c3f172470f4a67895a511c5334e378b9248122b3c56728bd38c61b58e549c5b2df42de8b809c4f06649414cb596da16f45b443f387e6102485446798dee19e21fac3f51969389635493d70c8d38668de8ab4954714fc5514e11a366384a52ec3b5212123de47b8a0f14ba160452d467d8afe19f2290c5270a4216823a2d4c729121d122a0c54122d138366be820b1d2138062a583389bfb08dc2d245e18bc2506249ac51b126937de35f93a89a77089469d4df396ba46945c74def90da11026f3c2650015303e6f18d8704ce36aa5bfcb7f1e692bae5658de7181d045e08b8e24876f2bac7278e7b076e39da575caeb20e20ee48674aeb877a0eec83546298a6a18a2551c4491ee614ec7ba44498a7214d42998f76822f045c9168448822f2a245758aa3022e2b5a010cebd0041379e2c285811819373e56685bd15a107fe0f2945d03fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a4841dd9b8607741b6836083bb07741b483671b8d07761fd904282cb276c4eb89ff13f212f49ce40d980d606d441f88410f021db409b818b1ef1022604487151445022609189b701122cc406c8b1902ca0f0444a4165824626dc25d81b50eda21048bd82108113048c4db81dd01b22c64ab98b1f00d605942338b2d1d861e0c3b68865112a288c2668b37046a2ccc0448a8482cb048c4db81dd01b22c64ab98b1f00d607242848b3302ca2cdc2de86d7165a3b0c3c1886529622a120b2cceb093a072409189b705ce13344c08b0714462cbc07a889502821da48ac81648daf036458c8ceb093a048c4db806b03ba1c842de8715144622543b78869244e1c8443488910bd21b5c2b9861509cd1c5606c82e91631036609189b7036a077418587eb0fde1fa43c0876f10ba1c5439e80d9163e01ac7618b2d08ce031404c8a23038a133472985090f5503660ee8715024626dc0da830b0fd221743f780d9121b1274a6d40d981b2288c09188df136d03660ee846b0e7a07142668e5301b21eae59b8b2f11422cca38acb310e2a2c4c59647158f562c1c09189b71662262458f81b503ba08e432e84690e2a2ca4891834d0346454c599921d166e1ccc35d94630e3615cc48647158e62048c4db80a30e291eae09189b71662262458f81b506161fbc40887910fd61f3c3d58b0f243a0bd459b4b13824626dc089844b21ae2a12587cb1304c60c240ee8123136e08e45118e5101ea331c7908b2d165e127432e82f70d7e1ccca70871b0c2a18d431c86bd1a7e18ac5948b0f166633dc19f87168f572cc416e8a2305be570459b4715a9d62a1233ec55d0cb21eaa1e0c069150907761e08715024626dc0dd8b350e560c443f5878103ba19f45988a8500d22424a748b2903160d5c09b844f165919f692a8b3487832ccc1e08b31024626dc45292e11082219441f887d166a2a142c0894b0df6384a1e0cb3503ba048c4db83c116520d5c596945715090f0609189b7166a05645424211846a2cca0eecb35163e077459982351632048c1ec89b683bb2c7c2f185a5166a15fc58f8123136e2a14036807f1bbd048e11b8de51d4a08bc59981b7169e1cbc3f587ef0f021ecc43e88431dea2c1c0918b1f0b0601bc76c888104222cc45968f831d5e3aec59a826b0cf9048e1178de507822c3c0ee9407166248b411783c1161e0774a038b311bca0c2477a82b300ea3a9411b8b3308962cb479c8b290246571279cc07510ee448a0eecde5046e08bc7528b33169e1fac43e8b350b0207744528f8316610f0611783c11eca2cd21e0c22f07824d5c6f2823716662d3c3f788430e5e06dca03871716623ce427b4f65845e0f049ab8de5046e3a945998b4f0fd621f4397858129de2cb49d8925516610f0677a8de5061208dc1178ea516662d3c3f5887d0e5e0f0459a82bb0b0253bc9c78b2c87833bd46f28237045e2ccc5a787ef1022210c39781b7280e2cc427b82f90886112c24e8b2d293a231c38b8f3b22322ca419f943b0b8e0f04176c39905d93bd61178de5046e3a945998ef5166a16047b28b311f06290277ac22f1eca2cc47c18de5046e3a945998b4f0fd61e040db9407163e01bc78981371dea07a40858dad161d3e0e11784431f06548c59a4f838886379411781b7046e2ccc230844f163e2cb4a998357166e20cc5944f659bca08dc1178b33169e1fbc42181b705e2237459b4f55aab629a2752c22f15091e4e390879299232df46488c389c4f01bc8844de5846608bc58c4d559cba457c919492f9c4e17c47138735125d2a5e1068a911d822a5a0ffc83903fd22ce6aa88b31dd6099471c48b384ce22ca6bccde51dd63d946bc4e7585263c12025ce2b07763ea2024c049009510d6024843480570124015433b80920cea4a4c049129134ee0248d3a9a130124684419f8092067a51dc049147505c6024817098b3012462c4173809205ca245c04909151e16024878489ff012427f44138092104a067c049019d37b60248dec8153012405441478092051a71ec049222d16c602485b09a1b01246864dc580923d52674c04919d1356e0249144999b01247c14cc1809238f265fc0491ce9327e0248c9e8ad701242b546eb80921baa575c0491ab52b3e0248cc09553012465f4951809225424a7c049129d132e02484ca928f01244a3468980921a22130c04904c125160248944928301244a0493f809224fa300c0490c0124a60248ccc9233012449448f78092246244ec04911391f5e02487d68b7701242dd47cd80921f3238dc0490e3506a602481a88db70894a4944dd89ba0ba47c644dd9f1a2b3c5668ad115d6234426e88f71d4a4ad441d883d10ba0b4455482fb0d6a4bf436d866d1b893e365758ab11efa48b27bdc04926de24fa7bcc1b5246d3bd60db92709d7b4d5ca3e95408043008475e8ab086330c6415d4e5182261cc422593f49a3f01248884cd7881a103c77543518ba64b1c1a8492f80923bd23c6c5490ac60dec2d047198a921fe21e6c225227d0d562e9835507991c5611a8b1882d706bc0b5878d0f1e1e043b6951502611c268b585068beb17e420280d7269d10fe0da94e525710c1e5ef85bd17b508262ab8208834f1e9442884da834b00a4102837321c901260d28048832f0ce428f931e8093065c19b8048834b069c0d28e50834f012401c8cd6834b) (ReplayFast.packedGroup 6 0x826104821305c60832109c21315ce03e459782e90411084e1758209957e084c3e08abf04122bec2668a1b0362084c57f872f06221fbc3c889b71356237c2608ae6936f082457d84cd14362b9c46180f70982565457a47c1836e2c0c57f87c1109716f429647c1960612fc57346c98b7a12fc296d0452409084e55f8213143608dc4d581bb04122bec2668b030e4a0c443f4885d0e820714880924515ce2bd424e959305de4f62109c2131606131411b815b19022afc39289ab299e1fbc3c893d115cd084e0ad82f10d920aec42542098a5a082410987c1135608dc1198a668f832a2c1048b0304261f0450d452d8412084c116823114cd082616f821314362b9c25b8aeb15fe2e1c4d591e5108e1fc410491e3157d08261098a1b03662b9c25b8aaf15d62bfc5c389ab23ca2104432876d10761efc42384ed027e3a8c296822d151602849958e5d2606232c7bc89b70a6608225c3cae7155e084c50d82331dda2afa575c213143608d455f8ae71dda0b7c557421385ea2c0c5c38aff15d608cc11689ab04262a2a575c2f515d62c0a54ec4b915392e1e17a8b03046a2bae90e8abe94cf286c55f8b0315fe250e0db84c50b7a41145c848c180d656740c5843e8d931b2450d48b5935201ac5664879970e5444549481f9286299c53742d5a1fa49e416a4241973203140c3809f013a43d416292eb042a090494b4793847a37fa030c061013e53a2374c2531c05196e0a78c6528cd176e1ee947c8a47148c674849a8baf150c29f90bc870316f43c942518dc61ba45758d3b10e502d639e8cac8163119c978407784a240a2028cfed051631ea011d0f5004601440178d8680a33564011cd1900a201d401188791e2d008e028807707020e2c03a801d1a32008c7a58105016a175c2ed88b480ef014403a801d1a32008c7a580771e2e006443c88c080f3020417a958280a3346440f80b100a201e494940b98a36149432d8e2480a321e402880b92561014600e80511d2102c640f8d1900463a340588d1310f20a0c354481f9a32008c03f80b1103e344e04081c1128d207e03f8d19210a3a3414195411ce6207a1bec37d267d341e2a586070c5517562ea85d10ba63c74a14435d80ea45b21acc35908d20d7267dcf7b07dd33c609f92aa99d743dc1c84ce79ce6509a670c04f00f9069e0d387d2996f09e43038b070c8d32c63508c6498af158c62b407d9ed201f2650c27d0fe532762f4915d1129320e0408eb70a2314446d84c6f8102351c75b484b81023ada358c64327b23baa326c64d0d62185c38f884b242131962a495668fbb4dfc3ee4c5786fe4c4a0b7c16f02ea06a2626c72b0cfe220c3f894ce987f026497f4c258e561c946264b8780de544a24ac0e104e64b12210c4110841124e24984948e0b1c142834b8596fa2d742228b8491af377469390b289cb1c6c164894088633a1457e84bf15c50d6e7c28d9482e70d6c0b990a706f200121adc379085a13920b9c379000a235c19a851b066e00341ad842d08624c4c0078e61076a422c1e483c7166e31643758172966f428c1de8e6091a3234427b4b3584ee48ea241d06705750fce1f990a307ee42da1b0c3611c9a084419b833519c2120c008851f27c52cce0de8f569663381476283bb1dd11f1633a8cb68dff1f1437f4b2f84c6190c9f280811dd521d63138eea8d0f1d5470b429183d621d437d8290806b17ec01a913a8caf1a1c15286350c72195a122c68319d20912596d0a12162101477146e782264eea370c6e10dce1c6a1e2c113036a01ac1e24b299ac240e2288c0f701f228ba1a1c675006209ac3e9925b0f4a1444428834295b70ff46374ad595a62acc56d844515a92226a128888963f118c30293ac86db0db41b98c3e96332c641b7836d1be92c6683883731b911ca61af8c348dfb0c4c138955689971c6c1928e3c891f3adc818902f03e6409a217cca1085d122e6f186d51bc110be2458ded09962e1c217848e824f06f4394806908be3d3c96691f50dfa062c0c281269627110c9724b0f95322c4c17a8a9f09722c3a589ca99153629f450584bb051a266c1198304961f2a6c53e85c91b052c1e583808e8c8b181c13c8644960f09e430382df04be004487b4a858a8e24642d0487390e64552130c01704c118ae11b801d0c5528ee87b801119850f7610c82390cad0526007814883130f740c44a2387ba46824dbc3dd2af50bf61ee82fc93130f74980479787ba1e5a3acc3dd0eb1063e1ee818e8eab0f743aa479587ba1e5237fc3dd0dfd212e1ee884a854b1ba4371871a83b307641524413870e5312114c229082524c622e922c92370a4c76542458a8e1804122481d86f2490a40dc02912610f7664183dd077634ba3d5c9190b4505f6264814d038a05f21eec7ab19e20f746418d25077a34ba1eec3dd193a43dc40e80391036348240ec3dd26ce339a40dc12b18c91eae1ee91dd19e10f766418d2f07ba0ef4692419786f2065a1eecd351a5e0f741dd8cf087bb0f7468d8611076a344a1eec3bb19e20ef469287ab1a420fdc1ee881d0f5232c41f291e1123632723d5d32f206634ac0028c6519620d7c1bc8c4f18ae341a38ac93f1476468c21784810e351b5e233873d115d1426174823a84b7437411287d684b3096440d825a87f730941f443c181ae42921b0ce4d042233ec19b42119c9a)) (q (ReplayFast.packedGroup 6 0xe0e2458ddc854723d40e1c06f00d6268a039c2752699013e746934119ea0e0c1c581c322de3a3411d92c70546013c36d8073074a0e8c62886c70e7a3332151d30b208e33d41c1838b038645bc746823b258e57241d2822b18c231420e1ce8d1e1a3d2c746807f2616222c8238e8d003a0e2c20e85290332196466f93410b0e425c1d29549258e2dac11d82a30e7e0bac38d83cb0386327a20ed30b208e3a3400e841d120216c46b2441da6160e2c655888b208e3a346289341212e3a041d241c3838613621a7ce350017002c7ff432ba61639f46b242a38b320abc32f8f15054656a4303890e82670d3c572832b154a04444158a9b1a8a2be409989a9036a03e43298209096a2af420e9573159912d61a78ae506562a94088882b1536351457c8133135206d407c865304120c2439288bb19320acc50c84431d6e05ec978432b869e2b944158a9b0c4e03e409989a9036a0cac55e872525961fac3e7826d047a12d410482bb27ee448457644b5826626a4572834f10562a6c1958abd1176286496587eb0f0212d407c882d088611ac45a8134905b12d439e834f10562a6c1958abd25961fa442e8ae50c4e4bc47298b0c865712d419582e9143112d61a78ae510562a6c57c84b5108e1fc49658abd105a0b44556482d8c4e1ad48b9482b869e2b9417182ef05ae2af450c82d515590d3e58082df00be0d3c55e8ae516020bd450c80f7026626a40da8aad29f247121a7c2eb16010d0615d902886570b4455682e315360bac5808133135206bc07a832b0682110c2358467116a2b9457684c3171a50221a0c2eb05c60cac54d80f505a22ab458081c9026626a40d793d5093a510c94f8aa5047a0abc32f920d045a0a8c2b2811c86572a6c07a815b165d04ce0998233157904ce572832b15f204cc1048341099a2c041a78e5b15350d3e1a0834f05b22ab21a7c32b15f204cc1048341099a2c0430f81b70d6a017c788434186562be409982091432017c644432b86820cac50c434188aa06dc17a8b01289a4ef2195c32b1dda2a6c16b8aac82670d04a03873d08ce04ca16ac13f05a904ce0e3850715da044c5728acd088606dc0998a19099a2c0420e82ef15350d06a91936d068240a2099c113036e03dc9be813316021df4263882310620d3c57943418682501c57c91e30fde210c572936d096a471c58082f514310d061a08aed1d5e2b3457c845d245a2be21a0c1132b5e20ac3f5882d0f020d0456c8acd089a260c8df8aa5055a2a6c07c8ae486830d045668ad9a80e2be4225805f23490d061848007089a0d0456c922d1d5a2be2415c1b70fe21e1c18891e30e4a2be45809407099a2b345728a1908ae4eaa3c4c1b71056350a23ec14101324be49b287890de220c423e4b99a95e313c85c46138cb2184a5c8c45918052e1e7b58e4c86a30d7c726835100fd2ca66eb8f8e86a3393473993d280934d5c1a84037806e01f4024906896070cb467e4af79cfa40ea4dbc9b715c31aa41044ad38a7e5202520c335066e40cc28e800f1d5a0e947974a1588d21aa240fd447103d068689f935b0341284e07092c489e706e4279915b1e41255626288de91ff563c44a48f180d25462454cf611c42129e1de8f5c88630a4c782825a8853308c4554381835e02641c040c3a7ba022202fc0c305ea030c24e88a90862129c4aa805f097e26b40a681c50852562c568807f065e01ac6e04429838a3fd45808429118311ac9ea4429958233141ab88fe80bf255425380c3086222a424e8ae9156a268c0db88c104120f647fa8ae50b7a3ae490285c30b8a3f4c56281b71a861fac413878111e2110c2328adf14823b0493d84290a6a185c02f48c195d207149ea846b158a110c55a89a3252a23045724955a8ee10c2253c95515d2129c57b4955897e12b457048ff9d722b72454c431046e030c24e886f1152255447f84bf15ca2ad43a281b7106601d47568ad291ff21bc11b897b1fa6119466248a9893a030c0e088ff115208224aac0c30382127445448ff893a21bc11b88ff097e048c5728ab50b9216f490a48ff893a21bc11b8ae916022b0422c8a408187030c4aa8a11098a2ba2061ce7f11fe1304571849d0e6e474447f84af09822b84a90849d11fe13042578a130186268c04c8ab515ca2b140358ef881872ad457089a3013254c457f8ac50d7e0f64104846715be030c56985d315523592509c4af09821274570953108ca2b7c089846b088654841048ab50e564fd41788a9491ff39fc24e8a171422129c50a88ff29b60bc404085dd1422283c1978aff1d8923fe5088e7f142e1cdc24e820911fe283c2808465142621bc2228a0c91ff39fc50b8a11094e23fc50a4affaa9a219a47fca11065e08241af88c300fe23fc1788a111416177404086231dd655346b74afba3a6062c465434f869e1bdc3734af59c7e305a400c2b92051199e400866695d711640444ae780d22b8a1f9c3f31a212afe111935687bf21bc1ef46679aba199c6f84aaf803631b2545c5570945299e6af8208837f06fc0de89ea943730cc60c895d17b126de96c90288dcf111c37341278b02049a1e2c44d078923ae39388ea8067074401949ab8b3633d2340c72f184912a62a586808033005c00c418989520622059d4a701650f0e25783c28f832ca475b84191ce1084e5668dcf1342283c7b392511501) (ReplayFast.packedGroup 6 0x5c006854718be0bca160c219047217646b540cf861a242c11685470d06086411c8595058a033c2ec8d6b05ee0bcc44e92c51ac9033e1868219047216540ca8227019e0a0c1778219047216542a387cd064a1a0c162821529761354160430d8d1e242c10a854719ea2a142ae86e30c8e0bfe141843a85e7242c10a843a85b717c49fe42d992163592162c63507ba16ea160c2f31dca377409590aa856f237c64342758a7e3b3a134cdef08dd09360ce81952b4e125a10ac24d20be1a5449a855f0a4e5434292833b0aca085413a83df049a55a210ac215049b0e1412695011ac909361c2888a847f06d411f42418cbe40fa10ad54d1ac9043611b801d0f721f32048c35f01224cb46b240918be208dc00e8cc10e6a0d7c086813d0dca1eac2a486eb012219a415b409186be024209ed32d11150436997888b05e217c437283130905040e08182f50219040e08182ef0219040e5bd80f317b227e40818bb7186e25ac4b7866b0182552c3f688650fd221743f387db0fde1dbc3f588270d6a1cbc0dd88a10b7a22c4a2485e915424814312861d0df6170c2e28d6704821464424879b105e214c1d980930ea21fec3de8215058a0b040c3818504d24d8c0648f7924fe3264407842a821b03044fc80f302062edc534810d01322dec5ec92330fde1e4409f89f9037603d40b1410d81e62f640608103176e27e453492330fde1e44178878b186d040e0798103021a04f416d8c36827b27e45ec80c10ef629a2086c2d9020703cc5ec8b7b021a040c08980c10e5e27e418687eb0f022b8caeb80f505ba29a2081c103184e04f40b2c469293904f606080f317b21cbc4fc830d0fde20443358a1b18321b64051890919ee14cca758eb4821b2e9408880f317b227e45bd82dd14d22b9c4b0410397fa03040798bd90e5e27e40dd8ae31b26256c0448c19064e07a478940f385c604f408682e90182059408180f314ca3e1c08992e1107e1e04508821f80d2426a079c10d05d2122c09e816502060304040821f01ea2ddc22592e10e5a177492480f2843f03043968eb7055e0ec45d18adf02ee03ca081c081020505961748081027a04340b2810394d22dec07a8eb701ea0abc5718ba50222040a0b2c13d021a0ba424580c102ca2844079873f043e02842e480691cf22ccc52b85731209087e1578a11241628fa0b2c13d018208b41468088827b0434174848b018227e44ca872d027a27fc25e82e3191a272410f89f705a2276c0b284f3055e110c6f4421f897a1cb422584f305a2276a09ec2e905e204f4157841c827b332c20e410d85d2043209bc8a310d253c2086c2e3021a04dcab98a56826f04dc646806b021a0d7c0608a1100fe160c8b78db90d42377a086c0c105d604dc0868721191a06d407a8a952ae62d8ca6c80f2821b29bc07a8b808207575c3be87bf0fa20a4407940c1821a030408193c7026f02043ef4123827e0bec034871f035e1944089844f24f6225c7948d6d0d0e1df42c285790afa185c04f80a30fb626243cc85af248d03ce1168088818304cc07980c105c62f6a081c10317b5043607982e90de22f6a081c6f101e708cc08680f30206048c26694071922190c5b99030824703cc2818bda821b0bbc079c8bb14d603cc614810d024630cc7e2941e8247040c03a94072a6630e461d844f0ca243f499a87eb0ae60f3a086c0f31852044c53581ad0206048c086940718721caca15865116fa0bfc17882d7062230ec5dc87e70d6a04fc4c487db058a087c3aa410d888603cc614830914d630cca3f8e5105e22df2079ca6b01e6487c61940f394d6040c23286f3280e0d5ca99849d09ae306c61d81ad21fa1fbc3c8813d0fce1efc3f587d502461734340830912e647ec0f4813717721c1c7908e6f1e462624079810c826f30e46ff823d201a2e9c126938e820722d461d823317b61c940db8bff024604cc188806f0fd61f9c3c0887d0fb6220461488d718724ee43a28103026e301433f8ba7021606140f4864b1c96231c5dc823d25d5235e5ff88b5187608cc5ed921d186604cc0db872506221fac3c088811d5e30a245dc23317b522d61788bff04662f6c45a8a6b16fa487c61988bb0e6e2c4a45dc1b706161fac3c08e27026522d62668931186520b604093c71d6d1f7e1898eb68f0b029c0c746f388ca557a378c13301831bc453580c10a0730cc90e82f5187503063ef86f114d627ec03481bb099a30ec39283110fd61fbc3c0876f0fca04dc3c28443183603040c380a10112133461d81c52ac6140c8838c2f093a0e6423c40c193f606ec3788a6b099a30ec39283110fde1dbc03486f301811f7e3788a6b13f601a40c595c318661334ace8c3a8de327ec04c86f08de727ec69887850de6306a3c2c1bb00d2444a379c1bb14d6133461d872506221fac3c080690f0a1bcc617478580d205f426482ef01de00dcaeb8667022653141ab8c288de706ec39283110fde1f9425686b3247e0ed497b959c8de327ec0dd86f10eda1fb418546f193f601a4062423f81424ab20b0c13f0362044411f816106221bc437987df19e11926684864884e709cc3c241d5839e0754792482b9cd623bc710469f99ae561a18ac69f06291ac63fe85dd1dd5194ea3690ac8b6342cc46b8cef20f912d636786b0891706b47b740098f8e1fdc2fd80090f3910760408c8d1d6d))) (q (q (ReplayFast.packedGroup 6 0x35c031c0630ea503c6004800101e2063c9428225043205720c7cd7304163b9a0aec21703964a140c7815d1bc6152c76a826304ca076c6d5415d83964a1410590bb0a96057413182651ffa076e14986451e0a2b3a0e5c92b2171063e135815da2f223f2078c0090432000402780f103963ed40ed815d040a378c1358ed482bb3eac13591791c5503c66588565044a152410c8239046246bc488878d0d3a1f5c07386c501e2013c9e182390a9215948d787d7064a1a743358dfb02ba063c6d58de31d26376a0c7d3c302ba3fc49e1815d1bf6063c1f8812b09fe2cb20aecea71dd245e470240f1852609847cd40098002002498580371cfa3e3a004c001001205746b98e89041603c4773415d9bf605746c38f1903d6053c2a4913f001a442c0f641eba6ae3d34021831f03a607a40238f611c423c9404380d50e960da43fd81eb1ebe32c40f6c12b1eb507ae3a783b50f8505760ae81ed008e07aa0f6c14f009e40c20f5c15d26ae37ec0c7804f03d609946d5820b1ff907ae027821711fa4d5c0f387a7069e03540f541e7a3c2079c85c41eb810e013c0f58ddf1bc2079c0f6879e842f3f3c1058da083db021c13f804f039e07ac6ef8dcd063e155465787530bfe00f46ec8251191d07ae0e7820b266e41fa0c7c1cf1bf642f46f18fd1210639ac71c93c3010e0c7c021939723c105769ab826b0a8605740c7831307ca1e7c3d287c710a20d3c4b68287207e07ec0fe800d002e146c29282b90cd6136c33090f91eea46420c7c14f04aa40fc32f865b08750576023814f0a9244fc006910b0875011e1898271108900260008dfb250a519c0278fb518ba086c023815d1b2e36846c38de3012a356476a85ad010e175c88f81eb03da1e7c00487b7042e36aa0aec1cb250a04ac9979468808f00040e5821b0022519c7da92850a92013c023826327860c0c0ae825d0e0209ac47b8f0b1e061e340c794691e9a3904110842120da3d620e5c1cb1ae5088634e83130a92241c16482c70f1a33441da87d712321ba487791571ea5085e1388c75042d086e00087192509072e74482051d35063e1898cd10b3e21dc15c85611b4d05765d48f6281e31524297403780723382000cfbf20ae05746e080f100023d0472393270f6e1e7c8f08263006d05760ae8e4682bf1bfc110415d9e8203c4000853f264e1edc3cf8c4f1036478482a8f9104c6013c2b2901303960384149870103fa0c4c12d410f8b7e19342c440f19d8a057482a810f1b823d04627800101e105760008f41009e416407883e4821f39f480940f18f3e1edc9938e468003391c80980f1057a416402790551e82000410c90c70f6e1e7c627815c8003416413f80871e8200bc2d6853f039e043c762815f11b24d5c7ef903d04ca035418f911f0f3e1edc3a3803d00020944a06415f84fe0c4c02790551e823e44445936720a2054c0aece7d1b81054e2ab83730945043e82c827f0626013c82a8f41000e37040878f910aae128c1af82811889043e0779059009e41547a09357197a40f44c58ca881e303c476283bd20a63c2480940f19e8209ac8bc8087057e09d40af815d07ca1e9442887a7005e073c67680f101ee0bf4087930d07e2054c28a92eb0ea61e143f1410f84ea03dc7a0853f0b5a00bc043826b22f205740af810f07ca1e9442882bd031e240c7ef906d04e2404a0c7cf4104d645e415f82fd04ea03c40af815d07ca1e7c3e3802f19da1b4c368818f0142029c10d956b1f2216f418f903d0ada54dc45f42fd824a404c0038dc0831f1d640c787d50fc64bb43fb82fd043a4b6a087cf4107ca1e94428879f102a1ea43d3826b039e33b418e904f0bf2035c20283e309b61e6c3a994710d661c7c32785cb021e029c51142bf8626404a13acf410b5a021c1359179005e14fc3b182bf04ea0ec417482eb05c628f21d8c5e31a9d0afe7a082bd04d645e41f283bd20a6021c29f8763005e1e9c3bc911d209e411c23f80a10f3e1f1c077861519da1b3c36983b120da3f7c06a82bf0fee1d5c08881b505824f643aa8795099e135c3f3883708ce0ba4188887e87630bbc26b4369810e4a5c863435d933e01ac558433b949e03d45ad430d86f22b1217fd0bb214a101477340ff81fe41e2179d0291d6e0fe4208903485b303e443a42c58e36159c24c42c1ab0e1a7c82c84111d89091e997910e848b01bc09941c181021ac20a5ce5521020ed483b404f8296013c72281c1009e091a0e0c5f30be2180402785470c7e052e02782f1125d013e027859b2a9a0b62067c0f701f228da027c90b009e052c1748233019e40fc341868f042a151c17582e3281a191c68f808101e616843029573280640a41fa86090712519a0a5c04f0d1e151c11d814b048a0bd417781c106ba347a122c2450506013c11d8e8d05e50916027823b1d1a242c10a90291b720204219414b809e08ec2a38c550b42085434182a51d1a242c17f940c823b0da480e40cf92161a0c02780cf0b2a151c65b811c819f242c2a38911011609e4485854712221684045868f150a1674360940c809f1a0c4858547009e052c067891111260a9a0a5c3dd044a1b2a067c90b009e1654797821904721a0c347890b0a8e091467482251d05013e10c82390a8e0c3406786c50f9a089c1ee82250582462c0a58081009e0bca067c04f0d1e033c11286012a06) (ReplayFast.packedGroup 6 0x197c02792f480af390c52e909c80a705ec437405181b60922011d4c50001002e00080090046002c700805300a205e40f540538672146c028803b0196015ca28828b0102508c0294057807605d4177894680a7093c100405184fa020419c92c50a36032c44e400b80020024011805300a2375c00583950ade09f406592a301d9002e02980df04fa4b14069808106f23c2424a85911bae014c1af805701de002c6f190831ec642ec5698ca88017018c415818f04ce002a031c37906be018c0418dd9070637746ac83fd1aa1020e2eb81e9005207fc3d28851019a010c041875d1ffa42cc85281b523de1f6456d40cda10241f40e99078810700a449c93a280c73d847ae8f590daa0ff40ae40518002008c004806300a64774028827703aa0bbc17880830076508c1bc838706be0cf4298851d074a0efc1a7902f1b7240c4816901d1f7616b42fd8f70810700ec08080dd28460a2ca1c81d70106075c3fc84d909ae146c27d89290a56088c1014083a0563a7c40f405180a647741bc8051010502ae79f80991389020e2c88081258a31ac06e889d010611bc26687fd2061020e96984410e061c2c1118d8e80a3284c8ee846b0076475c2c881d7194a0144a708119015640aa031c0010012008c02b902880a7014c02b91df1eb60e246ed802900c609f448581150b22540c8588ff91a024282031c05723be3d6c1c48ddb0052152401d9503227e24dc32f8219215e076429f808303c63f2c3cf85ad2ac9015e02b866b088600ec031828308da190c93393192a62046c4bc406380c6015c33584431abe15248d78231019a143208ec549236d04162a485a280af015c031c03b04fa110c0eb8edb020a018c44e8abf08862abc304405780ae0822078c39b08f9018e0bd8fd280af4774221803b0d52383c860856529ae0dec073806300a7015c029816f0515018e666873d0c11008e004800101e2008c2218063023a3e9c7d5867515c203c408e8fa700c63eac33a8f0b04fa3ea42c88fa107ee17e473e8d97005238aca5787a507e221447bf8ca303b63e9208ec063088603c408e827d03d5047608e80630892155c0e8859102a619d40d28f591ec20c8c1fb85f903e225c494d885710a216e431441f1834a04741b383731e9a19946c341a5823a054c33a81a50b22018c22181f10626001c6ac8dd91bc200bca5783f70bf20fc43d28dab10a2076c6518ddc83e303c45704153823a018c22180f11ec6054c6af81f082a70c4c0a980071bc507c60318f63023a07c40d28de283e3018c08e8f631cd6081c1b38665210507ae3548a6683b709dc01d891e823b03c485c806321763d7c2a1803b1f9e399c2d694af0f3e0ef4859817b28a23ff42fd80330a7501e62998f6080c70a0c2c8854b0076110c040943f00f21fcc4b48fd3087a1822011c0010012008ca62806323ba3d8a031c06301e240b408e838700c636e408e806306f20d7c29c80ef1952407208ed02900c703c403190ad1f463d6c8588e0106be155c13e8313000e128c6ed406381e2125413e85911cfa037c6f18fab217a018c7e840df9cfa00ec700881d19d5018e2d681d5217642a47b190011546155c627832323e1008e000800900c609f4078803b092a04747848081020a037c44e80231151063e2538f6082bb0bd45c040238076041406980811942164407780231f5242e485390b51ffe39a41fe8267005e05748f7866b0ce60a1c14482b523aa21bc5bd40238b222cdc4b48591031e008c7bf8e2b1f4a099c01781d387fa31c2011c03b082653143fc817312ae0d7c28e83cb074e0934028870b2a8619ac0118c9721ca0ef4733418f8c2a234c0c783b51056399423b83fd16f1063e489908e823b125413e85910c2a3d6c8578c6723ae428430a90ab07e61b54671802f1cc5018e0008063010b09dc5094063800200240318fd70c2a03c408c85911e6a38ec01780852989018e00080091e6a018c0178e3a80c73f5c13180f1298a018c042c54303ca1e9c3af81d506be04746dc902906f230ac03881b50bf6150c0f2879f0f8e43c43a48f89203a38ec813902d28f600cc6b481f10b1e3394042866d0ce61adc28b411d870e40a2031c03b00c503c68ef80f104c609f4141827720524c2c8188f0f023905762a1862f03c904766dc815d21ea3cd47c4854303ca1e94428879f0e92150c7eb811d203a4c3c223912e82bb3e246dc8fd7023a407479a90f526aa1e7c3a4926a81e303c40a7d1d7205e38ec1de902a81e303c434590fe81e300ec6258cca80130024000934301c639f4071827d1996038c942829901c64a1476d816f0196146c8f340ed82de0202071d3431652053a031c0e31ced0026000806300723384000800900c64c2c77e8f8e80c7002410c8063029e013c97d8f35068e40ba031c009000203c474480630ae6013c0ae8f5901da0c4c0c781d3046208bc3c692c729723cdc9e141d38626238a0c7c313009e3d8c20888e31eb503b60318e891bf6361c07682711e4a03540ea8e211ec2361c10c81ef1e9a0c7c021818e82bb018c6c38f611d1237ec10c832301ae03b40f78f4d0086057413881d51c42063e1b48f1882bb361c40c80ed8d4207b2031d2851e32074c6c38f611d1237ec10c8e21218e021c3dd815d1eb2063c03180d501da3c920c7d2851b0e0c7c7a689850256194a0aecd870646)) (q (ReplayFast.packedGroup 6 0x1d2401e4031806204ac73140319c8e00b42a58009042a399c41c879f1c76205476f8e35006211d49b18045827a3982018ce470a9608547338e3b1dbe38d47348699001200b441c879f102a14e40928c93035a1ea40e780311cb20c842d5804500223d1c730931b0bfe107c3cd84710aaa0de472a40458642085473381cf18fe207472a80431fc6011487d8796806300b473383990012058c41c879f0e9200c47238e67007a3564991812b1caa05cc731403d9cce391c01c93171cc638ec0528e550aaa0d9c1a5803d00f902967399252806300247238031083e05540528d59262e398c226844f1c76242c733925b2746153c1be8e5482c714fc734415581a6035c6618e60814b00c400481e50f421d3420f8e470a96073c3e3874918fe324c0d681130256398c71d82150d323b7ca658e6708e238d4730835f06f201441918e55027e1d3c67780a5071904f60958e631c7609fc34c84a8825b026493b411f823e08cc04c89f0823f047c09f82d11769047e566811f046627c406081af05c62da407d81630f1e1db411f411f845a2c8a08bc6b512fd04264a79534820f124c0aa933308ce330a080c28511662a4a075cee5216e3d7485180e98a86069a06ec099145d03462a18ad280f701ec77340bd80124f0c18240af8a6a17e419181cf041609ac2bd8027034e1e7c2da93f080ef0fe41fb8eea8097041c125403f9e5a39f4412402b80963adc01f807f0055012e02587c100ee0e2c768404b9d6e10643e0807701d60e2c6de403f9d6e3ddc015ced108320422001c0d1017a012c24e803f015e08bc119800301ba000401580e919560dbca4240e9800602bc02e8233045e00fc02580bd01a203740158001046e04cc24e85a50ae6110c074916d2a8e06ac08094d30d120e643578485022e29fc5068c9b1575045e39788710b92282454488cd150d040611b80bd026600fc2b9822f046617047a7810081d32a0c4448acb15122b5c55d836512a651d2015c2370b4a017402785ef038e3ab4a5d8eaf00561784344860d0fb90376068804b000602bc02e8237007e14847ee85a5009e08bc43b878d0a9252b43b0954101ba290497a40dd8b4a0cb401194ad0f1a10ec34d868929ae0d14008848119f50346057805d046e02f4025849d000600fc2d2804f045e08cc43b87732a465214068832d0f1a3bc4a56802329ba3904aa082cb21623b8c08b826b1b5a2c3a068c237000602bc01f804b093a02f411985a50ee6548ca42800106de32aa05ec04b093a000c057805d007e15cc11782330bde0344a33953701d2071c05e92a700110346004832d0096127411b8003015e017401f85a50ae608bc11987732a4602f41b7942f2a6e51a205ec0d1017a172458a82f9164102f646480bd11122f02068c23728d6037205ec8c9178204b463e404b800604f401fc03f0a6e0004057822f000602f40688371023e2a0488a939322a2226401e804b00e2452475e87c31585047e01f80af01a2082c88a40d1a00a00fe00180d1007e399c85c83b52122184400290a4807f02bc01f8f610a7202f49c9908102e642bc095811e807f0344001803f1c420ed47a98611000a3d6201fc533015e08dc1968009026603441178233000602f49c981a515622a046e7888711320bd401f8d55141d069602e8373034a05cc0a581d18c2208420d2cc790c220014850411f80060cb401180af017a3a249c98ed32a6e05cc74d8ee306e62262068c0af065a00240018023017a034408f8f5d1dca4e4c83e812b02e642aa08fc32d0012017a068c05f216502be057800300024a2c0578001000600246ac805f1bba03440028dd881a318446f083b51ba902be8a08003110a020e1968d6480e342049ab8fa8800701d41af80bd045e02bc041832d001206940018ee91ae614fc44c88871d36010c9ab8ed280070694041832d001201d40578dfb045e0d7c11b80bd00061e341bc935701a207443d3875f00e201040958fa281a301d4117800326ae020c1bc82370f1a06941968009015e37ec1af8ddf1bb6365c1a190e51bc619ac65d8db880070694041832d001201d40578dfb045e08cc43b835f000637846ac8dcd0a7e52bc3d0874d076a0ef46ea8ddd0c2237640e98de3009e152c87b83951bbe003c00985550b1a19ac056846f023e37bc1319286815b01d40688ead015a0e8c4618d28823f020c19680090466047c17783d483a701d46f094af0f4a214429f8237026609ac20285bd28e1000e1af80bd03a6175c0f188870f3e000c01e804318561f1c80e908303f60a4c13582870fee3fa20e9c07506be02f4027839503a21e9c3af807100864d4c80e41d183c62e6464241a5810601d40578dfb1ec238846c38e89034a1d6c1da83bd1ea63d743088f590646035c0e88f4d008655ac78c41d19d12361c0b981ec834b01d46c3832d00120d7c05e8071008604ac7a683791eb5020e057822f000201d41af911501062cc49ab89590722063e0278cfc815f01d4117887702f6222c0418ec9015e05c2041c075010600041af80bd222a450c44c804a82f70cb40054179994e13d20bac1a902de342c154415d82f6134a0a9c0811d6e033e0678f548237412c2f441198b7a2fda08ac6fb129504065448e6d1575037e06684dc81bb08dc0378bc281b7383477f40cd8afe160c10440838a82013c29b4063a0c2) (q (ReplayFast.packedGroup 6 0x164c34584db13422a0454980a105e20ac447b8ad115620c94ace8ac905de12c44c94051808e01440168009004652bc3cf87c7006a0c4c15d82b904e20a1c4b68daa80a304ac0118231005a000400494af00a207bc023879f20f649943e390f1050e25b40fa8ff905263e8a028c2090ae61e7c878823708860e1408289a11502153c05f823515620ae46a18c4d050e1f9c37d92bb2721011e0278573005a002429f8001006a08dc6f18047041207bc84180430256221c85894cd070a08d41ae4031806a098c13582650062013c6f18819008f1a8409590b0806300b40048023295e1e843a6853f000208c42f1803126ae011cab7850b1f563dfc335854b0c8900c60168009004652bc3d0874d0a7e00042f180311c3a011e03d90bb1a0e152ca9786448063011c1a7402d804600d4016805900460eec0168031006a08c485c8de106e201540288263205e4d5c1898a8b1f510146774832d004631a4201840f2126222c1f590ae805b00b4028803100460eec4ac8ee8805b0cb401a8231004600b41dd938526ae3ed2016c051065a0d7c0168573006200d4011820907720eec7748de1270a381c85a836521260f841f590a680a3013c5814031865a00c40c7832d00a2359202ac05500450146018832d006a08c4011805106be31141408b828063008c01883bb205d00c601890fe80a3178c028805500b30eec0e540558a8a178c8b383bb0f4242e4275908080a3151419f9357250a459c1dd87a1217201268e580708063185401883332a5e1cec35185d10ba601241ac805900aa05c490b40498c2a0ccc352952f0b9e1744335832d0a9a00d42f18b8700924fbc0288267181e3ff42d48fe880a30cb401a85e30046079c3d0914319aa1d34105850a80930cb430a83330d4a2e1c2a6952f0c561cec33594bf006a08c4309866112361004942833080630cb4018859b005900c61968035046e00c48a1832f038500c6041832d006a008c1dd9093111601247da82090662116420085f10be600c46554049911608c40248e4901fa23da01ace7d1d2a3d0c01a40458a7201e201ec10f0f3900d6041800900020ccc819877704124cec6af40338776008a018c715214d00b611889ab005a35943508313046e013c159827d05820a8c8a1402d8b2e1cec2c9804f046e007432f8d650d420ab42f8895111ee241c1928f3b005a0d5402485b30ce21b3449f8ebf0cc6068c7cc402d906a411a011ce3b1c4200b4011832d1cfa00c448593c111fa0cc422c8cbd1cc500c673e8d591cd200b43358023065a39ac018835f00de0d941b793c100d63954731950d0ee637f42b18c57012226b431086d510f2399482382e319be0f2467981a8806300b433590ff1cd6388401189591c0900b60168e7d1c7500b671d8e211ab200b47318031042a1a84019803504c620ac104820510aa38aa01ac27d041900ce0168e630062085473586a11c4235640118e05041201bc4ac40319c42008c6ac8e6711fa00c470280331cd60c0c20c897480671a64104403180460cb4784888a805b00b47358e3b1cfa35640958e05121639f46ac8e2111fa008c19689271116411c9ba8e60805b38ec011840d005a39f46ac806f1c42008c01a82051c6a011c715402d9c42008c2068e7d124a3562011ce470012008c731800b1c0a00b47358e210a861f4c3d0874d025638ec6ac930b014a399c3e28e54805b3884723854b001638140118e63196e38d406a826500620fe42058e611cca1814376864704fe38ea011c023005a4774723402d9c8e3814011854b042a4c5c7338d591c4200b472a80431c763b7c71a8265007900b60b98e468047388473580091c8e150c0118e61005a477c1c28e0506061f4c3cf87a5102a21442fa402d9c8e399c016803304c6284c18140339cce0144016ce6b008a20ac016800b1c09008e73585430012391c1eb80331cce011404e802d1c0a008c0cb83871caa39a40f08d590aaa1e7c3d080291fc601443a4874d101e3ac471a409d84c6164418140519cd6399c0228e47005a381424a8e3a8067391c735800923be0e14a6b8e05060600343e9931d0f3e1e9472a874910a200cc1f6841f013a04747158051225d02763508e3a80670e14a6b800d263a39543e391df1c0a150c71a85fb12da39a444682871cca184472c85ab0066540c71540519cd6391c022932f1ccd0116004835f004638143e9879f102a09ac2a187a510a217d47308045013a10b4028409d8fa61e94428826b0a860fb471a9177261d01462b980511c8d01162b9800906be008c70287d30f3e2054723826b0a861e9442885f51cc2073c20b8e650c22396473483210b560114028d0331c6101164c2842d1c560fb42ab92571c6900b673580090686398c01684051cc20114734402d9cd600241a18e631c8e00b441c87a10e9a1e7c3a4853900a2395471d93a319de39a46738d59015e3f8c991874f02524b7405191e91051014673580090686398c1868e46808b0024723802d10721e7c29c81cf082e39943088e59064216ac0288e55130a38ac2ab804511c9014641c879f0a72073c2aa93a3008b18643ce403d8012391c01688390f3e14e42a58e3b1dbe38d4ac0875d0252049402287c718fe01446188143013a1e5a018ce47005a00240188d59262e398c71d890b014a39a47338e5528ba0d9c9d1879f089e) (ReplayFast.packedGroup 6 0x26c64b409d829a55641ad409b988e1c3c61640878a964ccc694826880ff0714177870880f743dc0098011001e05ccaa6854b149a207ca6d8107266634a472283a5049a46141e981910e0901e639d815080eb2b3c370848109ad01961388e74806300c403f40598482095202ad03b04ce3f6a028c069008d01265278b5b179a028c95e40479d8e4a92022c09914ad01060288045008e0104024882c80a7013c38e4051808a011c1718bc30092014452d404580820114174882d00a60b9c60a4053981a01141748a5b27fe0302022c0c1181a115402240479826014c5e1872b008e296c02080c1277203dc222882d19323adc6038111173e09dc8904053808e047c52d4047a7720104814847305ea305460980c1008e2f0c1728b690c86014c16c40478182187c77781b7249e1fa437b885d097e1c4a020c041181a0c4c5e191e30fde210c39895cb0181010606080470092296c0208bc304660ac417582d1055e27c45b48511182a2ed489b8b9e8083011c0248a5b018201445b480410ffe119c603405181820bc416b8c1505aa2ed2020c0470092296c39e80c112be2da412187ff1816301c32e8041182a219c26386bf130218e432b819103260b1449940498182133417482dd05de30545e18bb516d21ad43ff86272986301c24e80b0808f304c0248c150182011c5b4805105d2396c5e14051808e012460980c116d2188c52d80fb023e2f0c17b8eef04861fac60587cf0f2609b2024c0c1008e2da42668a5b01f60bac16f8bc3176a505c2608706808f0bc460982e317863bbc3f4885d0182305417782d714b6045c5da4045a45a2f0a020ca5b036e1c9418887ef000625544f8403d89864f4201acb31083233f2018ce8b00ea4a2a017ceab129d00b60dd811a805335949858741046e4d040a88f2e804b00a4454802d0012017c01680250016000401a8029216a3b94017835f070a00c421d402f805242d4016802500163b940178031205500be012802d0012002c02780291a72008c85a83b5211e17cc000802f0cd6164c07580250a9200d40148237003a17c421a842f1b4900be012804f005242dc85a8023005a00242eb91670f3e000401781cf0bc607bc082820920fa153c18f8fcd0b5a486c2434029807a073c014849d004a08dc2f18023009e00b401785d70002002400581e31dd23bac3cf87a70f6e1d941da8ed70c224cbc7708ee306460fdc2fc8ea7046a16b404390c7264e1e7424386d300822ad42e594cf1e021f9c2ad89888083267c383809a807b00a47448ccf001500a601a8025005237847b0802d00024cbc09590ae8053009401183bb00024cbc01481ed1b0d00a60128023077600049978009076a436c02785e30a7e078c3d28851007a00a424385130b5a011413580410c6218442088c78808b00940278fd0808303bc135863108222cb201ecde31baa376c30881f31bb100a601280230776000499783b5009e00a47e88fc71f9618440f98fc8805308d4367853f00460eec00490db03c61e7c3db802500024cbc0439327057a00a401e80250be617c411a8001265e002402780ef093a0bbc49680bd060a250497d826b003625242c38f6c807b008c1dd800921b603bc012823705ee10ec131803100d6019445381de805300942f985f101de034c06a834f128209c421d4025804a42e47af853f1f9e008c01a802d005e377c00080090016078c02f8ee70f3e297429d90b3063e010c30883c12ad500961188025005a002c012802d001215cc00080350052178c01e8d730b523b4c0b98ee306e6011c03c403d804600a41de85e3008a0094016800922ce0ed43d0874d0f3e1edc000802f006a01242438055264e431c17d86b5007a37546ee86111bb20c8c06b956b014e00141af956f0b16142c2a885530e3e057a01ec029004600940168009008a459c3cf87b700aa4c9c17d90c700921e843a687a310b600040e785e30b5201041b9805902e6014463c84910aae0874308803d0646428202cc35f004600a41de8025005a00242b9804522ce1e843a68001006a178c0a581d10b610106012802d001200042b9804100510156012802d001200042b980350052178c6d085a91f8605cc7e58373008101260118029077a009401680090ae601148b387a10e9a000401a85e30a1e16b42c58da11f9a0d7c2d481a48083011c02c40258ae600d40128ea9013a01240004025813a002c74480090002008c01a8d87004a08c402285e31152095c03d861110a63d6419180d71e3255ac021804100a9027601183bb005101ee677956f00ab3d349ab8f0a8093361c1b9805480533d848178049005a00042b98ce7005205cc9c54029809200b40008ce71bc200a401680090a72178c68787a10e9a55bc03d8fa8809300b400485390bc642bc0118231006a00bc6f083731a1e16a402487a080f73d842f1856d0b52420203cc32d00e3002c75b4059806a178c077843b1e6a05cc2d4901c80ab05cc7ad4047804652bc3d0874d0a7e0ef401680010016011c2f1850b0cd6162c2a78cef2ade00d411883330256014483d8e1d029616c48aa81fd0baa184400a82931ba631642374051a6ae05cc7d14047804652bc3d0874d0a7e00d411885e31ae63b9c2d4956f1da64d5c74d4031806200b40048023295e1e94428853f000208c411b801d0a92011c028866b0b36))))) (q (q (q (ReplayFast.packedGroup 6 0x13203cc0cf245a351a026c443227a0bd4040824908d200a4367802500f25384026849d0b8237cc011800901560eec9024079a27a00a437286bf043629cc65288c51cfa090c87580691af10136221802929c22aa424e807880530bac02680c7005210ec12d82fa809b03c431a86390d0a085c15240298dda00a498b888a805300a473e81288053013c01486e3159d00a631c863500521bb4783863b1c4a02e48c782f50276020499d804d1cad04ee1038db31986532c0088c41073a43dc9bb4129809e3d1208ed27d026504363158216806700cc00440c78c76355a014c63b0dc6031c4a7873305ea043438d865d159e00a481480811f0e03d475b410d8dc6031c4a781098dda54c2063c0f30c6a18e417a873303f60f74063849d0212043408f8a49179204743b3880905960cfc0948bbd078a2f542338cd2825318d431c862b018203cc086811f03f62f241ee82f51492031c24e811d0ece2024898839905960cfc371819b275212bc5eb411d81e604b408f410d81e60bd4063849d021207fc31d86390c6a07ec3998b0707ba18ac06080890e2200a439783110fce1efc0868143029647ec0f4825d0d3214140c8819329fe0aa408e81610251043631c86350c5603041ee8089014230fc31c863503f6031c31580c101e60bd4530823b077a55da084c6390c6a031c07983dd0c56030404482f5285a040c08484bb1c6e050c05083bd25fd042631a86390c560304081872d018e127407983dd011218ec0fd82f5023e3a5c5e484e3226233dc1cc833f1bee066c6a391971779031e07986350c720f7431580c1011204240638103051a092a063c10901e618d431c83dd0c56030404481fb021a047c5e481af014204ec0638b5f0ece04fc0a08809175a2f5c89884c705d904ee079810d023e0264084410d821218d431c862b018218ec17a81b124661fbc3c8810d045e059c8e28b07027653fc08e410d821218d431c862b01821cbc45b8028821303cc31a86390c5603040fd82f502862924530823b03761cbc18895770fde20441da9130805303cc31d8b5505ea28cc014921f16f503c631a86390c5604342fb40298c760bd451980f301e22de4263802916aa030491987ef0ede07b444a806b29b62d8a014c63b05ea02040f68a330dc618d431c862b159e253c014841481e303cc31d8b5503da0bd451986350c7211d4084862b021a549453a80f116dd042631d82f5146605040798b5503da030491987ef0f224be437180f30c761274a6d82bd04060422079c23501e50c1625982f8860732540ec42fd98a6069a096c1af025909ce324827285f700940f742e795ee37e2108c36b101d021e1af8086835b0d7c1084181835a060216cc67d1a09062638f8188831b01ac0c642d5a00a00041b89142859702248f58bc8858b0c5c27242bf8c66320a15ecb63018207b45b78d3d16a90a8e39385e683f307e40f7428fa3b64b82145c89b0513061c87441fd8cba07f2141c6032265085e1ee81ee83371974246821708d2066ca708499163d0a0602f82f883bf07543c481de84eb411c639888a84db2b44034815e80a708940f740038006014a134c00306b9007600e91848157000c0554267800621e2079c00301e5040e001810284c3000c668425d800610720dfc003037d084e001821284b7007432b4257803a132a12ac0030a11094600182a2849f000c7b9424d803a2742125c0031e6509260018dbe8487000c6c84241800636d211fc00314f108ee0018ac68473000c3e54237803a345a0a3c01d028d08ce00e8f84845f000c6464221800656d210ec01d0649086e00e87c8842f007435d4207803a1d82101c01d0d7907fe001944483fb00749f441fb803a19ba0fac0031e5507ce00e85ba83e3007414741ef800608ea0f6c003139107ae00189c283cf000c4e941e5800627120f1c003138d078600189cc83bf000c4d241d9800626620ebc00313190756001899e83a7000c4ec41d1800626720e3c0031361070e00189ae8357000c4e041a7800626ea0d2c0031369065e00189de831f000c5024171800627ba0b1c00313b9057e00189f282ab000c4d04153800626ca0a8c0031405052e00189f48287000c4ca413d8006268a095c00313fd04a600189d6824b000c4fe411f8006278208ec00313b5046e00189f6822f000c500410f800627a2083c003139d041600189a681fb000c4dc40eb800626fa074c003131d035e00189ac81ab000c4ea40d38006264205fc003132d02f60018a068163000c4de40af8006278a056c00313cd029e00189ea814b000c4f6409d8006272a04dc00313c90076001801c810f0d84306821080ff242c160407b84d603a203ccc6f234a054a029c133153e266c5058381151d00be02986d68027152c87b954d042a003c03d801309b211ac27c8643197e4d9c171802f1e5e02b40a8823a805f57247974013aa9a004c235807e802701ecaa690f70026003c2a584cf063601fc342869108d21a6451d852300f218dc0178f2e80f3553403f846914761a64348807b0636133c87b8013001e08542a5844323ba0cb43238d33281a180424d95c900f22dfc0048b0e805f0e94337802e80ff0bbc321407b80fe01ec10a854b262a05cc64b866b0c8609fc815407f80fe152c8ee8f9f1c2a4c5487b8013001e08540b9954d010e11a451d809d0cd6) (ReplayFast.packedGroup 6 0x4b666e8f8a8253285c17c8a0c824301bc7be820904d248b41ec810481e306340ea40df9156302421440d980de075205ac0d91b51020e02e8037810600da054c2510ccd027e25d88fe80f7079c0348a9e80e300a404f4039806236e201bc001001736e401b8453261640cc01c800b21ee40c2005d02d1e6a0024814867500e240ac36a84090016185479a8eb725f62eaa038c0090c22409c03d8070806f36e48198db900724c2c01b88e121ee26da045c2770101016602c82e905d610dc17580a929ae004401285a5295a3bc432f808b05c60b12054d54d05d200941968009026601644b280df01e101661718059271e08d40e48743015206740d195a905420a9c2d2870b0c1615ac11682e905d60b4412f801118823e2c109833706a102a60e4805911f608d4093822d05d20bac16881210116322c054855d0169048601885a51f1604cc1048003042615fc68188fb19164bea02cc23503921d0c090873905c6016414e8129026a06746bf82c71ae20b3428f86db044a21cc12a800d025904d60e4823505c6016414e8129053e048439c8743035208a406582230e1a146c12a84e500223104096d0f9057d04a62ae85651afe032c0d44059846a08b409480590b4904a6093803105d60ba417181210e7208d40968351008204a466d8dcf07a204d42de8a5e826b02642de815e825304a406ec0dd03c504b611682e3046a1d0c09385772a9a22cc8e78267225636ea094cd4d07a22a4a090c1c90e860b8c89081210cd204a4164860f113e067c77b4129a2420484334871b045215a4163939a824f0ba4171808081e3293426c90b281d300a435440b98e3e19443738189111e53f441185e50c59027ea70821b20c9025ea6d8c6f012e027c0408d4708d601e405c80e901e221b46e840f188d6001c1cb40e99dd6189c0528a5517ce02642238e088173025c23580291f01025e2cd80970172135c10d8c6f0fae177c0f740b98e7a11ac04b910f032616542cc84c7043a0bdc63785990d161f5c15981fb0bbe094c0d082a8812f166c24e80811a8e01e404b80b9098e31bc4858eeb0c4e02944788a54817301e42cd8097010211ac39e84d7005231bc3458d5b0c82002204fc0811a8e11ac39e865d06ae027c2cd85990b2a02e426b8d5b00521b5c159940b0f1a33fa05cc4c705ee055c11b82c3196e1e34160409f81021cf448284e700520d5c23582b322320ea46478cfe812f075455982390266283405185c7035e03ec67c83c30cee2ae203cc079145a01340f240918102382a03cc07905ea2d8203cc1e5004a2d7403c80a3152249fc3b78869109901e65a980b9012201e41ab846b1a5a2d5c5aa8d470102111c771407980f23cfc11f8b5b097200945ae85bd02f218540f291ff0a6a15cc46e88410eda20fc41387810f5e17142e186fb0e5a024448e8921152201a4876927f0126025c0c5809f01d22d5c2348a15293a0aca074c44b026231dc2134079804a01e2067c4bb01320a241d5409196a200945ae80910b062a42048c1e516a200945ae804916c21c84048880510ca451c58281e500d64b1c19f8b5508ae0dd2048c1e516a201ac0128b5d00922d84390884127122d6c048802516ba07940248b610b7a1cf464e85e9145a218c729880316aa110c9d740b9841a02e45ad81e5004a2d740938a9081732d4c10680b9004a2d740f2835716ae515c54840c792464e9405fc6fb1c2102e6106802516ba07945a880ab8afe1c9c230809d10d6220ca7d9430813b1dc43c38f7903164ae2048c09116ba2d645b084ad0b7a1c840f292b322fe22442e487e512aa28b458282dd24e63bca048c1e516ba2d645a988bd1012217c048884d16c102460f28b5916ba2d4c45e8809107633245ad88130ee213340968a2c80f3079404c815b16b62d7439681e500f22d8425e8d47051501e65ad872d03ca0b7c48a8b4a80930124026c0990045012617a82f100920094048806b03fe00a4399804d14ee293c51b872f1a7a48c453187eb29d21e040c580a11d8604bc5128a7101de4b1c19388af22c64f0a026c35f00d600a404e84e706564cb48a140498156110c048806b06be0bd40ff8079009a0124a4a91088157119c04ec2f100d60d7c17a802910ce02741fd928b012a0cda04ec0230102000404c832f19fa2cc476e9114812313b41af845d245a024403580311bb502460248079009a110c04e80910e6608c495e80a3014244b458b404980d601e417a804d04c6110c55d830f257a01243c180a10f6a2c6c19381e9041e160c1188bec813b203407a91970e5a030203cc2f5088601e404e8a4501a602ac52892e1141a2104432876d107e200c0368583296203141dd8376815701e417a809d148a034ca16844300521ccc1188a210142283403680c90eda2104278849d0dde1afc456409d80f2110c916407985ea50b40268a59149e02fc131844300d60c2c3f58781019e04d2026c2f105ea00a43998079146e013424e86ef0d7e2e2c2558b7a809b0bc402682f500f228dc16f8b4d027e2a6422182eb0156078403691f680f3110c17882eb05ea50b416f80290d9e02e404e94e1093a46945a584f1027e20f48ac807902cd027635f809d094a05048d281e5013205a205ccf3f25c603a204ec09d25c62d62055c2f500521ccc7118a2f16ce127425286ef0d7e2d92026c2f105d6)) (q (ReplayFast.packedGroup 6 0x572c060406380b20c1406040118102004202cc1b103c22a6402c800900ee01e404181e11532018c0348de0810701a41dd8ef880ef06c40f0822d0105018e02c81b103c22a64031807701072c24050817724fe2d243b782af10d223ac1064077845a018e003805983c22a64025c069006d00ae11791c2802f515c54a4013810219ac25a86cf045a070406185810b9216f433593d905ce0a8c1278863098621f433c884e80230a7c25a819c800755cc079916f024e012c11d8215002621bc02c81c90e8600bc00280630c1a0fb48c883e91a1a246415f82850022005c26480cb049a00ac00140638026012c10a805924d1012e0098127045a0954171803100b23adc16a8510802745bc093805905a207243a1822d05c600bc4378031000a012c009824702e6021c12c812d020101661588ccb00970abc031846b00b101162c28244804f0dbc80c4005800a54c4376800505e245bc0228341000a0114178916f004e13340409531093a5584025807728764f0c0118d4b03d901de0409119056a123c79a404b83fe046c46d82b7080d009e0228005004e0bc426680812a625584041804b00ee0e7c7704083a8761844041848918f1020e04093c280970204596404585e2001426680812ac21cdc022804b0dae383c27f82f280970bc4002916f1f02009c02284cd000a54c43728737221e064c178808122de07fcab080830ae64cb41bd87190fae1a2c04b94dd001a003c2e083cd07f638f40258c7900ee21c4040829f026635d41028e9c808b0014178916f099a1cdcab0910f032a009c02281ff2a621b947c080c1065a15cc3eb85c1004600244388238808b03a4353932d0a920dec38c86590466003c01ac3a31e5d009e39b800505e21334a98956122de020c01380350576359201ac0810582411c37282a7072e0e3c6b282fb0fae0acc1e380b2804f0424002c005011e001417884cd0102011400ec0350001001604682f1099a02040028023003a009ca1d84a907f64f0c23280dc804f008c17884cd0102020c6fd932f02e6023402286cf012a152c68a82ff01fe050c01389871ae5009e18f8043004e313c09d879f07b6024c8a84143863e19848538dd92152186409d409580460bc42668081010637ec1968009265e05cc04680450d9e1fe40a18d1505fe03fc04a80d1063e010c01383b5189e04ec3cf87a122a21d243a6809307b60842013cee9217a009c85341438ff2003c002801d05e24a1c1d386ed05e221bc15d8f2e803b0bc439b84c710ce141c49a854b0952064400e408d808a020c1af832f00020cd419b932d02e6147c00881ad15fe0fba022c00501060bc4266804501820d7c040808d024a08bc2bf8b31265a3b9a046c0c100460d7c04c8a6d00d615fc8a1932d1bbd0116060800505e21334011804505d61194046811b83da04940a1811f2856046a046c09914ca29b4a2b8a10808b01140b8400585e213342358005011a0a9e0798081054e01241178b30854f02042888b30811b001417884cd010200a443384670119001617884cd010200a4433846708d6020c996800502e60fec0d685111dc10236445904709f609b413a89450a520232136c7e108060002041c031030a45bc0038082837f029c0e782a717ee06fc529826d07022eca0dfc1cf01220a9c5fb8bef037e237441e885d17ba0b7478f8bb2854f02445f782f514a60b7c0e7872d014e24545d94091854e294c1368bb3039e029c1c08bf705e209b45d981cf014e0a9c529838117ee131c04c807917ba130407d8090854f073c266811917ee13245ee84bf05de190c9ec90d284db029c16e804d14a5093612682ce84b73d4476641859cfa3c9a0afd2c705f504ae01c825b0b0a0a9a07cc12b01822f7c4ae8c1e807300e4163826d058a0b2c1568b6d01f2304439e815f00820b245e388b90fde1e4401c8443125a54d452f849d12c2061495b42cb82be01041648bc711721fbc3b781b504da444c5fc8ad10fce1efc3f587d517420444148880b164d0b2601c844301f245bc60842c79722305a01cc26d00720c4c136815f00822f1c39782c2858b09b401c40f984da0b14020815f037a3cc49d2828f107e062c3c08131180603dc07c8a5f05ca2db2162cbc71e6248b2161c1b706221fac3c088cf29d10afe10a86a111650af61d68fa8848b03340994025804a091208ec0250239014e012805283f300940fc4041804a0102001c02500050aa60128314818300940604103804a040a099c02502650a9e0128af4854b00946e742a1804a1a0214fc025278d0a260128cb484c30094468425f804a2e1212ac02504a90976012830684b700944bd4253804a38b2125c0251cf500860128020848700946db4241804a090211fc025122108ee012855c833300940cc4237804a314211ac0250ee508c60129432845300948d7421b804a167a10bc0250b49084e0128a38840f00945dd4203804a2c2a0fdc02516e107be0128bce83cb009459c4117804a045a087c025021d041e012810683c7009452841cf804a2fca0d8c025171d06be0128bec835300945d841a1804a2fa20cfc025168502f601280bc81630094058419d804a2e5a0cdc025188506360128b3c831300945134169804a31220b3c02517c505860128a7a82af00945fa414b804a2d1209dc1cf0aaa14cc62785a918b61e7a09ac02504c1) (q (ReplayFast.packedGroup 6 0x97406d407fa9b64fe423f807f229e01a408f40af8e3243dc273407f80fe0e5a048c01906ae023c9d8809501221cf49c0848c812b01643358094801b00641ab808f00b2003400a835303fa4ec40df8095810e2002026c3b70416199a00cc08d000a016400c810f03c6055c0b380690132131406080f7088e05aa00cc08d000a0064052804d14a901de08980f7088e04c200cc0770e7a023404780590b7a0bec04a80af0166017405c81970bbe140400c87b1090a333408f84471f6102e606984c50b7a1c842e385eb10c2217497e81d305ae025c08f40b38226023406984c50b7a1c8404780b3032e171c2f5886310c21e0442e92fd03a60b5c0c0801081670bec39e81ff0bbe4b1c28087b1067e121408f893b088e195406a40958b7a01a404a8a4b215e111c52440958b7a1c84262922b112901de046808f000a01da049c059021e055c0b38069172501de0df805911b602542c080790b7a432c0cc954f00ee433416b861f175a047c4a68a4902462f52047c46b037e0164002808d08ca02542c082fb0126023c802409583fe03040f181570d2e059a049c059033208dc1c2821506fe09d482392c7074a508c13680c1023e515c5ea408f865a0022046c1c5099223040df84c900b219ac046817d01c62aaa046c4c9029a071475982ba810f1164041c0c1023e05645e44079814a515c5f3407780220aec310903b23b240da02cc13301062aec0028ac100be01e402c8ab90b7a132485a405980b201dc22c8ab480ef2ad40418abb000a2b0403b80590266187c05c81cd156e0d5c55940838266016404182dd05ae0b7c50680111582188436f408382660754553808305e20bbc56083811419020e553813303aa0164008808305ea2b0435a8621231a2ad2041c011154e0164506813f1c3101de02c866b0042085c13480638062377a02cc13300c62b042de808303aa06d4099805f00b22aec0318ac10b7a47fc0bc85350f5e17142e188e911da0d7c94d861b1569016609980631582075402c8aa70702283403b8208810709a403dc0311bc1018e02c8aa703aa04cc0028abb05ea1cb448a8a0c80b3016416f8ac080b307540da81330e42016455d805f22f61ebc2de883d0df2217436e40598412018c02c873d08d6394c03cc2390045018e55882dd141a018c22b8ab480c70754558826905ae004407a92bd03aa06d40c581310f061db444a405980c62aec02c807b1582018c03c407b8266018c55d8ab9156a1cb4ae5883d22b20bc41708011198e283203cc6cf0266075455d8ab50e5a572c41f88271572127c22a81b504121ebc2de84cf0df643243738469156d018e1048063141a01de6968005158204cc1348067806216f46f040639572001456086b302661c8455a81d5036a050423d82d70021016655881d5041201240788ac0808b0d340af40279b72009c81440438cd6011201fcb191b0900f60c2916e8057255443488912451005e42e8d628027000c00280428023004401e82e900f100460158005007a01e4001801700b200440158005007a01e40018643041a004c004832d0056001401e80790006190c040807b007d01660158005007a01e400180438c86070200bc017005600f403c8003041a01645b180ab0181005e02c802b007a01e4001820d09be2ddc00b80c0807b010c01e872f0105010e01e8059011a018c75c804280c71fbc3b78087005600140338059147a01ec44a4043841a00f4397805900ce018c1af802b008601da046c7ef00b2019c031802b000a023451e890d11bd0236031802b08d61cf402c803d037616f4296849d0a01021e01e877b00b100f60338059005600140ce8213010e1fbc3c88099007a0302043c02b000a06743928083a99e016203bca3506ae28c2033c02b00c601dc6968083000a0a841068357077e056c1af805903760c2412f83110fd621f40218b7727b211644b18a96808706ec18887eb10fa209c3c0844f022649eca778ec10f124b74ad6804300ce15d41a487752239020e015806300ee34b41068357000a2e242228b8080ef00ac002807701062dd203bc059037601dc0fd86c916dd01de02c86f500ed020e0158005033a3ae402c40778e4a016405194eb0265018e0158063000a2a7c0318a9500ee01640dd86c880ef04cc031c05900560014031819d00821c9403682c308ae0302031c0590e5e099ca74818b00560014031828904a6115c21f40638062099c6f0405983da0164015800300f206dc08380050d92079a02cc02b020e00140f381ed0c864f642de90bc805700ac0f6807705f601dc015808900562a5402c81bd00c61cb492492e111ce00ac079407780ee00ac0418a3305ea23e2041c4bb00b101de02c822d00ed00ae015807901060be402c4077a24a01e2015c07700560ba41168a1e810712cc02c407780b212cc10c82fb00c61724015805905d601dc0f381b90f5d01de03180590e5a06f48f2924905d2282a015c07700b2018c146808300b212dc0d9806322f620f48ac815b005607aa041c059096e0b4402c82f900f101de03b8083045a01e402c81b300c612dc8bd88470fe2449403c90fd03cd020e17580590366018c25b917b108e1fc48f1807880ef070c53e806900c6016425b8afb0385018e0318079020e01dc050822d040501de02c806300f20bac0ce8723020e06f408e876d1082) (ReplayFast.packedGroup 6 0x147401781c506020bbc79783a1074a13240a4400f865a0014007803b005e05f41808034805f07fc004802f008a331200dc37f258e15cc235846508860014116801b01f2011600381b7018248c44198ad5127a307200dc37f258e11ac11b8199070a0854232904707420e9400d919111161324a11826c805f001c66286c90265001e003800d005e001c022800d009211545ef4049800e012402cc1bd00971ebc37c8a9c809300340248006808b003400380450093115408f404585ea0034003802f008a115452440458e5a033a017c45501810036006802f05ea50b40038045021e034c9d282f105be20f400881d322b2060c08f4045801a00bc17a942d000e012402c80450942012a022c007005e0bd40248063030e11d4006942d05be019c0f18a430e5a011435c8e9707324a02033c02f000e0bd40248063001a50b425284f1107620f44189159000e129400682f5285a0bc416f801121c6011446a8bac80c7028c0f78a470e5a0bc4274801101f62f22024c00d005e008417a942d000e01640248063034201a4147406380521afca70849d009713c4420876d24f90126010802f001a0bd4a16800700b2062c01480490d7e538424e84f1107e1e0410f404983421cb469b4045a20e0bea017c049008a0164034802f01a501260228007001a01640348249014a0b740e986b5153a043a022c007008a06f4024815709de20fc42087810eda03240c5909a8093001c02292e110821db40628059009600241dd804880970164019807a808b029402c8007008a043c2de8049a15e06146f04045821e058c2c185bd0972514a017c0a5021e169c003c00d0042016401780ad000e2f040d7804917e2160c0368074800f003401780ad004201640038bcd0146018c0228bf100e20b7c24e8baf027e02645af4045809600440068059004200bc00380ad179a028c110927f0ed2456408184c301ee0112031c221015a11a40818be100d249fc91280768097018c0068059009602b2031c263001a02b40038bcd014600bc11081af0042016403480f524fe0acc900876b067e1e0438b812f02262f82003c063001a02b402c8069006e001c017815b0676020404c8d4880571c842de84c50055018e00680ad00b201a40068021005e08840568059020603dc0318b9b022204bc3be87bf0fa20a444058b1a80c70bc45f8806302ca2f82031c0f70986088403b877f22b201168e182d7175d00be0068a4f05de003402280ad00b201a401b82b3005e110c0108a4f05ea2fc40da82dd175e018ca4e857080c72f340d78721015a171c88992010ece0cfc4c4871708462f82022c02f001a00845e08457020500be00681af149e0bd45f88721015a06d402c802f1782256ca6c8bcd1636160c034809d100e53cc1ba402f801a02b402c8069149e00841778011006e001c159802f05f602ec1938299052605bc9a886991aee36241328dae805f02b40da81af179a444c900876b067e1e0438b8b9517c10086006806317de02b402c802f0042515c033804517c1018e017800d00b21cb40dc9361274a20fc420887d10ca018c2c081150cfd018e01781b9001a0164053806900c5019e05681591799018e0df8beb17de1cb40538cc9094220ec92488cb10622c740c380a317a2441c1cc847924962fdc16f8bb280a306f404f402f801a073c0d78059021e06f40284021801a30d4010810f035e010405a81ce804300340188c350042085c02c802f014e2f140368dea805f003401780ad01562f02017c00d0462092461a802109ee006605f8f4e801b00640068059005e01a40b1402f80b201b406c4019800a003402c8019005e160c0338038805f003400c802f065a00140318163007206d42de80750bd22914434876f0fca00c45de80c5019212fc1d7818708f22efc264866680c700bc197800500c60cac12e8de080c7003403140758b7a327202dd1791f8100be004805880330304006804100b20cbc004400d800a016400c800d06ae00bc02d807917ed016e46d80590b7a0bec85792c7030a0dfc0e58f60805f043c0ab81cf036a030430f8092801b0064006800500b200bc08781ef034206d403480370576055c08791130ece20c416b8859035100be00c800d000a01640178091000a003400c802f00b216f4479886900b6065c451809a80b700140068019005e01645e58005001a006401780590b7a23cc430885d1e361acc2568d630c3e2f22017cbf702322fac5e88721026d00660068d2d000a135ca6d400d80320014046808f06ae01f432e8059005e1aac2738007001a18f404b80810165003600c8005011a023c1ab807d005e139c32e86ab0e7a003402d80e507ce176c3238ccd00ea0ab436388c103260b4a02dc005011a023c00c835700fa197401786ab09ce001c02c8d9b04ba09fc04b402f80320014046808f06ae01f432e873d005e003c00680590b32165410e8dc50e36016c03f846307ce043203fc32b282a453c70d82050579016e2ca859901ce016c1f385da80fb07fc02c81bf012a44641eb808700fe024404180f700f902460ab80a502b22f4a03fc0d303c632cc523407d897e187c361841b0b02208408781e30ee21e1c03480992a2d00be0068019011e0d5c01781bf012201f402c80870ca65054655402f803202bc047800d00fa023432e8c01005e01fc02c40b39a8e)))) (q (q (ReplayFast.packedGroup 6 0xc00783bb1a3900f6022826b01bd00de6b28037000100e61898271007900de1898271002200dc105820505f6096c2188038807b014c86e8065155100e67cb826b1d3100de0018d6f04d6372a01ac69f066100c60019142805f354c6e490c71b3d00ae00185fc803f222c823881704d90066838805b1c9d004e10794a92b5d000e02e8e7d006d000600c8003002607d4000801f0265006600c801300020ba450b4003805e00640018a1c803300bc00c801301ae04cc57e8001051a00d200cc1330e4216f4000801303ea0064928802a803304cc00f81048027000400c82e900250066171800080070ba4000c007036e00640008031007a000c003802f02662ba439780431a5a00e2021c06b08ae0b0a01ec047000500660218132800700bc00181d70266001c4a180d6800700040018d2d0061000e01780d7000e06dc0998003027a48c43f4885d05ba3c7c0e8400382aa001c01780d703ae3cf409e4001800200bc06b8007041206dc09992310fd22174001824100be546c16e81d08007001c06b81d7283a04f2000c001007a12740038133036e212a000c00100623f4c0234001826600c40038019169e1fb44328001000622c401e4019841204cc00383d9005e2b440db82a50031011e0178007008e04cc5a787ef00be237a023c133036e2874021c05f109500f6104800702662d3c3f7881107b200c40178ae90072331422c846506ae200456e8c3d276100c60188281000d00c600381b7005e04cc121801915f900be00282f100220bac17a800702661cbc02f812902da487c04c8104805708b4001401f845a007c001401980be14b2001c003005d005e814800d1d6d000e17d8019002e000c175802b029600c45a08cb905d228aa015c2fb05d2010c17d801700060064034803d00562892021c019002e01a402c803d85f6000c0c6872300a20ba40c440178032005c17d819f00d2010c59f8005168e16f401e801b164900f601e8de08087005c00c819f00d232e412a8a288033005c17d80eb0006069c0dc801701d60bec17581ab0006069c02580b0802f011c03482fb008e010c393858100de054c00c82fd000a06ac2de80170bce218c43e94ef09be03f200bc00503561c9c37c85c7034a0d5c43780fd093a53bc044887b0c3e005a00cc1b9254a117c00c4047808e1c9c2c0806305f6019c01b8049055600449f5808880932bac02440678cd622940238067037216040634067808e1c9c2c082fb12ce00dc03381c6808f018c058818d037a011a033c2ab002204e4044406385f6001403180610022019c310806d016206d46b681e509be19ac00d804080db018400880670c42001433586430b7a0b9a033c005029606ac335945702b22cec595835700362c9a031c7270e3e052a030c2e305f501260d38b11036a4eca022ce8f1d4208146bd404380d202c2018c069035500be17d802f05d22822017c02f151207640028a8d005604ca017c2fb01120764099872d05d2282425b80f706060a2a016cd65004b00949968385261605ec21d40258a9200b4114831305f6086c2b080250346318a016c313265a001c196800902661cbc1bd82fb258e1a2c2ca85490ae62d3c3f688650bda17a42e085c703e616f456e402584520b6c11540218b7a00e2006d1d7111605cc040814f1aae008422180ef04aa08b400082bb05660aa4346800d02de008c1138272801b0034124830b0fd61e0408589828047348c0b7402181025314008803123ae0084011823506c601042a0844301de0ba417a800d00722d3c3f587cf004a09bc1db86670b7a3d2484440258062189c0544023a3ae2aaa010d1d7197a2aaa00dc01b000a0d7c010802f004a01bc066820905c6001c01180d708c206dc9a4861f04a1008e010802f06be085c01280cd05c60bec10c800704c600b47e7802322f23d7a017c02f05c60082017c02f00420d7c018801b000a001c15081b71b720c443f787910086033409580bd06020b5c0b0878b040d010e1af8031005e0824003801b1b720ae41438021036e001415082fb0432098c10b8c051bea362c0f486fd036e0c443f58781110205440cd81b7180a23240308ef90ab247843d681f6805f0084131835f0062085c0218df51b1600bc17d82191b4500be1af8031062636e2010c02106be00c440c8db88043004400d8005004a01bc06682090042001c230806b2896035a010c06f04120094008801b000a08b4230806b03b2035c3108e1e80370d7c10b801b008600c4010802f00360094037822d03ea01ac082845b03b100be1af801b008604841af802e806b08b4546402f842e00c4010cc351bd5006e394820900360bec01080cd06be085c018806f1bd500860b4819f017a028403681bd01921db442082eb04c1006e00d8169045a48b4003401b803608b40db800680370334104801b045a008200dc72f062248b4adc87eb031e30843d9806d25320c9a007c2e71afa09ac6c6400188d611940c28443000a006c11680070542003c1c8833f000200bc01a8151024a06dc18881130fd632644138424806b08b41c8833f005e08240028007054201a4161402f800a001c150802f037600141618789062201a45788adf0fd61fb4099861f10fa219433d86fb028900be00381df036e1e24188893d022d003e116846b08ca110c1bc92c7001e0cb422180050ff2) (ReplayFast.packedGroup 5 0x3601a8263002e00341898001001643fc7c08f9d1df6120c0ae8030806b098c00b831305f600ec01a90fe802f005c485803c802f005c0058b3104ca0d3a018c0030099005e000803106260bec131800b000632ec1598693007e366c1948de7002d00fe2a582831a7500f600585b6806f000c01b403980062bbc7ca90c71c5100de6c08d9b218e0ca201ac00b19963b6c4b4865f03e2008a018c00b00063a1c105817e803f000c00f8db8805b000c1058db8805701bc000402984c604d410c80030036077401f86ad055a43848bc8d810001001626b800509a1009e00588b3009e340a010c00b09c201541dd84fc801f0ffc005c00f0c0e002c013400f8042002c008800f06264bec17490f28043002c0108607004f003c7f5802924cd0086010800b001e009417d802b05660a5c14a8293004e00ec07081db016e25f466c81751df60c62013c02100160acc149800f004a000c016802100160acc1498011001e009413580268057003c010800b0022125401c8003004a00ac135802d81be0002015c025004f005c000402180160044007808525f5002e007827104c6009419682e305f608640058001003f000c1e8820b206e45e47de40178006005a00cc003005e082c00c4017808a082c5f2400f801e09dc00b8ccb002e0c4c17d800f01c21c0413b8295052600840b782bb044e1f5c00f40218116003a00fc003250a000200bc00f04ee00340708003002e0c5c168822d05d209ec6a089410a4a147c125800120d2455429e4017801e09dc006802121be2cd4954852505be005c0168003122e007a00bc00d01de0b64354801727c240c2010c2fb001e09dc013802d0041009e111829d01d90086001801f9f16000200bc0031b72005c1b98026801f003c015801f0006242c1cb802b001e09e4665802b001e242c00f8b0700060a4c0008d990652366c1dd803100420102018c00300de0db46e3402b801e013c001800107a200c4015401f801e2c1c039801f001e0854001800107a200c60018db904160eec81b401f801e08540158000801f00dc6b2827100220c4c01e835f003e0bec018800f006a0814218804280633594189801f04e2238a00fc03d06be359401b82710022000c00f839322c6003c01a820b040a00c201ecd65006e09c4008803d0002003c10280430fea08fa021cd9d04d638bc1dd8fb8807b010c0208d65062600dc1388011047a007c007803504160b0410282fb000e2d3c3f587d5006225dc1499163044610e45ce929d17f500c600180df12b23a8200fc0431aca09c40088003007200c400f820b0079007e01b801f0661010e6b2803704e20044000806f001f)) (q (ReplayFast.packedGroup 3 0x9f4012800104fe0b042b9831305f6001c0018dfb001607a42b282250402004c00a802b24ea0944719859907e2095c72f4019801a004413e8005004a000413f82c1003649d4004400586260bec10c800d002209f40018dfb05de09fc00080d1223e1e7c3db8037044a005c00c802300522aa402b8031090a0012014c01104fa09fc0018dfb01a2447c3cf87b706260bec10c80190046153401b822505de0bc422881f90536051c018402380220b040149274802f0cb40048000801b098c000800b06260bec00b800d21fe0acc345803500460a6401940359db6005a019c00300663ed2006c017000200d4006943f0061) (q (ReplayFast.packedGroup 2 0x2aaa002c005004a000c6b24005800600440308219003e0002001c00d0022000413e827f000a0094001823506be002400e927480070034008827d000637ec13f8005004a150488f879f0f6e0c4c17d821900020b04003800b24ea00ac76a400b800600bc1028038800f001400c869d0d16003400882ad0cd6) (ReplayFast.packedGroup 1 0x8017222900060028003000200940278020800300040018005005a003c01391dd287e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31287 : (runProg 6 (evenMask 217) (s31287,get4 s31287 0) p31287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h38 h40 h76 h84 h86 h88 h94 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31287 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R (R Z7617 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),Z4891,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2144,(R Z5772 u106 106),Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R Z6891 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3863,(R (R (R Z7780 u40 40) u104 104) u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨Z1330,(R Z5212 u84 84),Z1330,Z1330⟩,⟨Z2327,(R (R (R Z6074 u40 40) u70 70) u104 104),Z2327,Z2327⟩,⟨(R Z3097 u28 28),(R Z7037 u82 82),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4251 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2501 u104 104),Z6566,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3248 127),Z7171,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4710,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1853,(R Z5571 u106 106),Z1853,Z1853⟩,⟨Z2665,(R (R Z6749 u82 82) u85 85),Z2665,Z2665⟩,⟨Z3434,Z7328,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7659 u28 28),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),Z5091,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,Z5833,Z2191,Z2191⟩,⟨Z2978,(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),Z3931,(R (R Z7818 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1388,(R Z5236 u84 84),Z1388,Z1388⟩,⟨(R u38 Z2350 38),Z6148,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3117,Z7065,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z557 79),Z4379,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5469,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R Z7218 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4774 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),Z5616,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2696 u84 84),(R (R (R Z6786 u40 40) u85 85) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3489,(R (R Z7377 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,Z7737,(R u1 Z91 1)⟩,⟨Z1241,Z5123,Z1241,Z1241⟩,⟨Z2241,Z5858,Z2241,Z2241⟩,⟨Z3013,(R (R Z6981 u28 28) u70 70),Z3013,Z3013⟩⟩,⟨⟨(R Z374 u24 24),Z4042,Z7836,(R Z374 u24 24)⟩,⟨(R Z1469 u30 30),(R Z5267 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u38 Z2366 38),Z6260,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3154 127),(R Z7117 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4490,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,Z5505,Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R Z6696 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4812,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1998 u40 40),Z5713,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2806,(R (R Z6841 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3540,(R Z7450 u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z148,Z3827,Z7758,Z148⟩,⟨Z1287,(R Z5165 u106 106),Z1287,Z1287⟩,⟨(R u12 Z2262 12),Z5996,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u127 Z3056 127),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4194 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1536 94),(R (R Z5293 u84 84) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6454 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R (R Z7152 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z689,Z4630,Z689,Z689⟩,⟨Z1820,Z5541,Z1820,Z1820⟩,⟨(R u113 Z2622 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z886 u22 22),(R Z4852 u106 106),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2107,Z5739,Z2107,Z2107⟩,⟨Z2855,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2855,Z2855⟩,⟨Z3594,Z7591,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3680,Z7626,(R u1 Z16 1)⟩,⟨Z980,(R Z5058 u84 84),Z980,Z980⟩,⟨Z2148,Z5777,Z2148,Z2148⟩,⟨(R u113 Z2952 113),(R Z6896 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R Z7796 u118 118),(R u1 Z201 1)⟩,⟨Z1355,(R Z5218 u84 84),Z1355,Z1355⟩,⟨Z2331,(R Z6090 u70 70),Z2331,Z2331⟩,⟨Z3105,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4326,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨(R Z2505 u104 104),(R (R Z6576 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3252 127),(R Z7180 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4726,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1860,Z5576,Z1860,Z1860⟩,⟨Z2669,(R Z6759 u82 82),Z2669,Z2669⟩,⟨Z3451,(R (R (R Z7336 u28 28) u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R (R (R Z7668 u28 28) u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1174,Z5100,Z1174,Z1174⟩,⟨Z2214,(R Z5840 u106 106),Z2214,Z2214⟩,⟨Z2986,(R Z6922 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z318 15),Z3990,(R (R Z7822 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1393,(R Z5248 u84 84),Z1393,Z1393⟩,⟨Z2354,(R Z6182 u82 82),Z2354,Z2354⟩,⟨Z3121,(R Z7095 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u12 Z576 12),Z4410,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5481 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z7223 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4781 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,Z5639,Z1923,Z1923⟩,⟨Z2700,Z6810,Z2700,Z2700⟩,⟨Z3496,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z113,Z3765,Z7744,Z113⟩,⟨Z1260,(R Z5141 u106 106),Z1260,Z1260⟩,⟨Z2247,Z5869,Z2247,Z2247⟩,⟨(R Z3017 u106 106),(R Z6995 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4130,(R Z7844 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1480 94),(R Z5272 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2378,Z6276,Z2378,Z2378⟩,⟨(R u127 Z3165 127),Z7132,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4510,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z5517,Z1788,Z1788⟩,⟨(R u113 Z2570 113),(R Z6713 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R Z7256 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z794 79),(R Z4819 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2016,(R Z5725 u106 106),Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6846 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3559,(R (R (R Z7468 u40 40) u85 85) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3831,Z7762,(R u12 Z158 12)⟩,⟨Z1298,(R Z5174 u106 106),Z1298,Z1298⟩,⟨Z2276,Z6006,Z2276,Z2276⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4209 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5297 u84 84) u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6468 u28 28) u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3216 94),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4654 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1827,Z5548,Z1827,Z1827⟩,⟨(R u113 Z2633 113),(R Z6733 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R Z7282 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z917,Z4856,Z917,Z917⟩,⟨(R Z2130 u106 106),Z5744,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6874,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3615,(R (R Z7598 u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R Z7643 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5066 u84 84) u106 106),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2152,Z5785,Z2152,Z2152⟩,⟨(R u113 Z2958 113),(R Z6900 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3878,(R (R Z7800 u40 40) u104 104),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1366 u28 28),(R Z5224 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2341,(R Z6112 u85 85),Z2341,Z2341⟩,⟨Z3109,(R (R Z7051 u82 82) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4350,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5439,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2515 49),Z6600,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z7184 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4757,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1867 u104 104),Z5582,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2673,(R Z6764 u85 85),Z2673,Z2673⟩,⟨Z3456,(R (R Z7355 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R (R (R Z7672 u28 28) u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5107,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2223,(R Z5846 u106 106),Z2223,Z2223⟩,⟨Z2990,(R (R Z6959 u28 28) u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z335 79),Z4006,(R (R Z7826 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1433,(R Z5258 u84 84),Z1433,Z1433⟩,⟨Z2358,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2358,Z2358⟩,⟨(R u63 Z3125 63),Z7102,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u12 Z587 12),Z4426,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1736,(R Z5490 u106 106),Z1736,Z1736⟩,⟨Z2541,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2541,Z2541⟩,⟨(R u63 Z3274 63),(R (R Z7229 u28 28) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4800,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1932 38),Z5660,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2738 113),Z6814,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,(R Z7390 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R (R Z7749 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1265,Z5145,Z1265,Z1265⟩,⟨Z2253,Z5915,Z2253,Z2253⟩,⟨(R u63 Z3024 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4158,Z7850,(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5276 u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6312 u85 85),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3182,Z7136,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z657 79),Z4530,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,Z5532,Z1799,Z1799⟩,⟨(R u49 Z2595 49),(R (R Z6719 u28 28) u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z7264 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4824,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z5730,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),Z6853,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3572,(R (R (R Z7473 u40 40) u85 85) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3848,(R Z7766 u118 118),Z164⟩,⟨(R u94 Z1315 94),Z5179,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6032 u70 70),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3079,(R Z7028 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4225 u84 84) u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5302 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R Z2476 u40 40),(R (R Z6543 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3232 63),Z7160,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,(R Z4662 u106 106),Z704,Z704⟩,⟨Z1834,Z5563,Z1834,Z1834⟩,⟨Z2645,Z6740,Z2645,Z2645⟩,⟨Z3399,(R Z7289 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z936,Z4865,Z936,Z936⟩,⟨Z2135,Z5749,Z2135,Z2135⟩,⟨(R u88 Z2892 88),(R Z6879 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3619,Z7607,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R Z7649 u28 28),(R u65 Z26 65)⟩,⟨Z1129,(R Z5070 u84 84),Z1129,Z1129⟩,⟨Z2156,(R Z5819 u106 106),Z2156,Z2156⟩,⟨Z2968,(R (R (R Z6905 u28 28) u70 70) u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u38 Z262 38),Z3883,Z7811,(R u38 Z262 38)⟩,⟨Z1375,(R Z5231 u84 84),Z1375,Z1375⟩,⟨Z2345,Z6140,Z2345,Z2345⟩,⟨Z3113,Z7058,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z550 79),Z4366,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1649 88),(R Z5457 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2524 49),Z6620,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4769 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨Z2687,Z6774,Z2687,Z2687⟩,⟨Z3464,(R (R Z7363 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7686 u28 28),(R u65 Z65 65)⟩,⟨(R u88 Z1228 88),Z5112,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2236,(R Z5850 u106 106),Z2236,Z2236⟩,⟨Z3002,(R Z6970 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),Z4030,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u79 Z344 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5263 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u38 Z2362 38),(R (R Z6228 u82 82) u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3140 63),(R Z7112 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u12 Z591 12) u28 28),Z4466,(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,⟨(R Z1761 u102 102),Z5496,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2545 49),(R Z6668 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),(R (R Z7235 u28 28) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4807,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 Z1942 38),(R Z5690 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2761 38),(R (R (R Z6822 u28 28) u40 40) u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3522,(R Z7397 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R (R Z7753 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1282,Z5153,Z1282,Z1282⟩,⟨(R u12 Z2258 12),(R Z5970 u85 85),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u127 Z3045 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4174,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1532 94),(R Z5289 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6416,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R Z3199 u30 30),Z7147,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z669,Z4546,Z669,Z669⟩,⟨Z1814,Z5537,Z1814,Z1814⟩,⟨(R u49 Z2607 49),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3342,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3342,Z3342⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4838,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,(R Z5734 u106 106),Z2084,Z2084⟩,⟨(R u127 Z2847 127),(R (R Z6863 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3578,(R Z7575 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3858,(R (R Z7776 u40 40) u104 104),(R Z189 u76 76)⟩,⟨(R u94 Z1321 94),Z5189,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2316,(R Z6062 u70 70),Z2316,Z2316⟩,⟨(R Z3093 u28 28),(R (R Z7032 u70 70) u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4238 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5307 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2492,Z6558,Z2492,Z2492⟩,⟨(R u63 Z3238 63),(R Z7165 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4686,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1846,(R Z5567 u106 106),Z1846,Z1846⟩,⟨Z2656,Z6744,Z2656,Z2656⟩,⟨Z3418,(R Z7297 u85 85),Z3418,Z3418⟩⟩,⟨⟨Z961,(R Z4885 u106 106),Z961,Z961⟩,⟨Z2140,Z5767,Z2140,Z2140⟩,⟨(R u49 Z2920 49),(R Z6883 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3642,(R (R Z7613 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3654,Z7620,(R u1 Z9 1)⟩,⟨Z969,Z4892,Z969,Z969⟩,⟨Z2145,(R Z5773 u106 106),Z2145,Z2145⟩,⟨(R u113 Z2943 113),(R Z6893 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,Z3864,(R (R Z7781 u40 40) u104 104),Z194⟩,⟨(R u94 Z1333 94),(R Z5214 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2328,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2328,Z2328⟩,⟨Z3099,(R (R Z7041 u28 28) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4314,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5312 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2502 u104 104),Z6568,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3249 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4714,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1854,Z5573,Z1854,Z1854⟩,⟨Z2666,(R Z6751 u82 82),Z2666,Z2666⟩,⟨Z3436,(R Z7330 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R (R (R Z7660 u28 28) u40 40) u104 104),Z35⟩,⟨(R u88 Z1161 88),(R Z5095 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2197,Z5834,Z2197,Z2197⟩,⟨Z2981,(R (R Z6914 u70 70) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z309 15),Z3978,(R (R Z7819 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1389,(R Z5243 u84 84),Z1389,Z1389⟩,⟨Z2351,(R Z6164 u118 118),Z2351,Z2351⟩,⟨Z3118,(R Z7066 u118 118),Z3118,Z3118⟩⟩,⟨⟨(R Z562 u76 76),(R Z4393 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5470,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z7219 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4777 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R Z5632 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2697 u84 84),(R Z6790 u85 85),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3491,(R (R Z7378 u40 40) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z7738,(R u1 Z92 1)⟩,⟨Z1242,Z5127,Z1242,Z1242⟩,⟨Z2242,Z5860,Z2242,Z2242⟩,⟨(R Z3014 u106 106),(R Z6992 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z375 u40 40),Z4046,Z7839,(R Z375 u40 40)⟩,⟨(R Z1470 u30 30),(R Z5269 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2367,(R (R Z6266 u40 40) u104 104),Z2367,Z2367⟩,⟨(R u127 Z3162 127),Z7129,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4498,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1785,Z5506,Z1785,Z1785⟩,⟨(R u49 Z2550 49),(R Z6702 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3300 127),(R Z7251 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4814,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2001 u40 40),Z5714,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),Z6843,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3542,(R (R (R Z7454 u40 40) u85 85) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3828,Z7759,(R u12 Z149 12)⟩,⟨Z1288,Z5168,Z1288,Z1288⟩,⟨Z2263,Z5998,Z2263,Z2263⟩,⟨(R u127 Z3057 127),(R (R (R Z7017 u40 40) u70 70) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4198 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5294 u84 84) u106 106),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6460 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3210 94),(R (R Z7153 u40 40) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z692 u30 30),Z4638,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1821,(R Z5544 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2623 113),(R Z6730 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z887 u22 22),Z4853,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2108,Z5740,Z2108,Z2108⟩,⟨Z2859,(R (R Z6868 u40 40) u104 104),Z2859,Z2859⟩,⟨Z3595,(R Z7595 u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R Z7630 u118 118),(R u1 Z18 1)⟩,⟨Z986,(R Z5059 u84 84),Z986,Z986⟩,⟨Z2149,Z5780,Z2149,Z2149⟩,⟨(R u113 Z2953 113),(R Z6897 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3874,(R (R Z7797 u40 40) u104 104),(R u1 Z207 1)⟩,⟨Z1356,(R Z5220 u84 84),Z1356,Z1356⟩,⟨Z2338,(R Z6092 u70 70),Z2338,Z2338⟩,⟨Z3106,(R Z7047 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z512,Z4338,Z512,Z512⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5428,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2509 49),Z6580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4730,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1864,Z5577,Z1864,Z1864⟩,⟨Z2670,(R Z6761 u82 82),Z2670,Z2670⟩,⟨Z3452,(R Z7340 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R (R Z7669 u28 28) u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R Z1181 u85 85),Z5101,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2215,(R Z5841 u106 106),Z2215,Z2215⟩,⟨Z2987,(R (R (R Z6925 u40 40) u70 70) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z320 15),Z3994,(R (R Z7823 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1421,(R (R Z5251 u84 84) u106 106),Z1421,Z1421⟩,⟨Z2355,(R Z6194 u82 82),Z2355,Z2355⟩,⟨Z3122,Z7097,Z3122,Z3122⟩⟩,⟨⟨(R u12 Z580 12),Z4413,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5487,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R Z7224 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,(R Z4782 u84 84),Z758,Z758⟩,⟨(R u38 Z1929 38),Z5647,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2706 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,(R (R Z7382 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R Z7746 u118 118),(R u65 Z115 65)⟩,⟨Z1261,Z5142,Z1261,Z1261⟩,⟨(R u12 Z2249 12),Z5870,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3018,(R Z6996 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4134,(R Z7846 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1483 94),(R Z5273 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2384,(R Z6288 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z7133,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4522,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z5521,Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R Z7257 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z810 u76 76),Z4821,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2019,Z5727,Z2019,Z2019⟩,⟨(R u63 Z2824 63),Z6847,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3560,(R (R (R Z7469 u40 40) u85 85) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3832,Z7763,(R u12 Z159 12)⟩,⟨Z1308,(R Z5175 u106 106),Z1308,Z1308⟩,⟨Z2285,Z6014,Z2285,Z2285⟩,⟨Z3071,(R (R (R Z7021 u40 40) u70 70) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R Z4210 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5299 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6536,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3219 94),(R (R Z7157 u40 40) u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4657 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1828,Z5549,Z1828,Z1828⟩,⟨(R u113 Z2634 113),Z6735,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,(R Z7284 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z922,Z4857,Z922,Z922⟩,⟨(R Z2131 u106 106),Z5745,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6875,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3616,Z7601,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R (R (R Z7645 u28 28) u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z1038,(R Z5067 u84 84),Z1038,Z1038⟩,⟨Z2153,Z5786,Z2153,Z2153⟩,⟨Z2961,(R (R Z6901 u70 70) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z251 38),Z3879,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u38 Z251 38)⟩,⟨Z1369,(R Z5225 u84 84),Z1369,Z1369⟩,⟨Z2342,Z6120,Z2342,Z2342⟩,⟨Z3110,(R Z7052 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4354,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5447 u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2518 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4758,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1868,Z5583,Z1868,Z1868⟩,⟨Z2678,(R Z6767 u28 28),Z2678,Z2678⟩,⟨Z3458,Z7356,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7673 u28 28),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5108 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2224,(R Z5847 u106 106),Z2224,Z2224⟩,⟨Z2991,(R Z6961 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z340 79),Z4018,(R (R Z7827 u40 40) u104 104),(R u79 Z340 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5260 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u38 Z2359 38),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3127 63),Z7104,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),(R Z4442 u106 106),(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨Z1754,(R Z5491 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2542 49),(R (R Z6650 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R (R Z7230 u28 28) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4803,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1933 38),Z5661,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2743 113),Z6817,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3510,Z7394,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7750 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1268,Z5146,Z1268,Z1268⟩,⟨Z2254,Z5918,Z2254,Z2254⟩,⟨(R u63 Z3025 63),(R Z7000 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,(R Z4162 u106 106),(R Z7851 u118 118),Z406⟩,⟨(R u94 Z1529 94),(R (R Z5285 u84 84) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2397 u106 106),(R (R Z6344 u85 85) u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3188,(R (R Z7138 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z658 79),Z4534,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,Z5534,Z1800,Z1800⟩,⟨(R u49 Z2596 49),(R Z6721 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4825,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),Z5731,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6854 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3574,(R Z7487 u85 85),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z174,Z3849,Z7767,Z174⟩,⟨Z1317,Z5183,Z1317,Z1317⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6034 u70 70) u82 82),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3082,(R (R Z7029 u70 70) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4226 u84 84) u106 106),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u94 Z1545 94),(R Z5304 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2477,(R (R Z6544 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3233 63),(R Z7161 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4663 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1838,Z5564,Z1838,Z1838⟩,⟨Z2647,(R (R Z6741 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3412,(R (R Z7290 u82 82) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z940,Z4867,Z940,Z940⟩,⟨Z2137,Z5750,Z2137,Z2137⟩,⟨(R u88 Z2903 88),Z6880,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3620,Z7609,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3704,(R Z7651 u28 28),(R u65 Z28 65)⟩,⟨Z1141,(R Z5071 u84 84),Z1141,Z1141⟩,⟨Z2159,(R Z5820 u106 106),Z2159,Z2159⟩,⟨Z2971,(R (R Z6907 u70 70) u82 82),Z2971,Z2971⟩⟩,⟨⟨(R Z268 u22 22),Z3885,(R Z7813 u118 118),(R Z268 u22 22)⟩,⟨Z1376,(R Z5232 u84 84),Z1376,Z1376⟩,⟨Z2347,(R (R Z6142 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3114,(R (R Z7061 u40 40) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z551 79),Z4370,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1652 88),Z5460,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2525 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R (R Z7199 u82 82) u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4770 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),Z5604,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2690,(R Z6777 u118 118),Z2690,Z2690⟩,⟨Z3465,Z7369,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R Z7687 u28 28) u118 118),(R u65 Z70 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5113,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2237,(R Z5851 u106 106),Z2237,Z2237⟩,⟨Z3004,(R (R (R (R Z6975 u28 28) u40 40) u70 70) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),Z4034,(R (R Z7831 u40 40) u104 104),(R u79 Z346 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5264 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u38 Z2363 38),Z6244,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3151 127),(R Z7113 u28 28),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,Z4470,Z618,Z618⟩,⟨(R Z1762 u106 106),Z5498,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2546 49),Z6672,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7236 u28 28) u82 82) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4809,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1943 38),Z5705,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2764,(R Z6826 u28 28),Z2764,Z2764⟩,⟨Z3524,(R (R (R (R Z7427 u28 28) u40 40) u85 85) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,Z7754,(R u65 Z130 65)⟩,⟨Z1283,Z5154,Z1283,Z1283⟩,⟨Z2259,Z5978,Z2259,Z2259⟩,⟨(R u127 Z3049 127),(R Z7012 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4178,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1533 94),(R Z5290 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,⟨(R Z3200 u30 30),Z7149,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z671,Z4550,Z671,Z671⟩,⟨Z1815,Z5538,Z1815,Z1815⟩,⟨(R u49 Z2609 49),(R Z6726 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3351,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z878,(R Z4842 u106 106),Z878,Z878⟩,⟨Z2099,(R Z5735 u106 106),Z2099,Z2099⟩,⟨(R u127 Z2849 127),(R (R Z6864 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3589,(R (R Z7576 u28 28) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3859,(R (R Z7777 u40 40) u104 104),(R Z190 u84 84)⟩,⟨Z1324,Z5190,Z1324,Z1324⟩,⟨Z2318,(R Z6064 u70 70),Z2318,Z2318⟩,⟨(R Z3094 u28 28),(R (R Z7034 u70 70) u118 118),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z478,(R Z4242 u84 84),Z478,Z478⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5308 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2493,Z6560,Z2493,Z2493⟩,⟨(R u63 Z3241 63),Z7166,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4690,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1847,(R Z5568 u106 106),Z1847,Z1847⟩,⟨Z2657,Z6745,Z2657,Z2657⟩,⟨Z3420,(R (R (R Z7300 u40 40) u85 85) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z964 u84 84),(R Z4886 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2141,(R Z5768 u106 106),Z2141,Z2141⟩,⟨(R u49 Z2921 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3644,(R (R Z7614 u40 40) u104 104),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,Z7623,(R u1 Z12 1)⟩,⟨Z973,Z4899,Z973,Z973⟩,⟨Z2146,Z5775,Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3866,Z7788,(R u1 Z199 1)⟩,⟨(R Z1338 u82 82),(R (R Z5215 u84 84) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2329,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2329,Z2329⟩,⟨Z3100,(R Z7043 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4318,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5420,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2503,(R (R Z6574 u40 40) u104 104),Z2503,Z2503⟩,⟨(R u127 Z3250 127),(R Z7175 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4718,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1858,Z5574,Z1858,Z1858⟩,⟨Z2667,(R (R Z6752 u28 28) u82 82),Z2667,Z2667⟩,⟨Z3437,Z7331,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7666 u28 28),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),Z5098,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2211,(R Z5838 u106 106),Z2211,Z2211⟩,⟨Z2983,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z315 15),(R Z3982 u84 84),(R (R Z7820 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1390,(R Z5244 u84 84),Z1390,Z1390⟩,⟨Z2352,Z6168,Z2352,Z2352⟩,⟨Z3119,Z7067,Z3119,Z3119⟩⟩,⟨⟨(R u12 Z567 12),Z4398,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5471,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4778 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R Z5634 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2698 u84 84),(R Z6792 u85 85),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3493,(R (R Z7379 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R Z7739 u118 118),(R u1 Z101 1)⟩,⟨Z1247,Z5138,Z1247,Z1247⟩,⟨Z2245,Z5862,Z2245,Z2245⟩,⟨(R Z3015 u106 106),(R Z6993 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4122 u84 84),Z7841,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),(R (R Z5270 u84 84) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u38 Z2368 38),(R (R Z6268 u40 40) u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3163 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4502,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z5507,Z1786,Z1786⟩,⟨(R u49 Z2551 49),(R Z6704 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3316,(R Z7254 u82 82),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z788 79),Z4815,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2002 u40 40),Z5715,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),Z6844,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3543,(R Z7460 u85 85),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3829,Z7760,(R u12 Z150 12)⟩,⟨Z1296,(R Z5172 u106 106),Z1296,Z1296⟩,⟨Z2273,(R (R Z6003 u40 40) u104 104),Z2273,Z2273⟩,⟨(R u127 Z3061 127),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4202 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1538 94),(R (R Z5295 u84 84) u106 106),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6464 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3213 94),(R (R Z7154 u40 40) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z693,Z4646,Z693,Z693⟩,⟨Z1822,Z5546,Z1822,Z1822⟩,⟨(R u113 Z2624 113),(R Z6731 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R Z7278 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z888,Z4854,Z888,Z888⟩,⟨Z2109,Z5741,Z2109,Z2109⟩,⟨Z2860,Z6870,Z2860,Z2860⟩,⟨Z3613,Z7596,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,Z7631,(R u65 Z19 65)⟩,⟨(R (R Z991 u24 24) u28 28),(R Z5062 u84 84),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z2150,Z5783,Z2150,Z2150⟩,⟨(R u113 Z2955 113),(R Z6898 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R Z7798 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1361,(R Z5221 u84 84),Z1361,Z1361⟩,⟨Z2339,(R (R Z6096 u70 70) u118 118),Z2339,Z2339⟩,⟨Z3107,(R Z7048 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4342 u106 106),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5429,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2511 49),Z6584,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z7182 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4751 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1865 u104 104),Z5579,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2671,(R (R Z6762 u82 82) u118 118),Z2671,Z2671⟩,⟨Z3454,(R (R Z7341 u28 28) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R (R (R Z7670 u28 28) u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5104,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2217,(R Z5843 u106 106),Z2217,Z2217⟩,⟨Z2988,(R Z6929 u70 70),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z328 79),Z3998,(R (R Z7824 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1424,(R Z5255 u84 84),Z1424,Z1424⟩,⟨(R u38 Z2356 38),(R Z6196 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3123,Z7098,Z3123,Z3123⟩⟩,⟨⟨(R u12 Z583 12),Z4415,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨Z1712,(R Z5488 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R (R Z7225 u82 82) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4783 u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u38 Z1930 38),(R Z5656 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2707 49),Z6812,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,Z7387,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,Z7747,(R u65 Z116 65)⟩,⟨Z1262,Z5143,Z1262,Z1262⟩,⟨(R u12 Z2251 12),Z5872,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3019 63),(R Z6997 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4138,(R Z7848 u118 118),(R u88 Z385 88)⟩,⟨Z1492,(R Z5274 u84 84),Z1492,Z1492⟩,⟨Z2390,Z6292,Z2390,Z2390⟩,⟨Z3175,Z7134,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),(R Z4525 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,Z5528,Z1796,Z1796⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6715 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3320,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z811,Z4822,Z811,Z811⟩,⟨(R Z2024 u104 104),Z5728,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6849 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3561,(R (R (R Z7470 u40 40) u85 85) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z160,Z3842,(R Z7764 u118 118),Z160⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5176 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6022 u118 118),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3073,(R Z7026 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),(R Z4211 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1542 94),(R Z5300 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2454,(R (R Z6541 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u94 Z3222 94),Z7158,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4658 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1832,Z5550,Z1832,Z1832⟩,⟨(R u113 Z2635 113),(R Z6736 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R (R Z7285 u82 82) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z924,Z4858,Z924,Z924⟩,⟨(R Z2133 u106 106),Z5747,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6876 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3617,Z7604,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R Z7646 u28 28),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),(R Z5068 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,Z5787,Z2154,Z2154⟩,⟨Z2965,(R (R (R Z6902 u70 70) u82 82) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z256 38),Z3880,(R (R Z7802 u40 40) u104 104),(R u38 Z256 38)⟩,⟨Z1370,(R (R Z5228 u84 84) u106 106),Z1370,Z1370⟩,⟨Z2343,Z6130,Z2343,Z2343⟩,⟨Z3111,(R Z7053 u85 85),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z530 15),Z4358,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1645 94),Z5454,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2521 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3259 127),(R Z7187 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4761 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1869 u104 104),Z5584,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2681,Z6769,Z2681,Z2681⟩,⟨Z3460,(R Z7360 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R Z7677 u28 28),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5109,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2229,(R Z5848 u106 106),Z2229,Z2229⟩,⟨Z2992,(R (R (R Z6964 u40 40) u70 70) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),(R Z4022 u106 106),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z341 79)⟩,⟨(R Z1443 u76 76),(R (R Z5261 u84 84) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2360,(R Z6222 u82 82),Z2360,Z2360⟩,⟨(R u63 Z3128 63),(R Z7108 u28 28),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4454,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5492 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2543 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R (R (R (R Z7231 u28 28) u40 40) u82 82) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4805,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 Z1934 38),Z5669,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2755,(R Z6819 u28 28),Z2755,Z2755⟩,⟨Z3512,(R Z7395 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R Z7751 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1273,Z5147,Z1273,Z1273⟩,⟨(R u12 Z2255 12),(R Z5964 u82 82),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u63 Z3037 63),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4166,(R Z7852 u118 118),(R u1 Z414 1)⟩,⟨(R u94 Z1530 94),(R Z5286 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2398 u102 102),Z6410,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3194,Z7144,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),Z4538,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,(R Z5535 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2597 49),(R Z6722 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z7267 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4827,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z5732 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R (R Z6856 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3575,(R Z7568 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z180,Z3854,(R Z7768 u118 118),Z180⟩,⟨Z1318,Z5186,Z1318,Z1318⟩,⟨Z2295,(R (R Z6036 u70 70) u82 82),Z2295,Z2295⟩,⟨Z3085,(R Z7030 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u12 Z471 12),(R Z4230 u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5305 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2478 u40 40),Z6546,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),Z7162,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4678,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1843 u40 40),Z5565,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2652,Z6742,Z2652,Z2652⟩,⟨Z3413,(R Z7291 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z941,(R Z4876 u106 106),Z941,Z941⟩,⟨Z2138,Z5751,Z2138,Z2138⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6881 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3639,Z7611,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3706,(R (R (R Z7653 u28 28) u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z1142,(R Z5072 u84 84),Z1142,Z1142⟩,⟨Z2162,(R Z5821 u106 106),Z2162,Z2162⟩,⟨Z2972,(R (R Z6908 u70 70) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z302 15),Z3886,(R Z7815 u118 118),(R u15 Z302 15)⟩,⟨Z1381,(R Z5233 u84 84),Z1381,Z1381⟩,⟨Z2348,(R (R Z6143 u40 40) u104 104),Z2348,Z2348⟩,⟨Z3115,Z7062,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z555 79),Z4377,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5462,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R (R Z7215 u28 28) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),(R Z4772 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R Z5610 u106 106),Z1911,Z1911⟩,⟨Z2694,Z6778,Z2694,Z2694⟩,⟨Z3467,(R (R Z7370 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R (R Z7734 u40 40) u104 104),Z88⟩,⟨Z1235,Z5114,Z1235,Z1235⟩,⟨Z2238,(R Z5852 u106 106),Z2238,Z2238⟩,⟨Z3006,(R (R Z6977 u28 28) u70 70),Z3006,Z3006⟩⟩,⟨⟨Z353,Z4038,(R (R (R Z7832 u40 40) u104 104) u118 118),Z353⟩,⟨Z1447,(R Z5265 u84 84),Z1447,Z1447⟩,⟨Z2364,(R Z6248 u28 28),Z2364,Z2364⟩,⟨(R u127 Z3152 127),(R Z7115 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4474,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5503,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2547 49),Z6676,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),(R (R Z7237 u28 28) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4810,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1944 38),(R Z5710 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2767 38),(R Z6828 u28 28),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3525,(R (R Z7431 u28 28) u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7755,Z141⟩,⟨Z1285,Z5155,Z1285,Z1285⟩,⟨(R u12 Z2260 12),Z5990,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3050 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4182,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5291 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6442 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3201 u30 30),(R Z7150 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z676,(R Z4561 u106 106),Z676,Z676⟩,⟨Z1817,Z5539,Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R Z6727 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z879,Z4849,Z879,Z879⟩,⟨Z2104,(R Z5736 u106 106),Z2104,Z2104⟩,⟨(R u127 Z2850 127),(R (R Z6865 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3591,(R Z7577 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3860,(R (R Z7778 u40 40) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u94 Z1326 94),(R Z5208 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2319,(R Z6068 u70 70),Z2319,Z2319⟩,⟨(R Z3095 u28 28),(R Z7035 u70 70),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z484,(R Z4246 u84 84),Z484,Z484⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5309 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2496,(R Z6562 u118 118),Z2496,Z2496⟩,⟨(R u63 Z3245 63),Z7169,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4694,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1848,(R Z5569 u106 106),Z1848,Z1848⟩,⟨Z2662,(R Z6746 u118 118),Z2662,Z2662⟩,⟨Z3432,(R Z7304 u85 85),Z3432,Z3432⟩⟩,⟨⟨(R Z965 u84 84),(R Z4887 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2142,(R Z5770 u106 106),Z2142,Z2142⟩,⟨(R u49 Z2927 49),(R Z6885 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3647,(R (R Z7615 u40 40) u104 104),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3660,(R Z7625 u118 118),(R u1 Z15 1)⟩,⟨Z974,Z4901,Z974,Z974⟩,⟨Z2147,Z5776,Z2147,Z2147⟩,⟨(R u113 Z2947 113),(R Z6895 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R Z7794 u118 118),(R u1 Z200 1)⟩,⟨Z1341,(R Z5217 u84 84),Z1341,Z1341⟩,⟨Z2330,(R Z6084 u70 70),Z2330,Z2330⟩,⟨Z3101,(R Z7044 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R Z510 u106 106),Z4322,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5424 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2504 u104 104),(R (R Z6575 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3251 127),(R (R Z7176 u28 28) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4722,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1859,Z5575,Z1859,Z1859⟩,⟨Z2668,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2668,Z2668⟩,⟨Z3439,(R Z7333 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R (R (R Z7667 u28 28) u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),Z5099,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2212,(R Z5839 u106 106),Z2212,Z2212⟩,⟨Z2984,(R Z6919 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z317 15),(R Z3983 u84 84),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u15 Z317 15)⟩,⟨Z1392,(R Z5247 u84 84),Z1392,Z1392⟩,⟨(R u38 Z2353 38),(R Z6172 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3120,(R (R (R Z7075 u40 40) u85 85) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u12 Z569 12),Z4406,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R Z7222 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4780 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),(R Z5635 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2699 u84 84),(R Z6806 u28 28),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3495,(R (R Z7380 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R (R Z7741 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1259,Z5140,Z1259,Z1259⟩,⟨(R u12 Z2246 12),Z5865,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3016 u106 106),(R (R (R Z6994 u40 40) u70 70) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4123 u84 84),Z7843,(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1479 94),(R Z5271 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2377,Z6272,Z2377,Z2377⟩,⟨(R u127 Z3164 127),Z7131,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4506,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z5508,Z1787,Z1787⟩,⟨(R u113 Z2569 113),(R Z6712 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R (R Z7255 u82 82) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z793 79),Z4816,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,Z5716,Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6845,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,(R (R (R Z7461 u40 40) u85 85) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3830,(R Z7761 u118 118),(R u12 Z152 12)⟩,⟨Z1297,(R Z5173 u106 106),Z1297,Z1297⟩,⟨Z2274,(R (R Z6004 u40 40) u104 104),Z2274,Z2274⟩,⟨(R u127 Z3062 127),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4206 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1539 94),(R (R Z5296 u84 84) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6467 u28 28) u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R (R Z7155 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R Z694 u30 30),(R Z4650 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1826,Z5547,Z1826,Z1826⟩,⟨(R u113 Z2632 113),Z6732,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z7280 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z889 u22 22),Z4855,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2121,Z5742,Z2121,Z2121⟩,⟨(R Z2881 u24 24),Z6873,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3614,Z7597,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7632 u118 118),(R u65 Z20 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5063 u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2151,Z5784,Z2151,Z2151⟩,⟨(R u113 Z2956 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3876,(R (R Z7799 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R Z1364 u28 28),(R Z5223 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2340,(R Z6104 u82 82),Z2340,Z2340⟩,⟨Z3108,(R Z7050 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4346,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5436 u106 106),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2514 49),(R Z6596 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R Z7183 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4754,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1866 u104 104),Z5581,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2672,(R Z6763 u82 82),Z2672,Z2672⟩,⟨Z3455,(R Z7342 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R (R (R (R Z7671 u28 28) u40 40) u104 104) u118 118),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5105,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2218,(R Z5844 u106 106),Z2218,Z2218⟩,⟨Z2989,(R Z6931 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z331 79),Z4002,(R (R (R Z7825 u40 40) u104 104) u118 118),(R u79 Z331 79)⟩,⟨Z1427,(R Z5256 u84 84),Z1427,Z1427⟩,⟨(R u38 Z2357 38),(R Z6200 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3124,(R (R Z7100 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4422,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,⟨(R u38 Z1723 38),(R Z5489 u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2540 113),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R (R Z7228 u28 28) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4799,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1931 38),Z5659,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2713 49),Z6813,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3505,Z7389,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R (R Z7748 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1264,Z5144,Z1264,Z1264⟩,⟨(R u12 Z2252 12),Z5890,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3023 63),(R Z6998 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4146,(R Z7849 u118 118),(R u88 Z396 88)⟩,⟨(R Z1499 u85 85),(R Z5275 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6310 u85 85),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3177,(R Z7135 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R Z4526 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1798,Z5530,Z1798,Z1798⟩,⟨Z2594,(R Z6718 u70 70),Z2594,Z2594⟩,⟨Z3323,(R (R Z7263 u82 82) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4823,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),Z5729,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),Z6851,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3566,(R (R (R Z7471 u40 40) u85 85) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3847,Z7765,(R u12 Z161 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5177 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6024 u118 118),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3074,(R Z7027 u70 70),Z3074,Z3074⟩⟩,⟨⟨Z459,(R Z4222 u84 84),Z459,Z459⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5301 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R Z2475 u40 40),(R (R Z6542 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3224 u118 118),Z7159,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4659 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1833,(R Z5559 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2636 113),Z6738,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R Z7286 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z934,(R Z4861 u106 106),Z934,Z934⟩,⟨(R Z2134 u106 106),Z5748,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6878,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3618,(R (R Z7605 u40 40) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R Z7647 u28 28),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R Z5069 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,Z5788,Z2155,Z2155⟩,⟨Z2966,(R (R Z6904 u70 70) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u38 Z260 38),Z3881,Z7808,(R u38 Z260 38)⟩,⟨Z1371,(R Z5229 u84 84),Z1371,Z1371⟩,⟨Z2344,Z6132,Z2344,Z2344⟩,⟨Z3112,Z7055,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),Z4362,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5456,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2522 49),Z6616,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7190 u28 28) u82 82) u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4764,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1870 u104 104),Z5585,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2684,(R (R Z6772 u40 40) u104 104),Z2684,Z2684⟩,⟨Z3463,Z7361,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R (R Z7685 u28 28) u118 118),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5111,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2230,(R Z5849 u106 106),Z2230,Z2230⟩,⟨Z2995,(R Z6968 u70 70),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z343 79),Z4026,(R (R Z7829 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5262 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2361,(R (R Z6226 u82 82) u118 118),Z2361,Z2361⟩,⟨(R u63 Z3139 63),(R (R (R Z7111 u28 28) u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z4458,(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5493 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2544 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R (R Z7234 u28 28) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z4806 u106 106),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u38 Z1941 38),(R Z5689 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2756 38),(R Z6820 u28 28),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3517,Z7396,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u65 Z128 65)⟩,⟨Z1274,(R Z5150 u106 106),Z1274,Z1274⟩,⟨(R u12 Z2257 12),Z5968,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3042,(R Z7006 u70 70),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z415 1),Z4170,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5288 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6414,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3198,(R (R Z7145 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),Z4542,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,Z5536,Z1813,Z1813⟩,⟨(R u49 Z2598 49),(R Z6723 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R (R Z7270 u82 82) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4831 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R Z5733 u106 106),Z2083,Z2083⟩,⟨(R u127 Z2846 127),Z6860,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3577,(R (R (R Z7571 u28 28) u40 40) u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3855,(R (R Z7769 u40 40) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 Z1320 94),Z5187,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2300,(R Z6040 u70 70),Z2300,Z2300⟩,⟨Z3092,(R Z7031 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u12 Z472 12),(R Z4234 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u94 Z1549 94),(R Z5306 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2479 u40 40),Z6548,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3237 63),Z7163,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,Z4682,Z710,Z710⟩,⟨(R Z1844 u40 40),(R Z5566 u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2655,Z6743,Z2655,Z2655⟩,⟨Z3417,(R (R Z7292 u82 82) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z943,(R Z4883 u106 106),Z943,Z943⟩,⟨Z2139,Z5752,Z2139,Z2139⟩,⟨(R u49 Z2914 49),Z6882,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3641,(R (R Z7612 u40 40) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7657 u28 28),(R u65 Z31 65)⟩,⟨Z1145,Z5088,Z1145,Z1145⟩,⟨Z2189,(R Z5822 u106 106),Z2189,Z2189⟩,⟨Z2977,(R (R Z6909 u70 70) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z305 15),Z3923,(R Z7817 u118 118),(R u15 Z305 15)⟩,⟨Z1382,(R Z5234 u84 84),Z1382,Z1382⟩,⟨Z2349,(R (R Z6144 u40 40) u104 104),Z2349,Z2349⟩,⟨Z3116,Z7064,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z556 79),Z4378,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5466 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R Z7217 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4773 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,Z5614,Z1912,Z1912⟩,⟨(R Z2695 u84 84),(R Z6783 u85 85),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3488,Z7376,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,Z7736,(R u1 Z89 1)⟩,⟨Z1236,(R Z5120 u106 106),Z1236,Z1236⟩,⟨Z2240,Z5857,Z2240,Z2240⟩,⟨(R Z3012 u106 106),(R (R Z6979 u28 28) u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z364,Z4039,(R Z7835 u118 118),Z364⟩,⟨Z1464,(R Z5266 u84 84),Z1464,Z1464⟩,⟨(R u38 Z2365 38),Z6256,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3153 127),(R (R Z7116 u28 28) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4482,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z5504,Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z6684 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),(R Z7249 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4811,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R Z2775 u22 22),Z6839,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3536,(R (R (R Z7446 u40 40) u85 85) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3826,(R Z7757 u118 118),(R u12 Z146 12)⟩,⟨Z1286,Z5156,Z1286,Z1286⟩,⟨(R u12 Z2261 12),Z5994,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3051 127),(R Z7015 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4186,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5292 u84 84) u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6444 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3203 u30 30),Z7151,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z682,Z4578,Z682,Z682⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u113 Z2621 113),(R Z6728 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z885 u22 22),Z4851,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2105,(R Z5737 u106 106),Z2105,Z2105⟩,⟨(R u127 Z2852 127),(R (R Z6866 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3593,(R (R Z7590 u40 40) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3861,(R (R Z7779 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 Z1327 94),(R Z5211 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2326,(R (R (R Z6073 u40 40) u70 70) u104 104),Z2326,Z2326⟩,⟨(R Z3096 u28 28),(R (R Z7036 u70 70) u118 118),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4250 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5310 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2499,(R Z6564 u118 118),Z2499,Z2499⟩,⟨(R u63 Z3247 63),(R Z7170 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4698,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1852,(R Z5570 u106 106),Z1852,Z1852⟩,⟨Z2664,Z6747,Z2664,Z2664⟩,⟨Z3433,(R (R Z7325 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z966 u84 84),(R Z4888 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2143,(R Z5771 u106 106),Z2143,Z2143⟩,⟨(R u49 Z2932 49),(R (R Z6889 u28 28) u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3649,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31287 ok31287)
