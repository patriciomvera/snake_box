import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 1319063) (lf 116562057658446) (lf 1319063) (lf 1319063)) (node (lf 62128917192721) (lf 1099000917779185732) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554573168874) (lf 7748515307749944885286) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 83572548509830) (lf 3506545) (lf 83572548509830) (lf 83572548509830)) (node (lf 102266259726474) (lf 1004403881100640264) (lf 102266259726474) (lf 102266259726474)) (node (lf 134704470204565) (lf 7674584199774221926408) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798484) (lf 129757942218856) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936836693155233932) (lf 1245208) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135801968418983) (lf 1099000914557960212) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 101164465455116) (lf 139103322218715) (lf 139103322218715)) (lf 68727329366109)) (node (node (lf 31337759285257) (lf 117659958689846) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248559289) (lf 1099000916034355242) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 91270471270436) (lf 15638241477) (lf 15638241477)) (lf 17248952513))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 2214830097) (lf 123159932829786) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 1044946171204460618) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 8117396148228301717546) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 1004384090159480844) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950551) (lf 97865662087176) (lf 16711950551) (lf 16711950551)) (node (lf 8121147479) (lf 8560226100085774745656) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 8043735262827291246616) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 1004410480049553444) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 8560199054298754662412) (lf 778327) (lf 778327)) (lf 139104664527069)) (node (node (lf 6789122479188201341064) (lf 9150593969139103825978) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1468229559387799623) (lf 14967079004) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040927463) (lf 120957285662756) (lf 16040927463) (lf 16040927463)) (lf 3457297))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 12953329809) (lf 8043744303011894837332) (lf 12953329809) (lf 12953329809)) (node (lf 1089988771796639890) (lf 1044956066809110620) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419347153) (lf 108863999754296) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5301739535) (lf 1179664) (lf 5301739535) (lf 5301739535)) (node (lf 16308986035) (lf 945832893937762316) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 8117450172732132589576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 8560226109981379395658) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 1277980) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957843482) (lf 1062939679261450276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248821469) (lf 9002749779680795328532) (lf 17248821469) (lf 17248821469)) (lf 2105583)) (node (node (lf 51129505521677) (lf 138551351017536) (lf 51129505521677) (lf 51129505521677)) (node (lf 1486237360290619402) (lf 1004418177570586674) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1117024664621465828) (lf 8707745998485074772004) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652230) (lf 115461539487826) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832804051) (lf 7748263089678137262088) (lf 14832804051) (lf 14832804051)) (node (lf 16846332147) (lf 114362765934666) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 7084252369413516525592) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443187365) (lf 1004403881905946644) (lf 16443187365) (lf 16443187365)) (node (lf 53332555817045) (lf 6125057699778824273932) (lf 53332555817045) (lf 53332555817045)) (lf 8389615707)) (node (node (lf 3691192343) (lf 9298122869240100470812) (lf 3691192343) (lf 3691192343)) (node (lf 2072769) (lf 1062940778773078054) (lf 2072769) (lf 2072769)) (node (lf 1990887) (lf 7231952420594004721684) (lf 1990887) (lf 1990887)) (lf 8658067553)) (node (node (lf 14832378013) (lf 117661971955796) (lf 14832378013) (lf 14832378013)) (node (lf 114912858300559) (lf 1062950674377728056) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726059) (lf 9003074047650059616292) (lf 15906726059) (lf 15906726059)) (lf 3359031)))) (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 1269911) (lf 131955220676686) (lf 1269911) (lf 1269911)) (node (lf 12396716473473078771728) (lf 945864779774967878) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211023) (lf 8707908129171172032550) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3309941) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422538) (lf 891787499385962504) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12617996332616565440534) (lf 8707601867903835865096) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664576213) (lf 8117396152626348228658) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 765702102982148132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 114358605185036) (lf 139103053766813) (lf 139103053766813)) (lf 139105067245805)) (node (node (lf 10268893333) (lf 8855446061760190873654) (lf 10268893333) (lf 10268893333)) (node (lf 178126521409540) (lf 14966784056) (lf 178126521409540) (lf 178126521409540)) (node (lf 15906676901) (lf 8560036937906308562980) (lf 15906676901) (lf 15906676901)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 3162451) (lf 2483134469) (lf 2483134469)) (node (lf 4362346521) (lf 136354475212896) (lf 4362346521) (lf 4362346521)) (node (lf 12470512451469814947858) (lf 945870277333106768) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129856913489) (lf 9002956957358282653738) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946263563) (lf 3441023) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176664260750) (lf 1004393985764278284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101239449) (lf 115457848393736) (lf 15101239449) (lf 15101239449)) (node (lf 16712130791) (lf 9002956965054864048184) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 9298239960631389061144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 909832139095752740) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 8560235083095773691916) (lf 1827031) (lf 1827031)) (lf 9445872513900345131228)) (node (node (lf 6107389979) (lf 116561118134336) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511622) (lf 15839256684) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040911047) (lf 7305712384087305895972) (lf 16040911047) (lf 16040911047)) (lf 3178773))) (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 9150666041026793046100) (lf 1351717) (lf 1351717)) (node (lf 51132995625029) (lf 1062977062656868447) (lf 51132995625029) (lf 51132995625029)) (node (lf 1085498367919587536) (lf 120958627840056) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731956875) (lf 136349106503696) (lf 9731956875) (lf 9731956875)) (node (lf 12416606373) (lf 1062926485121916940) (lf 12416606373) (lf 12416606373)) (node (lf 121510733439131) (lf 7748569334452799012872) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130805) (lf 9003074071839315427408) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537345173) (lf 123155772080156) (lf 10537345173) (lf 10537345173)) (node (lf 12550758555) (lf 14966636582) (lf 12550758555) (lf 12550758555)) (node (lf 9445746397716005126304) (lf 9002758786880050085908) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 2056431)) (node (node (lf 10478164982626875818004) (lf 1687630) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 129207314800843) (lf 1062972119552196658) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880550) (lf 7748569349845961801764) (lf 136355549880550) (lf 136355549880550)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3506535) (lf 13356032135) (lf 13356032135)) (node (lf 3825524745) (lf 630578720997998600) (lf 3825524745) (lf 3825524745)) (node (lf 121510330785989) (lf 9002641686692668473352) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880243) (lf 115462680232016) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512728584) (lf 8855139800492854706200) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 2007189) (lf 1004411578487455764) (lf 2007189) (lf 2007189)) (node (lf 68725718605853) (lf 7674584201973245181964) (lf 68725718605853) (lf 68725718605853)) (lf 16980599019)) (node (node (lf 10268893331) (lf 9298275991627431346204) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 11409285162) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 9002839851673342902292) (lf 7315726437) (lf 7315726437)) (lf 8658034753)) (node (node (lf 14832345229) (lf 136353669906516) (lf 14832345229) (lf 14832345229)) (node (lf 131405532717255) (lf 1004411581708681284) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 107763280150566) (lf 16846250155) (lf 16846250155)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 1237135) (lf 119860995244116) (lf 1237135) (lf 1237135)) (node (lf 132505178595473) (lf 1062958370959122502) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 108863060230186) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 7315169293) (lf 1004413776705437704) (lf 7315169293) (lf 7315169293)) (node (lf 16577650899) (lf 8117315064743311228936) (lf 16577650899) (lf 16577650899)) (node (lf 16980582645) (lf 8560280139982768406578) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422773267) (lf 113259898847256) (lf 3422773267) (lf 3422773267)) (node (lf 4362543159) (lf 11006631972) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520916) (lf 134149814779916) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16980599021)) (node (node (lf 88520954912905) (lf 119859250413626) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377182341) (lf 13288333382) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 7748398213060121411620) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3342675) (lf 4630814725) (lf 4630814725)) (node (lf 6510092321) (lf 138555109113976) (lf 6510092321) (lf 6510092321)) (node (lf 133605092925651) (lf 1062963868517261392) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323242088) (lf 107764085456946) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720901) (lf 83572547584016) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225610002451) (lf 1004400582834143244) (lf 63225610002451) (lf 63225610002451)) (node (lf 123159665344664) (lf 134149546344456) (lf 123159665344664) (lf 123159665344664)) (node (lf 16577880247) (lf 8560226106682844512324) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526425) (lf 1004417077119418404) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 8707908114877520871436) (lf 53332555735073) (lf 53332555735073)) (lf 1007727)) (node (node (lf 14698127515) (lf 136352327729216) (lf 14698127515) (lf 14698127515)) (node (lf 126458200178887) (lf 16375513183) (lf 126458200178887) (lf 126458200178887)) (node (lf 15503777959) (lf 7674674287159932289060) (lf 15503777959) (lf 15503777959)) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 6912663591) (lf 9298276029010826690656) (lf 6912663591) (lf 6912663591)) (node (lf 46734814781461) (lf 6124949611188743929864) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 114362363281476) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 119856431841296) (lf 11745222795) (lf 11745222795)) (node (lf 2007219) (lf 747678908379611156) (lf 2007219) (lf 2007219)) (node (lf 120410684874907) (lf 9002956938666584981512) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018101) (lf 9003056058540317540434) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537312389) (lf 116558702215196) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 1004410480183771174) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 107762072190996) (lf 876647) (lf 876647)) (lf 2023647)) (node (node (lf 121506572230805) (lf 1835104) (lf 121506572230805) (lf 121506572230805)) (node (lf 128656686538890) (lf 891813887665029176) (lf 128656686538890) (lf 128656686538890)) (node (lf 7315742795) (lf 8560235096289913225252) (lf 7315742795) (lf 7315742795)) (lf 3375405))) (node (node (node (lf 1677860873) (lf 3244397) (lf 1677860873) (lf 1677860873)) (node (lf 7046897701) (lf 1004392885984198664) (lf 7046897701) (lf 7046897701)) (node (lf 14832804037) (lf 8707529810309797806088) (lf 14832804037) (lf 14832804037)) (node (lf 9224480056519836713138) (lf 134154378182736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059465) (lf 9150404799263056248856) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 1004417076045676564) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 8707601870102859120652) (lf 68725718556701) (lf 68725718556701)) (lf 16846315707)) (node (node (lf 12282159251) (lf 116559910174766) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 909820589593149482) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 9002893894868871446548) (lf 7852630117) (lf 7852630117)) (lf 17249050873)) (node (node (lf 221207) (lf 131955757547606) (lf 221207) (lf 221207)) (node (lf 8191291231262545068174) (lf 1004417079266902084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194667) (lf 120957419880486) (lf 7584194667) (lf 7584194667)) (lf 3522875)))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 1826959) (lf 119861129461846) (lf 1826959) (lf 1826959)) (node (lf 131955422773392) (lf 945866978798223434) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040943823) (lf 127554758180906) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 1044909887320743944) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 6789167505832317108232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 9002893914660080746552) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 828752497765449764) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232471708) (lf 8707691942095406694412) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249050869)) (node (node (lf 12416393365) (lf 138550948364346) (lf 12416393365) (lf 12416393365)) (node (lf 125358554259588) (lf 13959422032) (lf 125358554259588) (lf 125358554259588)) (node (lf 7047274567) (lf 107763145932836) (lf 7047274567) (lf 7047274567)) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 15100813469) (lf 8855392031758801862734) (lf 15100813469) (lf 15100813469)) (node (lf 133605361377491) (lf 1044950569250971730) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107217) (lf 127555295051826) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85771571798154) (lf 102264245534736) (lf 85771571798154) (lf 85771571798154)) (node (lf 1378164162030886930) (lf 891789698409218060) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 136354475966616) (lf 7674674271766769500168) (lf 136354475966616) (lf 136354475966616)) (node (lf 9150697582724241866934) (lf 9003002007648207601732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046450943836164) (lf 105563585773596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780440) (lf 1004423674189283364) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12987084341976450695200) (lf 7674584206371291693076) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 909407)) (node (node (lf 14698111115) (lf 119859653066816) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442438) (lf 1004411580500721714) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121098345) (lf 7674728330355460833316) (lf 8121098345) (lf 8121098345)) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 100067236438150) (lf 105013293342740) (lf 100067236438150) (lf 100067236438150)) (node (lf 64327672045589) (lf 6789032397843495747592) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332435) (lf 129755526299716) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 8265096187314162008080) (lf 13892968591) (lf 13892968591)) (node (lf 1515685) (lf 14966489108) (lf 1515685) (lf 1515685)) (node (lf 9224371956933029675162) (lf 8707908112678497615880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018041)) (node (node (lf 7822122132367603810436) (lf 136349911810076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532061) (lf 945847187588923430) (lf 1532061) (lf 1532061)) (node (lf 1892581) (lf 120956211920916) (lf 1892581) (lf 1892581)) (lf 9445859000902036996286)) (node (node (lf 10805813397) (lf 116562057658446) (lf 10805813397) (lf 10805813397)) (node (lf 44535523139655) (lf 1004418177973239864) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 8707854084876131860516) (lf 7181262891) (lf 7181262891)) (lf 3162419))) (node (node (node (lf 684626317392527492) (lf 3375473) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333122668064718856) (lf 12818907144) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 14295802005) (lf 90169080578056) (lf 14295802005) (lf 14295802005)) (node (lf 68727597867093) (lf 134154512400466) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114909770817673) (lf 105563317338136) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107859607) (lf 1004423673115541524) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861148) (lf 8560036924712169029644) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9298289549712696230074)) (node (node (lf 14429905047) (lf 105565330604086) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047669792) (lf 1004423674591936554) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564517) (lf 9002956945263654748180) (lf 7852564517) (lf 7852564517)) (lf 17249018097)) (node (node (lf 778263) (lf 136354475212896) (lf 778263) (lf 778263)) (node (lf 1712209) (lf 1044942878508122180) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 6789203551122010554406) (lf 139104396091621) (lf 139104396091621)) (lf 3440961))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 1319055) (lf 117661569302606) (lf 1319055) (lf 1319055)) (node (lf 1513271053890756686) (lf 909835982755938374) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 138554371817700) (lf 9002893904764476096550) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 83572548509828) (lf 3539313) (lf 83572548509828) (lf 83572548509828)) (node (lf 128655344124075) (lf 882780300131205128) (lf 128655344124075) (lf 128655344124075)) (node (lf 9003002017000365523092) (lf 7748371176069194350600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936103172250566740) (lf 134155988795496) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 936836693155233928) (lf 113259898847256) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135801968320663) (lf 747687704472633380) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 107761535320076) (lf 123709890977949) (lf 123709890977949)) (lf 14020102025499227619436)) (node (node (lf 10330428900450345598996) (lf 131953610063926) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1153027620231119008) (lf 12819251250) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241445) (lf 6567788577942053109796) (lf 15638241445) (lf 15638241445)) (lf 17248821441))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 4362346525) (lf 131956025983066) (lf 4362346525) (lf 4362346525)) (node (lf 50033618231379) (lf 1062960569982378058) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 8707691958588081111082) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 738667311078342668) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255833) (lf 101164197019656) (lf 15101255833) (lf 15101255833)) (node (lf 8121147447) (lf 8707800052675719594040) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 8855392002071987912728) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 891817740586237988) (lf 8120639513) (lf 8120639513)) (node (lf 778319) (lf 8117504218126684389388) (lf 778319) (lf 778319)) (lf 16980549869)) (node (node (lf 1269787) (lf 9150666026733141884986) (lf 1269787) (lf 1269787)) (node (lf 1468220762757849094) (lf 15570821224) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577798375) (lf 127554355527716) (lf 16577798375) (lf 16577798375)) (lf 3490065))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 15100813457) (lf 8265123246295321624660) (lf 15100813457) (lf 15100813457)) (node (lf 1089990970819895442) (lf 1062970465587028060) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 141303419314385) (lf 111063023042616) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5301723147) (lf 116557896908816) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 1004418175020449804) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 9002893888271801679880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515496) (lf 8707908148962381332554) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117108525670547) (lf 113260167282716) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824107) (lf 1062972118612672548) (lf 12550824107) (lf 12550824107)) (node (lf 15101304993) (lf 91269397528596) (lf 15101304993) (lf 15101304993)) (lf 2105567)) (node (node (lf 51129237020685) (lf 7822347334334842257472) (lf 51129237020685) (lf 51129237020685)) (node (lf 1486246156383641610) (lf 990889780932476978) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1117024664621465828) (lf 9002893903664964468772) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3260771) (lf 13355835527) (lf 13355835527)) (node (lf 3825524773) (lf 127556167467103) (lf 3825524773) (lf 3825524773)) (node (lf 14295916741) (lf 8117197971152999383048) (lf 14295916741) (lf 14295916741)) (node (lf 16443662547) (lf 127556905664586) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 85772107743256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443187349) (lf 882786897200971796) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057755) (lf 90169349013516) (lf 68725987057755) (lf 68725987057755)) (lf 8389615675)) (node (node (lf 5838675991) (lf 9150593952646429409308) (lf 5838675991) (lf 5838675991)) (node (lf 2072733) (lf 1062972118746890278) (lf 2072733) (lf 2072733)) (node (lf 1990891) (lf 7674674278363839266836) (lf 1990891) (lf 1990891)) (lf 8658067521)) (node (node (lf 10537312397) (lf 119860995244116) (lf 10537312397) (lf 10537312397)) (node (lf 131405666967751) (lf 1062972119954849848) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 93469628776486) (lf 16040943819) (lf 16040943819)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3293509) (lf 155659) (lf 155659)) (node (lf 1269903) (lf 136353267253326) (lf 1269903) (lf 1269903)) (node (lf 1513271053890756624) (lf 1004418178912763974) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584210991) (lf 97867943788586) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 2885984269) (lf 1004411577682149384) (lf 2885984269) (lf 2885984269)) (node (lf 12618104422856248672278) (lf 9002749773083725561864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549875) (lf 8560118010396182773810) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 131951596797976) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 1004396186398179364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218709) (lf 120955675049996) (lf 139103322218709) (lf 139103322218709)) (lf 139105067245789)) (node (node (lf 101715094462601) (lf 105565599039546) (lf 101715094462601) (lf 101715094462601)) (node (lf 178127595151364) (lf 13154902084) (lf 178127595151364) (lf 178127595151364)) (node (lf 16443547845) (lf 8707610890496253411364) (lf 16443547845) (lf 16443547845)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3195219) (lf 4630618117) (lf 4630618117)) (node (lf 6509830169) (lf 138553498501216) (lf 6509830169) (lf 6509830169)) (node (lf 12470512453668838203410) (lf 1004418179583852624) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 62129722695761) (lf 9003001993354556440618) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946296333) (lf 3506559) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664227982) (lf 12818939916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711852185) (lf 120955406614536) (lf 16711852185) (lf 16711852185)) (node (lf 16712130775) (lf 8707854095871248138296) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 9298275989428408090648) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 909817291058266148) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827023) (lf 9002956940865608237068) (lf 1827023) (lf 1827023)) (lf 1056891)) (node (node (lf 10537361555) (lf 117660629778496) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 15838576735) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 7674647265562168016932) (lf 16040911015) (lf 16040911015)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3277149) (lf 1006706695) (lf 1006706695)) (node (lf 15302172804) (lf 8265123247394833252438) (lf 15302172804) (lf 15302172804)) (node (lf 64327672045651) (lf 1099008066416705644) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731837136) (lf 127555697705016) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9731956871) (lf 138548129792016) (lf 9731956871) (lf 9731956871)) (node (lf 16443187379) (lf 1099000914021089292) (lf 16443187379) (lf 16443187379)) (node (lf 138003542139083) (lf 8560226073697495678984) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130793) (lf 8707854110164899299410) (lf 16712130793) (lf 16712130793))) (node (node (lf 117108525703317) (lf 131951865233436) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845856939) (lf 1004400584578973734) (lf 16845856939) (lf 16845856939)) (node (lf 843877) (lf 93468420816916) (lf 843877) (lf 843877)) (lf 2056415)) (node (node (lf 10478164982626875817996) (lf 1736788) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410416439435) (lf 1099000916571226162) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549880548) (lf 8117504231320823922724) (lf 136355549880548) (lf 136355549880548)) (lf 3375401))) (node (node (node (lf 7305658333200028598407) (lf 3539303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897703) (lf 666607518017028104) (lf 7046897703) (lf 7046897703)) (node (lf 134705007206611) (lf 6051198663690790535176) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315731) (lf 120960238452816) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389081661512712200) (lf 9297861658262689251352) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16443023509) (lf 909808494965243924) (lf 16443023509) (lf 16443023509)) (node (lf 68725987057749) (lf 7748371178268217606156) (lf 68725987057749) (lf 68725987057749)) (lf 16980599003)) (node (node (lf 10268893319) (lf 105564793733166) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 1004400584847409194) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 7748515297854340235284) (lf 7852597349) (lf 7852597349)) (lf 8657969249)) (node (node (lf 8117288054694580748428) (lf 138552693194836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 113813078204559) (lf 909834883244310596) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 108862791794726) (lf 15772246187) (lf 15772246187)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 1564823) (lf 123159530176596) (lf 1564823) (lf 1564823)) (node (lf 132506252353681) (lf 1062972120894373958) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 111062083518506) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 164933992267788) (lf 945830694914506760) (lf 164933992267788) (lf 164933992267788)) (node (lf 14430134423) (lf 8560036922513145774088) (lf 14430134423) (lf 14430134423)) (node (lf 16712114405) (lf 7748515317645549535288) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570453523) (lf 117657945423896) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 14966620196) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008927827197329564) (lf 7231952416195958210572) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16980599005)) (node (node (lf 10805780629) (lf 123157785346106) (lf 10805780629) (lf 10805780629)) (node (lf 15302557893) (lf 14966898758) (lf 15302557893) (lf 15302557893)) (node (lf 1892455) (lf 8560054952304818077732) (lf 1892455) (lf 1892455)) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 10805813401) (lf 7896161339924160348238) (lf 10805813401) (lf 10805813401)) (node (lf 118211795902611) (lf 1099000918584492112) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242064) (lf 114361155321906) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 702640716170477700) (lf 7822104113566684741648) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878437907) (lf 1004403881369075724) (lf 63225878437907) (lf 63225878437907)) (node (lf 1117015867253227672) (lf 7674647250169005228040) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577781975) (lf 8117513256112264724548) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 8855256896282189807644) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711688377) (lf 945846088077295652) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 9003074034455920082956) (lf 70925010313249) (lf 70925010313249)) (lf 1007711)) (node (node (lf 12550627475) (lf 138551351017536) (lf 12550627475) (lf 12550627475)) (node (lf 117661570228358) (lf 16376389748) (lf 117661570228358) (lf 117661570228358)) (node (lf 1908841) (lf 8117396144929766834212) (lf 1908841) (lf 1908841)) (lf 3490073))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912193109417990) (lf 9298276037806919712880) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 64327135158293) (lf 6272523563778688778248) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 115461874925636) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706443) (lf 131951059927056) (lf 13892706443) (lf 13892706443)) (node (lf 12013838485) (lf 1004393986301149204) (lf 12013838485) (lf 12013838485)) (node (lf 138003407790235) (lf 8560280116893024223240) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114409) (lf 8707908158857985982556) (lf 16712114409) (lf 16712114409))) (node (node (lf 117108525670533) (lf 117658213859356) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001260044443) (lf 1004411579695415334) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 111060607123476) (lf 942183) (lf 942183)) (lf 2023615)) (node (node (lf 10537361549) (lf 1966192) (lf 10537361549) (lf 10537361549)) (node (lf 128657491845258) (lf 1004411580903374904) (lf 128657491845258) (lf 128657491845258)) (node (lf 7315742763) (lf 8707809048879858073636) (lf 7315742763) (lf 7315742763)) (lf 3391789))) (node (node (node (lf 9739988966106397196292) (lf 3260781) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046733833) (lf 747672311309844488) (lf 7046733833) (lf 7046733833)) (node (lf 16443482325) (lf 9002677715489687502856) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 120960372670546) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 102264782405656) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 945837291984273428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861204) (lf 9002749775282748817420) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846250203)) (node (node (lf 14429642899) (lf 9298276001523035996206) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 936842187357421610) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 8707800032884510294036) (lf 7315693637) (lf 7315693637)) (lf 17249050865)) (node (node (lf 221199) (lf 123159932829786) (lf 221199) (lf 221199)) (node (lf 8781650092566125297806) (lf 945863680263340100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389533805) (lf 127554489745446) (lf 8389533805) (lf 8389533805)) (lf 3350935)))) (node (node (node (node (lf 80273610948740) (lf 3244363) (lf 80273610948740) (lf 80273610948740)) (node (lf 8191210140627507527822) (lf 123159664394326) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1080987069898670224) (lf 1004418179181199434) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943791) (lf 129753781469226) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 1062924286098661384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101255893) (lf 8117333079141820743688) (lf 15101255893) (lf 15101255893)) (node (lf 16980549845) (lf 7674755362948341383224) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1004403882979688484) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 7674728317161321299980) (lf 1826911) (lf 1826911)) (lf 141304224653533)) (node (node (lf 10805780617) (lf 9298122885732774887482) (lf 10805780617) (lf 10805780617)) (node (lf 125358554259588) (lf 14093639762) (lf 125358554259588) (lf 125358554259588)) (node (lf 7047274535) (lf 108862657576996) (lf 7047274535) (lf 7047274535)) (lf 3375377))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 10805780625) (lf 9150539936938691559502) (lf 10805780625) (lf 10805780625)) (node (lf 133605092909203) (lf 1062964968028889170) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192074449) (lf 129754318340146) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85771370446980) (lf 105562780467216) (lf 85771370446980) (lf 85771370446980)) (node (lf 12550856883) (lf 1004411577950584844) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 8560117987306438590472) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 8707908145663846449220) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046451145187332) (lf 105563585773596) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 1044940127917113380) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 7748371182666264117268) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 115457138689183988937637950)) (node (node (lf 14698373275) (lf 123158187999296) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 1004413779524010034) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 7748515306650433257508) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 126456052433063) (lf 122606552866852) (lf 126456052433063) (lf 126456052433063)) (node (lf 64327135043605) (lf 7231754255613330292744) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332403) (lf 134153572876356) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 8855391997673941401616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515669) (lf 801722103908155412) (lf 1515669) (lf 1515669)) (node (lf 9224371956933029609626) (lf 9003074032256896827400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16712016057)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (node (lf 2072763) (lf 1004418176765280294) (lf 2072763) (lf 2072763)) (node (lf 1925349) (lf 127553281785876) (lf 1925349) (lf 1925349)) (lf 2105473)) (node (node (lf 121506840682645) (lf 117661569302606) (lf 121506840682645) (lf 121506840682645)) (node (lf 43435743043599) (lf 990893079467360312) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 9003001990056021557284) (lf 16040960235) (lf 16040960235)) (lf 3277107))) (node (node (node (lf 684626317392527492) (lf 3441009) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 9127583752) (lf 1400875) (lf 1400875)) (node (lf 16443416725) (lf 6789140484234552836104) (lf 16443416725) (lf 16443416725)) (node (lf 112434676557187077582389332) (lf 127558113624156) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 720655664502898824) (lf 105563317338136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 1044916484390510612) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492372788973043740) (lf 93467883945996) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2072701)) (node (node (lf 7896026202252887867526) (lf 7822284278442500816950) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806492703664705568800) (lf 1044928579018416170) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 8560280123490093989908) (lf 6778560549) (lf 6778560549)) (lf 17249018081)) (node (node (lf 778255) (lf 138553498501216) (lf 778255) (lf 778255)) (node (lf 62128917192783) (lf 1044942872669577284) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416036) (lf 7674647266661679644710) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473729))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 1564833) (lf 119860592590926) (lf 1564833) (lf 1564833)) (node (lf 1513262256791076880) (lf 1004413780866187334) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 138554573168868) (lf 9002956955159259398182) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 128654538793098) (lf 1004410478170505224) (lf 128654538793098) (lf 128654538793098)) (node (lf 1761367) (lf 8117306057544056471560) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 134156257230956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155217544) (lf 116558433779736) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7010591510958326464662) (lf 1004393987374891044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766869) (lf 108861046964236) (lf 139103053766869) (lf 139103053766869)) (lf 14020102025499227619420)) (node (node (lf 10330428900450345598984) (lf 136351656640566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1613893) (lf 14966734898) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 6789149506826970382372) (lf 16443613413) (lf 16443613413)) (lf 9482761497348356702400))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 6509830173) (lf 138553095848026) (lf 6509830173) (lf 6509830173)) (node (lf 12470512453668972429395) (lf 1062972121162809418) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1974385) (lf 7674728333653995716650) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 1004392886252634124) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711868569) (lf 107761266884616) (lf 16711868569) (lf 16711868569)) (node (lf 7986667575) (lf 8117513249515194957880) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 8855446045267516456984) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 891802892548751396) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 8560226075896518934540) (lf 1843423) (lf 1843423)) (lf 16980549853)) (node (node (lf 3959660571) (lf 1572928) (lf 3959660571) (lf 3959660571)) (node (lf 1468229558850871302) (lf 15570108511) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15638257863) (lf 129753378816036) (lf 15638257863) (lf 15638257863)) (lf 3424531))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 15101075617) (lf 8855419056655101018196) (lf 15101075617) (lf 15101075617)) (node (lf 1089990970954113170) (lf 1062972122370768988) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9445818464107210014928) (lf 114361557975096) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5301723143) (lf 119856431841296) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376620322962) (lf 990868890211549196) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733439179) (lf 8707773004689676255240) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 8560235120479169036368) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14295408787) (lf 116558702215196) (lf 14295408787) (lf 14295408787)) (node (lf 12550824091) (lf 1099000915631702052) (lf 12550824091) (lf 12550824091)) (node (lf 17248821457) (lf 7231871355800711905300) (lf 17248821457) (lf 17248821457)) (lf 2105535)) (node (node (lf 10477894764999764770828) (lf 9150539929242110165056) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1486246157188947978) (lf 1044932977064927282) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 131957033582820) (lf 7748542328248197529636) (lf 131957033582820) (lf 131957033582820)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 2617548809) (lf 129755190755423) (lf 2617548809) (lf 2617548809)) (node (lf 16443416787) (lf 8559919828922833928200) (lf 16443416787) (lf 16443416787)) (node (lf 16443662515) (lf 129755928952906) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 85772107743256) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1351829) (lf 1004410478975811604) (lf 1351829) (lf 1351829)) (node (lf 53332555816989) (lf 6789140486433576091660) (lf 53332555816989) (lf 53332555816989)) (lf 8255135803)) (node (node (lf 5838659603) (lf 9150666010240467468316) (lf 5838659603) (lf 5838659603)) (node (lf 138551351525532) (lf 1099000915765919782) (lf 138551351525532) (lf 138551351525532)) (node (lf 133056612319460) (lf 7748461254658811691028) (lf 133056612319460) (lf 133056612319460)) (lf 8658034801)) (node (node (lf 121506572181645) (lf 123159530176596) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912858267791) (lf 1099000916973879352) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 97867675353126) (lf 16040943787) (lf 16040943787)) (lf 3506487)))) (node (node (node (node (lf 1161938600137375748) (lf 3342661) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1564827) (lf 138552290541646) (lf 1564827) (lf 1564827)) (node (lf 132506252353743) (lf 990900776048754758) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 101166478721066) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3375481) (lf 5033517067) (lf 5033517067)) (node (lf 7315218469) (lf 909832137216704520) (lf 7315218469) (lf 7315218469)) (node (lf 12618104422856248573974) (lf 91268592222216) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443662549) (lf 8560226096787239862322) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570207763) (lf 136349643374616) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 11006369828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890928797) (lf 127552744914956) (lf 123709890928797) (lf 123709890928797)) (lf 16980599029)) (node (node (lf 10268893321) (lf 1523770) (lf 10268893321) (lf 10268893321)) (node (lf 1459221260487139332) (lf 13154115652) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16443547813) (lf 93469494558756) (lf 16443547813) (lf 16443547813)) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3227987) (lf 2483200005) (lf 2483200005)) (node (lf 4362346513) (lf 136355548954736) (lf 4362346513) (lf 4362346513)) (node (lf 12470512453668972421138) (lf 990906273606893648) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 70926084153425) (lf 8707908131370195288106) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 9396019212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711950489) (lf 127552476479496) (lf 16711950489) (lf 16711950489)) (node (lf 16712130743) (lf 9003002001051137835064) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 95667980976156) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184567) (lf 1004413778584485924) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 8560280119092047478796) (lf 1843297) (lf 1843297)) (lf 1056879)) (node (node (lf 10537361547) (lf 123158187999296) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 15839518828) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 7748434241857140441124) (lf 16577781959) (lf 16577781959)) (lf 3293461))) (node (node (node (lf 2617319431) (lf 3293533) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 9150666047623862812768) (lf 1368103) (lf 1368103)) (node (lf 51132995624981) (lf 5460866824533992112136) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731804368) (lf 129754720993336) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745239183) (lf 113259361976336) (lf 11745239183) (lf 11745239183)) (node (lf 1466533) (lf 738671709124853780) (lf 1466533) (lf 1466533)) (node (lf 121510733373595) (lf 8117513223126915891208) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 9003002015344788996178) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876933) (lf 136349911810076) (lf 10268876933) (lf 10268876933)) (node (lf 16845856923) (lf 1004403883113906214) (lf 16845856923) (lf 16845856923)) (node (lf 876645) (lf 97866467393556) (lf 876645) (lf 876645)) (lf 2056383)) (node (node (lf 86322065875085) (lf 1753174) (lf 86322065875085) (lf 86322065875085)) (node (lf 128657491869899) (lf 882806688410271800) (lf 128657491869899) (lf 128657491869899)) (node (lf 1925227) (lf 8560226089090658467876) (lf 1925227) (lf 1925227)) (lf 3424553))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 7046750217) (lf 1004384089891045384) (lf 7046750217) (lf 7046750217)) (node (lf 121510330785941) (lf 6272559592575707807752) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315699) (lf 127557308317776) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 7084369463003828371480) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476094877844) (lf 1004413777510744084) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 53332555767837) (lf 8117306059743079727116) (lf 53332555767837) (lf 53332555767837)) (lf 16980598971)) (node (node (lf 12282175639) (lf 105564793733166) (lf 12282175639) (lf 12282175639)) (node (lf 516143) (lf 1004403883382341674) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 8117450179329202356244) (lf 7047258181) (lf 7047258181)) (lf 8657969217)) (node (node (lf 270351) (lf 119861129461846) (lf 270351) (lf 270351)) (node (lf 131405532717199) (lf 1004413780731969604) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 111061815083046) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 1826967) (lf 136353669906516) (lf 1826967) (lf 1826967)) (node (lf 131956429430990) (lf 1099000917913403462) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194319) (lf 114360618450986) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 164933992218636) (lf 1004418174752014344) (lf 164933992218636) (lf 164933992218636)) (node (lf 16577650887) (lf 8707610875103090622472) (lf 16577650887) (lf 16577650887)) (node (lf 16712114389) (lf 8117450199120411656248) (lf 16712114389) (lf 16712114389))) (node (node (lf 82814444134824463330082835) (lf 119856968712216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 1004400584444756004) (lf 66524816023607) (lf 66524816023607)) (node (lf 9298167940976811344028) (lf 7674674273965792755724) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224719085)) (node (node (lf 101715094446217) (lf 117660227125306) (lf 101715094446217) (lf 101715094446217)) (node (lf 14228693124) (lf 13556768842) (lf 14228693124) (lf 14228693124)) (node (lf 7449944167) (lf 97867541135396) (lf 7449944167) (lf 7449944167)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 10805813393) (lf 8043735292514105196622) (lf 10805813393) (lf 10805813393)) (node (lf 133605361361107) (lf 990907373118521426) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323209296) (lf 115460666966066) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 702640716170477700) (lf 85771570872336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1378164162030911539) (lf 882782499154460684) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 136353804877976) (lf 8117369107938839773192) (lf 136353804877976) (lf 136353804877976)) (node (lf 16577781943) (lf 8560235113882099269700) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187346) (lf 9297978754052024352796) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16711622809) (lf 1004418176631062564) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695248) (lf 90169885884436) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 974959)) (node (node (lf 14698111123) (lf 113262583201856) (lf 14698111123) (lf 14698111123)) (node (lf 126457663250566) (lf 1004403883919212594) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584161895) (lf 8560118002699601379364) (lf 7584161895) (lf 7584161895)) (lf 3522841))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 105012488036360) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045637) (lf 76974940848136) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679251) (lf 120959433146436) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 136349106503696) (lf 11745222791) (lf 11745222791)) (node (lf 16443138213) (lf 12819005460) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956933029675210) (lf 8707854069482969071624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16712114361)) (node (node (lf 14295474325) (lf 119857237147676) (lf 14295474325) (lf 14295474325)) (node (lf 9224227823600260169882) (lf 1004413778718703654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 114359142055956) (lf 942187) (lf 942187)) (lf 1958111)) (node (node (lf 14832345243) (lf 2031736) (lf 14832345243) (lf 14832345243)) (node (lf 1053962173398212746) (lf 1004413779926663224) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7449960523) (lf 9002956954059747770404) (lf 7449960523) (lf 7449960523)) (lf 3457325))) (node (node (node (lf 84122371432583) (lf 3211631) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046897673) (lf 1004393985495842824) (lf 7046897673) (lf 7046897673)) (node (lf 14832803989) (lf 6125057697579801018376) (lf 14832803989) (lf 14832803989)) (node (lf 68727597867123) (lf 127557442535506) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114908697043081) (lf 8264979098121896673304) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 1004418175557320724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839366271999406669852) (lf 91268860657676) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16846250171)) (node (node (lf 12282159239) (lf 102266795671606) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 945849386612178986) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 8117513229723985657876) (lf 7315693605) (lf 7315693605)) (lf 17249050849)) (node (node (lf 778267) (lf 136354072559706) (lf 778267) (lf 778267)) (node (lf 8781650092566125265038) (lf 1004418178778546244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 129753513033766) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (node (lf 1080987069898670224) (lf 990902975072010314) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911055) (lf 134151828045866) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 1099000913752653832) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868629) (lf 8707628889501600137224) (lf 16711868629) (lf 16711868629)) (node (lf 9298276040563618513108) (lf 7748569360841078079544) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161191059) (lf 138548666662936) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 882810541331480612) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 7748515293456293724172) (lf 794719) (lf 794719)) (lf 17249050861)) (node (node (lf 12416458905) (lf 9150566947541339553850) (lf 12416458905) (lf 12416458905)) (node (lf 1630279) (lf 14966997074) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 111061680865316) (lf 6912794663) (lf 6912794663)) (lf 3408145))) (node (node (node (lf 11074117765) (lf 3539287) (lf 11074117765) (lf 11074117765)) (node (lf 12953329817) (lf 8265105228598277226574) (lf 12953329817) (lf 12953329817)) (node (lf 1089990970954121427) (lf 1062972121699680338) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 141303419347177) (lf 134152364916786) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85771571798148) (lf 105562780467216) (lf 85771571798148) (lf 85771571798148)) (node (lf 12282388627) (lf 909804096918732812) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 8707691939896383438856) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393833) (lf 9003056050843736145988) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86321931657363) (lf 8265006121918684200988) (lf 86321931657363) (lf 86321931657363)) (node (lf 11584834533905444192282) (lf 1044925280483532836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12987084341976450596896) (lf 8117306064141126238228) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2105595)) (node (node (lf 8043618171440365453450) (lf 131954281152576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979639883) (lf 936846585403932722) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 8117450188125295378468) (lf 136905372803303) (lf 136905372803303)) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 126455515504774) (lf 1826879) (lf 126455515504774) (lf 126455515504774)) (node (lf 12544200348022960848916) (lf 7453115184498247565320) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7718199347) (lf 114362497499206) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 9150539902853831098384) (lf 1187857) (lf 1187857)) (node (lf 2007225) (lf 1004400583371014164) (lf 2007225) (lf 2007225)) (node (lf 9224371956382669815962) (lf 6051198665889813790732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445854497302812360888)) (node (node (lf 1677910035) (lf 7896134290838605381660) (lf 1677910035) (lf 1677910035)) (node (lf 16980074653) (lf 990883183862710310) (lf 16980074653) (lf 16980074653)) (node (lf 1990885) (lf 129752305074196) (lf 1990885) (lf 1990885)) (lf 8658067577)) (node (node (lf 10805813389) (lf 123159127523406) (lf 10805813389) (lf 10805813389)) (node (lf 114912858300615) (lf 1044940129259290680) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846266603) (lf 8707908128071660404772) (lf 16846266603) (lf 16846266603)) (lf 3309875))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959808043) (lf 14966390792) (lf 3959808043) (lf 3959808043)) (node (lf 134705007206597) (lf 7305649318299359805448) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936103172250681428) (lf 129757136912476) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7674566190327676371080) (lf 8265006119719660945432) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669463) (lf 1062930883168428052) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839492374438441811996) (lf 6789167508031340363788) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68727732084845)) (node (node (lf 1253401) (lf 9150449851752004452406) (lf 1253401) (lf 1253401)) (node (lf 1441222253865320480) (lf 1062942977796333610) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906709733) (lf 9003001981259928535060) (lf 15906709733) (lf 15906709733)) (lf 17249018049)) (node (node (lf 86441664369572614215221262) (lf 136355548954736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 53331750412305) (lf 1062957271447494724) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 8560090982201348735014) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506497))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 1826977) (lf 123159127523406) (lf 1826977) (lf 1826977)) (node (lf 1513271052884099088) (lf 936857580520210502) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1957999) (lf 8560280133385698639910) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 128655344099466) (lf 891817738707189768) (lf 128655344099466) (lf 128655344099466)) (node (lf 12618104422856248672326) (lf 8560027915313891016712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114419) (lf 7748461271151486107698) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 860280998322323492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733455517) (lf 111060070252556) (lf 121510733455517) (lf 121510733455517)) (lf 14020102025499227553884)) (node (node (lf 84122774184073) (lf 9150539923744552026166) (lf 84122774184073) (lf 84122774184073)) (node (lf 178127595274309) (lf 12819300408) (lf 178127595274309) (lf 178127595274309)) (node (lf 15906676933) (lf 8117315080136474017828) (lf 15906676933) (lf 15906676933)) (lf 3162371))) (node (node (node (lf 1409392645) (lf 3260753) (lf 1409392645) (lf 1409392645)) (node (lf 2214797329) (lf 131956428636256) (lf 2214797329) (lf 2214797329)) (node (lf 12470404365078758055954) (lf 1099000918181838922) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 62129856946281) (lf 8117504234619358806058) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140957195) (lf 3408255) (lf 1140957195) (lf 1140957195)) (node (lf 1071961176664260774) (lf 747674510333100044) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711950549) (lf 114358336749576) (lf 16711950549) (lf 16711950549)) (node (lf 16712130803) (lf 8707809059874974351416) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 9298167903037351002136) (lf 14161436819) (lf 14161436819)) (node (lf 12416639129) (lf 1004411579561197604) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 8117513225325939146764) (lf 1827035) (lf 1827035)) (lf 16980484317)) (node (node (lf 6107144219) (lf 113262583201856) (lf 6107144219) (lf 6107144219)) (node (lf 1468229559387742214) (lf 15571083368) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15638257831) (lf 134151425392676) (lf 15638257831) (lf 15638257831)) (lf 3490067))) (node (node (node (lf 7231862348606289805445) (lf 3178845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671490523280) (lf 8855446078252865290324) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1744981) (lf 1099000919389798492) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 115461069619256) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301985295) (lf 123154966773776) (lf 5301985295) (lf 5301985295)) (node (lf 1515699) (lf 1044912086343999500) (lf 1515699) (lf 1515699)) (node (lf 138003542139091) (lf 9002920909869565952008) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259417144) (lf 8560280156475442823248) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86321931657349) (lf 119857237147676) (lf 86321931657349) (lf 86321931657349)) (node (lf 16845856947) (lf 12819152934) (lf 16845856947) (lf 16845856947)) (node (lf 15101206689) (lf 7748380189865518874644) (lf 15101206689) (lf 15101206689)) (lf 2056439)) (node (node (lf 85837127537679366701088780) (lf 9298239982621621616704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175328519692063694858) (lf 1062947375842844722) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136355080093924) (lf 8117477209723059650596) (lf 136355080093924) (lf 136355080093924)) (lf 3522847))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (node (lf 7046750245) (lf 860264503768612872) (lf 7046750245) (lf 7046750245)) (node (lf 14295916693) (lf 8707493781512778776584) (lf 14295916693) (lf 14295916693)) (node (lf 16577880275) (lf 134153975529546) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728588) (lf 8264843990133075312664) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 2007205) (lf 891794096455729172) (lf 2007205) (lf 2007205)) (node (lf 51133398294557) (lf 7453223273088327909388) (lf 51133398294557) (lf 51133398294557)) (lf 16980599027)) (node (node (lf 5838921751) (lf 9298239962830412316700) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 12819185706) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 8117396136133673811988) (lf 1876069) (lf 1876069)) (lf 8658034785)) (node (node (lf 14832345237) (lf 131955623329876) (lf 14832345237) (lf 14832345237)) (node (lf 131405666967695) (lf 891820484734795844) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250187) (lf 101166210285606) (lf 16846250187) (lf 16846250187)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 1826971) (lf 117661971955796) (lf 1826971) (lf 1826971)) (node (lf 123709085573265) (lf 1044943972181205062) (lf 123709085573265) (lf 123709085573265)) (node (lf 110620845065368920025317422) (lf 107763548586026) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 80396297311661228071944203) (lf 3424633) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7315218445) (lf 909801897895477256) (lf 7315218445) (lf 7315218445)) (node (lf 14430134471) (lf 6789149491433807593480) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028053) (lf 8560235103986494619698) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570224147) (lf 138548666662936) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 12819136548) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 129751768203276) (lf 139103322218653) (lf 139103322218653)) (lf 139105067180253)) (node (node (lf 12416393367) (lf 116560715481146) (lf 12416393367) (lf 12416393367)) (node (lf 1459221260487139332) (lf 14966882372) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15369543845) (lf 6789167521225479897124) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3277139) (lf 4630683653) (lf 4630683653)) (node (lf 6509830161) (lf 138554572243056) (lf 6509830161) (lf 6509830161)) (node (lf 120410953392339) (lf 1044949469739343952) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184976) (lf 101167015591986) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86321394720907) (lf 83572547584016) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 14966423564) (lf 1466419) (lf 1466419)) (node (lf 136354475983060) (lf 129751499767816) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577880279) (lf 8707908139066776682552) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496389) (lf 9297942725255005323292) (lf 15944596496389) (lf 15944596496389)) (node (lf 136901614297241) (lf 936838888822538276) (lf 136901614297241) (lf 136901614297241)) (node (lf 70925010313297) (lf 9003001976861882023948) (lf 70925010313297) (lf 70925010313297)) (lf 1056863)) (node (node (lf 12550643867) (lf 131954281152576) (lf 12550643867) (lf 12550643867)) (node (lf 127007486173319) (lf 16376127604) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 8117369123332002562084) (lf 16577781927) (lf 16577781927)) (lf 3326229))) (node (node (node (lf 4764803079) (lf 3342685) (lf 4764803079) (lf 4764803079)) (node (lf 3691372583) (lf 9298240000213807661152) (lf 3691372583) (lf 3691372583)) (node (lf 64327135158341) (lf 6051162634893771505672) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011597586640) (lf 134152767569976) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13892722831) (lf 116557896908816) (lf 13892722831) (lf 13892722831)) (node (lf 1466517) (lf 1004392886789505044) (lf 1466517) (lf 1466517)) (node (lf 138003407855819) (lf 8707809033486695284744) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130745) (lf 8707908153360427843666) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295441557) (lf 138548935098396) (lf 14295441557) (lf 14295441557)) (node (lf 102816351084699) (lf 882796792805621798) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 101165002326036) (lf 942181) (lf 942181)) (lf 2023663)) (node (node (lf 10537361557) (lf 1785946) (lf 10537361557) (lf 10537361557)) (node (lf 119860593516682) (lf 1004410481391730744) (lf 119860593516682) (lf 119860593516682)) (node (lf 7449976939) (lf 8117513238520078680100) (lf 7449976939) (lf 7449976939)) (lf 3457321))) (node (node (node (lf 1140924423) (lf 3178861) (lf 1140924423) (lf 1140924423)) (node (lf 3825508361) (lf 738665112055087112) (lf 3825508361) (lf 3825508361)) (node (lf 117112149942421) (lf 81372987424776) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 129756331606096) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059469) (lf 100065759117336) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 936830092729516052) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 8560027917512914272268) (lf 68725987057693) (lf 68725987057693)) (lf 16846315739)) (node (node (lf 14429659287) (lf 1425454) (lf 14429659287) (lf 14429659287)) (node (lf 1581247) (lf 1004410480452206634) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 8560172037099036901396) (lf 7047258149) (lf 7047258149)) (lf 8657838145)) (node (node (lf 778273) (lf 123159664394326) (lf 778273) (lf 778273)) (node (lf 8781650092566125297862) (lf 936856481008582724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 114360350015526) (lf 1941613) (lf 1941613)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 1564815) (lf 138552693194836) (lf 1564815) (lf 1564815)) (node (lf 123159329751184) (lf 936859779543466058) (lf 123159329751184) (lf 123159329751184)) (node (lf 16175194287) (lf 120957688315946) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 990866691188293640) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430036119) (lf 93467615510536) (lf 14430036119) (lf 14430036119)) (node (lf 139104664461525) (lf 8707746009480191049784) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 860288694903832612) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232520860) (lf 8560117989505461846028) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224719069)) (node (node (lf 10268876937) (lf 136351925076026) (lf 10268876937) (lf 10268876937)) (node (lf 15302434948) (lf 14966931530) (lf 15302434948) (lf 15302434948)) (node (lf 7986815079) (lf 101166076067876) (lf 7986815079) (lf 7986815079)) (lf 3440907))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 12953329821) (lf 8265096221399022469198) (lf 12953329821) (lf 12953329821)) (node (lf 120410819158163) (lf 1004423677276291154) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 120958225186866) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79174300680324) (lf 102264245534736) (lf 79174300680324) (lf 79174300680324)) (node (lf 1378164161762451474) (lf 1004410478438940684) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 136354475983000) (lf 9002812823478508863496) (lf 136354475983000) (lf 136354475983000)) (node (lf 16577650871) (lf 9002956971651933814852) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 102265050841116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184537) (lf 990882084351082532) (lf 136902151184537) (lf 136902151184537)) (node (lf 12986944728738600452128) (lf 7231862348601457147924) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 974943)) (node (node (lf 12550627467) (lf 116561118134336) (lf 12550627467) (lf 12550627467)) (node (lf 126458200121478) (lf 882803389875388466) (lf 126458200121478) (lf 126458200121478)) (node (lf 8121032807) (lf 8707691955289546227748) (lf 8121032807) (lf 8121032807)) (lf 3375389))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 122605479125012) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995510293) (lf 6567671468958578475016) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679219) (lf 127556503011396) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 7822347307946563190800) (lf 13892706439) (lf 13892706439)) (node (lf 16443138197) (lf 9932890132) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 9003001974662858768392) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249018089)) (node (node (lf 14295408773) (lf 123155772080156) (lf 14295408773) (lf 14295408773)) (node (lf 1581243) (lf 936839988334166054) (lf 1581243) (lf 1581243)) (node (lf 1594336947366314084) (lf 115458653700116) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1958079)) (node (node (lf 88521223348365) (lf 2064508) (lf 88521223348365) (lf 88521223348365)) (node (lf 1695823) (lf 936849883938816056) (lf 1695823) (lf 1695823)) (node (lf 8255266891) (lf 8560280132286187012132) (lf 8255266891) (lf 8255266891)) (lf 3359023))) (node (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (node (lf 1333122668064718884) (lf 860280996443275272) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 16443416773) (lf 6272631650169745866760) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867109) (lf 129756465823826) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114909770817677) (lf 8855274908481676066840) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957927) (lf 990873288258060308) (lf 101717107957927) (lf 101717107957927)) (node (lf 105181121531399715726983196) (lf 6789149493632830849036) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 16846119099)) (node (node (lf 14429642887) (lf 105565330604086) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 1004418177033715754) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 8560235087493820203028) (lf 7852564549) (lf 7852564549)) (lf 17249050817)) (node (node (lf 188431) (lf 131956428636256) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 990899676537126980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 134151559610406) (lf 139104396091627) (lf 139104396091627)) (lf 3408193)))) (node (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 2214830105) (lf 138552827412566) (lf 2214830105) (lf 2214830105)) (node (lf 131956429430928) (lf 1004423676739420234) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040911023) (lf 7231952432688632627242) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 666609717040283660) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150809) (lf 9002776794681489833992) (lf 14430150809) (lf 14430150809)) (node (lf 2023543) (lf 8117504242315940200504) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 7822347312344609701912) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 882795693293994020) (lf 8120705081) (lf 8120705081)) (node (lf 778331) (lf 9002893890470824935436) (lf 778331) (lf 778331)) (lf 17249050845)) (node (node (lf 12416393353) (lf 8855446063959214129210) (lf 12416393353) (lf 12416393353)) (node (lf 47834057990151) (lf 14764728412) (lf 47834057990151) (lf 47834057990151)) (node (lf 108203214782563847118569510) (lf 114360215797796) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3440913))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 15100813465) (lf 8265123242996786741326) (lf 15100813465) (lf 15100813465)) (node (lf 981902380739747986) (lf 1099000918718709842) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507057856721) (lf 107764488110136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 7822284257551779889168) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 936825694683004940) (lf 16308953267) (lf 16308953267)) (node (lf 67626206978123) (lf 7748515291257270468616) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621122665) (lf 9003074065242245660740) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876947) (lf 9298023790048298139676) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957909018) (lf 1062954526426628132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305041) (lf 8707601874500905631764) (lf 15101305041) (lf 15101305041)) (lf 2105591)) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (node (lf 1486246157188972619) (lf 1004417078058942514) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136905372803301) (lf 8560172045895129923620) (lf 136905372803301) (lf 136905372803301)) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 126456052375686) (lf 107764958093380) (lf 126456052375686) (lf 126456052375686)) (node (lf 12544308438262509879316) (lf 7674476113383164837896) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896691) (lf 129755660517446) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082815497) (lf 9150593946049359642640) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416491669) (lf 828743701672427540) (lf 12416491669) (lf 12416491669)) (node (lf 1810525) (lf 81373255860236) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 1677910023) (lf 8043735265026314502172) (lf 1677910023) (lf 1677910023)) (node (lf 1581213) (lf 1044926379995160614) (lf 1581213) (lf 1581213)) (node (lf 1925351) (lf 134150351650836) (lf 1925351) (lf 1925351)) (lf 8658067569)) (node (node (lf 121506840682637) (lf 136353267253326) (lf 121506840682637) (lf 121506840682637)) (node (lf 131405666967755) (lf 1044936275599810616) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726091) (lf 9003056033251550101540) (lf 15906726091) (lf 15906726091)) (lf 3326259))) (node (node (node (lf 83572078723204) (lf 3482023) (lf 83572078723204) (lf 83572078723204)) (node (lf 102816082649227) (lf 828737104602660872) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330671253) (lf 7453223270889304653832) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724918087124272316500) (lf 134155183489116) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936828446616682632) (lf 9150449835259330035736) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 100617327796375) (lf 1062972117538930708) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890978005) (lf 97865930522636) (lf 123709890978005) (lf 123709890978005)) (lf 70926889558125)) (node (node (lf 13745439023113) (lf 1490998) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526433) (lf 1062972119015325738) (lf 12953526433) (lf 12953526433)) (node (lf 16443580645) (lf 9003056024455457079316) (lf 16443580645) (lf 16443580645)) (lf 17248952545)) (node (node (lf 1319067) (lf 138555109113976) (lf 1319067) (lf 1319067)) (node (lf 62127843434513) (lf 1062972120760156228) (lf 62127843434513) (lf 62127843434513)) (node (lf 131957302051044) (lf 8560118003799113007142) (lf 131957302051044) (lf 131957302051044)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p32731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14e229ac51d0a6914de28e85369feb149c7fa4d478462351a78cc5271e310e0e12283829ef316c47bc4ed58ede3b52811c2411f253e063378f80a043017c79d4f598a4e3d62446c3751119407e01f83969deb160477a4eef8a123bba77cc0431df10a9e1ba82a6855b0dd415643f78a560fda26ac52709a90fc629583f087df14ac1f743f58a560fd2183c373060d0c2e1b9830a861b0dcc186435586e20d5224cc52909310c161b9830486130dcc18444dd8a4e137226cc52709b1135e29384d689b7149c26d45498a4a1522700c32f1c0140762c48f749e630dcc798501b807e3bda240c0430901406630b864ca02f040c80ac06104b91ee628e853910aa227c3dc8369034a1f040e580bf014a03ea809c1832023215c3d8c8910f610aa612c825f0b560aa2807c4eb1f9d4036017838ca017380c09c5009821a38123e6c8910f9920ee42e883a8fc722443f1500780c2086a802c6170c8d400e0388ca2a00308ec0814fff8cfe3ff61c6880b111135260858e049a8b35146a44ffb8f5a22227fcc0611f6e09721cdc58707353fde2fb85f90ac93fd60dc8f1885471d64151821a877301a42d883b89f6f0354068801a9c030dcc356816d0611351e28e876f0a7125e64bc831d1f6d25e64bc88f89a8b35146a3845b1c013516229844f1a893fce2768fce9fe30dd4066888c9fdf00dc7e08fed8ab2092a7f5c5a71efa003c12f4eb388a63aca75ac45b08a63ad27f4c1b91fcf032410d4fe58afa171a3dfc8010f7d3f3e1188fce884706a4372842309813f8e11d81a08a7b147429e4fe180720e627efc5290a4a12ba7eec5a70b8d3f6e30986110ac9223e448888e91db0c8c18c831f11d93f662d385c2999b163c6664fd38fb2200a75ccd7d1d7211447664e05805e04dc701cf99071925f63378fd291e325f44784d499a9238142288e029faf2c0461f845118013f5672d8d5f08a239e27e9c12708813f46486807111913f3e28e876f0a723d541be4fcd8bd615927e5c1ff041206824bec31d062e25f27e4c207042a068247fc045073523c6478831111fd3f1e08e84429f8b3ef47e04fc38a5214942594fc180ba097a7dfc5270a5210f27dec5af0b561d627ddc23303413ee608e84409e9f1dcc7a74fb791de0c4447c4fb5861605b40ba807e9f6716941da4fb18b4e096a7d7c5eb01420a1a155c37505553eb61538fab8c3e186c2b24fa9918202ac4a043838f060e0a7d3c56d07193e9665180e11a01288e5118a2f09c6289a7d1c02b1f4315cc1c7480b90a2202a3d6c8510f593e7e191867e9f3b070c7cdcf271e923e6640687af8fe61eba666c045049533066668cd7089e33027cbc55f0ac21be27cac55b0aba1be2775c5b11dd53e4e06681009f23182c2f986329f1f1d8c1bd4f8d8ae60e2a7c5c7d90f513e267b487710eb13e1e1218f648fb3225c3ec41058be628aa07fc105040603fa7c2c0cf01f93afe7c285790aea3afa7c2cdc10ae2370a7c1cd9904ca37a27c0c12708890bce1b582f29eff00941c580730f2b1e544024f7d8b06092a76ac3671da93dee012838a9ef30bdc7754f778b063dd601e824a9ee7025c1e74f718a5205dc00d81ab04351f5e45287d69edf34d41328d429edb21547b5c89f0f713da637486e78dce15927b3c2411ecb033408140bd9b3e37bc1328ca6817302e400880bc9ec7025c1e84f6186de1df419683829ebf0dbc1c14f5d834e130a1f9c52b01b20fca7adc09707a53d66377843509b13d5e2be85df0bfd3d563fe885b90ba216a7a9c03b1e16006a7a8c3710dea3d3e30887589e9b149c1b886f70eb13d2e066824101f53d2622d810b027125e618b89789e8f167402b83a68f2b22643ca4f4581ea01f27a1c6170c953d063b987289e7f1e244014f3d8e4e180279dc55907693ce638084590d013cde05981cd03ae086a79ac34904353cce4038871911621c23c7c78f110e1a02798c6b702f20c2240bc817112e200a797c011072d3cb600a8011012203d4795c07b1e5306440c3821a9e4f15dc017845b071d3c9631e86370eb13c8e229810d02711f0611281fd0a721f0445288529e431954086842a8f5721dc3d54f1f82c61a840c286c71e3b1ecc42e88929e371854325488d8c2e0aaa3f0c36b02c21a8c17a86c70fc222944464f198dd61362041c09501650206041800f01013c5e2e08f158d961b5c3ac4f138b4e3c4617c864f80ca097a324c6490e82193a787c5eb01420f42786c0051e053c2e08c811704353c263ec889711090fce31083f29e0f0dd41544f058a5618841fb4f038cae0ada780c16d064e068277fc52b07e5203e44b88168f131e244074efd9022206277dc16f043520be3c7882e90db16641d2478b8f1621b23edc78f0fb520463c588109df311e41ca44818b16120277bc581072d12062408398854b0dd41524ef588f20e623e4c8970f911e8642c860590fe1e820bbc17302ee006a300c6050ab61802779c17502e2006a778c16b02d2006a777c6eb03621362776c64b0afa1932775c06904bd0df61b3837c9dd302ac0714ee799f60a4470d4ee599c636941478d8c9dc70a446884ee1835a06c41e94edf88aa11247544edd93a6274420088c09db71d143a18ed980c2019410d4ed7807e0e6a66eced71db2007c0118cdc9db33b5c635802918993b5e0108027005a313a76ac23106f5) (ReplayFast.packedGroup 6 0x16e474050118be624624cbca2d132e246c51885f30dc608ac7f44a519e96090406688df14a20d5c7d74a51a0463d2c0668a4d0e820aac02e87830f021df43a1824111be0dbc2578415097205bc1fb833100ee086c7758f31013a0af400d4a4d848203347a588df1ebe0d5c1988325149a0aac02e8fc10abe0a1c008807e949b033414f90891343004400a807e92c71d9c115901091bf3c1c15287410c3e3d7c1928fc09137237c1b08a5106ae2684371835f12c6069413d80950682438c3f48a4d113617cc3af90c70e0d438e3c08357050e157c2ad85e121c5237e1b790e711be090406690ed9e0e0a943a08f5f06be0c94875c2a921d3003c00a80baa1cf0d7c06e80b8a1cb0cc40d050e38b8e4012870c371035e086a86fc5030a9143762548398a1530a1430c90a8a1b7188406c83f4a0eb0a2c587505184fa41d20d4c27d0dca06a482890d986821fac3fb50d78bc20a1282bc60b04fa0a4c3e887d50fae1fec14c81ed20ad43561428099012a040285ac23120a11cb613e82930fa21f543eb87fb05321cb41be45cba16a072a2e4c5c90ab2172a073c53b0f42039a869c3b707ed434606a82550555433e01980b2a17f188485f50cd8bd20a1a865c1850f661f92864d0b50391431e51484ef12b1431601a807aa18711142414fe98ec23fa2860cfb7055542fe06c82aa83ef07dc07450bd87e63ebc81647978f2e061285dc1b5043542e63c18548a16f136c1058efea16b1ef43f747978f621e5a3dfc56d07151e46026859b0f211c163df8704a05b036481650b38472424a858c0351f22006a7dacfb5204942be1058102a15b00e41ca50ab8f621fe41bd50a98bd63bfa853c3f901fd41261189048a14b032408050a39072215a0e3c131038d3dc61be81cb0f7a1ff2287c7750a1d0b0e12a82c30035057e0588f7082bb057c0ae82b70f1b1f6c3c650a1835606b400d509f8952020284ec5831fb9426e35787588cd319a43ac50998c1a0a6284bc05f00f514ee27787610a7542560d286e30681424e3bf8548a11f17841414efb8a523bea3b1c763211d42463c0864ca11f0df4383886b0fed42360a3813d003514d642d8534a02314f48088184a11700fc1ca5089854a0aac30d8286a10f072c7b588550a6d421610881a0a1070dec81b8184a1033bcc185507f8dee1372352c6a502ce123283ec23b01f541ee0b68308a0f300ec05a50778196040a450c60b20ba220c31947bf8f7e228283ac1a920e71b941a0507182da0c2a837c05d04b941b61468de29fd33fa429d506b8b4e0972834c5870725419e0cf8080a0cb058c0c2450f8472143c2a450638362136a830c5b1076d40e610580fc8987069c27486e1098540d6119814b03d5226681c863290f31b8c44c860b04fa21e43eb87e9206a0a6282fc13103911ed63da8844a0bb088c82b505ba0a241663fe885b0a79415e3b6837ca0ab1e8c3fe5053819a3c1a828c76f06f9413e0e18d5aa09b3db40e5504b819a40ba824c76f06fa3d5429d50478afe171a822c8750c69410e0d281caa08300cc81fc097017540f637584daa0770df4441c7ff110540e6818853ca06f1ecc3fe503583e60d02819cf9100f940c642d8880a05f185c783502d8c423c1a14dc60d053540ae2d285c6a05316041c95027905e20227f4c7071f6b21ac42a4fad84da368a7d3c36f0705351e3fe885b1a8d1e9e40587a69f3b08dc7af4f9180b2016c10d47918f221e9a7c7c57d0b853d7611e8f5e9e9f07f443242958fa60a527a4c61507e901e600a80789e8b15dc7ff4f398c2a191279bcd990aee369a796c4ef20493ba62278d5091e331ac2298c8a91db3154657828f192d22b66868e81051e3862455c617054d22a63f8885e914f1fa419f47b9844a1ee2151c3750545229601d8f368f8314743e048a386e63ed244fc3751f5922760498f2c8a731d9c29c48998ebe3e4244bc5711e711f8618d87e091230884774488b8a4e3fa2211c51f0845221e0128fa690ff1ba47a7487d91da23c243bc3671f1d21760178f9c90a31e0432548438a3e3d72400c02f1e910db60198f4485330db414c453b8a3a14ea17ac36b05e90a6e1b6829a86f70d9c1bd437986ce0de2261c51f09851e9640087a48fff20043ff47f190021fc23f3c8010fcd1ed640087b483fb21740fe411590ba045241ac85d10691ef642e87bc8fe7217442147a390ba1e8a3d9c85d0f6500363f9800c8f331fcc3cc47df8fe61f7a3c8c8510f212136428884c90eb21fc43e47d590fe1f523e7c87f0f9d1f1e44887c68f2722443c94839912220e2435c89f113920ce44f88328fd7227c3f547d3913e1f4a430c8a510c120fe452883e8fd322943f4486990ee221a425c877109521264458848904b222c412481b9116206a307c8990c1d208e44c88228f87225c3e14787912e1e1a414c89710511cee456873a90cf229c39d486591561cea431c8a90e752186451873a8c1f21d4307459f90d6167a3e3c8670b3d1f16434859e8aaf218c2ab47c390c2155a3d3c8650aad07f63e281fc8f4b1f1c0fe47978f8607f208ac7a702291e4e3d28114811f1e5c047400d8f2600323c8c79100191e363c6800c8f0f1e1c006447f808611fc1cc433d86d20cf219fc369067d0d061b483408983147c26044878a42121a245c521091512262908488891b148424650258a3a)) (q (ReplayFast.packedGroup 6 0xdd412c825b1252012400a855f150e2a341e883d710d90ace1dd874d06e21d5c1b983750566157c2f68261002a0a02159c37106ea0a341418b66856344741b8837306ea09cc12c825b163a2c8c59f8049002a157c2c9802505122c1c1588b2907a20f5c436878910063dea158c5d306e20dcc046838b10061f0c3c382b3056225d2894c5eb01420a22890cb4722420dd41b9855904b5449e2ec83c2a24b004c1cc51238abe0f42890cb47072e0dcc1ba800f04b1447e3a6820d08c611c426c511d86e60dd488dc5b100d2098288cc55f002a098288bc5df1eb5445603d9113802a02d223fc58108fd44461ee8f0e874316641d0510f898a3d6a886c48f2217017c1db51098b160e4a883c53f09614416238839aa203198c34e50ff8eba1f8287ec37106e643ee093866f058943de2ef85faa1db160449950e58b023b5a77ac0431de9438e1b883751ecd4346022858f073142e61b88375211d1f7632b810b21720adc3ee87d90f5a221409b83210cfd42e618a83132021415632b810b20aa0adc3ee87d90f5a22147cfcf9f026d415618b8319202304dc7fd867e9ecf025414043a78b32013c1d34a4d8b163f82511c48f1f71268e24789658b4a0eda4b0c65d022610a249ac58b08ee3f82499c039072d24c632b867e925716047f0492986e60dd4493c05d04b11cee2088f488cdb1ffc39d443b88761262334c66d0cd11c1e371870691ef162c80f48f58efe090c209854891d31cfc3a7864691cb1e541c4489b83761bdc26c47d18192032c00d41ab835a06ac3d9c07700ea006a29ad05506f50e0e0d286e3067d091612290b882b709041b780cd0a6a056c87641c589de072a0adc1c502b609044cd893106c204140668535012a44041b787d0838b09044cd8931019a14d404a9101038a0cc47af873f06ae0a1c2af855b0bc2288c7ba8fd921c507160668535012a44040e287b302b609044cd8931019a14d404a910106de3d7c1c1873f06ae226c143855f0ab6288c7ba8fd912c107160ad80cd0a6a0254880836106de071449387d187061ece1af8357064a43f20e2c15b04f614d4052836f038a0c941c1835f06ae0a4c47388f5149a1f420e2c0cd0a6a02548808357050e0d7c04a90fa82b709040e283311336056c1b087b311ca17cc48e48e5838a0cc4120899b1262056c1b0901112511ece47281bf038a0c94120899b1262033429a809522020d843d948e5838a0cc4120899b02b60d7c47241c5a1ca14d404a8241019a44047af873f06ae0a1c2af8a231ece0fe44cd89310ab63f647ba835f0e861d6c0ad829f04f602941b087b911d2268c00790d11db643dc0d1812b11ee08940e28f6d0a7923de47b85f312d20c6449a48f792ca0c6449948e9925617cc47b88e8925724ac49485b9195a43e61378da291ef089429d85f310a6293447b50e58a6a025412080cd22023d7c39f8357050e157c511899b1262156c7ec8f750bc2438e4cc87b8945b15ec1c649a386de3d4c4d1825e944700cc02e91031f81268e0b690e493370ccc3be8f5e82b724c44cd80cd0a6a0254880815b06ae0a1c2af855b0bc23dd47ec8e4d1b4a3a0419282731f8232ba3d9c0bb0c02003c019803d1b4a097c65782730b4e3a020adc9310f66056c2f98a2c93371ecc0ad822b0482033429a8095220209ec052830f1ebe1df43c0835f06ae0a1c2ad85e11eea3f644cc85f312ca268c27785cba12a06942e549999b4a09c474047b38482033429a809522020a7c35d835f12621ecc7af873f06ae0a1c2af855b1eea3f6487c90d1220600cc4b0c3230f73328c72582731b2d1ece1af815b0ec208ac0668535012a4404126827b061e0c943d983570f7124c629a809521c51ece115816114521f9442d87b30a7a06141fc806d1ecd1cd642b8859111e21d439a86c68f7324c43b084ef204a214c3f4909512e91cd639a862e82b71ee41af815a8f7314d404a836104821d6c3b587671ebe0ccc8718a5282b708ac2968241019a14d404a9101053e09ec1b0836f21fe3d8419290d11ebe1cfc39e87430f020d5c7d782870ab63dd47ec8f53220600cc7b383f913320c2479882ed02b60824339853d10ae223c518899b12c21ee426f84db1445258688289609337266c882c32314a1266611582af05fe086c0d1853d10a61fa419e8998a2073bcc00d82bd061144061ab9088a1ff14d404a80cd06ae422487ec28721f7157c87cc25f001e02ea7a9c0951ea543de77890e4a1eb0fec4a5504d844a069c272904d204923ce18d88f2949b1fa484a4a298636058435182f48a6b0d84526877d0f021e0c29a8a28a1e734341488da2a18f34041488d96945328a430085c9020a431c4fb4105820a289a878c179093143be6d38ee31d09294635086c491e705844b148df824a048410d45359e9603345268741055601743c187810efa1cf43ad824111be408c1b08a5106be0d5c1c08faf0a6a10541fb85b1093e0eda29acfaf0b920334155805d04f60fe4879825711e643bc26f90f10a6a1fba878c3f90b9223cc20a83f7076e10bc79884dd055e068c19e898ca1df13544cbc42f096d23ce28b88f3132e43bc511ca23064616e472550ef86463922839c1a720e523ce87788e521e223ca879cfaf1dd6439a878c91d044a1b8c8088fe8932f256451884ef132d43be48e84ef11c9439e1fb8414a18f) (ReplayFast.packedGroup 6 0x2fd425e9185144213ac512872317fe0bac1488b20984b149429481970961307e818863297db331c60d8c1f17da11248eb8c250a4a149c5088a1309c61c8c50b495f998e0294103820f0a4e2be457681eb15ea12f48ee895f08922b948d9ca4d236621128eecaed15f2331c57a84bd0e964614292852709da28828edc47b15b1455e25e9156a3b31e2c2dd51d785220bac59651d58b0a1c8c8c051d38a4e14ac7b951d18e4a14428e7c0570b3a0e928e6c6551ff63c8a8e5c0f5082d472625e91c6a37b11c48de51c78a4e273a8ccc5250a5211c425848458a4a14a425848418dba12da3f8c1bf2331196e32b87af0aee200408586810cfe087c0d3865b05720adc27484c102c2210442287e30fe21e9451480512129471632b8680a38711d47e151c188ce3c328dfc55b050d46f6292852703d2144a8ddc19923731b747ef51b78ba212f41df51b588c6149c294843f1f7e157489251b39f921b547ef51b18a5214ac64d51af897a273a3c7c78f10112a362ac8a8ca35b161c80f51ab821604da8d4c5771c09469e2c391a588e20e4a8d1c5290a4e14ac1e783cd003246862b18444a2c34584406519f8a4e14ac05085eb07a946763928516a337149429391998df6145a062c5270a560f3c1e680110ab60e62061c0c3018a1e1a8cbc88f0d8d465629285290d7612da8c9c5290a4e3e028c7c5250a5212da89ac1371ff73fec340511985ba1ca284cc0c7213143d6822837aa0c340c431a5045a08a1fea81cc3b307623e2e0078559072d2ac62948527020e04340858ac3156219bc2224f0d8a52149c6624cc78cc63efa662c11d087d2aee5618f8115612aa655d83b9155132de293852b196b177c1e64c9f8a4a149c39385109937017c1d9480b8aee221444487d910163c341c6465b8cb61b8c15c4337847a0cdc7af4c8b80d241824a1d0f5128531ce0858657026e3e2c15c4c6d91be4462635c1ff20710e468c38c7318da0e440228039008631ac0868655088e00740088c9b18fe0f4c25d842b10621ebc6454c9b808a00e40218c6b088e007465b4c8b9e46070c6454391851632d400e8c9f18e6461c2238cc718da0e4401c8011198a462464d4cb5803a327c6398579230e111c6638c6d0caa0e4401c801105220a2c65a8cc5852215e432a81c3198a04e430187ad0df622243404cb5888e32d464d828706760ae43ec88850d021bec301847119a932d62388cb4998f00e40218c6e993f010c01c810d18dd31b601c80450086327c635829118e20a2c2f08c6c993f461c64f84470072011400e8cc7052200e41458caf0072178464b4cd7811244d2663cc7f196f464c6454c9f993e00e42ef85eb196d326e2388c9a996f0a4464ec28b1939327e02280390bd6177c644828f18ed322e2388c8498e700e40228c8b18e60a4466d4c738072335c66380451916461c22380110bbe0f4c25d8c731052455c64f8cb698e7461c01c804318e6043400e87a9088e463c09c4cd78072010c6399187088e007466b9193811204340e184bd02721ea44078829078a46462aa842a8cb3196432e833ea31f070c66bc47119ad327e148828b19b6327c2f09188a31b0d0c7d7518b90521ea28c2c42109be46128c4c343050d461e1c88392a30b13548c1c4bd142146062f086028d671acc2b2517f8bbe0f428bec28522ef157c12e4cc588a6195408681c31e461ea4414842b097612f41458cc5193a23c62f583d2872300fc01c80450086162c2c383910b02272c8b5845322ee336c478829118d145de8b5845322ee369a8bdc0e101fe23028bcc53f082945de8b5845304e63a0a8b5cd5b22d631ba8bac19d031e086a8b9c511036214628b8c5110a3206c426e516f89721aac258516d86760a1a8b5c2731a6945a604485d10785459e2cc804f0749459617b825ea2c720c48b0c7af026d43c635b90f0a2bf156c2ac83dd076a457600a83d0a2b7409c1c7513d898a3f1a89ccb0f22722c3c158826704ca2e8c89e8a78a2b3088c7b847bb83961b1c44787baa2af044c32e842aa2ab177c30151538ed24546362837b229f1ffc44a405181160144006514d8ab6158c34e513ba2760b34587514b830238128a4c019002602da8a3c015016d44560199114a28b004c00c80b4a28706fc05c5141a04e10a289dd13b04c60ac289fc019017544f61b9836f033e1b6c19c513b858e2e1a89cc2b104c62e1a89bc6c10cfd1ed63da8184a26b12f41e2513380ba3c7277ecefd078544c63318440a24315fc23b8398968f192c2e042b1968e0dcc1ba8fb105611e563ca838c97f315f431f85fe85632d1c5fc82b0a23311942204fed82fa38125fcc37306ea0964007837306ea3fb412d4b1d801e092a53bc37106e60dd4141911905010ac689082b114ee15bc2b68b1c94ef2fe42bd8b3a85630ac45d14a678abe17ea158cb4722422c3c158837306ea09cc12c825b1252003c00a85590abe0dc41ba828914ee0a2c3018a6706c602ea897c5850d3a158c2fd512d8ab2157c2ff512b81ea3c7601a8b3f832e01ea594cf1d0305261e188898696471614390869c960f195c434867e951b157c3014a8788b63522158c37106e60dd41588b83150e005c162856104b52a1e1b9837504b10ac61588ba290db003c05b42b38a7e107a158c2b1161e2e2c5d482b3006221b44bac78910060e2a436d11d06e6))) (q (q (ReplayFast.packedGroup 6 0x165a0b2c8ff0b1e111c2ae8fbf0b162b74856816491ff111c7f084470a52149c47f8a7512be05965768a9508a6059454e4aed8256111c1398b3508a646cc5a24a7594ea111c09591b315bb2b746238453186d2b7622c844d187d29d622385290a4e257e892843e91ff111c47f495d8e86149429487511f921b7425943b98a5214ac5c983b91691210635d817d096d20ee2c58ed68fcb149429584168b2f00dc12543db8fb21f0c15c85cd22d905fe2cc859b0b2621040bf8be915f22d4c2cb83db14e9165e0cf803917d90f6e2cb827307b516de12f8327065212ca2cbc2d9108105fe2cc859b12ba05fc223845b08a2257c6638aec82ff25742cc859b10820c3c2cb854b0aa614a429585b712be1b543f283b9236229d40bf82cb16951f964ae802f0a9621042cc859b0b6e257c36a838d10061f6418785970aa6164c5a98add1f8229d40bf82cb177105fe017838d100620a43ec85250a52042c70282b702fa05fc17a84b30fca119441d8aed091a10a256ec2ef05ee2ee408582b68b6f257401785b6951700bc1c688030fb2042c15b8a291c0916de2a585530b6d25762cc859b1082152c2a9853315b20f6c8e0895d00622bb44af844f0b6f16dc7ff4845805a04da420c59b0b322b7429285291516464c4208a75108a04ac0108fc915da04345a64aed8a5214ac5ad83b9181521164228a8b05ae2b62422c5b3160a2b64576814f10892c163a187510b661b744208a4d8a4a14a40958fc9096d21063a185250a521d442d98a4d10822934554c5250a5212dc34a84b0949b2a2c8c985992362302c5828bd5165a2aa4086859b15ba152c2d9817d026e1eac3d6880911122d8c4af8a4d071a2fa2526c47714992d8e2a58553226d29363a18751149a46e2596c5990b36111c228845317d229344af4aa9955200b41ed4b05832e2bb2554c59b0b3214cc013802f15522fa457fc58f203d2a2e2cd85990b2608543a8830915fe2f545968b53160a00847e08a8a960b166c2cc8b2d16a608543a883090b263f0457f8b0517aa16642cd8add165a2ee408585250a5229d45a6c4b1030216642cd854b0aa6111c8a5813717d21eb423b8889226e257a596c59315f12c1610a8751061216642cd85931f9246c47e08b5295ff166c2cc8add025614cc13883da95f314a429583b094eb14a42958a8b077229d2576c5250a522bb423d84b095db16cc3a185250a521d444204add8a5214ac5e983b916992aa6294852b15512b4e2b1855d0c050f6e294852b07b52a4604a828492bb1b544ae4a578892460a4aec19908f63f0a432c48115b120f60f285250a4e11d4289474b8432081c081467b8f123d1a299c2e515b112fe0aa80b88223119466340c5822232dc0628ad888d711ac66340c5897e1d2c08880c5233e0a3c58540c5974e12fc08880c50a6611f48cf867b107a0a3c5bb483da33e1954175828f170119ee8cf883d233e0a3c33d84750d763f0c0cc8b6d0d82219233dc56908ea219423e8b770a4a149c2278fa3101221a433d86fb03ce1452299c0c5174e15a48cf8533051e2de45b791c116ee11247d1880910d2257432a886292bb467c432c2eb1701218e380867a8a672e9c1758532907b0a3c5b74533a33e0a3c5c086c105be2db225fc111174e2bfc25f856d018a2ffa25fcba702222bfc3a58b43234630f425f85270a560f342e680c517fe00ac41e8803071a113c29940c588f2031225fc5290a56166c2cc84be907b1f0c32e865517920b5c625474b8222467c3a5829105162dfa3a5ccb702211afe23a8c248cff1c9c28b45d787b2473a299c2eb189504462998ad90222149429381e70a2517568ec88048a67044423a8ad8897f304c1dc8b62890f1784143447d88da3c321edc59b0b322c141dc8b26878b08c43b78d4706f50ef60cc91c2873f1494294819f096d07062388c9e82cb1494293847d23a104465d385290a561d2c5488af915da2cb40888ae9077246c4569826d14d904465808af915ca11542b5802b071e200c4078089014a081c10781eb077a0f142eb85d50aaa0f04294852707b605944f684550ad600ac1c78803073e04443c3416596022be457284550a4e10842418a108223059422a856b00560e3c404884b10d2295c294851b0a4e2bd47c08add02220704350867e8383122c41e88390f4a218c0e0853309e90ef65ea84550ad600ac1c7880910d2200c3c48a570a52146c29384bd097e2bd47c08add0cae24c435e86bf0f8617541de886510762574243848b00aa0e924aec5250a5214ac51e84e512b92f56294852b0b36166456983b915d12d564a684e513f12cb629391b5235e2bd2548c74b152211e44224a9197421d2c5d391c1171e15b40158a91165a306c61384490caa0e3c40187c30a5214ac2cd859916aa0ee46024b2d974e15b4596802b0892335c40b838e95232a44596d1c117392a465d38c4520622a441398275165a0b7c5ea40df8056070406f80aca0631d2c6228c2717422e3c5d385552061461629289d0a06300ac2b68449071e2024434867f032e4652622d1c917412fa6294852b0b3616645a883b917d12fb602e807e92bf14a42958b65077230521cdc043073521163a18751237621123a5d1db12be12043a582eb16720a441458c4523aa2de23a5cbed0e9640c48c28cc7173946162249184a063331c3a585250a4e) (ReplayFast.packedGroup 6 0x171294cc14d01754a5e3908602a52b04fc0d05277864e49da949c5610ac6188a0c1c21f03060dea43bc131045213c443b81838ff21ff43d887bd03054a467ba824b006e03fa947c309060e05d412e528d8422040a945c21102014a260b784aea50f1a2439446c582621b12915c5db0bf9476634d91d8a19317945484183a456060a1c1c383034a4322942c5a10b814a0e2ed85fea5030c948eb4b638c3a2d8a346c7490e9e10c43468670a4ff00ec0ac527d8cde159293dc32720f549e6019807ea4ef0afc83d51ed8e821d248f652758362110a939c7410e9e1a4c19a86dca4e306c40f5526fa4be1922936c0db043535161278d44a4d70264142526989ba082424c4fb5801e005411a80ba8e0f3ed43835263896e498c25c526795220a1404c80faa4cb118c24c5263885e43c280bd06f202d498628490628d8b2ca4362525f8c2a105a92ec7670a79496e00c801701b5404e8098536a4b30aec798525782f20c32198c3311eb947768ee90889edb3db4812525586ae0b14176525386c21802928c2351701493e27783c4a49b067c36e462f8d4218ba179c16105e5492e24784dca0870894821524989b613540da8440a48f1dac29e462f8eca18ba922c50109b5490e8f0821aa48300c41c7523f9e1605ea91ec34f043548ee351831b0d8d48e6091821aa46f033c0498097170247fc1f852358ede420a4cbc997097148ce2ce83a8a46305e4185522f802e01ea916c33323ad47ee07d91fb01fd47be36d91eea45707c40e45229876a03541525227a40601a43108c12a44b24044d2832113a9488e25c84b708c21262910c34305d9487e0c6807ea43b1da4841521b84be470a90cc3590175420e1149082a42f11c41ca40b3812602ca90ac097016d484e02d8498a42347a47c8520f806647a2906c5f3142d482e2f989c0a41317cc4eb5207a0b226ba902c1bb06a9480e034825ca40300fc05d51dd81a247728ecc7490e8247628f0c20b23c20a928ffc067092e0eda8fec62108292fa66b78be91afd47ee12184149e9f1a8c0b08f4ea3f33c4c10d51f780ba016c18651f58ece08ac29e5113801e444a8f9c1e3017102ce0e980b2a3e3003c8f451ef8daa16428f6c53f0e5147ae238908aa3d3024c0e980baa3cf091c10d4079802201e28f2c46321e1478e249821aa3c30d2404e9088a3bf0d24143519786f6465c3fc51dd812a0a9282cc23120b1473e8e791db842203ea82cc76f20b23b528ecc50b0e51475e1208f5ea3ab07a405c51d187be3c3a8e7c55b0ab21d5c8d980fb239b2e040668622a39711cc25c51c9821a1e1a3d3c7a71e4d21ee02f8fb28c5f18bc363888f10f5470e06682a4a3831b6c2e451bb819a46e611a8102a36b025405b51b383fe082c07d51a381ea00cc05b519d87be3d8a8cac02f08b6464632b8f44a307017c1da516d8cae042c15c514b846a03ea89bc10b1e0531b614f82828223044463651258ad644da431c57110c543ce8798e80838b08940e248a18eda22827e2c9291f892be62728af8a01b15b480650f980560e3a29cc51d0a71437e3b387e0a00f15ec80350bb8f023d7a21dc6af0875288e2338a22a09b08e486f453b844a14ea818c0371ef914ce09585328e77033c39d4eef8a4e3bba803c03107153ffe0ff820b02013f5e2b68f7a9f7f00fc81f4add88a62b727b8c4c507a53c3684482809af715fc3698fdc9a8f16842d18758993f141c64f42f38d460bca66bc5032165331e04a80911e0d327e2178c4683bf006400980f703be02d2623c1b109b131163a787490ce23f6a61bc06707653096104820103d5304e2d483b4980b018c10d4c0184ea43e25fac2350196086a5f4c45508b635ea5eac32904b52f4e158826704c62f725e0c2b104ca29e25c4cfbd04be05ac8034b818a56033c10d4b7f8452060a5bcc5b11ed12dbe424882c96c718642b24b53844a1dbc7b84b51813e13341e94b4d812a0a1a5a5c7410e921ca25a4c23b11161ecc29390ba866f1df419b4b398486104c0804b2d9de2068257cc1a715f12c1611281c895f308940e54aed8446410a504c3d914112b7601691cc94eb309c8cf8b80947304340858bc092bf149429591ca8fb71f6c432cb8f08ee219409591b28fb70b9c4af827114721f6c2b685b3154a03140138165021a0e3440687af0272149429381bf233a2a940e18b38947304445ce495f85ba2e223edc2dd0fb525763b3904c8fb72e2413887da91b728e452383fd11b51f6e58985978b1a3dd22abc4bd2322335a0b2c5570b2e05943ed895d04e62a124aec447198e11441398a948fb7111c2ab8cc70b2e257422887db04e22f624aec4470aae165c0b287db04e22f3a3edc5250a521b540cf84b28aaf05945c785970ade0594223812b02fe14a4293852b08b6115c7eb8c4716ca3e0421f8fbf1796041c00c80170ac219442b183d5184e155c15b82ef04bd155e3ed85570ba216de64f8c4a8b2f05942d9895f0b2e111c09585250a52149c4ae8a7508b63f5c2db8b6494eb111c29285290a4e2d445fa85b7887e3efc00b85610b6d2576223812b042a14a43a8852714ea2d444ae8bf494eb111c09582150a521d44293845b1fae2d944aecf811f7e257418485611f81165e4af8447198e2cd42c682e10b2e2f6413a8a9492bf059422884531642300447f82e1150a09d45e748ff8b1a)) (q (ReplayFast.packedGroup 6 0xd843a487410e9e43a41db872b1eea2d8c345872924961a3416388f88e570d843ab85a9265608d414a862104860d6c87483b704761f4c3a487410d321ca42c884df24960b64282849d0e5623f2496c3e311ef304c1b190e88fa70a543a487410f7b23dc84584710e510a563a482950c7242bc30b835b0bb618547b185ef06c20294393836311ea136c4d2896f13a242d43fe87f50fee1ef43f487d3125a0a4c57c827d13210a5699885db06b62d341b18727203a0d840528749250643a42ac8295127210547b18623215e4cb48e184db0476274412f89fd134a24044a1895d063a275419487b892bb25744e749fd994e367c1398e6c913327f444c903b135927f690389f6927317bc0528621127126ae112908692730d6c1b089a5131a274c82b896e91f30c2c317c9790f710a5699892830b0e15641b190e90bb60d6c5a687230e4e17bc1b087410c0e090c2a483f9081e188c8e1825f254e0a541949050852b029449c849b052a40ec47c89b113560c8c2dc862e852b26bc4fe890b13e24be43b4831f0d42058c1bd908325aa1fdc1398294a54f4c4c5f4c32702da3f8a49cd2a713a640ec47c8939135226c409885b917d140ee3b692f9207618ca998c5a1133f15f42e2494b93ee252c4d747b7933e414419a87b6933f267c289532f8d2212e2996c93d215e1d5c0818b81019a188a925d0af0eae1d24995823521d2144c60983b707d2492a995c93d215e040c5c092be9cc7398c72b8e7b14ae39d2994c6230bfd4c9e25c84af02de1262992c31f13494c8e34c932092b3088c4ac831f06222612990c68b1fb5267e25c899f095d4c7e1b187b6a6370b1c98d531d934a0c74480531b85b24a742c88faaa6330ce41639256a62f18647ad92d6a62b142c2a44ff39fe62502989c1990312052449b4d4592fe272c6a2896e98a7314c1468c4e9c5b0a2c7164c9d98ce32746445311853e4af2982c99d26094c3e706930d851e3402093cfc7024e4c12985c02f08b63d12984c4b90476229a983c66f024d4c1639282eca60715cc75f4c9999320a3463d52b99b3e0a4468452b389624acc28952898c562822932c62b13a5478e34c8590a12b1a6484a51599b4638641468e808f6f1d5c3aa874f0962144c3db91e324d1435626f9025934a3f3c4e84e119c1e0a346cc4aed9b360a3470849939cde38541468d9e924b179486a48e789be181c4d28fcf12924094395c8e11f9e25244c981a50e9e03fc49e80a50e562bb48ac82af1ed61db418487f7124a0de2470c8e711c144663a48741257141ce3a487412231418634c868b16c541163b59060a04b0fe44df8a268e57239c7e789571326069439549bf8eda411482e49b989ca28424cfc7571df6132493448a7a51206823dbc2090962144c26484988e5745640e5872b0eda1edc453899e931704c448a496d8972499425b493b9d5e0a446da48fd86b60d8c47089bb137e26f43b2902510a61fa44b6893b131626e413e907291c3238447e53018eae1d54946c8df087d48de35092d492b30de43fe87f50f7a25643f48769125a456457681a7132135d63ab86190c3a3d6c91b83f1017647fc009928c9adb35d42278d6c95bb15e40e18adca53b1d243a7929ca5ff1db41bd52fd87f6272297dcd0d0d823442319c76d0c653ba67748d56931315f42ff492593120c4c49248998ed6226260fcc1f0a6d071e10f81c6a0b708c43b7905a9297252c7f989e6a5331db431850518e821d3c4a3c6910db924de0d092c5253124b64a3893720a224b297cc2290446238a473c8e10452088c47352d1897210cc25b499da5a20b124acc7bd12b226740e550958d163eaa454c53b1152425221ac4350a314bde1fc86488147082410880a31de14b762f183df07990a263ab87550bca0a2496e809904354bd62828728a50f141494352f388ea12e282fc4f120bd3cb63ae8f2ca29f140c8314a51a29e294292ec22f24b94bc6968801a824f049c22152ef8a021ca2976c1491f750c56351831525a948ce02b9232a5d700cc03d52e98a1a42ca973c1ff0a914a1e3a48741250d49a63a4874f24d13f9e3ab875504360d247f3490392062422972c12721e11c1e2778706a5c71c8489752e18b0a17ea968c7570eaa047c91c4fe78eae1d5496892dd1fcd4b7e12180cf081e040296ec09d25a14b6e0bc84b6a5b304740ac52d7819e0fc296ac769232d4b4e4d789fd0642242a470c231044a08ac47052d18bca0a22967c57f25094b362d483b0a3b708048ed46238ab2188a946c1bd170126060b18161130124f6100928c91fb23f410f893c936b26bc4d683fb13694b2e2be92848c47156c311499d834e06944ce44e989d22882964c5e307a14b1e0678414a58b1d5c3aa92c38126024410d52c1833e3d7a921c7570eaa0a7c15092429e6b1d5c3aa8b2924d63cd295fc06307694af62f28284a577027410d52959de24a5400d52b985ce1ca295bc2cd06a94ad60a6814901754ace21c8498a563073405d50af83fe42ba957c5e31ec54ab630892ab86b60a0a954c01105094a9e01d80bb00320562952c47308c23112951c50b11e94a2e100928aa02713b48094f6d89ca069c3e041c589de3db40e24b298bca0a0a0c1c13109ce060a363cb290d8d4a8625a853f21e2198c5a5529f864a3e9a481c3fb120547f630b91fca53b1a2c338529b8b42) (q (ReplayFast.packedGroup 6 0x38228f6c9a5078a2742704c127006601fc07987570eaa484244ccdf11cf6099c6d04127824e226494391ed024e22649339051249638241b086170c261d5c3aa91b323b64a2411d8fe304360b9406592999f5a23e2944d0510e9e488c25b9227246221f447351ed824e22648f69287882603fa8f6c8990c2e47b41938db7024e0b6493388f8a3db049c44c91ed24cf18ec07f524b8c7203fa8f6c899024e47b431c91db20e60b6447c86170c261d3c9138bd52445473e3a79095858e0c32164c2c90619404e121840f1f09381e06680fa9923324484a827304ca381a6dbc5ab04b5220e44192fe983f1dac60f46338c664bfa632c4630731239e6518e4b04da379a44cc89911ce44646db889911ce0b64632905106c20b341729119024e1d3c8ed8fe3061221f46518e4b04da379c2d59227244531962d085830b89239e473824318ca049c8e780fb019603347d6929b18e9239e44c8c65202641442d085c50e921d04348835b0b661ca41b18361024e473c11d88e6a0273194711c5c9137d38263a487410e521a6c17493089b6f049c7114c65824e382444c8c650db636da711c53f01fd38262e48c651132049c6dbc8f9224e0a7c6444c6598ca1b6c8094c658b92404a628cc6504d6314266cc23b01f603349334c959b6e33641358c949b6f09d41348e089a3336dc68c828b1c45449e772828d1dcd404e44c8d8b98ee3a02649c2250262404a644c35b165131de65782731b49314e629828f052231da244c1630911242e4858e091bba099466c490b921632241338c94921709cc6c5488391064a62481c9031215300697e89d29133449c2ed85ff26620d8c2c488991802324a893c127061e4a0c8e782351133049c1b085ef224d181e3038898a24f03fc1fc8607239e0874121823b113118ce44186329feb02348934cd39fea45fa668c45508923342648cc91190a099c669521b8eae1d5446f84409927324c63c520799c636646ca8d351b4e21746d051ed824e03fa8e1ccef04ca33e289fc587250542d6628826718c93386677826d19c142566eb826d1b0d421e6e78d3d08a6376a82bcef11fc540262bb9008a07704342bb844f1c0936d62bb8dde9b17362c1368ddc9acb35846b4844f1ac936261378c8c9b0b04342288e049977113c7a24c93995a09c46514c878af23a1263acd85191e321c63a826b18f5323e647827104c6324a647cc8f197536166c2827504d209bc6c44d859bfe36141368db49bff09cc1328dfea04b15cc2b68ddc9d7715bc2ba857b1d753eb62d5825c9e6f3a1422d8d5c991f099c6474ea9804a3d12731c46725b1351679b85790af6396a69bcd3708b611447544d379d32114c7494b5388a2375252bcda51b4636746cd92891b3d289e01d846d25b123e65138cad11f231e2513ca271f5a3602513c27304ca37ca4dfc7b913233004656827118f125664ac8fd492bb354c6ac8d5114ae355a4acc45308b6394a49bc013227d23e61398267191923de32a86808e57205c1e142959b7634dc2298dc2824f23e439585a1024e171c1b0863b0c2e0d8c7ba893d21d2097436d82948fa732bc63c828d192d0a563a7830b11fa25e411d8936824f1f4c3a4872b11f218ec30b829506b616fc1b183610e821a64394893d024e4a8c28289a509be02943a792231f9e08ec95388f6824f1d2414a83610e821a6439484df204a1cac2c188f90c761d2430b82950b7e0d8c1b087410d321ca42d090e904ba1f4c2c0855d127a1d3c1218127258a126405d84b500764a9c6a247d38fa623e249cc6910b8d049e280843d024e128c98c492d93b20fec4f248fd9bce328c1328d9691f30a5439587410e921724348872909be0d8447c862122f23e1c81248f9852a1cac2e4869106c616842e2835b0e821d2439483610c46033c47c80f7081e1cac2d085c50c46033c14a835b0e821d242e486910e520d8c2c1855d0b660d8436d88e7254e4c4c98248f98b66040c80082430db6239a3dbce6f051a3852395c2950e561d243a093230e5247ac14a872b0c92104c3e98611233a03dc07787490e820d8c39487b711f2414416c91ef058e4a9247cc7410e920a5439483610e5619241fc841301de03dc308919d0fa6185c1b1835b0f6e141426f80a508c2269447c90f1254e12da47cd04911ef25644a447d38c2a23da3dec69b265d1cae14a87490e821ef41b182950e561f4c3108415212a47b23e9c2950e5603dc49680ef07f20d843e9841507be41843a487410c0e1ca426f87b711fa23e44d248fd8e821d243949051058e118494e82d923de2d8a47cc9412092289c4df85b913f11f4e14a872b01ee03bc3ab874923b2103c94986231eea1f4c47c84a30e4a0b741748fcb0222136496e8e630f7209c413a8c7891f31a448ec836105a20b7425a8f310c5d1f4e395829523d91cae1b187d30e5623e449e829506c202943a4874121d223f47ba835b13fa24e47c38fab134a27444c6868b1286069439484df16a524e614a893d0fa61cac47c90e911fa3dd41ad90c9131a25bc8ac827d1b1a09cc64b48fd8e9e15642ad862323c60d6c16c82cd169a0c2490d48f9927a42bc14a8757019e2e048008243046a4b5c04b93170e921d043a780bb007a478c5b1868b250e4acc394472b8eae16a499582350e5643a4609472b8eae16a4995823b046a090c913893d052a) (ReplayFast.packedGroup 6 0x33449284baa0c322641b087410e921ef486a87288d170a1c25d45aba282049c0c6868b20c201dc1e6905106c21d3c2d591919146295a839cdf304c6368a2d5c12700ea08ec2d5906f23fa3e4a830c23b258a049c07a807500ee0f3482883610e9e41cc8308a57a3220c6418f89768d17049c8a0807500ee063411d8899024e47743458a56a3bb0f3444c8e4d261e47662f292431e69295e1e688991c9a392c1b0812701ea4b147228a570c5644644d789f709be0f128a0c3cd20a222641b087490e821d3c3de84b9096e1ca4223848525e611842388e09228221f491890f1239f16ac91351419c96340471f8e4f1c9a353c723856900560e3c32a810d228146464c2831113614186451830b00664a2a44cc1271da2429483083cd20a2049c91a83610e8246448e786390a7e4a0c34c8899244a065c25492891395473e3938ee4a323429483083cd20a2049c91a83610eae1d543a7919101e203e48ec818d032e01d410d8727239e048c60991dd0cde2d24221849f1f01304e1f18c12a3b31d243aa87410e9e2684644887d097212dc1ad923102f20d8c2d5922720de0a8c24c842f037946468529061079a414409392350bb60d843a79191032e1c9c8e791d90c2618542fc918324fa4776993869b090547661e6812706c242948309191031a08ec2ed875723b23ffc0808b81019a4ca28ecc3cd024e48d41b090a520c246440cb91cf00ea01dc0c6823b01da4b1497851cf8e460bb28c8d0a520a24892852c6372661418609391d900ea065c11d9061079a48d46cb8d01214a03c48e78fad053e46428e7c6390bb61d3c83885ff133b157434c82ed06b62672852d0a5239d476609389a120c20f3491a91cf9b2e34046ba931123230a2c7065061879a049c91a803301e6365c7259061031a01d4962923514ad449e28780ba94af392c6cb8a5720e71d243aa87410e9e440c7e2506180fe017452b4f33a18e39326c7c2911b1d3b9e2fa8f33070d3b9612185489aeb392c6cb8a5784ce379a4a5d2f105d922667248e7b04e23682345c0f50c910f363458899058e0d8c16c9073079a1b6c52b894b08261922644c013002e01fa4a5c335129612c252bc47123c64a924a5c127066a26841e6861525921b6c44c82d920e6184c8c1849d0a2649a421c860723c63f6a345c127033e0f3430b8899024e1a343454899879a049c2fc923526420f3430b85f9255a484409389330c6e1a3439382c705b6481c6a28898879b049c0cf83cc89773b948938ee70516343a1e6c3cd20c2295c25d9073079a0d8c1ad86211aea049c346868b0db61aec16389a11912186416d82d923de252c282849d07a6486c07a91591dca449c844c2671be935d606782430a7e14046ba92de92970d841b180cf024e1bec2589089129603e41ef931ea1131d243a7848f206f19c45b1468b86c21d3c8c8931923b212d21e6c127033e0f34093869b0d2212d41b086910d161a6419c81791f561a348e743cd879a295e09384bb20e6181e01c9216879b181c311929b09763224093868d253a41cc16c90370a7e14041e68a5722b2099c8368df4a06f12ec1b0903720e5252e4a5928725f218ac9594607824e4a7406687490e82049c3ab87550c0e08ec0c5832704363f148f04607824e1d243a084bb06b603348ee82d90eaa26848448fc5065217248f1931b1f561d2409387410eaa3f14194805d058e12ec839860708c24a841218f92a3bb1d243aa8741006647747e2805d064e01fa97ec2790f9a1fe21e6c5e3079938b66ee8e2d1a614be67418e571faa356a959cd5d1cb23f54742529d80be304a943ce711ca23f546aa44bb89761a6494144bb824e12ec91ac0371fa5486e30e910b25ad40de26f830f23d912ee09384bb1da3161c4994185830a40dc1bc4c6d8b520fa48c1468d80ba3eb225dc127033e12ec90885db0bfe188c96f855920de1a3244cc899256633d2346d33106c21d3c8c886bb25f1181e0cf87490eaa1d047e28329097212dc3468faa89773b4406682db058e0d8c393835b024e067c4d092110bb61bec2ff86070ace14b412192072112187c2ed87490eaa1d043a78f1100ba31b4151807f0022004c00e81bd09764a74943838f125b13cc405c849100d181e76881270c420d841b1819f0bde0c3c036874f101624b48c88329093a238430389d1120626944c09234a3234c6425b492d8c4224b2405c127058e1c9c1ad92110bb61d243aa87411f8a31b4177880a925b2384303892d12953b4606682db058e1c9c90885db088e3b448c882430bfe157490d92072512124c9219286a3230d841b189d11fe73fcc4d24ed185b6256233dc67b100534762298d1c9aff3b442288d7e9f273e4c7d64b53a3222d4c6a05191889e116c69d4ffd838604e400580ac9fab15dc017845b1ffa1a0a774c02b232125664ac8ee91fa933d6686826719e94be66a286fb06b61c9c16382db165222649039289253a00c41c6880910d21a0c95152d99b32395c1338de89fa71624125480b8df60b646a282db240e3f4c94492b31a0633fc688865710161a02959c029254e0e2c406828b0f5e352c7058e1d03862002953c28b1c1d4a8e70e828b1a214a76707828b1a054a269448d5f08aa3542944c45908ae396a7e9ce371a1639fc72a8d5902163c0c0148fd307154a1e68592678516385a908c127033e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c3eb8f6b051a0a642f98ad708b63f5427986810396154c32b8139026a0bcc004832304a609e2053d32d00da159c39c85230a3e07bc0fd872f26ea00c4813934b200e491c401880d101e1ebc3c48b7b0afa30ec5e28a6515fa18c444087a301c62244053828b10020f045be8bc7231a308a532ca650a46147c28d8035023a006c04283c11846027c04d8f2a978b148c290804900be0e8c6084b7ba6ea401c4018789101a1ebc407806d0a4614845bd8afb178a012402f83a3181d2f162b38031204e30e408e803514c6401c404884b1006203c291851f0a3614749bb801b188202141e08c21013e026c22a84f51e5206fc7314b7b8e72148c28f81ef03f61cbc31888810f46038c448828b014e20045bd83c1178a0d0c7d78c20a6ef1574291851f006a11b408e8fc70036131404283c11841409e2279026a6e7303c2c18b24a65b03742ae85230a4214749b9845b089e4cb49a584051042208c3c488051f1a00045d283a30b062c945668a2316654cb606e85670a4614749bb932d07154dce06e856726e5409e1c6902726f14dee6218ac91846443c61d53798a3e148432a8424a6ef00c49bacba50afa160c5a053738a461474202931b070d462e8c58f2296df147c290865508964dcc5b78424a6e7147c28e8701089613ca9b8c09700354d9e28f8521089e19549b38fa0a6df00c42ad936f05222ae29b7c51f0a3a4dac7d088031012203c42593631806443c606936d8e0213ca9b5c45508b630345739369832e289a9b3d02708494d9604880971dfd4d8e291851f0ba20efa1d0c5230a420e829b0c08907814d7e8139358a6bb070c9ac8b6f09e94d6e0e184f4a6b3147c290810d084d4d5e1e09355901e211a9a9c11d00354d463c483a6a69f274c4e489d10efe3ce29a6c04f07450e6e23c839aa697148c28e9007265b4c6c20252478a46147499650a38cba0ada246d247214612329a4c03700ba01f2894c8c113a20ff44e44f87965244a477f4eed8a02091259cc3730d5a1d62492c77f2096104c59c8f431dda3e1c6638925230123c605088f0a67b01a499e53478b7e16f42b253458d561b729a1c77f0c2a152410183f49db33b64130533d8b620ed2991c7810c2e4c8c8028fa7064a0d841ab8a8d2676121c99e532f8c2e223499782a6a683157c2ad85c6a67f01c44715323a64615642ad933ea3f347e4446533f9f4e185c192835726760a1c99ec2a71e0e035412f533b802a034412f888c8ccf19ac3338758a6731abc3ac866b09314c8e2928fa70db61e041b793231a8e171a6ddc44b1b754cde22a9335889e373a991c6171f4e4c8c36d8fdd111a0344999c34b21994cc62c38396a65f0344143532da00e4c6c20152bf9f66169495f806911194ca62d3825ea6470a9c78380610b4e3f74196825ea643240403888c0a63f1b6c815531b904a201a98cc6610cbe1d6298ad069072616048024a51845a1da4528837aa627088405581ca85371de47a140c7818e0a6a988c6a90d4e1592987c77d06663e72342c7791fee1a9c34286dc81d308b40745309866a1722982c32f20e14c0e10883f48a6b08b403880e98a6a03a297cc40d0c2a1dfc32652f38efa475a978c3f90c994b2e1e583f6a3731dc4394511786423b52777c2350822033c08091b90822033c39d86151dfe1dcc325864d222e16948868eeea373104406791b89673033459c50738b020e626bacd7520e609c41358d80a5670ec496692ad8b5a1d62952cd470b814a8672687011c9d4a1e64582ab0c424b3293bc147027a0dd47db821b035a4232934c01b1f6e0174155526180c60eca922c16d0341490e90183eea463198c21e52279ca239ac22b8d54a43715842e04d7f9afe3af2909c561257d48469448e551cfe116c6ac520788ae394a533c55914cd480e1db80631dfd47f602f807ca3df39d472b84511ab5478e72a8e7308a235628f0c043072947762ee85fca39b1d2439e8646a33b1d2439e864a8fb71f6c5d3413b8ef2193209ac13b000a04d28a0c5a50b89413e8278d0ca27f0a7c34651278ed61d844e351198516386286acef1169106a611881a8a0c318e489f50258af64092513c1e5144d41463ba93149fcf17bc9814e098dd649124cec63725950bce18d82f292971ac493b49398dd6498244cc6b7246116ae2d892028b43178c8ce443b82e610ea0aec16102b90f3602f9212824f226409387490e8216ac12183cd0b4240c449c87290a7e252c0c680772282418430886171e6a12ea4a5c8991c1243521e6c5ab04862264093894b031a01dc83083cd2232092c29f85590ab619244ce43cd824e16ac4a5818d00ee418403a83cd20a2226412183610eae1d243aa87410e9e3ccc89380f10a7e086c39482d120f63f148f08fe70975449e3a78f9320e2295a830c24301ea4b14893494b879a414409385ab11320d844d089251296090c09387570eaa00dc88c807f0a7e3ffc7c8494ba44a3cca492c03301ea449a2d5c8990b56049c8189061047606340cb894b2282185c31d8925239924e634c8938a39b40c425d51419132049c818818d032e252c03a8077047616841e687570eaa17142ad899d01e2086c8a0809d097526763ab8fff239a04024a5c12700ea01dc11d85a1079a1d3c07692c52282185c3469071133a252c2e351418b92252e348894aa08b411492350d58202) (ReplayFast.packedGroup 6 0xbce001862b1762148c28e844708c61f9c17942999762000c08a800d0f8e2f9c238829921a20a4459247c7800618ac291851d070f0e84409882508050a667f08ed721a21f2213cc03f012e02d208ac62b0bde15ac2d983f904f20a6441088230f1220141d08f27070e3e347bd8455089e007401586310f8e0e1c22784551ef6147440c8881186a04545494881812e0e1c22a8f7b1e4e123c4408af7152e047402f801a9103147c29084c5143120662278c0926d62a223c9c51f0a4227b2287c0a70386207442584f48007000c3c9850e8fcf1e2441483a126f230223e6c5df0ac91e4e3c9844720d11f26534827315451f1641288128f7709cc59b47938a3a272c071849b13a1143e001800d0f260e5c02282731681101600691a480072e340018baa849300ac05388170715000e0068bb10a4614741fc87bb0006101420180dd0c4a17fc2e685630bbe143c05c8fa90491143e28f851d0a1e24e451042498ad6148c28f8abd077e2064407881110060922001c56b0a46147c41088230f12203c40283a107163dec7938387003a000c0158455089e0f043e285ff0f8e1f24318c63115811f2681f80971ec63bbc05b46318c622ae4534856122191f1e55e8c1d18322a3c9b48aea8f8b158c2ef8c191806288c57547bb976215ac00685230a3e147430186010b9a158c2ef8625080620844118789101e20141d083bf1e4e0e1c6018aeb089e288c60c47a38a46147c04685d9078d1e7e2ff86030c2a1dcc37587590f3b1abc3594793872e407c499839314d20e442f84739a6c64d540e545f188c62a4a14cc5230a3a4d8c201825390462062006c00d17620a64129459f8ef2191214cc5810b0e0a642f883f90c9218ac2cf45f18b0e2eaa2cfc5210a3a27c44fb849b21150bd600b81588533161c2c7858107f20a645a0862b0a4614749a7429985320bd41ca803904e629a217ac5871592147c290844705ea20a49bc8ac1139a10bc4e742f58c56148c28e82f39042100a14cc58705222eaa129c00d0b022e9208ac9d113a631b42a08644801b00345c6408f8a4614743158b6f08062fcc41088270f12212c1d081cb17ce11645118ae2801b2ec42b3800d011e045414c802f05e611541c3880304a620a49bc42f38aba159c6218af704f220844118789100a0e841c38c0d089e288c61a4299822a159c813838b04a7200c402878910460e8413c8c3b04a6304213cc5230a3a18ac20141158b12159c13c88030f120e8408a4279a00e0e1c22a8b36822b2e442b3858904a609e499b8115166509e601890271735094e24780e38a422732047c00d176215742b385230a3a038c047802b204e0e2c40188050f12203c41183a1014e100c31582790b122ccc5928253165509e661d8c111846094e262848f08c210f2047cbb10ace023c2278115a6f220bc4048386811f2ec400680e304a615742ad85670a46147c04785891666443c5958461022a2c941d088130f12206c40183c100060e2a08ac5211446123c566845b141d023e5d8800d01c6094c26f85230a42147408a83a1011e116c79388051046100c3158c3b1822123c2308a0e822b156c2b385230a3e14744098789104a206c4018403071618ac00183c126f5023e2ae85230a3a023c201862b18762bf45118c10811f15742ad85670a46147c4108823101e20147eb838b00060f0404781151832288c601411583ca156c08a42538aba159c291851d15461624564862b080620844118789100a09261d08f27070e113c31840e3801a16cc12480e30b21045688790411525038e92386251e79029e291851f26c100365d8855b014e2e942be858304f2200c071880f001a2a6c537936300624d9c5478a93221e0a44534400d900a208c401880f0ab6159c291851d004a409c5d59363080a100c070800d15462ccc8878b2a801b01bc006408f95d6443c579400d901a137c3d7873703ea07bc397800d04de17cc0388fd50f760bca006c52110061e2429183a301ba203c9b18567004a409c406855d001a09bc132808f0cae0a343ce82530f36025c04a8b70811f1fb429087890a460e8c3ec85670e721cdc39981f503f2023c14685f106821f0c14c859f0fce0bd2047c5210f12148c1d1880f26c6159c81387390e6e07d40fc81fb051a17c404787c30f0e04543e2400d81ba14843c485230746203c9b18567004a409c2ae87390e6e07d40fc826f04ca1f1c2f887c30cae1e4c00680850f3a1e6c129cac104a62af23cecae715be2b6c7bc8ad08f37079483c463195822a7c5118ab885e7116c09a42998cae0ad213cc5671ef62a6c53780311f19038e404884b01c62a6c54b84550395038e40187890aba159c2918521004a409c071845508b630d457b8a23269a3032071c80910962eac0e58b9e814f2ec45d280a70aba159c291852104f2012402f8299070e200c4048789101e20a442583a326c64de40e58c091806303412980e2853309e402f80490b06029c291852108aa116c227829910061e241d1937326de302214cd0071f1a2cdc5668b330056065c5138aa284f3160c053932d04f2200c8038f8d1e4e007459f8acc84f34cb478e80e284a711b489e40e38b06038c58841cb8a3e14749b640e3814e4d2c9238031200e2034404884b10d21ebc3e4806d0ace1ce428f81f503de07ec28e829101c61e7c3cd879d0f9a)) (q (ReplayFast.packedGroup 6 0x16048d24d89898a110a6b2c6ad260931b630a83ad07e92f1e14080d31f0d0cf60d2885310aa1fa47b59043051e0cf25e2c57d0c7e17ea5bec45521f12dee11e92c096e314a484d4b4b8ac215742e34b478cd20b1259fc55d0bf50d1632a810d202106d60da843709ad07b61a282c481d700d49a940e581ca07b407547a586d605843d24adfa0ba069486c4ac18f02475a55ccdb71f62193254fc28101324aea544c3251131299613182651945298e6c48de694c3131c21e4a5f9a6e359252cca8d0b8d295698390f0948b08a48554a3f8226428a51ac74f0d1a0c2a50cc5df07a5284691f821a941f1d1c24c4a0d8cf23ab2505c56d1b69281e2af855b0b8128161ba877f0c2e1d62501c37302e248e4500c6ad061127c615e830493df160481549ed9fb6191a4cac7790c95254e369904692730c441278de6923b254450b84ef1425246e0208f7c922b18fc30049138a5214ac3c148918ab63cba440c09523451cae395900690e7195421548278f02191a410c5ab01b24cf240cc3750c3e1d623f3cfdb0c991e7e1688f308f0716941d841b983721e7a399c03326e105de3bc87730d39000e28e89d1000605dc3bd878301c6128c339873703de1cbc4ea89a5244a454227fc4ff07e905de0bb88248e0b080c85d417781c6126c4e5817701c51b162c2857f0c8907d625089d082ef209400186c502ee128c1fc904d0ce61ccc0fa81ef0e5e275c4a0890109e21c1482f46c58fce000c0bb84a109460fe482686730e6e07bc0fc872f1dda48944a086c512011f9e25089d48f9b15fc34e47c78b0a1f323cfc1b500351b1e11a8f8489ff084424c42c184161372001c00310490a665b183ee822b06ec83f40038006038a006c77509fd000e2508115001a2ec41fc86c70eea000c14c82c109ff14049738e088583148c28f851b140a0fbc77f84950756085c7b48758800713fc006849b0d8e000c5d8851f058214044e742998a46147c942899d0c2a2d2c14c8a048ddf102426e46c789fe12845d889d50cf2275a27fc49b1395102637786f30ac90fb630a8efe822b045407188250936128c25083f9048a00341c980031762272c20484ff07da275227fc5230a3e146c48a891112360f2433c891d0eea1bac2a48729040a1e7a1f6d22507d9102622d845917ed0fb639b81ef03f21cbc3634383819e0fd2160cc4108aa11645fd8afb0087010c1cc41598aee409a08ac1150a3e1484160815913d90b06290851d13dd056608a8159098a13fc00683f91762137c26585410a02140c291851b0a42280c5078a1f12a60f2433c8a1d262212b4489813105822d8c1fa82170eb10b060f785210ce20abc16083831329056608a85210a3a0fb44f784cd0996131408a8003001a2ec428d84ff0a8615041c9840907d60fa43e391ff2216086c52f8159004a29523e3c51b0b4a16b453187588813146c1d892b30b4a298a1f6c1150f250e1e04f83d2822b04540bbc51f139d046e291851f0a3a28fc24d8a34822b045426284cb099a0e1c43983cb0812126c2a1854109461284281811b000630e4531800d0a361f1c0bb821b07d60fb424c93390d651f1e5d88577003a409a08dc00d1762146c3f387c7023600740ac92a50c2a1d620acc577204e298208dc7c702ee056424c811b0b4a209a3f3c00d17621f9c22d89ca8fcf146c52c87e7254910264398bb1001a04541c384cd0996148c28d851d07f222042238475093e1274283889126f220ac41788231012206431289f11272296420487c7104124e61c38bb1112215dc49c49f197622204448847500060e1c2bb8afb127300bc8134819800600345d883f910323c9c57d48198b824a143e3881891232204283849d093e11d4223887317620e1c2bb84cd0996131408a8003001a0fe461c8af3005e1f1c44885c1250a20662d2881891231f1c530851b07f22244410c0dd0c2a2064410875891231894291851d071e4c6c204488197620e1c2628405089e2e6a439c2991761209e33885648fcf18543f34387870e209628e89d090431e0424b83eb23cd1f1e2d187c690334c0c91147e79a8e1d643e3c6af0ac9101628e89e4870f003424d8393171904565d8811507920a66291851d140e126c28084a11402283433c8a0a822b178c2f3855f001a045414c83930c4a000c0068bb10a3e146c14c808f0a8212842e08a6317f61d642488a11089e30e214cc51f0a3a126c4f941158a3e14744f981150bc6177c2af800d07f215042508b46822b178c2ef85e7000600345d8851f0a360fe4531808f093615043228759148a124461c8393089e2fea047c51f0a3a2882001c08f1762000c08a8b8c811f101404780030c562ec4291851d05320e1c2238463186a4de4415882308050e1e0478299001a3f841cc8a97008a1eea14cc0030c562ec400685230a3a0a641398403104e212c0e5844708b20e64021804515990a660068bb10532111c22c8fe10732010c5354299976215ac001862b0e02072c425884d10e622242fa85550d01023e5d88003022a2fdc5d88003022a2dbc5f982990c560034291851d011e100c2b08827221a212c541827303962c7c22c8ae305e7010412542999762000c08a862b0a46147414c838717cd0a66001862b05322ec400685230a3a0bcc7f084031042209c3c4884b0742303454481cb08b209cc57382e51649) (q (ReplayFast.packedGroup 6 0x2a748c28ba127ca118454a865508e211d453684470d762a12784c65705e244dc78491249f934f9416c9185174211d47e453e5a30a2e8429285290a4e4f9c9f284b0a7cf0b6410a85250a52081c0d084b0a7cb0524289453385b214cc103821503422aa27f6d185174211ac23986d5173a3f0c08684511fd94f8e04491c8a20b01148824a878aee2a1a542ca851e8a2a729f0cb8f1e8a2eca5b5d19316d5466e8c2919b17414f7e23890aa8cff46145d085250a4e19fa8e3d185174211cc8e34bb5a3262ed29eec05d1fba12ac03f4557901e20a42ab4a6da7ba00bc0128a6ca7bb2b940108a84a3433e046054b55a3420f524facb5513e93e6601781391f320e229edc19927b3149429486db096d47162bc91c4a7af195432b93d71669306e32b93c6977714a42938bbb1f02306a5e4c5290a4e2f247c08c3ca7af464c58a53cfa79e2e129eac1011db928de1338b12930f0c7c4c343fd87fa28da5dccbbb177e0f645dc51c78da63f7a8c2d1c723094f3e7c08b9c89c7275c27189cea38f4f3c1b189d709c6471a9e9c033016e4f4600a807ca79f250427291c6a7374e6c512895b09c625524e0d05b1381289627284ef144926e6293852b1ee62e5a270c4e109da26e2270c95509c22542982c5630aba17fa8a3c5870bfd3cee007914697a70e541c9800f1e75132e2659304962f14047724a4797a62c5a3cfc2dd0f3d0ff61fe83ff148d3ed680b8fb504b91a1e34986870ac94f3618793cb958221f21a2c18106894f26086845108514f1e2bb84550e021e3c7d053c588c640a2073c0ab01cd4f0e0b08184a6273dac98953c18d2a0bb2602c06718094efe85881eaa77b42840f553bb814217ac14253b981ae006a9dbd0e901f54ed605780b11de14ece2d583f3267900060008009026d4ec601d92b181264ac29d7c647275b1d3c3a086dca55b169c2e245a98b524ab27cfc8690f563e7a70cce1904ce378a9d5c5731efd06161148184a1bf093c86f4b3b867221f49c24b1785622cec1358b16a5eb1d24326420f841a083a383c2250e0d071611281c484630c7c11851578892455a6ffc6eb25e9323e6ff8c8ea6eb0ca49ba4a618cd629825e0cbc1161d31b606b8c6c83db048c0f64b7d8aee2df2505c57b14154d0e3c08f42940b11dc88449f18a4a28120b8c17113e1449e20693428edf1dbc89353a9812a4cca577c00315dd2e660018b9897df000c5f74c2f800630ba616c00318592d5e0018b56977b000c5de4bd780062f5a5b9c00316e52cbe0018b2e957f000c55f4c31800630c260bc003182d30a60018c28980f000c603465b8a3e196a7a7c36b1e9d3ff60138ffc8e0f1d843835317a62e0e0a79ac5e51e694876190921c8223198c0884dff84de37fa531ca631b02365c1348c78a16b033c77f4ce1847e1522283c1b10a0e40d2627c7610a7918d62dc863481d3182431940c1818203a23afcce1216a313a29ac31d0a691c0e3af85f30e054e9e0a782ec81d31da407442318b7208c29d2c2390a1a07aa796c2251e594e8e2d38fc0a743123c645539f805e15dc82a423184620fec30490f4a2571b243688758a0f3025c83c48a5a25603d444e805b00b222929cec6390c824c629cdc9fb09d225229ccc45708a23a9251ac61714694e5e2bd856d1b454e5601c807ca7271de436d864ca7231bc437a9346a71f137426b86eb0a314e360bc86b7244543d63b690f48bf715f42fd4cbb8aee0e3264ec6551975314e256841e928f1dc44a34a65859a3d82531ca6514c51e9e6298c9c8cef1ab418546758cee19d43d352ff84524bfa9c5c1270c8d4e267068d97051a39329c3c16316fd4e167068d9705163402927c31f249d4e0e3c08f9ca2b7105420f80cf07ed083e1078758a2af00c42bd915b22ad4e063568306885b148428f842c9edb1d847b641c58ec207129bfc12720a54d469a88802a6fb15cc7bd52bb824e0fda492c617124908f61a1823c86570bec12f423d847a0cac0b692bb0611470e0388c5499c3338413991c2a6f70b6425d53778c2a0fba782c0d91e094dd615d8a009ec30cb4356830904023d824f6c5590ac216f44f65373a11647840f553719dd642fa9b7d2592179438611990e0a6db20847835271846649c2267c759099e4d52387c71b0e1e1d629b5c2411ec14c6e98d8406a6d30f748bf53618f022dea9aac66708854d4e325864d269f16947f245ad8b5a0c2a9a5c2bb061916b62d686b722154cde3888a8ca1ab01dc86a4fe989de08947f4532d8bd20a12982c4cf09054c0e30a929ca5cf176c2ee8758a4db4b0c93652c18c2e461a95dc73f1ebd48f617f923ca4af176c2f090528ce319c47e65025a6660e043ac4ebb8cc6110a6e0cebb204a37042b48dbea48f090c08040d186ea034404f821aa47f00ac1c552398ef21f9a89ec5e12279479e017838aa31b121421451878ee619328bbccc70175454639f874f0c9944f6243828301320aaa891cf990269436606682aaa157461c1ca50a3819e18542088efea137169c82f507f8bc22d3282fc16d0c9d380e7018134a0831adc92b5027898a4c1a808ce851a220a3c70e4fe18b1a092a795c3d31e5645da7c3c5e709960f4a7c2c3dd26793cbe2df93109e5723c481683ce9e53026c1f083ce9ddf097c7d880611e0d3bb68af83dd072e003c008912307693b5e41884289b6b) (ReplayFast.packedGroup 6 0x312c5f182e1168503165528ab305c22b2a054ca7516da0b845854055800e474c65b83bb0fb601546258acb051e29d202acba702ca014c23e802f174e1efc40488690d82449432a80a880a7001c8e98cb7233e11f40058053015201540be819f150e2ed45ec40a9800e32dc02b847d005e2e9c3df88050f1615b40bf85bb261618ac32b8bc880ab46145d086bb1f8611845618b77051e30f2029c007077611f40178ba70f7e2024434880d0f5e200c414856d001601b408686551e4621cc47b8d852792087c26181630f69001e5cb8ba70016015400383b904ce46c4593400780a6015400387550e86015c1fc86450a562822003c05708fa00bc5d387bf10061e240bf862b0b722d0c13383b90fb60f6462583a52616001c2aa872a80ab014c005803700ae11f40178ba70f7e201c43888050f1615b40bf8bad0c5617442fa85bb0496163433a8bb280a7002c5cb923501522e9c51b8a5b00ae11f40178ba70f7e2014411880910d2200c40787890ada05fc1dc87db02ca0f645a283a527ae001c004805500a64c2c34083c11f3216e47b684028153015c23e802f174e1efc40687af1006203c3c4817f04e2099c1dc816507b20e94003800900aa014c00083c11f32087c0d3800b00da146c52e879680df149c2958c4b196a309a02bc47d070a002c8c28ba10a4a14a402b80a900de12bc25b8197088e11cc230817d153901be8c28ba10a4a14a425784b708e611840be839f00de11f45ec903b17c901be23e839f00de002c2928529096e065c2578447230a2e84239846102fa031410a8ba70ada38141668a38842b002c03785250a5212dc0cb84af088e46145d0847308c205f40628037042a081c3a8858305e10e7e00585250a5212dc0cb8ad885e317249ee82f0818b031423e8ac3154a2b9455040c595b211f41cf80c516890e7e23e802b0af636147018291037e19fc61e42f1861642ec52b40a980ae0e7c0054057801614540cf851502fa1aec23e800b230a2e8423584ab032e015c0548d850ae615dc2db40a988fa2c04578844f0a65015e00585150ea21d0c235819709561b740be86bb0a5614a410a85270152464c21f843d0612041c00c86510ac64e8c1ea8ad90a5614a40058c9b08fa00bc9858c1518662f945e58b65184e01bc178805715960adc044878c815311f48c28ba10a4a149c61f8af50aee3f54017845b0df602a4701446b8a2a05f423e800b230a2e8423586d3174e1f6c2b6819715b236141358bd88a2b2aa435d847d230a2e8429285290962111c23a84610a2a2bc457a8b010a6701bc32a8aa100563d1228ac47d005e11f41c28a9489670174835447d971e2194005918517421d0c29285290ea211c425784b1125649321dec00b230a1afc5d041c18ac215742e2406f92be002e53e800b04de01ba054c1bf0a2901be2998a7100160c3c8c28ba1042a081c054806f025606040d091990d762c842a88ba70da62d149eb930a80df02a435d853314e22b3c570806f174e1b4c77a8b4516424f5c2278ea8815314cc8c28ba10a4a1d440548ba712260704567847d08ea4c9a0e0c00b061e2932062d03b166902a62998a7100160c3c8c28ba1042a1494294820700de068456784b3030211c42a8406f8a6616cc09580c50f362a92005c53316262a0453e81c100162a143a583bd004646145d089131726013c7ef844708e611845168803101a0a443d78ad90fe201bc61e80a923911fc68c28ba108c2149c2958cb5172e4f8c5ce47e581c23dfa005c00b155d1d2e36d8a848383002c3a58b8f230a07045d0474ba30a2e843a58471156e0a445ff474ba30a2e8429285270a220d8c289406f987a3c8c625400b94fa14cc540800b00de2e9c8c28ba1237a1d2c3cd8a6d15b209cc8c28ba10a4a149c590856d0fca111c2398461110e2d1459a880d10124f5c08687af10d21a043f881388fcb46145d085250a52149c25985110d761b5437d8fd516891e6e8c2883d17411d2e5d38a810a6605f40cc8ad904e615468c28ba1164215b46c28b3508d6464c5a28a87162901be8c28ba1237a1494295891300de2c845988b270fca105402793d901ba18fc0be93ab168501be8c28ba1237a2e3c2bd86db077a154403780dd0fca2bc4038874a877b46141de8ba08e9746145d08d85185611ac8c98c33150e2efa2a8c6db122614942948009009e4f649ed84af02fa2ba42238e0480df15ec9ec817d1efd002e4dc83f90eaa1d0c292874b0016193476e400ba30a2e848de8b8f14fa244c5c9853315021d2c4668b13200e20343d788030f1201bc038857b004a46145d083d9074a1544395800b010a1e6c56c81371fda116c5d948cd922623341ec8b92919b14ac466474b87f21d2a572c57b1b092b868c28ba1166a11f45674a958a52149c5d993e10cae19549e74a81840e0854540812b034246145d085250a5212c42398a94950314cc58d8a81230a2e84292852915c211d4257918517422b8423e8bd900461aec54286d31dea2f9464e8bce950b09cc5d345338a660b6454293e51f922a565f2918517421494294846108ea12dc5ec8ae108e21aec32a930b179d2a169f284470a6646145d08a8508e2118423a8a6d152a2ecc35d8bf115ca2bd432a8f4497e31aec5c78577068a2e7254ecaf1186630ac8048bf0952b3f248c74a859f92149429484b70a66)))) (q (q (ReplayFast.packedGroup 6 0x7a40414b6d8692074c1b24b6b96d6115c22c8e9896d73a5422d8eac96cb11546b34b5b8b520ed25a3c6b50d6215925a2cef100a52d0e2f3805496731dec2a44b35a5a204a2598c5630d712c9e34385dd0ea92c863888b04963717842b2467f80a612d433f817b05e2120a58ac349013a121a589c34900a52c2e388871d00a92c1636786d900a92c06548855b1ee92be62c492570c050b0610182110582068230dc61b06b20a1a57ac12724552bc6102821702052bb644c84b695d3070c8914ae58e8a1d5c3234ae19ff604e2373c6e70c052b6698886dc959f06240c980529597027c8bf4ac38d5a1b72195c5af06552aee12682b107720c043a58564956f4e3c2894ab38a8e0a8a558c25f21423bcc0294aafa6820a1a554c57326363dea552c49500a92a863a3873d0db90e7e07b839e8f8b1f142034a9f8bfe4b04301439f80760e7c9588806953b161494b4a958b0a1d643014a3f84663bea3acc5f90ee61d643848a3e950b0334079805d24f23f0493481b309812a0638a851a94fb125c1d94a75951a460a538c23b020101e603c8a6d831a066c029406f8bba01ba52ec6872759296e10c8260949b4d9405b4a4b8a4e02da51fc2190ac928e633a8646946f42840294a2d945a33c42b48cee945b15bc2ba8d30942339f47328d0f0aae39da504d2b91cdd280e0dc84d893731c441dd4961840a085c080495fa5e62b042e449138812135246fc73f0e9e192a466caed1cbd22966d08e17051a39f244ec2852682435c14292bd0abe26542e2487f9a12367c1458e1486631e041984873a0e235942d185c690af12b42e447a986e24e4402a4557821a070c01385570f5204e2429c36f0f020eea421ce890216359a41fc1b70366006a3f4c61525350646259829b1fb9061e01d81870322149c43980b5039a0a8a3efc3bd21d11f062088f1a8cb308cc03a81ab00a60324076908d03d514e6101908489830dcc0b6805286d347d47aa9116867f16948ff42c1827e05347db41a784760334029415d87921bcc16083f6825b0c9c97640518dca089429c8853107e210c0d384c110aa3dac3f488570fc60da43b38af9160a0d0419f8659011204bc096815d12c21f0441880510fbe28a451f48738a4e00ec84680b490e301540038c1290cb15ec92048418c824a2a403c06500c2014a15bc45b005a32ec404886910061f640858657100e471487f82b688db11b4662483d804e070c7914819869e014a403c57b1a9120068e7936d0b551fc60e680528d031a043f88d7908aa35aa3f8c449089635c2340cd6d1af9172e07c80f102da0cbc70080531692172c34081ab013a06f235fc6170f020dbc1208ac1019a3fc435f80530a523c4441385590abe086438886028d7f412c56086170f020dbc1a4809d0d7e121c14390050d9a4d023edc09d00a51efe90489d28f6b369c7418273196119861e883cf0bce13621cfc0f7073d197e34e879b0cbe198431d864300a91e6e90d869c800f001c60245a9800e16a23cbc007277d1e3600388a48eb3001c9ce4755800e44aa068c00701a11d46003926c8e97001c97344cf800e133a3a1c00726a91cae00390e08e1f001c38746bf800e4092340c007247919fe0038a108ceb001c78a4669800e45d2333c007153d196e0038b468ca3001c40c45cb800e280a2dbc0072519154600393388a67001c952452b800e49da294c00723f1149e00392c28a4b001c333451b800e4c6228ac0072565130e0038ed888fb001c819446b800e2ce2201c00717110ef60038bf48777001c6a343b9800e19a21cfc0071ea50bc600388de8573001c85842a3800e3e42128c0070545086e003887e8433001c7de4215800e3f12103c0071f1105fe0038f2482cb001c7a840a9800e2272037c0071e2d015e0038f0a80ab001c3ac4053800e086a005c007180a0ed2003c3bd15b202a402b91d30776014c003800b00de2b2c148805480af014c295800b000e21ec02b80a9184e3054062c3d9139102a68e3800680ab40c45a2405380a611f42bb85250a5219546c288412615014e02a847d0aee00bc22d838d1006014c5c2847d0aee00bc22d838d101221a440687af10061f6400385b3001601b429285290a4e195c543810b273e3c0c40082b926161a041b5821f0eba196c78f87071495014e40787890a56002c003887b00ae14a429382af1f022f246058cb50afa2eec0bf85d700a62d6c2f093a30b4e0afc2b2405588fa15dc017845b071a200c407852b0016001c43d85290a4e015405480c50ba605940bf91d3157505fe02b83f90a52149c5dd8ff517720f648d0416588fa15dc017845b071a202443488030fb2001c2d98657150e042c781930b0d021f0c3ae82510fc1031602a847d0aee00bc22d838d101221a440687af10061f648c280c50cae2a1c085880105721a0410f85ca818b02a423e8577005e116c1c6880710e2001c029919f1776174406285f51faa189435d85c8818b015423e845b230a2e848cd81bf03d22ac47cc40a988fa15dc017845b071a2024434880d0f5e200c41480070b66002c036810d0caa3c8c47b8d851f3e4f24985821f0dfe3c7a02ac0550bde015c1fc87550e86192c4e94055814a015c1fc82190a4a081c31293d480a72dac5bb400788fa2e9c00383bb233e32dc8e9805504d6099c054845b00a502a605480c5051e) (ReplayFast.packedGroup 6 0x26ac7ba855904b60e7c0d48b0096db4bb46bc4b0185b2295c47349ab8d7e0e7c4748369035226ac558c78105b2475a4d5d1db0f3e476c17282d91fc621f47fd46bf873e2b941b486bf1eea00f407b80ef012a2c042ac855b050e02ec8028ff1035e3b6c55846bf873e06a48ed90b10d7e209c1208f348f3f0b3416c8308873f0da40d4858326823df47bb8fdd0b8e00448ed8ff10b460a1416c8f55059a3fec18493ca86d30da40d48413073e343c572879f209626ac1af882721d24a624d5c0ef01ee26ac5b680ef165243a415488f896cf384472c4b29815e02c40e98f50935712dc53b81791856074c5b383648f3f0e7c5948369073e2b9468781a913561e7a5b6cf01276213024d5c0ef01ee2db426080ef16da295c33487b88f3f0e7c5728d0f06d206a4209879f25b62db4615479f90fa0ce43dc439f86d206a420985b30c860e7c825879f0662475c192897f13a227544b790df12011e7e4a2879f06b60d64874906b135633645b3c1bb207526ae25b8a7702f21adc9a5494596ce2ea41468b0e8f3f1e7c80d80f7014a0fe466c81a30412024c0e991e921d224dc1b28c3f029a2e4c37582dd0e522f9426f84c912b225144d589e499b303bc07b84c114ae19a49c44c878b461ae23cfc4b7097229dc0bc879f06e62f9607b8c2b03a624dc1b28dff187d29de43e833927110e7e9a080ef01ee438c5488b4d1fe23f741cf857f1f320d0c29482ec86d312ec0d4841307f20da44748d0f14ee2ca61ab8b2894ef12ec20891db23663314164907d034e2f9453b88f8972708ec78a8fe28823476c662914b019a3dfa1b4c4bb03524d0466c836906ae1afc14143698c8606a466284bb06d20d2c1dd85c70afe18ec02a8343082612e420884bb06863fc413f8b9305f60ce25c9cf3305da21f40ab814504aa006a208d341097606a48ed828524d6005407d906b08220ce435b8b9288233ccc182887c86d34d0425d81a923b646cc662841307f20a0c0d382c9920226944e8836913a906a6209841101e203e48429031006e23a4687824b0ab6426c85c904b03521e0416c8f5e835300dc125855920de03d4104902100da06a40d981b70f6648947fd82c9190d06a610481a903560d920d4c4b70932265c0d450b9813a0a1c14281b30c2e49a284dcae50546487c029508581ea12ec8428371069203e40788053031a03d425d908506e20d241ab80f901e2014c209909b1e664b6c19c508581ea12ec07880f9210a2ca4858c41307f2274482d89a496531afc5948826a137063496d887ca10b4d047cc8283050e0dd499789a12136014a804d0b9201141d638885dd0c05296e12682b114b647c461941a9939e25bc4e889a50352263281dc517273622923e0c93d215e2bc43ef919d13261f043258b5b0c2223347b189c907b2384c732828d1b3935f66628d7ca0671dcc093864ca04b1dcc2fc87e6a0132d9c83a8aaa9c1f383c681828f1cb13fee706930d1c993fb60178d34990f25fc48093c3134915d62ba8c869fcf269482c89d09eff08d47bf4fdf87724d1a7e4cb4706113f165a3907a9f8715f43014fbda56e0d92455c5a30b4e19449d488aa9f3f177437c4f1384223c4c1554f99813a477a7c8c99709310c5611483149f13116c8d448d98a3623627bfc3590ccd358e6b183649edb02741434f5585b240c4172853920f93d4e36587a89ea33bc46154435886a145a792c5bd0f52081c1b24f23a41e42ba4dcc57d2682171c4dc8602949f2a442ad889c8ecf1f44800475d8ece1d7452746f58aee15ec7f38de08de30d5437886f49afb1c8c39387111af93c7e04b83f69e2f06246bc4f15829a4a52785c74b0bfd3b661ba902d0c424ea433a4e9f85760d9274ec09524323d9a5b8c37100aa05960b28b709d37051400d4e89857a1f425a2c0ed01e600cc0d580af16892c4e58986669c57063453683490ccd1abe3b986af00a9358e16383549a2b358c74e8d151d36155c74f42ff82f20bfc9e084b08bfb1d2c2fe4e1785e211120afc0af02bd38161ab82809ad717a46b54e038dee48123bbd1d70eee18026becb9700a935e629380ba9ae3014c17ec2fd00a91d460e9852710da1d42357c5a9076e1abc7fb4d6d9e62322a6b5c34b050535262928440833b06740cc81ea9a8f1de49d74d0f8ee64e2a662c205042e03ea65bc73d25e9327600383b69897201c12c4c3f9856149c0de4c3d846a07aa619c2190985309e23190d08e3f1c4c38f4a7794ee080c6134c2b81ee03bc0294c27a4d6157c2614c158bee1dcc2fc871118172d1c02a4c0586521a1c36e4bff86ea0a9c783806117692fd6030825e97e3001c1d94be586ca0d0c93d4be3a12a0c2a08ac3650a32145c230811497b31ab41948946979f1dc42354bcb86ea3fc411d840297930dd402a82ab168e16bc12f4bbf8d6e12da420c61706ea033411a8ff100a6201c12f8ef3060602c442080549777185c1ba8779262201525dcc2fb160a0ce25dac21904bd2ece17d8054975b091c19c82f900a52e9e22b845b1c552e8622b8680973b1a0422d8eb896e31bc42b246b396e21aca5cbd16f0906124425b4b938a8e12da5c7c587230119fe2a3853f093619fa46cc52509051bd637a856491af157c59843fb91ae0fec46c4b89807a46d25c2c45108b634aa5bbc2f108811c7e38f80548a8707842a182468107)) (q (ReplayFast.packedGroup 6 0x216c05185f900ee4d841eac3d514d9028e032900910b601dc07c80f1113a180c8c085df0146014c9b083d4913b0194804864101e2216c03a907500aa17dc5e48b4700ca216c2fb92ab26c2295c0cf938490b703e407880650c82104c80489a1113a15642ad885b1146412c25b906f0d6e05e484a8aec914701947cc90d72666014c7f8830300a9216e20983f900da216a44ec0650c82104c1fc900900da41d402a84b70d6e216e4ea890113a223cc4bf45d98bb2019431b857d20ea44e433a482392de24e44bf47cf9b3e37bc1318e448f9749e489c82a28f8b37b46f582531bc51f062be8a588e773e0c65245d980ca18f489c89b88baf2f8c59d41a99a064a9c6cc40658352019432444118ab2157c954824a881741b46c04407a71a12da1eccbed1a1d0f5603a81ab06fb20fc1b243458ab2158434e40c7813e06e41ea4065835210447bb80650ef20a6c06383d90c2a432494e87c0818f1cec20880c7012e4b241ec40c7818e06a4032829b08223ddc31280dd07b243246cd8d9d1b1a094c4c9419180420d12063c411018e025c1ec86152591031e0c890a310f606a4032829b0b56031c1be43d980ca06a44ca4191818e0f642038191035201943bc84111eee1f020c8c73b00ca16fc3bc84110352064470d8e5f1bea192c04692af1cc9101e0d48065053616fc208809511390f6606381a91cdd031e0d480650536104406387791e363ecc00a887b0b560a345278d13192d031e14680c700ca1de42088f770352192c14d90c90f81031e39d80650b7e1de42088f770352189406e81910c960a6c86488cd1bc6264c06392af1c250df66b88cae84a70f6420382531fe909de8dd8fb4818f175c1ec87c480cb104480d84111eee2a146d281a906fa412c2ec85a7018e10447bb806516cd031e120901680cb216c1be904b0bb23f742b3824d150a16cc31280dd00ca0c3c4518aa91ef609dc40287cb0f9e208c3eb87fb0816031c76a896a9147412c25984111eee31e2032c85b0bb20df4825906b00ca01242d5873b1fba15fc2b384b308223ddc54293410352189406e88a327563dec0be88051046102c29686251b1a237c6d385d3244629dc45248a398fa32647b18c7f07b2269c18f89de8bb310447bb8a8511463692046c5d9011934661b282c71c05228e2088f77150a2c3c42d837d268206a48ce8d8d1b02174c45188510482214c30a8f631b3a0234466887b265529de2b984550e023b9a046c08d07b23bf42eb48a388223ddc1be8b670352237c5428d8101ba228c3e9893d009a4eac0be8be314ed2a16542837d2096169c20881a91f692a1668c8a851ae309946fa4d1986fa412c2088f771a3212cc3e94d1988220df47bb87d311464d8420881a906fa3ddc4a28cfd81e649e479182a2914706a420888df0066228c67e83271a1f26847798be299fb0df42088f77128a03cc0198a77168a062c6bc48a3882200cc1be8f7703524e2467e8a570c961d3c4514a8586fa412c20881a9150a169c7da4a858c4a10447bb934106fa412c42d8a851a1e0a34689c2651bc5343e1be84111eee1f4a542c28d01ba03b425989451bc62d9c0188f8d100620143c488230816101c29683d710f623342eb8f471c26121404b83d521aa12da42dc37d08223ddc0d4899286fb10449a08a91169a3fc40d480cd012a185c2d38a85020608747a18773268646ec3ad8925134a0df43fe89d513ae27444a0885b1e5933f62088f772712412c25980330e7e4642542c033150933be127897e997b17a41414311934a4c741888d6512fd31ee74b8d13051e387a538d32513a928e62f480549357316463d8291197910460d480ff251640c425d84110ef216fc14d864b113a3cd411d89a0882326ac0d480ff206212ec4b0928b1ffe4d042089023124a03347f881a7096e040412689a1043a0a1c92c830f00da16cc4d292fd06f126ae0d480ff206212ec9d18ff1082303fc9a0828524d629c44d041a9835226ac208832919c910460d489ab0d5a0dcc31d936b082228e46778b29815e02c40e98ef3185528e625d903123b61e7a208c9ab03524dac3bc863b08d616fc2de86ad06e617a49c88565169a0a0c9978287077209540088e0100fe104479249ab935606a451c8f7705b2339251cc9ab035203d43bc8a39200a191c6db88f8947326ac07b81a9133618ec51c89450d961b6c6779389165225e2677c5bf0ef23c9251cc1a9135618ec365877921c61ea433a85e9169926ae51c82d9135606a4672c77913da23a432386dd0c221a1a4d5ca3913560b647aa8ac112f23fea4d5ca391fd63fc431d81a90ef23d4c4d54cd98b160e5a61fc27504de38b4677828f1b252f9600a8258963b4ccc99d8d6a947328e425d4a7d800e29f40294a3983521de44f68aab1472104458e90051753096c47c4b1d8ef218ec2df86cb0db62b0479246958d2a442251ccaab03521de44f680f101f23f047f88d6b1c56268495e8a3895572aac5d48291161d2ac62ac8b1c93570a0c140855b0022092a17ec2fd06e635ac1a48d7086a70dcc0bc86b700a60d4c02a42fd86e60a0c33385e905f920661b9817910323cc2448c25b1f16096235fc14f23c10e7e68c839f051e363a1cfcce5051a33f21b4c28311220a020d4c369073e23a435f904b13563dd42ac8ab103522c0616c82cd251d06a635f904b06d2) (q (ReplayFast.packedGroup 6 0x346e232910099eb33d41458e189a27366472c82911a05343e69a8d5d0522337a4e2c02f22c20e224c3cd9b1b3a36046cf808d1b1925ee4c3897b06322712677c7811eb907b60f682ec998b00449e84c9992b2272a26ec63b0c86083a26dc4dd09b611a428c4c7f8f0e31f6401838c974311345d08eb69817005412e4c058ef218dc7ef4be3896e4b448784bd5921e0c844d941238246014a5e5c2b104d229e2587c2b104c62c3a5e4c7790db90f364d08c8900fe12dc15183cd132e06f2411c823134925de27789d692af28ac4ab8877142525ae2b185e9190e0152127c96b049e25da5ceccab1be209946d0495b9d722e747598680923b14b448e84eb09da256a5ddc127179d2ea67ed805490f73ecc43d907680a313940284b3b857e3f6a590c0f901e2014a359c6b300a927b63bc89ec963b0934158805d215e201a186ce8906192be682f823b100e069c12e4ab184b62ac412c4aed8c2e36da56cd31124990f3e04f83ce9583201c12e4a8593420854376848694bb088c1bd4a5b863a416252cc14d027e006a527c2f1088506ce0d987b293bf1c2430147b98982027c3d9437186e21ee24d3c5ab0b5924e625b86b712d90df6850837c913b06ac53646858d0a1aa44a346118c22184c52e483f849a096c10cc2b104310d5617b917d06a9104e2d48c9c8147157c1db4065907e028c0328fd3001e48d480e91db00222e4c2c492910c8218fc209804124963334173889d0bee2b646be489d80ca028c2c49235199a3f4c007901d20ea0b3417391db00222e4c56091b30082007457c8a8d230209747de8305037e25e46a78e3f1c9e3e6c717483f85b2028a07ec24301f91ee603f883f14d918be0dc84d68aaf11342ab45d98b0a1a722ebc1b9070d07d6356874b1809028e05181f50ef248b21eacc6b187908166a18de9261637da0fac0a30bb207d41ea820501ea0cd44df4205814601943dc8ad30bb20814051833507ab019405187790bb20f542eb86392272227431786dd00aa161483a462f8d5a18ba44ec0650f7207d42eb91390c720f5405187790bb21b3c546805520ea1fec6158f1111f1175e03281f50bb2028c3bc901907aa1ee4546893887ab175c0fac1f500ca1ee454685d9134e40241ea889d20f90f5603b80f107a9269e07f85d9014607d403287b915a6067c102c77922a248e42c286dc83eb07d43dc80a30bb2269c100823506ca4dd431780650146269c10087b9046a0d949ba820503ea492c54685d911f22f548258b1d1609269e0fa80650f722a342ec80fb113b032c066889c932b346c1458e248ff70d341b281b11f2907d62ec80a30ef21fec8a880650f722b4c91c85850dba0c3c3268fff201232dc80c806d1342322495e8d63046a1e5c48089a509be06140b183c503ea27323fdc0650f72028c3bc85d907f2104c80487fb0e96180c2c286dd11eb0c3c7f3411583aa0452479c9b720b6284a3fdc0651342028c3bc87470d5a08547f890d70d9e1f7e4bc93848f731ee43fd88f30bb2028c032872311ea17e438885f717761de43ef48f38bb2028c032872311ea08ec2fc87110bee2eec3bc863911e523d63bc924d01ea45423fdc8f50ff61ee403285f901461c442fb8bbb0ef217643efcaf1215e24f432687df253123d63fd87b900ca17e405187110bee2eec3bc85d90c7203dc479cbcf14b623e23fdc5d70f731ee403285f90bee1c8c05187790bb218e48048b2115b10a4e1b28277857649ea051c27711e61fec11d80a301fe23d403280a304ee0a4c3fd88f301fe05b41b98a8d0bb2069c49ccfb511f123ce3fd80a3215e44e403288f30ff60a4c54680a30bb224f43ef892584be23e2479c7fb014603fa3fdc065052609dc11d80a30bb21fec1b9816d11e630ac47ad3b11e0123ce83e80cd151a032c44ec25d11f11fee0328293151a09dc05185d90ff623cc44e874d1856417c47c48f380ca0a4c54680a30bb22c548258ba8913b01943208293151a09dc05185d917962ea23fdc2770476028c2ec8cc520fa46cc06687d5989623e2149c2930f73176481944e189c2288450984e712ad100e713828b1b950a4e03287110bf217dc3b9863905260b261b98c0a852701943b9827701461764388829306c643a489c8bb511f10a4e11d90092366100c47c4277913a09dc2098243124a019447a8727151a028c2ec9151127a405c5f1427784ee22743c0928084ef22741b980a30bb201942f788f913221ee417c82c901fe42bc81980a50fbe2a3412e82772096238413d82930faa1fec1bcc37913490b261fc82c89147146c34e489d8146176403288a3151a22740ad8ba891470d8444ec0a30bb20ce49e687b88f9733bc4b747c589b6137423084408eaf27344ea8901134a1a360b1921c8147028c07a80ed1e461a343ab80a301da03d4791868d0bb219343a28a6c8eaf1d5c536468d8146175e07a8f2301e61f2a051c5d90146185c346885b00ca028c31c928b0c2e1a3430a87410e9e189406e930313424af4964887f0bae475c4b787c5049e0c944bf48419a1239447388d551c66217473540a380ca1764051864d0ee62a349458fff201221040d3906f10b7067c6ba4841814601942ec864d0ee62a343bf909125163ffc8a88cb71342216c5f1906f108226944ea89d113ae493c4a0485b80ca2cec7e08ff121ad028e032900901e2) (ReplayFast.packedGroup 6 0x1ca5d0c56d0ae63aba2e1c57f0b852d4e68b8c5904da33da4ded20b13790d3e1a781bc80af015c93f4b43995e2c361378da48d0748845a6467d8d06153c33e415782ae3a6a54fcea1197209cc6d847a7987e1e9a542c80720d52846066926a936b11cc28c49b18a2e385c2414989936216e44d7495793120eda48bc957122d0a565a98294934f06e41e749899f2e16a20f0c1e103aa014a03fc07f06e60dbc4d082d9131126864bc8b86931344e403fc08100fe03d467e4983a3d60912205c40b1be91c3638683ba92b707740e9805292870d641624123805e402a08fc11f0245244e03286008f173894300468192b61a0422c8ba08d6f1d4c3a286dc8ca335442248d568c5b3dc42b18d888bab10c41e945bb868612ea2cdc7710db910c62f18b42880f19447888250879b11ac5da4307940e2622140c3730d5a1d2a0fac431277504569b890da80ff01fc08a808123ae1cfc1b7824106be4bcc7d38357079a00dc0fa815b13420a0425d40f990fe395c7418d5b1b2638e203fc07f199a01fc08a803917da43b46ba407f930604543c580f9006e01fc5f6862c85ff2b546c98b8281f332244d08081130604540fa8ded05fe1b4c2e2830701f212ec55582871f320ae4910430793060bfc36586d30f1604544bc8081251626846f685d50d6e19dc093800f006a3e4c11a820485ff1e2c4bc811513061ab435b8035001e0dcc2dd878b134202040fa8ded136a166c20382ff0ef61b7425d933305a21d5489f830685ff0bfc6ba4407822a260c35686b7001e07d49ba86771402101c3bd82d10db9101e4d08ded082a101c411d02d1f5e3c122cdcc130b3647fc2d88d748b372f641b98b2126ea19dc4d38c8b2742095c7c288010942127414391730ab617a4489875512ba166c9068a108b771e2c04089830d7604540fa928b12f216ec9ba85ad134e42f499e478b8102260c08a81f51e6600dc03f8bed00b619dc01b8f7d11fe4eb486c88228ce31ab488145bb9e6643cc6e089430b7619c468180291b3119c60188e2a8b7719c41c588050f1609c42dd85991b3526d648c831d13791ad635a906e930704549128ded0b92252670f8e4a928743cc504862b133121fe13587579bca37a46a18d931bed17162af855b0b891ade4d08bed210119c61388d988bab172433b93750966095c82991bf0b8910c686d8f0e840b3a7c17641158102322410280390fa22fb403f8ccd21da268408a8333065207d46f6805b061e01b425d8aab21e64ccc786834905462c841218a09160a4af485f89b50baa240c31593c31305081608a86db05b60b1c16e82d9022a0ca40fa89a10d761b6425d8d0f21de43cc689933308b6085410284308bab3a048448da48863343c689802f1a1e43bc68985d51e8a3f5432b85f31c750f661fa874f0e9240da17ec44112b104564d08115058e0b640fa82fd064a0f6425d42fd8102268419c8431048619c42a280f109764af417e4671810210c41218373134201b47ff82a3097645f482087568863268425b86b7208247dc203d17d09750f667028338822b0b6c16382dd05b202040ad833907b200e408a43d999122684934874f07b10456040815b03ea101c6f685c90b2201b408a853f2422272c24d8756822b02041ba8ded096e12e435b904102f2095c590811521e210c47d5856520a617ac7828414822b123c8e78f8509061c7c08a44079bda17242c88081019a268492384b70d6e410412b867121b6101c42087df98022742338c801091e4ecc99986708dbf393c6a7845b1c7d1a1e4a189488cdb1b24368874b25c118b602d867712f10c0e6808e4f1c7e3ba471741f59bda194c0fa9235060602044d080f913361a1c70d8bd90ee2251c33686a90c5a1f7a343c303246a020470d83290ee219b44d0812721b2435c09390d9065233d43e58d808cdb02045428e1283eb07d46f686538afa1714127c55f131107d6181824f1c36251c35481f48c5b178486b8687275a43620fac0812516093c18189a112c207d4314d2351ae9166e886895883eb01747e0825d03ea4dd43a0848720a5093e18183290102268491a8e1b024e2a7c86c90d71da2049c86c869106660ca44b080dd0d762c1436f92d91a8a2e6472f887f1c5a33d46718b0d1b1a3604015923f010e093c2cd880d100a1e643c580ad0b7637ac82e86290c5a194c3364a9f8ee224a402e832b1f82249c3a58559153d0c0e18183611c35397e9518da69c5b343488c8da29c5700ac6714e1f93aa16e44e94303a46a387c0408ded244a4c1489686011f1e049c393835b0e221c745c380551c561ae425b93851dca2c5489e8303164138ae35b8e279f8235d2712c5850e2a3c2a70fc2c70672387c820806d0ead387e040833906e60bec6f88e1b9bda180270cce511c6639c46f18d54811b39146f38e411c1a02347214e139252017449380cd055138467238d011c8639242ab8d4e967f158c59f4e038b7223526f8c127161537b60328080840b154c2cd82048bab15b42ea838c9bd706a467a930b05b634d23d4c7790f51064622981908a5708cc2954af580ca2bd26f1c02f1f35364e22d939e97972f2c5c3475d961e2e1a30cc7650eb9057630c815c834f0dd40d3412d82da04b258bc775162d363e26284690ab60f4c00c855d0885086612682188e6b1d9439a452986ea14a26bec06523f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282e009922e8af315e45058dc30ad636fa063c20b07ea031a750cc3f07e93a7e72b8d5b1d062a1c71c4e9b93ce16e44f4423193a2274c4ea89a50462272274bc19f00fd2fc65c08bf08f0b1dd4772438187021e12152d02d0549035694380d501b20eca152c2a5267a15649144df79b4e37dc1328cb09ccb080c2a44e5f81de439a729c7090e2a14ca702c45b1ca136f615285aa89cf25044e584e7139d36ee29f86808f971f2c70f8df29aff394c72d844b1ca935de81688f11e0935be4ae8d6ba3c635a622692069a3f366472b8273194934760e882f499df30f4067917899a740b4668c0cd1af9227e1f883ef01ae3eb2152d02d267a227c90982a4998731bc6528ca11bc632c265fcfb71e0d294e6d08e7b04e632aa3b5c7d120f91d862d582591b6e01841fb46198c321d843b58a52987f034c9dc4a1980c20fd2450c3f501a62862387c9d3134a2504450896e8827334c65a41db94c225ac20984c90b6d07460ed81d100a5168e2d1870e8af3282c2bc856f1d7914ae61f852b1b76370a61fcddb266a36f247eccd1197e112c6614841920a01c446147358362135a386c5b90e690bd600782f48a5711542248dd4870f177c1c3425584aa05b42958fba8823179c7b14315a11a3eea0f0c1e10a310c460eb8a4a860735fc75a8d77089e35ba179c6110275013602682f308220c42179c8e705e618dc02685bd0ef22e1c365884085e7239c02685bf062a0c0c1798f328607013438685bd12a60c5435d82cd1a9e38fc727845b06051c36799831591fa239a026c70d062a052420883150e1a08cc9228a5700992e165c28d1d1a3d013602688e692d7082c10b84128f4f0054243470d809a31440328fa90f4d039e11780e6882333bc18a400b87ca002a0b7c70d12a5013618a841125da084c02686430c7604b40b4863f029205bc1ac865b042222344b58cef02fa295c9c48e2f1a9e38fc1738b53950e393a208c411062a013431f813f029a381462882e5268206240c984bb15560c62208c41114c60b9c1668c3e90e708fc922441194c60b9453183150a72013444685830c7e3dd42e384111ff51f9600380530016034c00d404d94c6160c18a804d0fb733bc3ed404d94c62d4c18a817d1c8a38fc6518de71a0201343f2857705ce393a3edc87314ad14367788fba813302643ed4319a4d62c4a18acd6b062a143434283151ad60c647d3877f0a1a35a472f86dd0d5a25e272fc5850c060a044bc4de9876e327400a81bc8a1b14346b44de587620ecc2af915c9b1312841d94d6b863235a418a8fa719ca48926b4c31511cd21062be88408a1b0c647d39224862b35a418a831100ca19ea18ac50d1ad216cc25a8899120226944ea831512fd133e24884ce844f2734113923692233f6c325450d86321dfc48881550a1a08e41ac8a631796160c2e383bb16a607ac1b181b11f2d24466b4806518a248944884d699f4e0c626b0c779188b01944d0d26f0c8d10d64bc88e686330c6421a88e7137e0b3417280f8886b0b9c63a435186a2379218cc319086a19dc10883730b7a08041048899193a1de435693810b7e019415f93471fb60a042188d890c9510d621a836f134130fe6f4875704d22d925b5c4311eb521061038840886b10d403289790cf510d618c87791ebe0d5c10186cb0da6223421a863b0c7e015465e8b5314c6246c1668c3f1ff52d966588ca11b2631ba21ac3190ef21b4c3658361261e16fc21a88418e963f0a21ac0650c963c6c7ed8b5314c6246c1668c45086a44a44204b539eee298a46cc49d11b2430a429c0911e3d0f6e62884ba86330f6c18c8c7505ca0b3417380f886330c6431e86370c7e0f6c9128fe526a612dc7af836106ae168c4298f9704023e42554cd5d1a960a3c66f4705994a06046a8431987b601949129341096e0d5c44c87050506298c18c8f7711d90f6e47383db0c7e18f431b8e3f1946379c25c84b7004a111c242838910061e247a393531c810f6e1ed88e68cf74c84651459d96d635845b28d6887b70f6c31d864311fa38fc5c38de71c9a340425c84b71ad6111c24290bf257e3e8c33d8e4087b723f43128b531e663fec71f8ca31bce39346808e45005615cc5548f8d05ca0f5c4018d4f1efa003c00882cd05ce3ecc7178e4f1c82195c085859d07b528e68718a39169923f67bb88fc9ad712147fd8d6b154a38fc6518de71c9a390433d937c9c57026c1e943199c5601c418c8fd09c57232419188ae9c4b0f2c00d46978d121a5c2b24e1b8a4e02d270bc525087937a665282691bd1381630b90c098b3003c1db49519fba21ca3c1d2030f0524660208fd2872331541c88ca892233ea462c48b1923222c41ff8910919f254405588ce9bd70b347984de58bd21be268bc219158124ee49d8d1698b34c8462c4db18e4a14626c8c065082d36261fb84169b033644675828f1ba525ae4b582829a8b0fd467ec0d720d533e66cf8ca704de39125a9cfa51c892d1e1dd856486172d1c18549858c422d4a436c3b7002a21b218bc31706462612628c06501712d4e06c82ac90db019443683b68f4f2d4c628827504d233e218cc31911dd0e7e3d3839e99ef169c777470591322234382887c99eb23bc18c890c997301542d486b899130d5c0ad8f66938b00244e24c3f91da09a43ab4c01a51e3ec25f6ccaf18f20a4462a4073804a) (ReplayFast.packedGroup 6 0x43444b846e5847626c425686e4936308ec07d80cb0192476c5c9823b01f6032c03285c9019a066478082d91c25263e11d80fb019603248ed8b9292e348444e5496183763eba49bc7170e16083a37ac6f51d7d21e68b18f208f8b38846d9828d1d55188e311929a8f2b3a549cc8d668eef27044fd4767813e0f42269c4d307a5062e44c8d65095d052e4b8898f13ce21e44f540bb8dd64922051c065017612ac2e4818d0ece03b40c580a30296111c4ad82b1227244ec1738b8315aa2e1c5d18f09175d1d9e051814b047601943b38fff12c24a2c9d28b810fbe12ac2e48e1f1cd91d9e05d84ab01e208ec051818b035629b4260836f0bad062e0cf80bb81461d9c05780b1029602ec16c90568177028c3b380af0162052c82b8065095617240c780bb0ece028c89c84a90476127c223817d01ba074c6158bf117021f7c6968e5d1ca2329c02787948147028c3bb807700ea062c0b6823b06e6149c49b801a8eef053c5f4818b829e08ec56f80a3031601dc1b78afe8317062c56f87c500ca1dda3e2c18b095612a47f1816b02d23f2c29c823b093e2b7c1b780a3017601941b0815b16a600f41739295012e1724625824b0ab215748ff89b10f8a1d2472f83ef0fbe1efc64a8ea296a708ec0c58adf02b612ac7e5836f00ca17246258c7495ff06346bc4adf8316028c05d817d15be03b42558aff05ce0b3452b8b2d9a9e38fc5a98e2e95ff44e403b807500ca12ac53685c91c4e15840f6869b06f92b7e0c580a30476019429c8fe31f9612a40b58adf007a4a5404a809715fe092c2ac91ff1cbe400257fc749024e3ef256fc18b15bd23960328e2280e7009447280728f2b01cc01287948317028c0c580ed019a085c105823b00ca0b6498487d48317028c11d8aff031601dc16c8b1da27235e257fc0a30476127c16c913900ca12a4255818f0cd2172408188f919162bfc8ec83491f5e397a57fc0650956172447c80a3227243aa051c4a901451e3e7448231860a0c242d79016814708c41b7876700ee01d4051878f00ca12ac0c68a6d034e475c39f8aff0192440a57fc25913ef17243e54231814608ec03289f706e605b45c084ab046127de3b380a30f1e08ec255818d00ca175c5c087df14ae3f9a2ebca57170d028e2548fff041208ec0a7849f00ca46cc05182e7041a082c5a4807700ea02ec20a824b041a082c2ac855b0aba442c2eb92bb136126668088aa918f62a1c71741b793323932051d1b304121e3c05180651e7a180434d81b6814746cc104820d0416019411d8fff1692105424f8075014612ea0dbc14f093e02ec9d381b709051e3e0cf8766855b322c1568985259913462bb878e899b134426689f6851304941444767895208ec372c065163a03fa144c09f09a22d5205dc23b01761d9c14486e5276a2bfa144c289148f163c49942898ece0a2405780b1029602ec11d901b165a291c5a24aff82961b942388c248ecf333423c8767031a0a24076807700ea02ec23b823b05da0dc44998d79126e15741b982c485131d9c87680bb126633342ac82891ffe258457c8d7485131d9c6668ed1097603c4499855900ee01d411d8065093e12a40c6837115fe442c20a88f11aee0a2257fc18d223e2d2204ec3730982047c04e47678ece2bfc05d8adf80ca12ac7114767847602ec8ed86e588f206820cec6e515bd02ee0cf82c7017606740a5818f08c6377c05881d302521d9a6efc0bb033a33340c780ef1782256a0cec0bb08e246cc0ce40a3841a082c5898f9911e2028c7824ddd8aea37742b88dde8aeb15bc2b585691bc10d3e2ba8da50ad2368a04ec09d069d27de44d8faf050e1bcc26a498993ee41644c44b1da58e03ea05dc06526120c9c0cf818f0952127c11d8ccd017623e411d8f65163a096205dcccd0176398407d40bb9f7e00fc032901f01de156405d841521d24b148694e6181960334709c25911f127de4fc85b913ed222e11190f4836f43f40db4437924e3f0470981a70abe3db20dbcf81047610dc44587b2836706dc0d94dfb9cb23a1471d8de31ab9235e0d68ee111ae1752696d3971b3215bc72b46798cf22942188c0b900760c42684c66109ad33b622a84491cf1332e8178bf5054d26564ca8db8832b065403f40db8122036a631cd2d18c609cc6764cb39a32145a655c5851145155e6848e611aaa155c7354c81889a3a4a51ec51d0a42148c51e4aab9cda367c1388e4493770864130491d9bf632cc1368e8c922f247448b89ba953f32ac7354a499ce6113c73f4a3ba6222f22491ca9f1246332c1388c80924709d41378dcc923f247c49183ff1165289651d88dd07fe2922336c66d225d1d662fb875889d328942744671865219c230cc52d0c3117968048aaa85431794150467f894e19fa1aac35504b12b663b88ad88b97172c6b247b984761ee230dc61b2579197e2bf865e91b7409432443fd86264f0a1fdc8db07fa0fea200c8690cf90ff620083fc9d33054c0a1801a99833b7c74c42a1854249aa358c5610d624a3a515cfb71f563c1a47ec8fd198113a62748a2a9ccb0fbc1f887411cc925ae101896a8c3b3bfc1f8861d076d3abe2c38e15894e0e4a6e1c05d27291d867758f050ec1227e1f985ab113d155e2ab8e689b7f30fc5b18efe99f7325c67d80e11c2932ae65580e11a15114e7398d5908a639fa144c28907ed)) (q (ReplayFast.packedGroup 6 0xb6411d427f81964eda11dc0650f7e362a118c23106b60a4c1b4823104fe0d8409382d907f20c3c11d8065131243ca149c23106c20b649bd8075067200fc07b829284ff0d6c093824304fe0da4066823b01f509fe1b082a8846308c413f82f90482056c644835723b6199a17cc06507020b6403a833906ca0d241a582f927760dcc26d939b0a2e0d466d08e7d0522342a17cc065082a42fc3108bb284ff08c416c82f91a3232cc9cd8a5284630b64121835104620d941a4834b04fe0dcc07d80c901960d5447c4373807e3a7213fc0cd04fe480407d435185b20aa417cc32502b6224447c42a985b201d419c937b048600fc149cd7905f223e211dc03f22ed08c60ad835706d1085e12190508427090c067840f020506ce1ad812720fe414a0d5cbd3093640e20d3c49b260d059e29f9210828f1efc6fd413d89262dda080c3b906a20152051c5710ad23a0a03bc981120e059c477407580ea0524080819f00ee028c0328ad50eba1d143a9903111fe434436e8baf1716116c10b410180ee084c03a8fbb01e30b6489c407780ea052403b807501e202bc0588b4520ad01de03b8065261103c603a806500ee03c40d580a312561724256823b031a065c25286d30cb2069c5c08623066e19d453087df052503c603280770b921b6c4c7407780ea04f45a2813d032e04f403a823b06b203c49458101019a0dcc03b88ff0cce0d8c03281470d261b2436885fd0975051e0518065225e12ea03bc147047603c4945813d00ea01dc08087d106b208c417682bd036508c609e807700ca051c11d80f102021f4408380cd019e4a2c0be9291059a1564118901713ee0aa425687de81e304f4078889d00e90dce05190ac828f067c09ec075027a05240a3823b00ea04f4096833500ca3d948578c4b0f9504f61b9813d00ea02bc058814920ad0dce09e80ef00ea063c4ad413d827a01d4032914b236633ba0a3c539200104f603a813d028e1daa1b8c3050d6a41ea1b7c5a9076d0bfe47e826f0a550aa67288d551f1239c210bc5c906e60dbc74d897b17b9062e7228e6d04d637ba08fcb8705fe2eba063ca15063e26da04ec3df013e134c107408d93aa25bc70f89a513a62504305831f111501d60c5809d0552065c0cf807700ea05f404680c9019a03b4063903111fe48d466692910ce2156c7f7926b115a0b3443f8998818f062c154808d031a08ec10b80ed019a02740cf807700ea01940638d750d96171493584bb214a2c2c2fd40c7819a1e3c12c408d8316129404e82a9032e06340cf807700ea08ec0808437206223fc666929106e24eb435b85590ab62d3453685272216414c3d980c7202e047c07c808c886f027411d81010552063403b8b1c836710dc6ba418b80ca0aa42e4809d033e01dc0c5820b042e033407681b325221f442ac8af902e21f2a0d9c0cd019201942e481b321e6368c68690d7223106ce0328e1e83170aa40cf818b1f4e02740c680770476491c6bc83730bad062e154809d031a067c05184af031601dc11d81b3019a1f44410892725ca08c20d9c92900ea2d240d9825f1dd615842d784e1093106ce49480a304763cc4266811f0f724eca0c5c2a9033e028c032818b0366056c4fb41b38552028c0cf818b00ca06cc06689f683670aa404e81b32522157466688ff0146067c0c58065032e063428989590bae1382289c5c912f63a6c72541b3855201942e4885a813b0aa40cb819f00ee028c11d83f901e206cc81888ff199a092c2ae809d094a12b419b86b716ee0a4e4ac88f2813b0aa403b81b30496156466688ff01e206340cf80a304761794257829312523fbc837851316923cc404e902c8bcb065c05185cb8a7e25c2149c2a900ee06cc125855d00ea03c41b88ccd11fe0fe40cb818d033e028c032818b05260dbc1b0815b09c225640a5429381460aa403b81b3049615740788ccd11fe40c41fc8197031a067c032829312b213841588ba304d62e1a270c0a304762d24527429392f607b64c48e4a83670aa40cb818d033e01940d985c90da601940e085c901ea179459081ed1aca172c956857d097506ce15484e1066e03d40c685e516421f540d984370b961ab425d8df10525138615480a301e203d427090ad09464b7c29f8197031a01dc03a823b00ca17945908b49134e16dc4ae8e1f139635a473d4513964203c405186e489c30aa40c680f50bca2c8405184af01e2067c11d87d503662d2421b851309c23cc46858da1013a499a3eac85b05511b9699e81b3169210dc266ca551e610aa611d86e5055213340818af1127a0cd43ea44cd855212b4372823b099a239401e85971eea3ddc93986b70ab225140c48b6c928b01947f1905723fe025c72f48e580ca2394372823b136200ec0c48653256a35e404a894493632394266823b1fc649140b5932914c523964df84cd866a0aa611d82a9099a040c49e80c901962e4a266c2a917961b942668597007a028c11d88e50a7e2db40c489b091cb0aa45e586e5099a00f4051823b1e2e229a3eac539007635e2266c8e505531b9411d818f05522bc4266803d1af1133626680650b91133611d82a915e242bc7b283270fa90aa616c86e521d2063c0cc80a3211644e4615823b0a4e01942e480ef0552128c29f89cb2422044470f91ee85530c9c2e4841511f21d8415484cd1e55270601d8f169363) (ReplayFast.packedGroup 6 0x333469a8f6f04de3f7436d8d4e88d3163c2c08d3508d2356a5a3c469199a34d2559c0a500da0fe48bd462d9ec63d6c8568463007203d41f082791dc2311c53691cd00f62acc20f41198a7e07a408c446984e6099c6378d43007229e21cccd8f08d20e6400880130c59225e04d8c3f07a1154e1d48553112d045e08b927e9383042c32b9134936b0f5c26d41198e4a26d208bc119022e4512493c9c1202d1d4e0ca8926841b082c10642a98ea60aa2188c19506211e360ca878c815306540544b298eea2ca2338c77f0ce12d1601c90968fe3034c96540fb80ca03ea158c24d05621dcc5d4471983ae06543f8416f8e3205ba0afc23502bd1e0e2d2878296531bac9774b238c9a0d54323457b8c2e22ac665437598e6365471d829119fd0d4e30a829f80ca44a213fc8230829069e0d38f808367421c0d98d41089a37520d9c44b08b234ea07dc60104fe090c59180cd00ea01fc0d980fa84ff01d403f860104fe0d4c591829f019a0dd46be835b1616208c24a80d486a72c8c85f8cd104ff15ec3008b23164203dc07a827f225a0d4c85f841486a741fc37680f7019a01d414f825f179e12dc38e83528af718042bd835b20fd2c8e300835b211d2c861b18600860f1b6c1834b1da44a2f644bc4b1388e2091257ccaf915ff01949294af986c21804198835f01024c8405c8fa918a917f62c391548807100c691457b80ea17f22b7c56f1b9a15b46dc456f8ade15ec7584af1895a0202574c35913190bc6176922121f5077e88784c50ac63ca422181df05e12b861ee84da95bf180456ac36301712a963008a9d86c63ea2492c5a712492a0607088c094f3017403e499d8066485238dc5df098a3dc496e801908861d0c2ae871b0c8243da2d1c57d133a17042d18a6694ab082c770861c8933086424c468f8d1e2362527c20b040607aa524c57d0dcd28667988abb11312616331813c861308441848bf4855b322c4c292610559241e483804c942b156412e4a0f941e33047564a0f941e3a942278e94941f3b7c2258e928ebb065401d81491301061e0c38195832a0b7c4058bca832b2f040ca875c93ef115c09145f78b0a17dc72949eb832e282c97584b924fe016c02c82390fe1249e51381e5124d01be2be8a6700dd2716967857f0cc63f6a4e0c0cd0bf50fc63bf901887df0fbc15083f0841b08241068b12936f01d437249b18bbe451a4d3c2bf0d6126662f491ff040e10240808fc886971d1c39f821906950c7e3b4831f232d176e3908473153a2b4c54685db164e2c8a450c8a119691b9e2ee86e684fb09f467d417f8c7a15f40bf83bb1e5e171a4c7c6e50b4e298a4c0c0750326062470d49718b064ab2233c4671f7125162e48fdd009900d601a81971cc524ae02e8929806601f2493c1931381249636d8fe4920f40c432448fda3aa1c9c4894073938a01ca477c583263d239604f807880170774005895a8d671acc1b748ad900e4ca2371c6e31fd121fe2bf86d308e621fc3e6489d8c164112445c7170e161a44299487f8e2e1c2c28d8b4690bb01947ee882181020132405c19700fd1fee6db8fb10c8d1f56009801722924ef23e5c5811fb91ee61c983950ab231623d9c58125591e862a3879b806603d423e46219e0a26143108aa519151e3e09e80528ed7202c1c747459afe33b45244117822e30aa387caa10e511b9603f89be879f3dcc1e781ea8bef1dcc2bf87090bee18dc5408b468d6f16a401b91fc8d6b01d46294693a0364e92338c40d1e35197e7248d4f1a0238fc717885d1c9d015e0f28056882b364420a46598cae042c5704623881a3ce22fec07f01fd17ee03a807f020501be915806f0bf5179603287be8baf1a6c6ff45a980ea01fa2c8c57f0f3515a693584ba8a871e84072452b80ca497a28bc015002201f603f807500f91386224886489b714fc6c89178899b1b4c32f4499a2362864130443793a623041ff89c886ab105c1aa82b117463a5c1368a7886ab0d5420bc63f0ca50e06009801700f90d5683382dd05b60d548d680b9037e3cec16c82c706c62a3449283272642330a1b9cf0507ee082c1018211141e30ca1aac499070218e4320837305b6105c21b82d9008e13341aa8327064a0ca460a82fb24c62f8c569874b00aa1be461f834d06b22eb21aac4170ec20d541f08d77205a208c58a835906ae3d3433486cf1759134e1bf8542899b322c41093a110023bac24b8b15064e0c9419480530972150c241449986e60e0431c853f0a8e190416d843705b212642668c1505f62a34569874b00aa15943fd81eb099f3ea41a444cd8b96129c254833889330c949918354886f18e432085872662003c195907500a90e061c0841e87bf38e465082731b290e0692982db06e615141ef85ef0c021064388836309322c141c0843689330fe4310870e886f1c445dc8b0a87bf451c998874b001e0caa1c0c17d0a7e12a40b38e9b1d06356c6868e7b1cae2ba45be437385b223e21b4cd7717ca0f4a1aac25b266e20fa145c28b192d0d2e17d825a8693338c62a82731a190be67758761099e1262154c807065508ee8ed80fb019a199a046c08d046a0d7c1ac807506722ca48a591db019a199c9bd408d811a08ec1b0830f04630fe47f3408d84760d8409382d90462164447c877500ea0ce41fc806505f601547b4825701190a4e79b8e588477))) (q (q (ReplayFast.packedGroup 6 0x187c783499f838619641ef499988a6113422c8e788c5b0fac3d240f181e218b20efc0f103bd030e07880c2930b03c44c2499381e2266238dc0f10e35261e07892508d1f03c4347407981e201e24c0c0f113d501be078806e8bef03c42fb45a381e2168a4adc0f11301015e0788056801703c400548e581e2239204cc0f101311d4607887508d6703c4359479b81e21e6a2edc0f10bb521fe078887e911703c4445417f81e205fa4abc0f1164d1e8607887a0915b03c4456462181e21882266c0f109990dbe078836e85f303c417c423b81e208ea1b9c0f106e50236078808c827b03c409e410181e204024a5c0f11581235e07888d6926f03c465548fb81e23052336c0f10cd9076e07881da91e703c468e41e181e207820e8c0f103a1239e0788e1691b303c446c48a381e22daa0b7c0f102dd223e0788de88fcb03c43f2487b81e2345a438c0f11509219e078895690b703c465c482181e235222eac0f10ba9057e078815e900f03c45bb480581e2256a218c0f10861081e0788206879b03c41e6478b81e21e2a3f7c0f118091fb60788b0a8fd703c445147e381e229f238fc0f10e3d1f7e0788c9c8cff03c433f47dd81e235e23e8c0f118551f0e0788ace8f4b03c4536479781e226e2357c0f10d5d1e3e0788b5a8f0f03c45da478381e2312a3acc0f10eb11d560788a3e8e9703c454a474381e2201a364c0f110e1001e07880068d1703c43cb466981e21d52333c0f10e95196e07887428c3703c433445c581e2196a2dbc0f10b6d154607885508a6703c4299452781e2149a28dc0f10a3514560788514898703c4261459b81e23bea1dec0f107790eee07883ba822303c408843b981e20ee215cc0f105710a8e07882a280ab03c402a405381e2014a292c0f10f1d12ce36984650b210fee07887730dd60eea19bc6db0b9d0cbe5a587cc84ef025403a80b904ee0d6436886c90c3628e213bc075012a02dc0198f3b017242341199245068a09dc5c4825f18e909de36987cd0ac60d645a64257888203c4949852484370cdc0788e01059e1ab40b6879f05a2252c1978257025a08142cd827704364d1a13bc32f1aca380416886ad02da1e7c1678257025a081425284ab12fa166c25680750f66256476e88f284af03c470086ad02da1e7c16882771aca0cbc12b84b3128e2f240cd866700ba41bc4948a670975095e70082cf0d5a05b43cf82d104ee12b46b2832f00ea095c5e484ab094a25f46e180d512b2208c1fd841d1555095e3c18d6504ae1ab402e816d0f3e09dc03a85c5125233144cf868a8f071ab46b2825700ba38040b6879f12960cbc3bc8a350b7e4d1c2358929157617a425d467581e219d20b2c74702c90a7e14f87de822f03c408b474d81e22c9c5e4470b9aee1052111c0f116090886110822311f601d445e46ff81e208cc51b46fd847e3c02377c5ef25ed1ade2b887dc8c4f042c4fb420f81e216841ee8435082a104453e84950a8a083a21ac3dd1bc903e6135807f01f2216a03ec03900f903e61358a47086a189c17282cd01f111f60788075033611f2351c4ad09521a72313c8ff04d503e6135807f02fa03e4596460f81e2292a21ace9704d723e4135843504ea09a46f9426b91f23234656826b086b0b6447343efa1b64eec1f743198c2a436c6a2425380ea24020b8c0f10631051630a878326ed032e0e187af0f323ff40388134819303240a280cd007a032c50a824a828b032401e8fe101920b6401e87d102e2094c07680750c1e163c2c1843511ce2d1c0a280f8886b01d497984348c1f3dd40644253859a032606680c900ca094c1508a11265a189c078860e8c4f094c06680cb01da03248be88f884a703b43e9862722b209cc06686a30b5623340778203124e157c4c9862722b2033c06480dd1b4a3634315825307a23672351c0ed11f2189e07880ed0fa603bc06780cd0192080c1058065150a102c43d862704ca261a313c0f108220f44964860f8cea281a295c52b083d174e5228b7e823f06040e1813481e3047c0788b86823f047c6668b0e832b0194591411f832a2e2c89d913905ce0b6408f45cf80ca20822cac10b0265144629f8473140a136c1f18511095e12c464586d30da21b5435a804d221615642af92970c8d144626d83e315c214fc239848f092e12541d58595156e173c8e586d30ba649443aa841f0e16144437785852399174e239874d0f7a45c22e7c4730a7e2b8424784db07c612542ca8ab707ca281403a841f147e1d3488e91710e42173c026913911de2b922e7c6b72271165649b917289a3169c600436b9fb6185c3588aec8683123c89842978eda29720fec181235106960278c7e82c3116c681404b8ae2195c01084d11e4e4c2c37f86fd1006012c40240c380ca1724046408b8c4a17d2025cde3150e087c3ec916d034a44dc32b810b08b600bc06183410ba61f0c02587a50b2a3d3a025c04b01161e1a061c6a306d60584085802f0fda1fbc3f587e3111e07f44338a8b2476030c2ca86270b9e0a5c3074879821a21e244ac0111ef91e963d288952475234e70188d289a3134465d4b55a67e22d23b2c065118101f602f807c83e30d8c4a041c783e221547b581c68c6b1d9431a4b53994638fc7208e4b26a23f5a5a4c5611296097a5a3c4b9096a3e9c798887c88d311a45a3893318dd2d1e2348b471ab6) (ReplayFast.packedGroup 6 0x15c5d88bf9079e16242c3915f00510f4e28f851d16fa11544964029955a2e945888b8d172200a41428159088e11545cd871b173d0f3e2ef85ff0c062ab40328a9c877b029c40b90f88657123c21a4285997609ae79f83a0813f027c53782751679027e138826f1531015e5cc8057050a177c2ff85891eae0cac07a826a80af46b45c68b9506560f3c5d8809f050a180437d8057088e2da43d1881d105e212c9bc83bd173611845cf405781de03dc2918057080a103c4ec405780ea11541e98057173d0f4e22d8ad6879f46b460b8bef065601d45d883cf08aa113c22d8c2d1852289c57743cf813e2dcc3d1881d10960a1430086fb077a23f461643bd8a3e1474279437388aa116c57b432b95be0a165cc80650c7e2e94142901d16210a1613993d314f5027e04f8b9901f6220431f8b8904d729ec58882731749027e07d8ade81374da41ee809b013e17b420a41db806e29e20d6c5230a424d32066c09b11c902c68788372815f08d403a807f035a033405880af050a3ddc7ba8ef304d615640ed8926850b033405780b100ea01fc18781ad046a263c53189271de6076e0778804819b06b403a807f046a0c3c8ed91b322960ef406681db132241ac53141db8f3e0b3439f874710f60c120d7c07500fe08d44f541ad86be01d44bc41698a0a1c2a0a5c80b128904b61db83eb0b3503661958406818f08cc03a83630952128c0a48169035a0fe429f854503b61044063840d01b228141ca839326e600442ad81af07a63c14229814a81b30d7c0d680c7081a0d8c03a82330952128c2a281db082214fc1fc8169029212b406c81eb035e04b446b8f051ade052a096c363029206b429f80d9046607ac0d78c25018e103403a84a9094615140ed841107f205a437e832710460dc40a582d11b7503660d6823301b205b429391a3025903660d680c7081a01d425684a30a8a076c11984a90822052429f828525ba25746b58513035a031c2068075095a128c0b4854503b6036411984a90822052429f828525ba25746b583e706c60fe40c7872b02950a160d680c7081a01d425684a302d215140ed80d91e760d8c300885323460f3c2ac855f0ac20f4c14284c10776159413544c186c60d647cb43cf80ea06b425684a30a8a076c11981490a7e12a420883cf12ba35ac52243cf9eb62cc445140d981b23c144788f5b1146187c59840c780ea06b420c80c70c2e15ec0ed85450292128c25684a904663c1c44683cf09822c5403a857b035a10640638617046612a425684a3029215140ed8f07111a0f3c0b6872b098240149a08f6c879f106498a861708220d8c1e79005115a3f745a581af1f2a321c02a43cf86c624dc26140c7818e05240d6853f0466076c03a84a90946151420882dd02d7114c4e540c7829206b429f816b046607ac0ed83cf00ea12a42518545082212b47e590ad06be38444ae8d6b018d05ae254908b03a605aa261cdbb139505ae2bd81ad03b608cc03a84190a8a0d8c3d2861b0982014c026816b06b2130a2bdc1ad0a7e05241198075041608440f58751029206b429f8233041607ac108852700ea10642a284ad0f423eec37e83590c2e01d45918aaf0af510462db88e707ce106430b861c83b706b42a2853f0292128c254823300ea06c493881db0822063c30d85270b421f5441045a189ae0f846844411835a052429f927103b612a411981b10a8a128c256836300ea1e848a492451042136426b889b082248542e2840d007a0bb42c889be83b71d242d0914e835b06b425685c9035a052425184a906c608cc0df807503b6140c0d8904d24e24dcc39e84d912fa18043df9149226237ea0edc1ad0292128c25684a903b6281491889d3139627542dc91ee83b706b40a484a309520d8c0df817d03b625f421f843d00262cfc1ca8dfb1d3e499470c41db835a0524254836303b61efc73b90ab1931076e59081ad8292128c25684a906c6335c0d6864915a6076a30ed30124b610fa0edd069087a176464c41ad8662335c8598149094612b4254836300ea16cc6da832f169610f44ac89e9118627844d486a1045a0c7a0b4c4a90466128c0d687df0ab20e4c2568363068a05a42a081db0292256452241ad83aa05a62518233035a05a410583e5142105a625181ad086a151425483630466187402987e3000e05a41f1882109ae0d64433461d835a15142518363035e06c430e83b11f2e145230ec1ad0a8a128c1b181af0362219c1f18149046612a400783950b6e12b430e87eb149518760d683e30a8a128c1b181af0362219c02f84ad0aba3e54096885a835b128c254823313761a040d59373072a0e4c10581ad0362003c2ad83d30c3926ee0a484a3046601d44dd818d00be442c64d855f14aa07ac019860e8d03052425184a9046629740f59271041616dc52282dd0d0129761198a5d03a6001a52ec4a307660edc2af8a55095a12a41b184a3076e0d142b083b3031e08cc2a4873d0292014c1f5914f087a292e3408a458952272a4ddc2330a921cf40a484a30952068429c8fcb02d647fc6128c370abe158430e813d09b23d6a261c4c31f2e26ea51fc77f0c8d28de1f2805f0dfd284600383b293ef40c417649eb81fe019430081038192040a4ccc5f3183d17b62a387e28acb08644dd85651f5617b2229c4531332355c2258d5e9373373c0e18d3a8c3f)) (q (ReplayFast.packedGroup 6 0x3de0138ab5176200a45fe815917ee1c04047851f0a3a03dc0e5d14309ed03de5d8802917fa05645fb873917d6009c55a808f109a222407b81e320f103de5d8882926f22fcc3c48b9900522ff40ac8bf70e722fac00d8ae301ee0cac5f340f78a46148402785528037023c0ac802700522ec400d8ab517fa2fdc54180f70e7226745f540f780362a0c0ac8bf7004e2ad40478bb108b2112c57181cb17e5006e0478159176203dc00d8455089e0dcc54b8c3503973c7401a807b80b6016438c401b81ee023c0ac80290036310c54b807b15ee0b9459b803101c6307404b9079039a075c0a082b880f700a40ac8c43011e00bc071899d1839006e07b80291762072c01781e5153600a45d8802f03ca023c00d8c4912562d8474b8be104c640c45a0401b80662ec401781e500520a14608805f00f605f40c6819b0a4e006c0838f888397023c07b81f903960b9456b41cb80522ec45a08acd14de072c78e9133108e017c5818789079e2c920fccb9900522ec401881e515fa1e3454d40f79762023c0ac802700522b245628a6908aa2dbc0e581ef108e00bc018878915464d2455383cf0c61023e07b808f03f22e6207bc159171a2ec418d80f708aa2e7a07bc02517322ec40f780e301ee03bc0f28c1d041e30340d68f3f197507962bb81e4863700a45d54207835a3cfc79341f981ea29ea0f7cbb10aee009c0148ac9158a07963b581ca83a300ec0f2847512b6045a0acc4351731038e9b188171f41023e0138aac8087111c8454027811e2ec40148c3101c630a40ac8c2d0e020f4c5f7802715de11bc1488b2f0b1e010a013c45907ce305c380828f16e602842f581c3004e15c432c9189177905660478029186205641488b2e82b3023c5d880291862038c614846102b207448688bee83a3038c61484610ae2029428f85210a3a0e14793845b0822200c40484c5204e1e243ec88691482290c5de848f094644dc4988c0703de24820acc08f05ca2bba071c0e317de2dbc9ef8c2c81c700ac9b3408f97620564047802b26ce2e6c5d8815903a2023c0158571071e0a44404884b0396200c3c480e30512081c6068b37035a0f3c54b81db16b9038e0158571071e202442581cb077a14742608c1c811f05642008b8d199a023c0fc80e308da07440ac80291762148428e870105220a3c58488f10a1e2ca428241f9999a108426f8398811f2e342008159011e3334071c2911655023e5c6840103a205645d885210a3a3bb40fc808f0636038c50d841502ba0c6c666845326f220b442481cb08e211b2229c49f093a30241e78b5908a630e42c085a70f3a10242e0847109ba1362229c521074e01fc54940e38936038a18dc521205242b48558c3908a62a4a047c79311e2023c18d828f16e90c6e24d90aa83f3333440a882f10964de40e5839883df0c6c0f781f90e5e14841e787e114520e9c865450f942e10bc50f45058a0a284a200c1d1176205642008b8c8a0b147c290851d143610bc51044c188c214fc50944018a4645a440e884b039620bc9bc851d080230d41488c27166d07462608b8d17620564015936708b62e6c0e88ad6879f148c290923283a30f3c2238505220e124c0ac81d11cc601041488b108a0b14fc20a811d0a7e147c28e814d187e1f0c2648a2083a3047429f81d1082a054461f43cf879e2e7a1ccc2910731130622390d1079e056421a846d85222cda229c3a718110f3e2238bb108aa11640ac8b8d21a23be41488acc82b300a45d8815917fa0f3c22384531886116477c8afc88a700a48688b412052181c2368c48879f00a41e78c4902b22ff45d8845318863be46668afd1682009c0e183b31876118c856846d84e62a6a229c51d080314fc23889e487cf0224291851f07cd0f3e014815917fa3bd42c08afd234a009c62181c3079d0f9e9ab83c6879f00a477a8afd17624f1461d83b3a3164de20accbb10aee00a40ac8c11079e30ec247828918460ef41f3844708aa2bf47dc8c4308da158488384c903261f7a144c48f07ba0ecc51e82890a8e001a1e7c02902b230445d88577089e0ef49bc8c23105e2b844048b7d18850566014802b176215dc291851f0a4214741248159184630ec1038c4316fa115440188090f12212c0d683a309ea2a6c02481c30b523c7457e439996562cdc1cc8b32840f147c28e84c50a7e2882014c3cf00522e3202bc2db179900a65d885770052092402b8aac805300a460b8bb100ae2af41e78beb040e2bac2008c1d086b1474202c53f13a1100628f851d16fa115440188090f1220a4425937909ea30640df8401180606b401a8a8e88030f4c22a8b7d100620a49bc8c190df62b4c511420780522e545d883cf00ae00a455682070ad60f9c5c643c78a3e14749ad42078822101410383c7082e3082103c45b08b22fec5fb857d0c7e168c03786cb225a4a0c10343c7878e15dc1de43c781122fec31f85230a3e24545fc86fb0b9a281c1e386bb08022072208cabf182e2fbc2bb83e788b60ef21e7c02900ae2ec42c383e7082210d460b8c2f079e36d4616443587ce105c5d24411957e101620b8ac687cf0e6c56b8057005241a42238ccd0b0e24cc28f851d234e1f241f382731656143c59b43e78a3e1474547850f152d0f3e28f851d014e2074417884b079e2bbc22c935a879f010c237844726f230a2014cb990bbe) (q (ReplayFast.packedGroup 6 0x29c00080bb04e22c9205dc09b001102a60008009181e30bc04d8a98814f00242cb801a813703d4014c029011d024e228935f110d023e07a808f00663bc486780c7146e1052047c05f25d501ee00d8887100620a407882cb15b501e60338017007607340eb87e4800b01ec8624001800200145cd404980ae2e32002c057000a2e32021c0f5006b468c014c091012601e200ec2751631001600d8b99000a15b41d087891006479c01a82eb15ad001600d8b990002010c40a88130f12212c40d8803200e001400e8b3d05d62bea00ec005200e006c232851f0a3a1b4c266808f0df6026c2b99363003a00a4024409b80362bf41758b40803b401c00d838b003a026c59582eb15d5026e00485230a3a025c4e889c9081e02d2024c9cb003619cc39b872f08be20d444986c313a9001600d84650a46147c01791e7071215342b98457077e001404780091846077c62140058012001461040438012148c29081ad074601244948a7a806b002428e87891006401c7bd91e714de2b34054803501d607344e88239054500160ef8c4080030024000803f19b2006a000c0050002029c5714001808600149ac883110561ebc40883cf169e148c290809b17f602ec2cc817d00020ea205dc52317f6459c03f8a828087001400d8bef0012111c0538043089a04645fb40a7800a2fbc00480a701e220ac40883cf169e038c05d8a8281c7006c2918521009e0e9c1d48bfb0b26254a053c01b05ae2eda021c009003620ec5714005800a1124228804301e220ac40880a680872b5c004801b01c6074402140e380360b5c5e1404385ae2ef2002c00510061e244149359014d001628f85210086109c21280050a9e0e32021c82b1022010c053c3a1079e002400d80a701c61b4c6bd85a915a211ec4c040e380122bec6178b5f017703d489940a7879e06b453980f7013735ec00d4043905620441e781ad0036010c04d8a991af629ca04dc043105620441e7801b01362d5c6bd8c2e813700bc021882b10220f3c004809b12562d7a04dc3cf001224ac0478fa116c1023e124801a80132e64412853f0176029c5cc8aad0226006c28f851d173e002407181c309ea211c4258829101207947d1900d0236026c60786d3011d046e0538b9918220a2461d40e39732029c103801b15ce3e1408d8ad114d609b457d802b8afe1b4c8154009955a044c05382071732006c071800915f61b4c0478afd1f4605bc4014009955a044c01585230a3e148428e81c309ea211c427884b0f121ebc40490f90a960ea4004813882372e644128545014e006c1ee805f1826326c8108d890f1e146c24d811b0dd61a7205dc1130176115c5cf40bb840e044c57b844915e6056457380e301762bea0b7c789079e35ec5684159814e0a245cc40e3822615b4556802b04d60e2a05dc01b088e2e640b784cc814f05641038b99155a044c00d851f0a3a029c60e8aeb0386115c0fd84f5109620248068fa31842308c369863f0bee12ca053c159040e2e6455681130056006c053881d109602ec07181f9041e0926369863f0bee01ba107c113155a0ef42b6820718820f1c57d40bb955a029c4078803040e044c22380bb041e2bec2b68248841f2e6400d84cd0da617dc10740bb888e05644128b990226006c28f845708a230d41428c41099a02ec1b192310946262c4aa4285822615b48f340bb8cc615142bf84cd0da6382437580bb0a66124426e427988a24d62107c20702262ab45758afd0ae60922103c2e9003507e60fc8afc83f7147c28e8c1d15d64d7460c41f998860f9c61141e5889a4d620e5c3bb0b8d044e089805715c62ab40f281cb17ee07be0e189408397072c29f81e5003611cc6d8801a83cb072c28e84050226147c0f2823903d606c44e741e58226309400185230a3e07ec397851d13e627740d89271130e07ac48488c7046e14d44d641cb803628145f74113971a120400d40f7874206b454c40f18cba044c216408f8bbe17dc5e24057940a006a021c26b2019009e288801b804e006c5564029837e13e200dc01b0086006c80d91eb211633342318057005230e41398b32805300a404787bb188100a60148b4104e63122047cb6f1761015e00d8b992116118c8f5805700522ec428f851d011e29ac57e8af315ee03d49bc87010e7220b407b8aea811f006c5cc908b23d6023c07a80f10036422c2318ccd23d600a45d8851f0a3a2ccc5a08b3726f21c0439c882d165603de4248279037e13da078cb9901ea006c845846323d600a45d880f7187603c461a40f7805a147c1d98879037e05f488a40f19732006c8458463203e156c8f5901b00522ec439c8b6f01e23062047c01b00522ec42f88a9b16de2a5a02bcef900372ec40ac801b011e03dc5fb845915c60b9458f826f00ad03de047801b02b22ec422a837305ca2cdc13782db17b5023e00d815901ee00940e582e503f2023c13781e4811f056407b801b004a07bc04781cb007600a462180e3242a30720f2cbb10052079416d8be08397056407b801b004a2ec40e58285040e20a4107937900522ec415c81e517550ae65cc8029188630d4071832b18390a1607b801b004a2ec42bb8c7c841f00a45d88c0d03ca30420fcc02917622cdc0f28b40839700a45d88af703ca2bf207bc08f02b2009c0148bb10a3e147455a8bfd17ee1c0407b88470395) (ReplayFast.packedGroup 6 0x118c1fc85ef0c92499473a42799ba20a4469441758b02169477b85c7001e12744b240e1999a28148458393072a42ac81490ad0ab2003c1db848f02ea33ac6418dd101c218ac0e6c76513a505d673a82730721059616082aa82a309bc727402d867600b42dd8d0f06ea43ba0a0c4ab094a1102021c0431da233347994139999a251207bc5391dea013207ac3690ec1019e22d8e5680370c3c03380f519ca03d43bc8067061e006c30881390502199c2ee80f6827303d4033830f0c22006c3bc813917922a8435680f786b203da09cc06701ea0c3c179874b003701fc18780f500ce0d8c0268ccd0b0e1de477c8ad30d2a0e5c17680130035019e03380f5861e4e0c912406780fe0c3c033804d0b4e1b2c09c85bf061e01fc033804d02820c3c36585bf0ef201fc033804d0b4e11ac3d480f504ba134465e800f02ea018455d8f7d100a12ea07ac07f061e019c02685a70b7e1de423584090d9603d41b1815107722aec08082bd1456467400282cd008d054618786cb0f521de423585bf01ea01fc033804d0b4e0d8c7988a010612322c78388230bd22d34612918109b646720a0cfdb057e0daa09cc25b15da33dc99d86750f52433207ac07f061e019c02681651fba160c9a085a71fca0a140aa814102a23fe425c84b5027208e40bc881901e9059618787791f3a4c72033c06700fe0c3c6668a6280cf0a242de87790b020d8c18781cd0c76406c13c86ad08d6102477a91a5184a28041dc8101268e36f40b28067082907360e6827984f24ca20e6cef505121ab418787790b020a2c1448779061e33340e6428b8536192c59d84d085130c3c14285811dea4d047ee830b1132082425b869309690a161af887c84fb17cc3b142679bf2099c745423d81f6414a0ebcc7917da315407d828a80b739b413a8ca680b3065c02c805b11e5019e34a80671d5e351a0e6c6d30d960bb433387ee82f7045412c40a78bc208f4143408f9396201c3a240678b023852031c54324b900163bc806500ce029c79d91492116023c2de85bf0c760db433a804d0da60014204806320d6105432d8cbf0076130a0b2c1290862179c1f08fcd0d5a3c1c41f412987ee3c1467e4005800a18ec429901b0b7e00244f687790cea1b2c20481871aee0fdc10582030f3621c402640a7811e406c03380651e764f4c253804d082a3b64835408f80ce01e60048ce480cf1b6c19a832900ce129c84589cb00ca452479d86d50a7e12840bd83112421019e3bc80091889018e3a38165147100a636e8aa10d5a20fa002c0650ef200a477c800500c631440eb81cd0d921d24033804d19164cf424b80a680cf00243bc86db0c8d018e354827d00f2444a014c02900121de403284a7093a12ac2958c8b0c8e406c19b40298012019484580290032005c8a2808f18261de400b827d00aa004c85089ed06c6191c8ff85bf0db6268c204804d025204046de402980c6422c3bc8065182609f402a802900ce16f42df8fb30db625948ff804d05f2264c6de40678ef2018c60980090c8d018e032806700c62014889427d8e8e1aac1b74279801e3bda135c06515da0ce43c08b22830f015420485d4800b061c002911484933a141468e1c841f019456a4207a3aa343a0fdc45b1b4d07e617683590b89079625a8ce1095d077e03293d283a33a5c03286d32682331417393d303a23ccc9c2933302fd074649a8e970afe1b4c42e8d7b0fb5015e02b91ec812b025486741ada0e201fa0b7c21904b905666e68eb11d1a3b1c76291571d81036685e8bc68097036443d40018002012a09dc00110c104e60f184ba805b00b47f68d98805b00c40168d5082370174780825a8233094443d41138e86097a07bc83f0b5e097c3d38bfe81eb026414340f184be03e2075cf1101f1038e3a289ca819b05b437f40bb9ad619448f140a9846a17ea053c3e500a5027e30a92c9002a18dc309861704ba03e204dc6170d6236dc02640938bbe01942fc87270126185430b861325923c3c3b38f63082649f437888c112de2634066827c812717e42ef87ed26221e5c326405793a201264bb8940806b1194898402b8cce180a004c0350056002436982f2806b1b54004402b8c7200242c286690bba277a013c853082900268d6806500123cec31f8639006a0d545508779079a013200ec80506c9006e36e86ad1285002600480f9001204ec30b80651e763eb2005c3091e0e1342004c6370cea16f4524400383a6002a000c001015200ac00d40018002000c607809b014e09cc59240038012026c053804900da000c49140098092026c03680a70012027c5ef4009801209cc04d4009804e007402b809b014e002400d85230a3e148459e8b33166e024c2248acd007611ec4ec89e113c60eb41ee862e803b012404d80a70176007459e40bb813601b402493a1191d01ee232834080af026c053805717f609cc58f40498092026c053807b165e09cc617407b8036148c29086d5004e0b8c03d8c4115f6115c05d8c3908ca123c1a08a33096a04941f2861a8177029c59e8279105e2024270407b80360b8c01386d5013602ec5cd809315ee112403d40bb8012006c291852108ca123c1a089db095e12d40098019081e031c05a409b80360b7404d40a980022e4204dc001001202a453f8bd701362f42054c0a7013e00040548c0700be24a400440a98152))))) (q (q (q (ReplayFast.packedGroup 6 0x3944086807f02fa3e2207ec0fd021f1b4c0e885c881fb40c47288e7108b615dc74b8e450b5200bc82a87cf00fe0e04719892b0b4e19bc0a08fe5141103de22392111f8e1d1207ac79527323202079c7ed0c0103b60e781d900a5032e70f85c9209d02b680d8581072e33340088417019618ec32180ad01d719d40e540cb8b02032c9568ccd1266298a070c6d70d96061a065c6db0b92160436d85c70c860eec1cb84170022333480d80ada66612ea04ec09d012e0a7c24d84a9094e2c4c0328901264227544d2868d1399025e04e847108f2118c0018615224e436c1fa820b01ae02b40ae8f59012e082c26c87471e3200fc10181eb0422000c876906b268e25b407b830f0662015a056c003013a18541fa93771c56157c2ad85e7015a19d42e340ad813a000c9bb86151142192204ec0ad013a3b72056c09d007e118c2388003053e4b5c1c1874f0e821d240658477015a4eb474b80fe819743b477b8c6b002213642ea40ad8e9e01d401f8003251625b204ec471007e126c25484a716260274772875b244a24044e689a502c6420c03680fe813b000c21b84711cca333401f83ef136212ea04bc649196e135426c820b1e922b2a01fc03f0b524f4c01f407da4c621f201fc03f203633344df403f80fa032c8f580e100fa00fc66c809706c61bac8d691b9015a42bc7df903c812f038407580972116105423180ed00fa03bc1048003007e407c07081b900d6156c05686cf0db20ca404e876081db3efc26b409781d6038401f807d05b201d4187901b000642bc04b846318ca156407c89270482245c529409789b2135c3a4809707061982075c07d035e01f407081b12036407c3e8855901d5038680d800301c203b480f80ad082a156c19480f501f103b6070807d05b2406c0019317053e27f2070c07d019701d404580ad127a260c19c82430bf600fc8f5901f1dca156439f8927061902b603e803f19b2406c998808c8117129c845407da03e156401f901b017203ac03e4089824a49d203ec1dd0c1d017e6ea828d1c51000e03e901f0ab247fc845803f0006017c144828501e603b40af87dc800701f48d680ad000633346c5407d8006022c03e8471215641a473b407d815a333403e85871da20e5c007808901962e3c15285ab1921037654683b6811301f42c38397001e0224065c71d0e220dbc3c784950fda1854941408980fa161c1cb800f20d23be40459075011218045698a8d09aa3f6c1db83b5092a126c02a939b0c82293c1f640898bbe161c1cb801107a20fa400790750bfa1c74359407d815a022c00180891d9e032c03e8cce819733341398dd2815b05d481440898006333485581750112322c144890a811342ac0ba8479088e02b40018ccd140a121403e80fd011234c41398c66811328146668003011602b4855844708f205d4242807d01fa126c070810f035612f404480dd0e6a273a044c4bd011219540658425105a206c1e083d7053e10546b941ab84e63b0a087ca05000602b4855844708f2121403e810f01c331c40708cda821f3bb48558447021e037476483d51501043e6ae80cb8caa04340658ed681fb33c469f8de101c3043432a842910621ebc41e40dd9a6607bc6af40ad8116000c6668dd91d9642ac0ba8ed304e609c466a8e971d55022e24784630f71000e03e8a05199a0384001908b21562f4c1c98559072a003c1db848f011612548ff80110ab647842f780dd19d637241f283e3015a06cc4dc8dcf12821c0450b8d8106ba0a1a06ec003211642ac81483930ab20e5400783b7091e0a441458d28815b14fc38f81e0811737541488d2a8007022c80f8559007e05d407085ef015a06ac1f283e323d247fc00187d100a6444c2a383b7083e209c24f8246815b33344fe408b82ea11c423c80e1199a281404580ad01ba372c1488d2281bb03746928ce904e6317a06ece711b3e1c0456e8d54815b022c666847902ea11c4231844701c2281477681ab07ae02b407e80dd1abe070c4a08735235e399a06ec447073a15c438080dd1b3a2b746a940fd8bde33341ce8a2d01fa339c06e8cf281fb333468885ef145a0e7406e80fd1a41037638086550ba212f48db881d101e21a4417884b10de218c215842509e613ec2fa86a1021e089424640ad99ba318c2f782911bba375c69e8c851bb6371c08686550ba202248b4881d105e10a42428c8b0f22361a045c47108c633340458d270522373a045cccd08c605d413c80e10516022c0568eed05223712056c2911b91022e0708463199a05d413c808b1b9209cc664408b940a111c2318479199a11c40ba8279051602242e885ef0aea33741518dd513721c040d583d70786207c40e880f0f32212c43780ad09fa0374296808b083d06ae0d58414854709cc654428b999a33ac140c27318c103f63af8273267a317c1ee8c5c81c303840ba80fd05021bbc76e4285968a127c1444281850a01f485340fd850a03841fc849b03560a0406780fd051324cc2ac910a8503038423884a9168a17bc0ba828b094e0a141408479088e333450285ef069e0a8c70f828885470fe454f88d31cf50a160708175050a11c4666807d14a50a2e0d5877f0c450a1680f8567050203840ba8479088e281414282899ab63a0c08687010caa23dc07c8885191620a48c642858c5603840ba85ef25ee274a140c0e102ea) (ReplayFast.packedGroup 6 0x333437241cb999a26da0e2cfa70662107a0e1cfab1f5901de03b81b3815a40a404e802280ef281403b8ccd1df2032c0d984710956025c4e882ed055e2a848dc905b1202275c4d2822b189e4c3c1ab8941131a13bc19e8706812f0fe404b829e8367281403b8ccd1df20e4c1ca855d0026272c4e881b30ee21df44eb900f134906ce4e589d115424eb4235925503f23fca03bca051df233341c284a7095a12843bd902921560e5436e93ad00261a7c35681b309be240403b89cd1396122c41b883308ba04c40fc89408367129c250839500260e4c2ae84412052281485590ad007e333477c80cb0366070c76782711d4d06ce0d989ca83870a441408d288197070c76880ad199a032c0328355137d032e0e18587072633348d2839b007e02b476883f9038a46cc61e89410196129c20a81cb137d032e70f80cb1cf5072e05e830f20263f9a0e2c1c30b0e00fc1cb839308c63b445028391083e12a499041c38046161c04e839283732a3458d41af80ca2c820c8c41d0321015e57c8056835710540d2c29f0045064676e80228317107c01141879ada4e020bbca0112f105763bd8ac2828b16a43bc85bd0b7e0e04040880b0da61b2c36d81450c762dc44fb821b0b89051601185bd0b52020425286cb198a16fc3bc83f902ba18540c3814482bb16a404084ad2251052e3bc92f9134104de4fd83c51365049630b86130c2a302c96441218bbe180c2ff871d0125047e1fc8edd26ee44a208ec6d30f9904369c282e7270a0b940868ccd059a197a086cd011ff61c9c48a8e4b270a38342c482e5010e180c6a785cd0bbe390c88285db1c7e393c2b6845b21f2200c40789b5078504263b8868e81fb3e9c05ec2d9010b021403280bd06661724192815b1522157c12d80f8817b01d403f808504820d5c11d408595fe019419985c91c3e456202dc5ab1b6e0fd2025c3f90139010636887171a35008e0118109278a008c02d84470212021404d8e711ca2116c22a8d551cd6012c01d8041017a2d2c2e493411f8e131c0bf8a08817b394402d8023088e0424042809b1ce2116c6aa804b008203f436d8cf88097016c7288023088e0424042809b1ce21154735845b1aaa012c05e84a503ce398a05ec05b1ca2008c2238109010a026c73884551cd6116c6aa8b4b0b924d047e384c702fe3df43a98a0881371b4c4a9832f1d760fec2e440858046012c02d844702120434009811d08763554042934120e63944913845b1ce2271443f404b81fa008c02d84470212026c00b8121024a047404284af0b9212d411f877f19c2068453082d9009602f2042c0fd02121b4c36d808519f1026e02d8447004625f408480fd088219ac5a581c10cea1b6c9e2809a821b169424789a30762005c220855d0cd62d2c3f48674810b355402d8e71010a381202dc10900b6355407e8ca71dea3944012810d023e1aec3698e710aee06ac0c582d310122c1c719411f821a016c6aa8ef50356160c0a5410d80b60b6c6aa405b81fa329c02d81811c8a0b6407e8ca700b60604722810d0db6008c08f8e51017a04dc738892501fa329c737800102b904de2d384650cc61f342e1857f02ee3fdc488411f82fa118c87280ff1081043607e8ca700b606047228e6d05b209cc6cf41099cda03f40d289fc80b703f4653802100b61eac0848137021638cc07e82c719f1042602d87ab01fa329c010810905aa04dc0858e328213008c07e8085034a39b42c1810d01fa329c0108e71010a062c4018789034a39b42c18e51004639745438e33021225f44828485094a3d1c7ee8dee821303f40958085034a39b42c18e7100b61eac4348ca70042008c2308e6b0322042416c8e45128a1aec25584a7026a047c33e81c51211016e02d8809004603f46538d9f035e39c423286630372162c1398e6d0da644842e4869d0026254c1fd8eba8373219472841af901203f4653802113fa02f467c86db0f96062a02dc80901fa329c010802300b639c4613818b99763942086d3a111de01348a04085984e008a02dc58d05c203f4042805b0da62512042c02308ca4342011c0fd0316008c7388477010a16340d28e6d0da604344a24191826e3552086c2d9010b03f44fe818b004639c423d8477021a3552011c0fd194e06446cf826f1c8a008c4fe80bd0db61f2a011c1911cd21954339818b01fa008c6aa808513f9008e07e89fd08ea39ac07e8ca71b3e09bc7228e5100464f1c05e89251cdd064633980fd199a0694736808505ca35520c5c1af1aaa06446cf818b01fa329c1378e4513fa02f436d87cb010906be0c880fd05b633e20c8c0fd032235540d2891b1cd906460c5819121a202120c8c0fd032106ae07e8cf8831703f40c582d9017a35ec4fe418b81fa0b9c67c405b80b603f674b80fd21da062a07ec80b1aaa03f40c5caab006e29e40c5405988ea01620d2c5b303230b6402dc05b1c8905761638e32821b03f404286d30afe06aa042ce511cd2114408680fd194e16cc0178e710aee19540c882d91b3e05742ad857d035e397475481a50f6e099415b8085050e0d0c71941af9ce20b646cf86551ca2114407e8ca70b66099405e8f791d520adc719415d9ce239a407e8ca71ca215dc0ae819105b206ae7ee80bc832339447348451021a329c0fe8e4482eb160c815415d8d761b6c0c88e4481fb03f4734810f1ce2)) (q (ReplayFast.packedGroup 6 0x12dc19c824702e610bc17d836306b21be402a41559d2e0b6401886db268202b40c881b91f32055414e81ac806300940188c78835b0fe4187852906fe151c7f3415585b2055474b8df70c4a06b20aac6db26823a5c056819103723e6431f82d91b4a32bc0aa829d1ae1055631f80ad00ca1b6c294861b06fe151c25c824702aa0b1c0df8dfa837318fc321863b00ca189416c85b309760a9c8178b670fa6475416d88ab049a018401288a522ca06e40d68da51aba037471d41b98492369a0d6ca770aaa4f1a0c8c63f015a0b6437a80651d2e064425d87d323aa0b6c90881b910061e240d680b9018e4c820dcc7d316ce06d6012838c835b0b640c8863f00ca12ec8ea88a51d2e1f4c1fc81ad036a0d8c0ee81d310e2102c3bb82651bee1c046d241b58c7e0f6a0d6c0650c7e0b640c884bb05b6475432180ad0c761b6c1bf8331097212dc5cb8483090a0154219848f132e124c46685271e8e102c438834d03a606f20c8c63f00ca0b6436d93411d2e3e649358a910c364c845f6417b818e02e20b9c2db05ba120a067c2a9019d05be2d4841e82bf11f403f4159817a257a0abc21f044102a623280a8828707fc10640a78422029a09ec4a90cfd037615b9194819f101c43d40bf8ee21c3a054c2111309029e100813c814b0aec182405d814e0d92006ced100fe024c00681971d2e48d402e80a51c7e353c2bc807f02fa361407c8e4712560bc49c240a5815200340528a568153024c0068e97246a017455080a90ef208546ba40a98126003474b92350152156471340a99d2e024c02e93ad00fe12b425284ab032e01d41c093d301522b643b887270bbe208435a8edd0aad02a6049800d1d2e48d45338e2681273a5c02e857d01521b2c36b86670126194a054c5c90c7a1e5a053c34705d9003603f8e97043600342be8950801b029c1b18a8d00fe031c03a8e97001a33140cb923500ba0bb415d848701521054816906f1ae902a60119151053e06b485e906e814f01fc0c680a51d2e003451a923500ba065c47d8204801b01fc74b923500ba065c03a8cc5070206340cd86010c5244b4837836305da0d6c38e87110602121c1288055205a06f49648419001a0642052d23500ba3a5c03f83311f4e2dec03a81970e3a1cfc5338b3f198a064405281ad20de029c81640a580fe01d41c09254812f297c18182710529024e0a28a3a80bb043c07c807f00ea025c049805d0c82107a02ec58500fe017404b80930e46067c05280a90bba1d2c8ee40a98b0a08640b787c71636188420a40978b0a017403f819f014a1c8c351409380ba161403f819f031a01d439180930da2025c24f8c8b004644a402e90db02f60b441b8409380fe01d4391892b11fe01742c2819f014a070c0cb8d7b126a176c5468093037241bc12f86e70f8e286455d844708ca0ab426a811f02b234542b78271080626546d58d3909d2189a052c56104be158c3328fc4812f2d2434e40938b0a2a343018957229901b697d8d00809301d419c4007839e01b403a80490dd6094c1b089a5000e0c4c9128bbb12fd001e03680650a5a137c0e780070092024c4a08361134a274c129829f07f20a5c3fc8839024e1a6c1c1839d014a04ac04b8421085e12244e64097812e120a052c1cf0a5a0a7c1fc806d0092137c003809304a601944a08361134a049c85a83cb07061a6c4e982970ff21ec49c389cd085e0eb404b815709050126024809380da14b414f80cf07f202a2003c06d039e14b414f83f9012606c40528383216a0f2c11a800709be01d42588987019e05cc0af80be814b14b426f81cf00da024c0d880750e92311c0528439096102fe11a868b0d8d029611a829f019e04f44c34093928213b44e5406d839e14b414f84df07f23b740368093139613b40f840938dd6185485b809307921a2434b83fb11b5024e3b980930e5101b6296829f1dba18540e7852f0a62137c1fc89d709de13ac4a089cb03b2273403680a5073a02fc428830f134a0dec3fc87b110721a944bf832701b902fe18781d90362185457c89a506f61fe43d880bf01ba293481a40dd861e24049909064817f003c06e40a587f20a7c76e81d9139a06c430a90db07ea047c3f8896f017e080c06b8e9903d602940a185ef15f226943968ae882870f247ac86490b664d1c4ea84b70d420cc418f89a480db0fe414f8edd03b206c430a809d028601b492181e121b60fd410180d703de07ac399815392960132036c3f9053e3b740ec809d028606c430a806d07ea047c3f882030422035c0f581ef0e66013418a8a8d0b4e167c25b406d8ab2076404e81430362322c1d7804d00da06d43168a0a80db01b40d88f5902a600440198c250d1640d42d68237120225fc1fe89a482a738946df41438c2a050c0a98c3f1d420fb40f083af07963a620f7c2030fa907868858c8b009907660d8861518da10bc64f84d70e8e1cf41e584ff1d320eac20486c50006132a0e7c4e3139e13940f840e781ce14ec0f9931310a9071e2768c93038e14da0e5c22509de17cc4cc87311fd1040e08180fe838b019484f90ac813b02740118039815a00e204ec3f9013a40a4021c0390046027466690ad137d00e677c8ccd137e072c0e781c5019600fc5028ccd00ee00e485686070086066c23184a9083e23a48e68f4103b24ef4501939b06a1076602e9190839f) (q (ReplayFast.packedGroup 6 0x1d404789008137012c03283630f7e0b646c5408f928216a4045804b00ea019416c8d8b0f7e023c08b89cb026245aa047c04b0a16036a045c09b011e022c07e840f0b5201d498e8ca3014e09b499e8de6814f01d42d480fd0136023c2d9931d1c7e019429f84a71c922d4c48089a513a6272c0b1876d08ae174a047c0fd00ea023c98e8e4a811f026c077824300ca0704056853f094201ac253808e813701942e480fd00ea48944a4409580961de40c88f38810f012c9bd4085817625ea041c0f51a9d002e46f800a80d71b4c16e85c912a6169c035407b8b4e0132035c1d1140a013202bc0d7149e034c74c404f87e20692025c04f00f60d8c7d4804f00ae01ec025865305b20d8c05c80810691012e025807b06c61dd402b804f047e12a4329930520d201ac2568549094606642ed8501087a256405c8e9b119e343203dc0570c01017e69a82731ab5015e02f80f900ae017c16c804f010201ec05c84ce80f7012c3bf823900f61d2431c80cf03aa42ca03dc04b00be1dfc0ca404b8096008c035c04f06a9012e0278edd00be0a7c0278edd07f2012c0358ad3151a01ec2238057009e020430a82d901f24e4c6968d1f113e09ac01887c705de0bdc1c687b507be200c32b87d9056a3c0c19d8107217a16ac12e800f1d41015e027805680f7013c76e807b0ef212e402bd06700ad01ee0278edd053e1854978406b809e3b7414f861507f2461a025c58700960e4a030c4b700064792027c06100ea01fc032804f01fd01860d7806500c1017e31e805e809f274c03580fb0b52334c03582d901f60c3c042807b1e7a105c71685a903ae0fe42f7834b0b5616d4139834914a6366c6c6804f010e020c0d48fd7100620343c48799074a037c07489a481074184079407b882e03e2035c1af00c30c1c89690e90c0203ec07c937f04b9016e7ee8fb10ef2269c7ed846a80830454020405780ae1dcc02f832700b61dcc3268aed01f1017e36d879680af018402f830f00ad018616c807500be1dfc03083f919c202e40cc91a7008e128c0c7823f066205cc1f892f9196e454432685150cce184c0b88d6306fa082c08d806a80c3066401184a9095a2b4c2ec90690b95017e02f8363151a08cc193833502263f9407c405f80ea017c06381b1070e047c19888f480bf016c1b1817300be177c9d980f880bf031c1198023053e0d4c9c9934f01f24ecc03485b11dc204b202dc07506a9010612c806100b500ce03a817a805f017c3d7813508b600bc2ca80331c7a04cc0838451088e076409580411c6a043c00691311d7601ec2428e370992020c01b815e810700bc0418e9704ce098c1388dfc81070e146e08d831b5225d47a34041821e041c041866322623aec053849103b601046d78e9104e23a5c4214041898e132403f819b033e1e9408c83090ab20102041c10f1d1e020c0ed8dac810709c474b8e8680bf1ebc09a802f0b2a00cc2288e35005e1ebc2ca81d9026a111c09981070066116c71e8e37012a017c04d82dd18e9017e3d78135088e00bc099810708b616540198e3d2262198c0ec8e371d76131c04a84910106017c36a89be80bf111c3318ebb098e44c424884c9023a0d1402f8503097249ec5fa8754823b140428486990e2e01541588b63024e1a1c20d80228107020c08e40958b1a3aec26391310cc6010424882e100aa3cc47d58b631fb636dc0b080950282128448184db123902562c68d1b0a122502041c6d30afe0ac47ec405f888e146425188e280670b443d7813508a2116c0ec812b070a0b340a8800d1d0a025414a8ecd0522017c5c280330b52020a04ac45b001a3a140fd829108b60034742828d088e4c1c33785a903d613240448d2f012a2e9a0f5c00d1d0a057c0198ee282a31ebc09a82cd08b6369c3d78135058e116c0a88cb083b3115c09a416f82de16a442b8080839f10dc011416f8b523b740b7802281cf13bc07341c38386189448f83ff144a0c844e141c391ba22cc19088be80b3016478e41bd818e24020dcc55b0ac6177c14c416188e615fc4458160835b16ac18c41918d9a1ea20b9c6db0f810586369859082ab01d4912413d83ee258a091c55f20bd036e3ba8ee50b52129c34d80c2819b337c0b08d1080cf3a0c0338d5a816f00240028648816700fc026409198b631a462b8c4d0d824652013c06501723ddc80e82d9007e0b94013801b059a048a013c065007a02dc0488f3b214202cc7bb901d147e036c119859b019a15844368026819b00f40328f3b016e024406682332142166c7bb901d239a0d648a4835f05b2036c90a8005007e0b9416281230b2e07a483180f7088a120c4bd4123837e38fc6a78e2f1742042c09182e70dbd036e7bb86490b1202cc01e864d0ee61dfc0328649242a45245698dbf034902ce666901d007a019405982e70c2e185430987410e9e3ddc172864923aa3cec90880db13962684580813c8273160c16c8138805b1b6c2e482dd015a019436d93411d2e06440dc8f99005a0a740b985290c36134a016c2d900ca02b431f8155035a1b6c9a08e97032206e47cc863b1e264cbc1a181bd21de0d4416d853f040e011c22d90c1005a05f459a41bda3aa2e720d6cd1323aa39520aac6db26823a5c056819103723e6416c84df02e6055439d41738db62d2c32180ad0c7601949a0829d0a52186c1bf85470972) (ReplayFast.packedGroup 6 0x31603a931c802f16a400b40c3a44a05744bc40c180ca1efc72640bf862e33d205dc909064627e2058c00900262b7a04fce3b19fe0a3c7054037813e00dc6f680af866229c2049c2e91a1d00de03293d31bda066c0578093035618546f6806500120e040c680b1006e30fa058c3f707ea014c086896111e102be00480af006f00dc79940af80ca47f2052c00919c9027e0a280930012358204bc00900463ce414f409380ca2bc404b809d00ca024c5a583810102065c25184a900d6353c2208d371395024e049802a812f024c7d3877f0012019404084ad14ae063451a864a812737b40cb84a9038a272c0b3853f038a37b425481970946272c04991310175024e0328380811f058c50e408d81822752044c0091e85002e166800a80f70024483406d8012180202ec0090c95016681881db01f1015e052888e80570024324400d86c6250438487210e2a19cc004804b250644b43c586690d3e275457c81e502ae269450c8a5722a5002602580cb001a1dfc004857d0c6e03ac049807b0dcd0026006877f00120fe401580c700ad00ae00483f9001a1dfc01580578c9a01947d480b90012023c30a8d05013e0314683402b801a00241fc90b303ce00ac025800d00120fe497483630196272c85985db151a2b4c3bf904d00ae16243f340578472025c044843d034e1494248830880570194006800907f242cc2ed836315a64ba43bf904d0196012c0268a0b00b2110c64c400d811e00241fc829f001a2a3430a83f521b6032c80a804b0119003600483f9011e0a7c30a8065023e22840dc87730dd602fc0bf80f88013008c0048363041e18fc032804b001a3ea462a8d0d04ea3402004c06d004610343208615011e012c0578f0507ee035c06580c3151a00243a385cf04c211ac5df40098162023c03680af0c2a0fdc101821100462a3400480c30c82012c7af840d0c7e0154015874d0b12161425c922300ae0172058c06d151a032c30a808f015e0fdc06b820304163c14032804b1e3a054a004c0c300da008c06586410096185404780af07ee035c108840d00ca002497584b7009a15440588491132e01547cf92590ec1030e0368615011e02bc1fb80d301ae012c52c800d0a7102be00680230c7e177c02580af0c0502fe04790db037218542fc86eb05921262036c00d0196008c05f8589004e092c48c800f082a012c0268fa700da2a348c0825f021a21cc98e406d8c7e01940258a9d0d0a1d6403689d4817f008c31f80a7809626fa047c04b014e4cf405f80a7011e29d2053c00d014d00ae320802a814f1854053804b0afa18f4075934f0bba1fbc0c38eeb017d029e02580a70b5602fe065804c814f185402580d5217e0eac77580a70c822864057c589137d029e025936e811f012c2fc8003011e1854006804d00d22de4357408f8006012c99e808d801a0132045c8bb063a22ba03bc73f09222082014c02913a1012600980228053001c7e7401781fe004e00b8013011601d43de4013802e004c00b8361011e055403285c901160fe40f64017802e022c4e84017802e056c120899b011601d405e81590dca03e425b8deb1561005e1fc8029002e25040e584ef209201944d74029802e0fe403a8029009201dc4758a5b127d01260328049138d01de00b802900ea022c47080650ede0fe429e885f0ffe41744d9402982b609044cd801707f201d4032802912ce23ac4978969045601da014c25302b609044cd802907f2089403286190a7a216443a808d0c1625cc19187bf0e1902361fc8635146101de2dc889c80c31b8c29d88551ed613bc821828f115101261fc8029209213bc4a0402980ca28ba00bc017015e022c1fc8065035e0d8c1af8e4d020a41644de401785ba012c2d4802d011a005c00985a900ca1efc00cce81195e09cc6d2806105b2393200bc9130027049c34880490b52004c16c86db0d9e006468f87b508aa1c7c5294013824e012404585a900ca005c01480f914c6160c8a086750026456c44a8f86802719d437582e51efa004c0844029893a1dc409386910092322c01486750d961bac376871300ee3ec426882bd059e236203bc08b04fd00a63b8808b005208f40b480be802f1dc40938691009201d403b8bd90dca251c550934501f20b943538787002e0bf44e540778092019433a81c10dd61c4c07b89ca8033272c09382230d9e1b6c375832905b21dc40938691009216a416d871f11b2006400b933311f2414c12c40619d0209d4657404980ee02f40458075014e12e40308048814f333401f85a91df2337403b8a05009602b405380c31b161ed41a7834908d20b1c3808459133d030e2d48a52814f0ca490b91a5001e156407840778116029c03a8077096d029e0458075014e01dc25c40a78b5202b466680a7007e3d2c065808b07f201d4032849d00c221f44c4893a814f029c4488ccd015a16a463a40a78006022c03a889902f224e424e83950726003c50a408b87f203f404580c3014e25bc20789c90c1a033c03289d3134a01d43df8363128241743fa87d7213209ec98e810c819f01944e989a500ea2404114931d0c65030e061877b014e103c032853f0942129c36a80cf1df20e54009825702d5033e06186d5094e0b6c2e540c385ba023a053c08b048616a4703409b85fe283a047c5a90096030a045c08b00ca47042d4808b0136)))) (q (q (ReplayFast.packedGroup 6 0x128c256814f12fa04fc03b927b006a3e9c52b4035895a04fc0a784a3018e25044e58117087e00d423385630aba033c59489d713aa13c45064117829e1afc4e582e9141d045604e804c8107020c4e541139c1e2aa422d9010821f08cc06388a68113022455c40958c2a0252085c059027101be004806e821300249714107801244ba034c00900d101de3a78076820b002412741038012209a080c009053503fe004864481fb002432340a9840202a207dc00911bd03de004934281eb00248ce40c58012031206ec1490a19035606a8822812309d4048400d8b0a003406e4065928202ac03240f380120322078c0090ca503be00487fa81db20047758101030d0346874906a80d30b6c77a80690b7e1b5c405804d0c961d2430b805a80d3202c77a804d0b4e01a42e3858301a202f44d5922526863e9c0d681aa81a303044058ef5009a01a425a85a7059e3cc4994864f17ea03b417a406990163bd40cc818903260134077889f063206b403480d114b103be077880b1dea066402685a703260524095813f029a3fe43e181a3035625048498fa702ae137c0e48f6b0fee29c44a0815706f103be4058ef50332013425684a519160c640d540b796a2225c3e1405f86c6005a003c00701de00ac1fc80b7007e005c0e981e303ba06fc16e805105b21e6c1af82c70672330c0be805f0f6a347c54383de81df012c00b803f06c6078c0df82dd058e051a003c017000e03240f1803f03d201ac90889cb0db616cc24d802d061e09140de89d500ea089c4d24007802e078c01f81e900d648440ee89cb005a008c8498007053d000600081ce8193000406440d38002034a045c001011503ae00081c281d300048f940e78002052a072c0011161036e0008436818b000455240c1800212fa05ec001264102e600091d4816b000405a409b8002091a03ac0011181019600088d48093000420c403b800222e2018c001117900a600088d0800f005c0f183630096111c16c835f06b242f45e380290ce2001c3df80128053008c01489a4802f000405c40138096369406d8e58800f352c69a828d1ab9000603289d3002e019400387bf0001001e00b89d68003001c2d48213000e00c401d801300ea24041148001061e01944e486091c3e220a009c0751202000418780130ef6129c82689cb10ee250201dc0310eda0d9c00b800704860004187801300ea00ec4eb80491202273c4e4822925fe1b8430487f50fee220c09d886b04fa1c0c26f86bd16722752024c0170bc900ee07380068063000405e89a4802f004c0038217162e000405e830f00ea07c448089a51396273c3b68182800f274400080bd061e012400391ec8003000407481590189000607480650b924bcc00086fb00620302000c0e500920a7c00080e900ca17243658031002e004c01d81270cea42d438f86ed1f5e1f1201dc01701ca04da018c0e900ca194a00bc0e900ca194c00b80e900ca172435d8f770b5201ac009810314c608d43d986f50076026c018838f101221a407780eb1c9d03be078867c813703bc71f403b81d23ddc26f85a900d601d4944809b0076398a078d2a10e022d0a077cd9904de3292075cda704de32c2074c001136d039600080e5048616a40098075131e249a073c5a9042503962d48a6281bb0024336401d841e007206dc2dd10ca20343d782d900963a141638e3b021621140be807f195e31dc13280dc819f00242ff40bb801228fa04cc8990cee12da046c09921520fbc996896a8103004c1594071826207c2031c009188901869a385e702510146028929f01b501460308051043602ba030c0db00a20c3c3c08f9d1282018c0248071118e01841ab88b680e3018c024808100a2008c05580e7121202ec038800518a9018e0318361121d018e024802300a20c8c040836113fe253c46580050156470a028c08d134a01440118049270600b4067405180a2036c011832d000a00247268a65218d0146028804901b60cc448488c700e20204072405181b601444a68331009222d41178b5511c647d442c86050279014607480db0f0200240318049115e23241ab84b7116e121425c8061088e232c02885d7118903961928ca280c703a406d87810012018c038890080c7039c055822500c603944ff890d0c0a071c42c89e90a6e175c4fa40e98662036e4d2808da0b6274406d832901b60c3c0758023081a03a40249321011a2722075c32701b503a602488c081b703a435d876920b6008c02480eb1182274420684a301b503ae07483770d7629c402480810cf503a602488c101d201240408901063a400a074c21b13a9037e0b680de81b70ddc53881ab01b612a406940df806e4bb206dc0c70952272c1bb8a7113aa273406bc22d06f61ff43f9800914a219cc594835b09ce263421189ce81a7272c4eb89d5118219e44e640cf8f0200244d040c99dba062a01ec013083d000600080d30b52004c07f90af127a0d8c01e80c900a6090c093903f216a033a000c5a9002603fc06980d705b2000417382e5059a3ddc2d48013127a01d4666801902ee012403a806525a618ac2f98d5b1d06395c5ea8fd480030b64000803f002d000616680d305ce0b946a78e4d0dbe16a47278e2f1946000471f40d781a616a400982410205034e032860101a6004c2c48af5024242d2069c0130e4e1e14067c29f0091) (ReplayFast.packedGroup 6 0x9e687845b1a25008e16c80428033002c0364017804e0012007c005004e002e005801921a20d8c00b802905ba1a441ad83610062002c01684bb1a1e3ccc01a802301b200ac038800e806b00a416e8039003100a60188019001600a4016803f06a2343c8778459139500c600c800b23c100660058029005a017c00c83511a26272c22a8457012643ba00cc2e50052002c4e582e72421002e005849b0021002e0088029005a240434d87750e521ba41ad8363002e00c414180d500160062018c08709760b9416680308053002401440319ff62aa4808809f0302364c4768a471c1d00a60148023005a0d8c00b829f120200c425d835b01b100c61b180171282008c14f800505b20d844d2872506b60b9416680d9013e3fec5549011025e01c435b40298a16140401b89cb12020d8c4a08131006a005c016872505ca044c066827b01560d841ad81cd006200ec0ce8028806f00b41b18017004612ec1ad80d9001500d61b18017005a434468782db08fe010a016c0f1005a01fc003402d8162012c01680c51a0100b6079804b1f4e03c458e40198032008a006c02700da0012003c0a70046012c0798fa7203a001c0068ca315663402006ca71095a022a003c0a7203a008c02580f31f4e3e9453884a7095a0034061400380960014011802d0c56368c14880071a1900060018000805b000c4e9402b80060392013c0030f7d007600192848037000c2e440198006012200ac0030079004e00184a90191004600180c8801f000c07589e68017000c06d400980060202002c009000a32ba004c00f1d02002413a8e4c8013002416f800a801f000c004800f1c9a25c41348df480130024007c2db0017003c00580111d0201ac6ae82d90526004a008c0050b660062007c00b05b200140d98d8a8017000c0028caf1c9a002c13a82691d0225c46fa400b800a32bc004cb0d1c99001603f800300b2067c0b781b68007006c001800f0db6002a001c00900060014007800b05b200b400881ab07da0fcc9a085688023003c01680f501f60b6400280090efe27c402a84bb17da0a840a1801c801700ac1fc800300a203e457687610015003e008801b022a003c1fc8003035601443b04011803602740078fa70a7e151c0088ca3017a12a401a89cb01060684054859c80234c74256806314ad003e001801b0022227c0d58fa7001e000c008889f03561dfc00d80630111004600d8114801f02f498e8ca2801703f43bf81aa8007009c00180410016004400a824b1efa156428b82d9199a011c026400b8006010416c8037199a009c96483d10abe01ec00782d90012002a007c55f0ab6092c0078ccd05b201ec023c04f04b9010600182d9003618540018ccd004e01340158061021500de001802727760404085802a8007009c0158005001212ec00180271e1e07d47d793bb11e20fac04a86f701ee06ec18785b30c360cfc0298359043a026c4f8869f092a02f44d2890125aa023c0c240038036009c002806900ba028478781f51f5e4eec00185a5009a011c0f0804105863cc2013c0050012009c25d801b199a016c01b804d024a0294030c5a71efa160c00880e080b700dc013805b000a29c4086405d800a002425d4037804e00da02dc781004e001400484bb0662333403f8037009a3d7c09282031e0e01840774037801200149bd4027800a00247d788f10bd6474401380370f02040c7a68f2f021600b47994037804e3c3c2068230804f009c7878faf11e21bdc0dd83e1081a47448888357006e006c187800500fa1f0c02d8507021d016e9928064804f3ebc1ab8f0f23a23ebc47886f7004e29c401bc0090cea039a013c8f11e1e006c7d781bb07c200146808c55003b186c05e401b9d2e00da002c1df000e006c002877900ba006c00e85bf0e92185c02d901b0099007603c801b803a006c0468ca30662083c01380c11b2e14e47e580750c2e331c4468077001e09cc725806b26520954102407580ea005a046c0af003501de06e80b48037006c01f804d00ee169c00e8fdd2682411c2c1800927120304341407780560fe401f804d00ee02ec0288aec80ef12dc01583f9007e013400e8447090a01dc0288eea8037006c628407780560fe40048051017e328c71f8e4d1c9639042b993510369007600b801d003602f4651401d803a1d747e58075007e0134068801d0eba00fc0268fcb00ea00ac1fc90e900a2096203ac0df04661e0c059401d8c2e331c198820f02ca0b04817827700ea009c910801d02460a1a03ac617198e4ad2031c23f02da015c0d040619f4e03240308fa70f02018a030cfa7011a06ac30a806100ea01fc04c804d04220cfc05683f480eb0cc40464061811a3e9c0d586150f020d84198807706020ee40308075096d01de7988076811b3e9c06440779ec212da03ac075151203243c080f7035606b404b407587f2014401e406180aa4d1c03086f301d9015e0cc8035894608fc063814d027e12b40c480350a7e150403b8075016e178c2af8563086203fc35c80010abe178c75083c91916015a03ac4ad029e128c063808d066226944e580af00ea27344ea80d30ed2035a046c035011a1c9c036408d80ee00d42a0853f0eba06240cb84a3047e0b9401180db07e602341cf4077806a14fc25680690b9100d603b806b006a1afc0a780e280ef065c17289be806b)) (q (ReplayFast.packedGroup 4 0xb6429c802b184e43744f782cd035600541ec400585b2004400280068033001402580f301960b9c003c6df14890016187800501e6032c7d38059000e006429c823f094612a4256887302220424042401980320012003c00501e616240038105003a002c037401d895a171a003c00500b20c3c0798fa70196001c0b38019095212b4439897a800b016400e803f003e1c1400f801d05ce0b340028b65017206040128d5f1a9a306c6ac401f803a0b34173803f003e00140168e5b1c6232942b88021005e484472a8701138100be05c801c805b007416682e7007e007c7bb8e9f04ea00c200fc2e7000a31bc6a88d5f1a9a009432b93c70172356200ec02b061e00bc02c801f02ea00b4007804521ba14e40d5801d002a0fd2016c02b003e42740358059005a00d413482cd0ead00d61668034803f0164016830f05ce010c00f8067059a09d401ac031194900be02c802d0b0616342c7801f00ce00bc13a8cb0805f163c22d8275194900b6015801b05ca01646ad827518dd007e00f802d059a00c2016c02d003e0014187804302560b3401780911a1900be7d1880d005e02ac03940319942364c658401f800a028c18780431a26329472b8d031cb6007c16686c11c6224c444482e50f5a35440c091aa805b05f4007402b802e002c014c4ad0021) (q (ReplayFast.packedGroup 2 0xfbc00040038006010a00ac011002e0044002800f000e343c4e5872506a2115c8848d12802300a40088723020d004602580f31f4e00a406589cb000e29c436f400f80660042003c0e9000e015c07940078056006c002819703322644799400585ca0014005806d001e0016173805900320014011858f008a) (ReplayFast.packedGroup 1 0x2002c0064001802600a40078007000a272c00884bb1a1e0054877802708b20d44004800313de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32731 : (runProg 6 (evenMask 217) (s32731,get4 s32731 0) p32731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h38 h84 h86 h88 h90 h94 h100 h102 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u20 := (R (R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100) u102 102)
  have u22 := (R (R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100) u102 102)
  have good : Claims4 f s32731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R Z5789 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2050,Z6568,Z2050,Z2050⟩,⟨(R (R Z2803 u86 86) u102 102),Z7356,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3831,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5984,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2182,Z6757,Z2182,Z2182⟩,⟨(R Z2990 u26 26),(R (R Z7564 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R (R Z5012 u36 36) u38 38) u100 100) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1382,Z6168,Z1382,Z1382⟩,⟨Z2377,(R (R Z6947 u24 24) u88 88),Z2377,Z2377⟩,Z3194⟩,⟨⟨Z579,(R (R Z5611 u36 36) u100 100),Z579,Z579⟩,⟨(R u94 Z1645 94),Z6348,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2570 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),(R (R Z5807 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,Z6619,Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z7430,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1171,Z6032,Z1171,Z1171⟩,⟨(R u108 Z2274 108),(R (R Z6793 u24 24) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3024 63),Z7670,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z5037,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z6196,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7013,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3220⟩,⟨⟨Z612,Z5703,Z612,Z612⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6388 u24 24) u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z792 79),Z5838,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2133 u97 97),Z6691,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2899,(R (R Z7503 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),Z6079,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6844,Z2318,Z2318⟩,⟨Z3086,Z7800,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1471 u30 30),Z6227,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2492 108),Z7052,(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u127 Z3250 127)⟩,⟨⟨Z686,(R (R Z5724 u38 38) u102 102),Z686,Z686⟩,⟨(R (R Z1893 u33 33) u38 38),Z6428,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2694 u100 100),Z7255,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z969 u81 81),Z5931,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2163 108),Z6725,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2943 113),(R (R Z7539 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,Z4910,Z366,Z366⟩,⟨(R u90 Z1329 90),Z6124,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2349,Z6901,Z2349,Z2349⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z518 15),Z5182,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6287,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2531 113),Z7108,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u94 Z713 94),(R (R Z5768 u36 36) u100 100),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z2007,Z6487,Z2007,Z2007⟩,⟨(R u113 Z2733 113),Z7292,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R Z5793 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2054 u38 38),Z6579,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2814 63),Z7395,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),Z5995,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2211 u44 44),Z6762,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2997,Z7574,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5017 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1390,Z6175,Z1390,Z1390⟩,⟨Z2384,(R (R Z6952 u24 24) u88 88),Z2384,Z2384⟩,Z3208⟩,⟨⟨(R u108 Z595 108),Z5647,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R Z6356 u24 24) u88 88),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2574 113),Z7185,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),(R (R Z5812 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2107 u33 33),Z6631,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2865,Z7478,Z2865,Z2865⟩⟩,⟨⟨(R u22 Z255 22),Z3883,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1179 u88 88),Z6040,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2281 108),(R (R Z6800 u24 24) u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3049 127),Z7677,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,Z5055,Z455,Z455⟩,⟨(R u90 Z1424 90),Z6202,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7024,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3224⟩,⟨⟨(R u15 Z634 15),(R (R Z5710 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1791 u33 33),(R (R Z6394 u24 24) u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2632 113),Z7218,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3412⟩⟩,⟨⟨⟨Z88,Z3745,Z88,Z88⟩,⟨Z864,Z5850,Z864,Z864⟩,⟨Z2141,Z6703,Z2141,Z2141⟩,⟨(R Z2908 u88 88),(R (R Z7508 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4866 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1316 90),Z6095,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2328,Z6863,Z2328,Z2328⟩,⟨(R u108 Z3100 108),Z7832,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z5153 u36 36) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u94 Z1481 94),(R (R Z6240 u24 24) u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2504,Z7067,Z2504,Z2504⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z694 u30 30),(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1911,Z6444,Z1911,Z1911⟩,⟨(R (R Z2698 u84 84) u100 100),Z7272,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3791,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z978 20),Z5955,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2167,Z6730,Z2167,Z2167⟩,⟨(R u113 Z2953 113),(R (R Z7546 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4918,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6136,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2358,Z6910,Z2358,Z2358⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z539 79),Z5192,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6295 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z7117,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u94 Z717 94),(R (R Z5772 u36 36) u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2015,Z6536,Z2015,Z2015⟩,⟨(R u113 Z2744 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R Z5797 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2066,Z6595,Z2066,Z2066⟩,⟨(R u127 Z2834 127),(R (R Z7402 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1095 22),Z6000,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2218 108),Z6775,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3004 90),Z7627,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5021 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u20 Z1399 20),(R (R Z6179 u24 24) u88 88),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2395 u102 102),(R (R Z6958 u24 24) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u94 Z3212 94)⟩,⟨⟨Z602,(R (R Z5667 u36 36) u100 100),Z602,Z602⟩,⟨Z1758,(R (R Z6367 u24 24) u88 88),Z1758,Z1758⟩,⟨Z2593,Z7196,Z2593,Z2593⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z768 15),(R (R Z5816 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2112,Z6647,Z2112,Z2112⟩,⟨(R Z2881 u24 24),(R (R Z7491 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z284,(R (R Z4742 u38 38) u102 102),Z284,Z284⟩,⟨Z1251,Z6052,Z1251,Z1251⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z6805 u24 24) u88 88),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u127 Z3057 127),Z7751,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z472,(R (R Z5118 u38 38) u102 102),Z472,Z472⟩,⟨(R u90 Z1432 90),Z6208,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2469,Z7034,Z2469,Z2469⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z5715 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6399 u24 24) u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2636 113),Z7231,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z926 20),Z5871,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2145,Z6715,Z2145,Z2145⟩,⟨Z2912,(R (R Z7524 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4871 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6107,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2339,Z6873,Z2339,Z2339⟩,⟨(R u108 Z3109 108),Z7841,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z5158 u38 38) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1491,Z6256,Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3258 127)⟩,⟨⟨Z704,(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),Z704,Z704⟩,⟨(R (R Z1920 u97 97) u102 102),Z6459,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2706 49),Z7280,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3813,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z985 20),Z5964,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u108 Z2173 108),Z6746,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2961,(R (R Z7551 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z386,Z4989,Z386,Z386⟩,⟨Z1343,Z6144,Z1343,Z1343⟩,⟨Z2367,Z6915,Z2367,Z2367⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5466 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6319,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z7136,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5776 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2025,Z6544,Z2025,Z2025⟩,⟨(R u22 Z2757 22),(R (R Z7316 u24 24) u88 88),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R (R Z5802 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6607,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7408 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z6019,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z6781,Z2241,Z2241⟩,⟨(R u90 Z3009 90),Z7651,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5026 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1403 20),Z6187,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2400 u102 102),Z6980,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u94 Z3216 94)⟩,⟨⟨(R u108 Z607 108),(R (R Z5679 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6375 u24 24) u88 88),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z7205 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z788 79),Z5820,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2121,Z6663,Z2121,Z2121⟩,⟨Z2888,(R (R Z7498 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4840 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6067,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6822,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3068,Z7765,Z3068,Z3068⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5138 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1445 u84 84),Z6220,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2477 u44 44),Z7046,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5720 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1817 u97 97),Z6416,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u20 Z2665 20),Z7250,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5883,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2155,Z6719,Z2155,Z2155⟩,⟨(R u49 Z2929 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4885,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z6116 u24 24) u88 88),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2344,Z6881,Z2344,Z2344⟩,(R u108 Z3116 108)⟩,⟨⟨Z507,(R (R Z5163 u38 38) u102 102),Z507,Z507⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6271,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2525 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u94 Z709 94),(R (R Z5761 u36 36) u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1978,Z6472,Z1978,Z1978⟩,⟨(R u49 Z2719 49),Z7288,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3553⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3826,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5974 u24 24) u88 88),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u108 Z2177 108),(R (R Z6750 u24 24) u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2977,(R (R Z7556 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z397,(R (R Z5002 u36 36) u100 100),Z397,Z397⟩,⟨Z1375,Z6156,Z1375,Z1375⟩,⟨(R Z2372 u38 38),Z6929,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3175⟩,⟨⟨(R u79 Z557 79),(R (R Z5599 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6336,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2550 49),Z7162,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z737 15),(R (R Z5784 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2030,Z6558,Z2030,Z2030⟩,⟨Z2790,Z7320,Z2790,Z2790⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R Z5790 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6571,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7361,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3832,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5991,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2187,Z6758,Z2187,Z2187⟩,⟨(R Z2991 u26 26),(R (R Z7565 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z5013 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1387,Z6171,Z1387,Z1387⟩,⟨Z2378,(R (R Z6949 u24 24) u88 88),Z2378,Z2378⟩,(R Z3199 u30 30)⟩,⟨⟨(R Z588 u44 44),(R (R Z5614 u36 36) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1657 u88 88),(R (R Z6350 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2571 113),Z7175,(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),(R (R Z5808 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2084,Z6623,Z2084,Z2084⟩,⟨Z2855,Z7432,Z2855,Z2855⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1174,Z6035,Z1174,Z1174⟩,⟨(R u108 Z2275 108),(R (R Z6794 u24 24) u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3025 63),Z7671,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z5039,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1414 20),Z6198,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7018,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u94 Z3221 94)⟩,⟨⟨Z618,Z5705,Z618,Z618⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6390 u24 24) u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2622 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z793 79),Z5843,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2134 u97 97),Z6695,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2902,(R (R Z7504 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4861 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,Z6080,Z1273,Z1273⟩,⟨Z2319,Z6847,Z2319,Z2319⟩,⟨(R Z3092 u44 44),Z7815,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z492,(R (R Z5149 u36 36) u100 100),Z492,Z492⟩,⟨(R u94 Z1478 94),Z6228,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u108 Z2493 108),(R (R Z7054 u24 24) u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3251 127)⟩,⟨⟨Z689,Z5725,Z689,Z689⟩,⟨(R (R Z1894 u33 33) u38 38),Z6435,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2695 u84 84),Z7256,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z972 20),Z5943,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u108 Z2164 108),Z6727,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2946 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4911 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1330 90),Z6131,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2351,(R (R Z6903 u24 24) u88 88),Z2351,Z2351⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z519 15),Z5188,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6288,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2534 113),Z7111,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u94 Z714 94),(R (R Z5769 u36 36) u100 100),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2009,Z6488,Z2009,Z2009⟩,⟨(R u113 Z2738 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R (R Z5794 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6580,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z7398 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1082 22),Z5996,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2212 u44 44),Z6763,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z2998 90),Z7575,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5018 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,Z6176,Z1392,Z1392⟩,⟨Z2386,(R (R Z6955 u24 24) u88 88),Z2386,Z2386⟩,Z3209⟩,⟨⟨Z599,(R (R Z5654 u38 38) u102 102),Z599,Z599⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z6362 u24 24) u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2575 113),Z7186,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),(R (R Z5813 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2108 u33 33),Z6632,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2871,Z7485,Z2871,Z2871⟩⟩,⟨⟨(R u22 Z261 22),Z3885,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1180 u88 88),(R (R Z6046 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2284 108),(R (R Z6802 u24 24) u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3050 127),Z7683,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z5056,Z459,Z459⟩,⟨Z1426,Z6203,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7026,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5711 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,(R (R Z6395 u24 24) u88 88),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z7220,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3746,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),Z5853,(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z2142,Z6712,Z2142,Z2142⟩,⟨(R Z2909 u88 88),(R (R Z7509 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4867 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1318 90),Z6100,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2329,Z6866,Z2329,Z2329⟩,⟨(R u108 Z3105 108),Z7838,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z498,(R (R Z5154 u36 36) u100 100),Z498,Z498⟩,⟨(R u94 Z1482 94),Z6244,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2509 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z695 u30 30),(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1912,Z6448,Z1912,Z1912⟩,⟨(R (R Z2699 u84 84) u100 100),Z7274,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3508⟩⟩,⟨⟨⟨Z139,Z3792,Z139,Z139⟩,⟨(R u20 Z979 20),Z5959,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2168,Z6731,Z2168,Z2168⟩,⟨(R u113 Z2955 113),(R (R Z7548 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4920,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1334 90),Z6139,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2360,Z6911,Z2360,Z2360⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z5454 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6300,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z7131,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z719,(R (R Z5773 u36 36) u100 100),Z719,Z719⟩,⟨Z2016,Z6539,Z2016,Z2016⟩,⟨(R u113 Z2745 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R (R Z5798 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2076,Z6596,Z2076,Z2076⟩,⟨(R u127 Z2837 127),(R (R Z7403 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z6007,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u108 Z2219 108),Z6776,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z3006 90),Z7646,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5023 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,(R (R Z6180 u24 24) u88 88),Z1400,Z1400⟩,⟨(R Z2396 u102 102),Z6972,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u94 Z3213 94)⟩,⟨⟨(R u108 Z604 108),(R (R Z5668 u36 36) u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R Z6368 u24 24) u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2594,Z7199,Z2594,Z2594⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z785 79),Z5817,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2113,Z6652,Z2113,Z2113⟩,⟨(R Z2883 u24 24),(R (R Z7494 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z294 u86 86),Z4744,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1254,Z6056,Z1254,Z1254⟩,⟨(R u108 Z2291 108),Z6811,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3061 127),Z7755,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u26 26),Z5124,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1433 90),Z6211,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2470,Z7036,Z2470,Z2470⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z5716 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6400 u24 24) u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2647,Z7234,Z2647,Z2647⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z943 u17 17),Z5872,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2146,Z6716,Z2146,Z2146⟩,⟨(R u49 Z2914 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4873 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1322 90),Z6108,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2341,Z6878,Z2341,Z2341⟩,⟨(R u108 Z3111 108),Z7849,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z503,(R (R Z5159 u38 38) u102 102),Z503,Z503⟩,⟨Z1493,Z6260,Z1493,Z1493⟩,⟨(R u49 Z2515 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u94 Z705 94),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6460,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),Z7281,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3528⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3814,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z986 20),Z5967,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u108 Z2174 108),Z6747,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2965,(R (R Z7553 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z390,(R (R Z4993 u38 38) u102 102),Z390,Z390⟩,⟨Z1364,Z6147,Z1364,Z1364⟩,⟨(R Z2369 u38 38),Z6916,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z551 79),Z5508,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6323,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z7156,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z5779 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2027,Z6547,Z2027,Z2027⟩,⟨(R u22 Z2768 22),(R (R Z7317 u24 24) u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3665,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z757 79),(R (R Z5803 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2080 u102 102),Z6608,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z7409 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),Z6023,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2269 108),Z6789,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u90 Z3010 90),Z7660,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5027 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z6188,Z1404,Z1404⟩,⟨Z2401,Z6994,Z2401,Z2401⟩,Z3217⟩,⟨⟨(R u108 Z609 108),Z5697,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6379 u24 24) u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2598 49),(R (R Z7206 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z789 79),Z5821,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2125,Z6667,Z2125,Z2125⟩,⟨Z2891,(R (R Z7499 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4849 u36 36) u100 100),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),Z6068,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,Z6826,Z2295,Z2295⟩,⟨Z3071,Z7766,Z3071,Z3071⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z5139 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1447,Z6222,Z1447,Z1447⟩,⟨Z2478,Z7047,Z2478,Z2478⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5721 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z6420,Z1871,Z1871⟩,⟨(R Z2668 u36 36),Z7251,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5886,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2156,Z6721,Z2156,Z2156⟩,⟨(R u49 Z2930 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,Z4886,Z349,Z349⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6119,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2345,Z6883,Z2345,Z2345⟩,(R u108 Z3117 108)⟩,⟨⟨Z512,(R (R Z5164 u38 38) u102 102),Z512,Z512⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6272,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2526 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3264⟩,⟨⟨Z710,(R (R Z5762 u36 36) u100 100),Z710,Z710⟩,⟨Z1990,Z6479,Z1990,Z1990⟩,⟨(R u113 Z2727 113),Z7289,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3559⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3828,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1023,(R (R Z5975 u24 24) u88 88),Z1023,Z1023⟩,⟨(R u108 Z2178 108),Z6752,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2986,(R (R Z7561 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5003 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1376,Z6159,Z1376,Z1376⟩,⟨(R Z2373 u38 38),(R (R Z6932 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3177⟩,⟨⟨Z562,Z5601,Z562,Z562⟩,⟨(R Z1629 u30 30),Z6339,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2551 49),Z7167,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z739 15),(R (R Z5785 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2038,Z6559,Z2038,Z2038⟩,⟨(R Z2800 u102 102),Z7325,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R (R Z5791 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6572,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7387,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z194,Z3842,Z194,Z194⟩,⟨(R (R Z1072 u81 81) u86 86),Z5992,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2189,Z6760,Z2189,Z2189⟩,⟨Z2992,(R (R Z7566 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z5014 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1388,Z6172,Z1388,Z1388⟩,⟨Z2380,(R (R Z6950 u24 24) u88 88),Z2380,Z2380⟩,(R Z3200 u30 30)⟩,⟨⟨(R Z590 u44 44),(R (R Z5615 u36 36) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1712,(R (R Z6352 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z7176,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),(R (R Z5810 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2104 u33 33),Z6624,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2859,Z7446,Z2859,Z2859⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R Z1176 u88 88),Z6036,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2278 108),(R (R Z6796 u24 24) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3037 63),Z7674,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z5051,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1421 90),Z6199,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7019,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u94 Z3222 94)⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6391 u24 24) u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2623 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z794 79),Z5844,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2135 u97 97),Z6696,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2906,(R (R Z7505 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4863 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1287 u81 81),Z6087,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2326,Z6861,Z2326,Z2326⟩,⟨(R Z3094 u44 44),Z7820,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z5150 u36 36) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u94 Z1479 94),Z6232,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u108 Z2497 108),Z7058,(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z692 u30 30),Z5736,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6439,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7266,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z973 20),Z5947,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 Z2165 108),Z6728,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2947 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4912 u38 38) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6132,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2352,Z6905,Z2352,Z2352⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z525 15),Z5190,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6292,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7112,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z715,(R (R Z5770 u36 36) u100 100),Z715,Z715⟩,⟨Z2010,Z6492,Z2010,Z2010⟩,⟨(R u113 Z2739 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3641,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z749 79),(R (R Z5795 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2064,Z6587,Z2064,Z2064⟩,⟨(R u63 Z2826 63),(R (R Z7399 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1083 22),Z5998,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2214 u44 44),(R (R Z6765 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3001 90),Z7615,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5019 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z6177 u24 24) u88 88),Z1393,Z1393⟩,⟨Z2387,(R (R Z6956 u24 24) u88 88),Z2387,Z2387⟩,(R u94 Z3210 94)⟩,⟨⟨(R u108 Z600 108),(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z6363 u24 24) u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2576 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z766 15),(R (R Z5814 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2109 u33 33),Z6639,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2876,Z7486,Z2876,Z2876⟩⟩,⟨⟨(R Z269 u38 38),Z3886,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1181,(R (R Z6047 u24 24) u88 88),Z1181,Z1181⟩,⟨(R u108 Z2287 108),(R (R Z6803 u24 24) u88 88),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3051 127),Z7684,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,(R (R Z5092 u36 36) u100 100),Z460,Z460⟩,⟨Z1427,Z6204,Z1427,Z1427⟩,⟨Z2454,Z7031,Z2454,Z2454⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5713 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,(R (R Z6396 u24 24) u88 88),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z7221,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z917,Z5869,Z917,Z917⟩,⟨Z2143,Z6713,Z2143,Z2143⟩,⟨(R Z2910 u88 88),(R (R Z7510 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4868 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6103,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2330,Z6870,Z2330,Z2330⟩,⟨Z3106,Z7839,Z3106,Z3106⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z5155 u36 36) u100 100),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 Z1483 94),Z6248,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2510 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3256 127)⟩,⟨⟨Z702,(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),Z702,Z702⟩,⟨(R (R Z1918 u97 97) u102 102),Z6455,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2700,Z7275,Z2700,Z2700⟩,Z3510⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u20 Z980 20),Z5960,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2169,Z6733,Z2169,Z2169⟩,⟨(R u113 Z2956 113),(R (R Z7549 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z380,Z4980,Z380,Z380⟩,⟨(R u90 Z1338 90),Z6140,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2361,Z6913,Z2361,Z2361⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z5455 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6304,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z7133,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z728 15),(R (R Z5774 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2019,Z6540,Z2019,Z2019⟩,⟨Z2750,(R (R Z7312 u24 24) u88 88),Z2750,Z2750⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),(R (R Z5800 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6600,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),(R (R Z7404 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z6008,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u108 Z2223 108),Z6777,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u90 Z3007 90),Z7648,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z429,(R (R Z5024 u38 38) u102 102),Z429,Z429⟩,⟨Z1401,Z6184,Z1401,Z1401⟩,⟨Z2397,Z6975,Z2397,Z2397⟩,Z3214⟩,⟨⟨Z605,(R (R Z5674 u38 38) u102 102),Z605,Z605⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R Z6371 u24 24) u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2595 49),(R (R Z7202 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z5818,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2115,Z6659,Z2115,Z2115⟩,⟨(R Z2884 u24 24),(R (R Z7495 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4758 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1257 u17 17) u26 26),Z6063,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6814,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3062 127),Z7756,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u26 26),Z5126,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1436 90),Z6212,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2475 u44 44),(R (R Z7039 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5717 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6404,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u20 Z2654 20),Z7235,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z960,Z5875,Z960,Z960⟩,⟨Z2153,(R (R Z6717 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u49 Z2920 49),(R (R Z7527 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4874 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1323 90),(R (R Z6114 u24 24) u88 88),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2342,Z6879,Z2342,Z2342⟩,(R u108 Z3113 108)⟩,⟨⟨(R u90 Z504 90),(R (R Z5160 u38 38) u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1499,Z6264,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u94 Z707 94),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1923 u97 97),Z6464,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2712 49),Z7282,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3531⟩⟩,⟨⟨⟨Z172,Z3820,Z172,Z172⟩,⟨(R u20 Z990 20),Z5968,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u108 Z2175 108),Z6748,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2966,(R (R Z7554 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z392,Z4998,Z392,Z392⟩,⟨Z1366,Z6148,Z1366,Z1366⟩,⟨(R Z2370 u38 38),(R (R Z6918 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5589 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6327,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z7159,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z734 15),(R (R Z5781 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2028,Z6548,Z2028,Z2028⟩,⟨(R Z2774 u38 38),(R (R Z7318 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,Z35,Z35⟩,⟨Z758,(R (R Z5805 u38 38) u102 102),Z758,Z758⟩,⟨(R Z2081 u100 100),Z6615,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2849 127),(R (R Z7410 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z6028,Z1167,Z1167⟩,⟨(R u108 Z2271 108),Z6791,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3012,Z7667,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5028 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1411 20),Z6194,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6995,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u94 Z3218 94)⟩,⟨⟨(R u108 Z610 108),Z5700,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1765,(R (R Z6380 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R (R Z7207 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z790 79),Z5824,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2130 u97 97),Z6668,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2896,(R (R Z7500 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4850 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1264 90),Z6071,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,Z6827,Z2300,Z2300⟩,⟨Z3073,Z7767,Z3073,Z3073⟩⟩,⟨⟨Z486,Z5144,Z486,Z486⟩,⟨(R Z1468 u30 30),Z6223,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2479 u44 44),Z7049,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3248 127)⟩,⟨⟨Z669,(R (R Z5722 u38 38) u102 102),Z669,Z669⟩,⟨Z1885,Z6423,Z1885,Z1885⟩,⟨Z2678,Z7253,Z2678,Z2678⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5898 u24 24) u88 88),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2158 u44 44),Z6723,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2932 49),(R (R Z7532 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z4887,Z353,Z353⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6120,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2347,Z6884,Z2347,Z2347⟩,Z3119⟩,⟨⟨(R u15 Z513 15),Z5166,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1536 94),Z6279,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2527 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u94 Z711 94),(R (R Z5764 u36 36) u100 100),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2004,Z6482,Z2004,Z2004⟩,⟨(R u113 Z2731 113),Z7290,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3829,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u22 Z1025 22),(R (R Z5976 u24 24) u88 88),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2179,Z6755,Z2179,Z2179⟩,⟨(R Z2988 u26 26),(R (R Z7562 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z401,Z5008,Z401,Z401⟩,⟨Z1377,Z6163,Z1377,Z1377⟩,⟨(R Z2374 u38 38),Z6934,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3182⟩,⟨⟨Z565,Z5606,Z565,Z565⟩,⟨(R (R Z1630 u24 24) u30 30),Z6343,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2568 113),Z7169,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z5786 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2039,Z6563,Z2039,Z2039⟩,⟨(R Z2801 u86 86),Z7329,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R (R Z5792 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6575,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2806,Z7392,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5994,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2210 u44 44),Z6761,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u90 Z2995 90),Z7572,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z406,(R (R Z5015 u36 36) u100 100),Z406,Z406⟩,⟨Z1389,Z6174,Z1389,Z1389⟩,⟨Z2381,(R (R Z6951 u24 24) u88 88),Z2381,Z2381⟩,(R Z3201 u30 30)⟩,⟨⟨Z593,Z5636,Z593,Z593⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z6354 u24 24) u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2573 113),Z7184,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),(R (R Z5811 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2105 u33 33),Z6628,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2860,Z7470,Z2860,Z2860⟩⟩,⟨⟨(R u22 Z250 22),Z3882,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R Z1177 u88 88),Z6039,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2280 108),(R (R Z6799 u24 24) u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3045 127),Z7676,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5053,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1423 90),Z6200,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7023,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u94 Z3223 94)⟩,⟨⟨(R u15 Z622 15),(R (R Z5709 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6392 u24 24) u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2624 113),(R (R Z7214 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3408⟩⟩,⟨⟨⟨Z87,Z3742,Z87,Z87⟩,⟨Z810,Z5847,Z810,Z810⟩,⟨Z2136,Z6700,Z2136,Z2136⟩,⟨(R Z2907 u88 88),(R (R Z7506 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4864 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6091,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2327,Z6862,Z2327,Z2327⟩,⟨(R Z3096 u44 44),Z7827,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z496,(R (R Z5152 u36 36) u100 100),Z496,Z496⟩,⟨(R u94 Z1480 94),(R (R Z6238 u24 24) u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u108 Z2498 108),Z7062,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u127 Z3253 127)⟩,⟨⟨Z693,Z5751,Z693,Z693⟩,⟨(R Z1897 u33 33),Z6443,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7268,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z974 20),Z5954,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u108 Z2166 108),Z6729,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2952 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4917,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z6135,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2355,Z6909,Z2355,Z2355⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z531 15),Z5191,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6294 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z7114,Z2541,Z2541⟩,(R u63 Z3270 63)⟩,⟨⟨(R u94 Z716 94),(R (R Z5771 u36 36) u100 100),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2013,Z6535,Z2013,Z2013⟩,⟨(R u113 Z2743 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z5796 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2065,Z6591,Z2065,Z2065⟩,⟨Z2829,(R (R Z7401 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨Z218,Z3860,Z218,Z218⟩,⟨(R u22 Z1086 22),Z5999,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2217 108),Z6767,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3003,Z7620,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5020 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1394,(R (R Z6178 u24 24) u88 88),Z1394,Z1394⟩,⟨Z2390,(R (R Z6957 u24 24) u88 88),Z2390,Z2390⟩,Z3211⟩,⟨⟨(R u108 Z601 108),(R (R Z5665 u36 36) u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z6364 u24 24) u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2577 113),Z7190,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R (R Z5815 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2110,Z6643,Z2110,Z2110⟩,⟨Z2880,(R (R Z7489 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z275,(R (R Z4741 u36 36) u100 100),Z275,Z275⟩,⟨Z1235,(R (R Z6048 u24 24) u88 88),Z1235,Z1235⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6804 u24 24) u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3056 127),Z7685,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z470,Z5101,Z470,Z470⟩,⟨Z1430,Z6207,Z1430,Z1430⟩,⟨Z2468,Z7033,Z2468,Z2468⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5714 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1810,(R (R Z6398 u24 24) u88 88),Z1810,Z1810⟩,⟨(R u113 Z2635 113),Z7223,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z922 20),Z5870,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2144,Z6714,Z2144,Z2144⟩,⟨(R Z2911 u88 88),(R (R Z7511 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4869 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6104,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2338,Z6872,Z2338,Z2338⟩,⟨(R u108 Z3107 108),Z7840,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z5156 u36 36) u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1490,Z6255,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u94 Z703 94),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6456,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2701 49),Z7279,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3810,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z984 20),Z5963,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2171,(R (R Z6734 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u113 Z2958 113),(R (R Z7550 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z383,(R (R Z4981 u36 36) u100 100),Z383,Z383⟩,⟨Z1341,Z6143,Z1341,Z1341⟩,⟨Z2364,Z6914,Z2364,Z2364⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z545 79),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6312,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z7134,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z730 15),(R (R Z5775 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2024,Z6543,Z2024,Z2024⟩,⟨Z2753,(R (R Z7313 u24 24) u88 88),Z2753,Z2753⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),(R (R Z5801 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6603,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z7407 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z6015,Z1148,Z1148⟩,⟨(R u108 Z2224 108),(R (R Z6779 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3008,Z7650,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5025 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1402 20),Z6186,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2398 u102 102),Z6979,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3215⟩,⟨⟨(R u108 Z606 108),(R (R Z5678 u38 38) u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z6372 u24 24) u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2596 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3365⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z787 79),Z5819,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2116,Z6660,Z2116,Z2116⟩,⟨Z2886,(R (R Z7497 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4839 u36 36) u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6064,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6817,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3063 127),Z7758,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z5128 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1439,Z6219,Z1439,Z1439⟩,⟨(R Z2476 u44 44),Z7043,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z5718 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6411,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u20 Z2656 20),Z7236,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z961,Z5882,Z961,Z961⟩,⟨Z2154,Z6718,Z2154,Z2154⟩,⟨(R u49 Z2921 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4876,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1324 90),(R (R Z6115 u24 24) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,Z6880,Z2343,Z2343⟩,(R u108 Z3114 108)⟩,⟨⟨(R u90 Z505 90),(R (R Z5161 u38 38) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6267,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7089 u24 24) u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3261 127)⟩,⟨⟨Z708,(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),Z708,Z708⟩,⟨Z1977,Z6467,Z1977,Z1977⟩,⟨(R u49 Z2717 49),Z7287,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3536⟩⟩,⟨⟨⟨Z178,Z3823,Z178,Z178⟩,⟨(R (R u20 Z992 20) u24 24),Z5970,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u108 Z2176 108),Z6749,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2976,(R (R Z7555 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z394,Z4999,Z394,Z394⟩,⟨Z1369,Z6155,Z1369,Z1369⟩,⟨Z2371,Z6920,Z2371,Z2371⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5598 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,Z6328,Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z7160,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z5783 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,Z6555,Z2029,Z2029⟩,⟨Z2781,(R (R Z7319 u24 24) u88 88),Z2781,Z2781⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),(R (R Z5806 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6616,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2850 127),Z7424,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,Z6031,Z1168,Z1168⟩,⟨(R u108 Z2272 108),Z6792,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3018,Z7669,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z5029,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1412 20),Z6195,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7000,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u94 Z3219 94)⟩,⟨⟨(R u108 Z611 108),Z5702,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1783,(R (R Z6387 u24 24) u88 88),Z1783,Z1783⟩,⟨Z2619,(R (R Z7208 u24 24) u88 88),Z2619,Z2619⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z791 79),Z5828,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2131 u97 97),Z6672,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2897,(R (R Z7502 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z300,Z4852,Z300,Z300⟩,⟨(R u90 Z1265 90),Z6075,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2303,Z6842,Z2303,Z2303⟩,⟨Z3082,Z7768,Z3082,Z3082⟩⟩,⟨⟨(R u90 Z488 90),Z5147,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1470 u30 30),Z6226,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2491 108),Z7051,(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u127 Z3249 127)⟩,⟨⟨Z671,(R (R Z5723 u38 38) u102 102),Z671,Z671⟩,⟨(R (R Z1892 u33 33) u38 38),Z6424,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2684,Z7254,Z2684,Z2684⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5915,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2159 u44 44),Z6724,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2940 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z364,Z4899,Z364,Z364⟩,⟨(R u90 Z1328 90),Z6123,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2348,(R (R Z6887 u24 24) u88 88),Z2348,Z2348⟩,Z3124⟩,⟨⟨(R u15 Z517 15),Z5173,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6283,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2530 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z712,(R (R Z5766 u36 36) u100 100),Z712,Z712⟩,⟨Z2006,Z6483,Z2006,Z2006⟩,⟨(R u113 Z2732 113),Z7291,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3830,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1063,Z5983,Z1063,Z1063⟩,⟨Z2180,Z6756,Z2180,Z2180⟩,⟨(R Z2989 u26 26),(R (R Z7563 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z402 u88 88),Z5010,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1381,Z6164,Z1381,Z1381⟩,⟨Z2375,(R (R Z6946 u24 24) u88 88),Z2375,Z2375⟩,Z3188⟩,⟨⟨Z567,(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),Z567,Z567⟩,⟨(R u94 Z1644 94),Z6344,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2569 113),Z7171,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z742 79),(R (R Z5788 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2040,Z6564,Z2040,Z2040⟩,⟨(R (R Z2802 u86 86) u102 102),Z7340,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32731 ok32731)
