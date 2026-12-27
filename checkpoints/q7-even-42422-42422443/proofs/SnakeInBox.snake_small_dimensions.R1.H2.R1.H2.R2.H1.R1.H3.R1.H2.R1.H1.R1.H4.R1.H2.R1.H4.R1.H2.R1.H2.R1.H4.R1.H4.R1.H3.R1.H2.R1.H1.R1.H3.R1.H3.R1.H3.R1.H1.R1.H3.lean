import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342675) (lf 90117) (lf 90117)) (node (lf 221207) (lf 1004418176765280294) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 990906277163663380) (lf 1695823) (lf 1695823)) (lf 132507057856721)) (node (node (lf 83572548509828) (lf 105562780467216) (lf 83572548509828) (lf 83572548509828)) (node (lf 128655344099466) (lf 1099008064269221996) (lf 128655344099466) (lf 128655344099466)) (node (lf 65426781003847) (lf 8707854088174666743850) (lf 65426781003847) (lf 65426781003847)) (lf 16577880279)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 1062963870396416008) (lf 101717107859607) (lf 101717107859607)) (node (lf 23623368796) (lf 8117513251714218213436) (lf 23623368796) (lf 23623368796)) (lf 141304224653533)) (node (node (lf 10268893321) (lf 860268901815189512) (lf 10268893321) (lf 10268893321)) (node (lf 516155) (lf 1044949472155336716) (lf 516155) (lf 516155)) (lf 136355549880548) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 1564815) (lf 115461539381296) (lf 1564815) (lf 1564815)) (node (lf 14027440272) (lf 114360215535652) (lf 14027440272) (lf 14027440272)) (lf 8255332403)) (node (node (lf 1140957195) (lf 105563317338136) (lf 1140957195) (lf 1140957195)) (node (lf 1071961176664227982) (lf 6789068426640514777096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136353804877976) (lf 114362497417264) (lf 136353804877976) (lf 136353804877976)) (lf 16712130793)) (node (node (lf 15944596496403) (lf 136353669906516) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622839) (lf 936830095748923404) (lf 16711622839) (lf 16711622839)) (node (lf 133056612319460) (lf 8707854103567829532742) (lf 133056612319460) (lf 133056612319460)) (lf 974959)) (node (node (lf 6107127819) (lf 105012756086796) (lf 6107127819) (lf 6107127819)) (node (lf 1153027620231151776) (lf 936838892378947604) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16846250187) (lf 3178789))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (node (lf 10805780625) (lf 1004411581171810364) (lf 10805780625) (lf 10805780625)) (node (lf 120410819158163) (lf 936859784173928484) (lf 120410819158163) (lf 120410819158163)) (lf 13724936103172250681444)) (node (node (lf 3154239495) (lf 95667980976156) (lf 3154239495) (lf 3154239495)) (node (lf 133603213631667) (lf 747672308155727880) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 1044956066809086000) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8389615675)) (node (node (lf 10268876933) (lf 113261912113206) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648939) (lf 936839991353720844) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547813) (lf 990907380701823058) (lf 16443547813) (lf 16443547813)) (lf 9445859000902036996286)) (node (node (lf 33537051025421) (lf 909808493555867668) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023109831) (lf 909808493555744788) (lf 127008023109831) (lf 127008023109831)) (lf 138554371817700) (lf 3227955))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 1062972121162809418) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916693) (lf 9003001990056021557284) (lf 14295916693) (lf 14295916693)) (lf 139104664461525)) (node (node (lf 10035244966473436872712) (lf 1490998) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12684927125) (lf 936849886690082824) (lf 12684927125) (lf 12684927125)) (node (lf 761885) (lf 990906279579582520) (lf 761885) (lf 761885)) (lf 70926889558125)) (node (node (lf 14429659287) (lf 138551351017536) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311901) (lf 936849886958518284) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 9003074078436385194076) (lf 15503777959) (lf 15503777959)) (lf 17249018049)) (node (node (lf 121508719730843) (lf 105014366699556) (lf 121508719730843) (lf 121508719730843)) (node (lf 58829979639883) (lf 8117414150532183326740) (lf 58829979639883) (lf 58829979639883)) (lf 1974385) (lf 3506497)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 1319067) (lf 1098983323579875366) (lf 1319067) (lf 1319067)) (node (lf 131405666967755) (lf 8117513229723985657876) (lf 131405666967755) (lf 131405666967755)) (lf 1085498367919587536)) (node (node (lf 5033287691) (lf 85772107743256) (lf 5033287691) (lf 5033287691)) (node (lf 26941189349391) (lf 6272523563778688778248) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134471) (lf 1062947375842476080) (lf 14430134471) (lf 14430134471)) (lf 16577650871)) (node (node (lf 5570453523) (lf 138550679928886) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 9002956938666584981512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623368736) (lf 9003002003250161090620) (lf 23623368736) (lf 23623368736)) (lf 139104664395965)) (node (node (lf 10268876937) (lf 105012487651336) (lf 10268876937) (lf 10268876937)) (node (lf 1564859) (lf 8707809035685718540300) (lf 1564859) (lf 1564859)) (lf 7315742795) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 2214830097) (lf 129755190755376) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 936849888569131044) (lf 1728595) (lf 1728595)) (lf 16443662547)) (node (node (lf 86321394720907) (lf 119856968712216) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695688721) (lf 936830095480487944) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398278219) (lf 990902974870536240) (lf 51133398278219) (lf 51133398278219)) (lf 16712114409)) (node (node (lf 46731190509573) (lf 138554572243056) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526425) (lf 8707529812508821061644) (lf 12953526425) (lf 12953526425)) (node (lf 7047258149) (lf 945870284513755210) (lf 7047258149) (lf 7047258149)) (lf 2105583)) (node (node (lf 10537361547) (lf 1004411577950584844) (lf 10537361547) (lf 10537361547)) (node (lf 1736836) (lf 9002749779680795328532) (lf 1736836) (lf 1736836)) (lf 1941613) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3342709) (lf 4764917767) (lf 4764917767)) (node (lf 1351717) (lf 1062972120223285308) (lf 1351717) (lf 1351717)) (node (lf 1089988771796639890) (lf 8707773020082839044132) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 13724936103172250566740)) (node (node (lf 11745239183) (lf 113260167282716) (lf 11745239183) (lf 11745239183)) (node (lf 12416606357) (lf 8707628889501600137224) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956382669815962) (lf 1099005860212703280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980599019)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 8560054939110678544396) (lf 138001394393259) (lf 138001394393259)) (node (lf 7986815079) (lf 1044956073788506204) (lf 7986815079) (lf 7986815079)) (lf 1056893)) (node (node (lf 33537050976269) (lf 122609506353172) (lf 33537050976269) (lf 33537050976269)) (node (lf 126457663250566) (lf 1044916484390125588) (lf 126457663250566) (lf 126457663250566)) (lf 7449927727) (lf 3424567))) (node (node (node (lf 1677795335) (lf 3383707) (lf 1677795335) (lf 1677795335)) (node (lf 126455515504774) (lf 120960239263836) (lf 126455515504774) (lf 126455515504774)) (node (lf 14295916693) (lf 936849888703348774) (lf 14295916693) (lf 14295916693)) (lf 2023543)) (node (node (lf 88520417976457) (lf 1736788) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675520901268) (lf 9002857859474782650376) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 139103053766869) (lf 9002956965054864048184) (lf 139103053766869) (lf 139103053766869)) (lf 68726792364093)) (node (node (lf 14429642887) (lf 138552827412566) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 7748479264659274694668) (lf 106115557187741) (lf 106115557187741)) (lf 7584161895) (lf 3187075)) (node (node (lf 121506572181645) (lf 1062939679261188132) (lf 121506572181645) (lf 121506572181645)) (node (lf 119860593516682) (lf 936857584076898324) (lf 119860593516682) (lf 119860593516682)) (lf 70926084186217) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 1826977) (lf 1044940128319766570) (lf 1826977) (lf 1826977)) (node (lf 131405532717255) (lf 9003001981259928535060) (lf 131405532717255) (lf 131405532717255)) (lf 1990771)) (node (node (lf 10403029131) (lf 105563317338136) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 7748263089678137262088) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798001593970114710) (lf 1044936275599491120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926621122665)) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9003056017858387312648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 7748542346939895201862) (lf 942187) (lf 942187)) (lf 9445872513900345000124)) (node (node (lf 12416458905) (lf 1004423672310235144) (lf 12416458905) (lf 12416458905)) (node (lf 35738222010417) (lf 9003001976861882023948) (lf 35738222010417) (lf 35738222010417)) (lf 8255266891) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 4362346521) (lf 990896933328093234) (lf 4362346521) (lf 4362346521)) (node (lf 63228026216531) (lf 7453331372673524531236) (lf 63228026216531) (lf 63228026216531)) (lf 16846315731)) (node (node (lf 79174300680324) (lf 1277980) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 9002677715489687502856) (lf 1466419) (lf 1466419)) (node (lf 12765696388745191309338) (lf 115462680231984) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 141303956185273)) (node (node (lf 10182981046450943836164) (lf 105564793733166) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780440) (lf 7453223273088327909388) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15906709733) (lf 8560235117180634153034) (lf 15906709733) (lf 15906709733)) (lf 2056431)) (node (node (lf 14698111123) (lf 990868890009985036) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 765693303735009300) (lf 1630279) (lf 1630279)) (lf 8389501029) (lf 3260711))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 160535408844804) (lf 1004418178912763974) (lf 160535408844804) (lf 160535408844804)) (node (lf 64327672045651) (lf 1044949473765949476) (lf 64327672045651) (lf 64327672045651)) (lf 139104664576213)) (node (node (lf 11745222791) (lf 131951865233436) (lf 11745222791) (lf 11745222791)) (node (lf 16443220147) (lf 846751500763267080) (lf 16443220147) (lf 16443220147)) (node (lf 8389369947) (lf 8707809056576439468082) (lf 8389369947) (lf 8389369947)) (lf 16846315707)) (node (node (lf 5838675991) (lf 136351925076026) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 909804095509233676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040927463) (lf 1099008065410072684) (lf 16040927463) (lf 16040927463)) (lf 8658034753)) (node (node (lf 85837127537679366701088780) (lf 1044940126843371540) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 22012559430) (lf 8707664924895688933396) (lf 22012559430) (lf 22012559430)) (lf 16175194319) (lf 3391803))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1342104577880973322) (lf 1004423677276291154) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 2007253) (lf 8560280133385698639910) (lf 2007253) (lf 2007253)) (lf 8121147447)) (node (node (lf 720655664502898824) (lf 2031736) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 9002902895471056437256) (lf 1499191) (lf 1499191)) (node (lf 138553297944788) (lf 9003056044246666379320) (lf 138553297944788) (lf 138553297944788)) (lf 114852675792886373586534460)) (node (node (lf 18143619751945) (lf 7822257252446690033710) (lf 18143619751945) (lf 18143619751945)) (node (lf 139100906021021) (lf 8560181039900245147660) (lf 139100906021021) (lf 139100906021021)) (lf 8121098345) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 860288695038050342) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315628107) (lf 9002902902068126203924) (lf 7315628107) (lf 7315628107)) (lf 13577312605488510992432) (lf 3391821)))) (node (node (node (node (lf 80273610948740) (lf 3375457) (lf 80273610948740) (lf 80273610948740)) (node (lf 1826971) (lf 105015977410608) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125265038) (lf 8707610890496253411364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852679219)) (node (node (lf 11476885643) (lf 138548666662936) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 6051198663690790535176) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711852185) (lf 945859281344233520) (lf 16711852185) (lf 16711852185)) (lf 13872496543863466164280)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 6789068428839538032652) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 990906280519106630) (lf 1990885) (lf 1990885)) (lf 1056891)) (node (node (lf 1946378259) (lf 1099000913752653832) (lf 1946378259) (lf 1946378259)) (node (lf 141300197728441) (lf 738671705970737172) (lf 141300197728441) (lf 141300197728441)) (lf 15906726091) (lf 3359007))) (node (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (node (lf 532513) (lf 1004413779926663224) (lf 532513) (lf 532513)) (node (lf 12470512453668972421138) (lf 7748524313849688014884) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 2007157)) (node (node (lf 1171471) (lf 119857237147676) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 8117306057544056471560) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 134154378182704) (lf 121510733373595) (lf 121510733373595)) (lf 2056315)) (node (node (lf 10537312403) (lf 136351119769646) (lf 10537312403) (lf 10537312403)) (node (lf 67623924949019) (lf 8560027917512914272268) (lf 67623924949019) (lf 67623924949019)) (node (lf 16443613413) (lf 9003002010946742485066) (lf 16443613413) (lf 16443613413)) (lf 2023647)) (node (node (lf 8043618171440365453450) (lf 860278798225293332) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6912925767) (lf 801722100888240148) (lf 6912925767) (lf 6912925767)) (lf 1135039063399416036) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 56628540203047) (lf 1098987173548294214) (lf 56628540203047) (lf 56628540203047)) (node (lf 1531287651155091538) (lf 8560235096289913225252) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 139104933028053)) (node (node (lf 26939175854093) (lf 9298023790048298139676) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685090965) (lf 945830694041813000) (lf 12685090965) (lf 12685090965)) (node (lf 761941) (lf 9002902921859335503928) (lf 761941) (lf 761941)) (lf 9298289549712696230074)) (node (node (lf 84023517546404981246148614) (lf 117660629778496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 7748434228663000907788) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 8707908153360427843666) (lf 16040911047) (lf 16040911047)) (lf 17249050873)) (node (node (lf 85837127663781805736230924) (lf 1062972117538930708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 8707691946493453205524) (lf 1663051) (lf 1663051)) (lf 16040911055) (lf 3277117))) (node (node (node (lf 684626317392527492) (lf 116557896908816) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129205167055019) (lf 1098999263142838335) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832803989) (lf 1062942977795948586) (lf 14832803989) (lf 14832803989)) (lf 16712130803)) (node (node (lf 936836693155217544) (lf 102266795671606) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407855638) (lf 9002920909869565952008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297895580) (lf 9002920938456868274236) (lf 138553297895580) (lf 138553297895580)) (lf 139105067180221)) (node (node (lf 10330428900450345598984) (lf 9298276025712291807322) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091037) (lf 8560199054298754662412) (lf 16980091037) (lf 16980091037)) (lf 1117024664621465828) (lf 3178765)) (node (node (lf 8117414157133615890572) (lf 891817740720455718) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 182526178721866) (lf 8560199058696801173524) (lf 182526178721866) (lf 182526178721866)) (lf 132507192107241) (lf 3440975))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 221199) (lf 990896932522786854) (lf 221199) (lf 221199)) (node (lf 1504262753983479822) (lf 1044949472692207636) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 141303419347153)) (node (node (lf 1006739467) (lf 117657408552976) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064422538) (lf 1099008066416705644) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 47834326425623) (lf 114361155076144) (lf 47834326425623) (lf 47834326425623)) (lf 16577880247)) (node (node (lf 5570207763) (lf 119858981978166) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 1098992667415445512) (lf 135802102669479) (lf 135802102669479)) (node (lf 23623073824) (lf 8707809062073997606972) (lf 23623073824) (lf 23623073824)) (lf 141304224653501)) (node (node (lf 12416393367) (lf 1004384089891045384) (lf 12416393367) (lf 12416393367)) (node (lf 516151) (lf 1098992667683880972) (lf 516151) (lf 516151)) (lf 1925227) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 1826959) (lf 120959097602096) (lf 1826959) (lf 1826959)) (node (lf 131955422773392) (lf 945846087204601892) (lf 131955422773392) (lf 131955422773392)) (lf 7718199347)) (node (node (lf 1946263563) (lf 113259898847256) (lf 1946263563) (lf 1946263563)) (node (lf 8781505959233624260750) (lf 6936642379230459625480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644751512) (lf 990900775847247920) (lf 16644751512) (lf 16644751512)) (lf 136905775456441)) (node (node (lf 46731190509587) (lf 138552693194836) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288719513) (lf 7748299120674179547148) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 9003002008747719229510) (lf 1876069) (lf 1876069)) (lf 14093889000144529899582)) (node (node (lf 6107389979) (lf 122604942131212) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 8117306064141126238228) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16846250155) (lf 3195173))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 12953329817) (lf 1004413780195098684) (lf 12953329817) (lf 12953329817)) (node (lf 133605361377491) (lf 7748542328248197529636) (lf 133605361377491) (lf 133605361377491)) (lf 13724936103172250681428)) (node (node (lf 5301985295) (lf 100066027552796) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322962) (lf 9002758780282980319240) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8191345281055680184474) (lf 1062970465587003440) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8255135803)) (node (node (lf 14295441557) (lf 119858981978166) (lf 14295441557) (lf 14295441557)) (node (lf 103916399648923) (lf 8117315066942334484492) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876133) (lf 1044950576230367314) (lf 1876133) (lf 1876133)) (lf 2105473)) (node (node (lf 18143888187405) (lf 909832138022010900) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151111) (lf 114359141793812) (lf 118211393151111) (lf 118211393151111)) (lf 138554573168868) (lf 3277107))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 1098989372571549770) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832804051) (lf 8707908128071660404772) (lf 14832804051) (lf 14832804051)) (lf 16980549861)) (node (node (lf 79724190736521) (lf 1523770) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220117) (lf 8117396129536604045320) (lf 16443220117) (lf 16443220117)) (node (lf 8389369885) (lf 1098992670636671032) (lf 8389369885) (lf 8389369885)) (lf 68727329366109)) (node (node (lf 12282159251) (lf 138552290541646) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656064114716) (lf 7748461250260765179916) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9076870068535266164902) (lf 9003074085033454960744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 17248952513)) (node (node (lf 103914654638221) (lf 1004411579561197604) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175328519692063694858) (lf 8560136008302017871892) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 62129856946281) (lf 3522881)))) (node (node (node (node (lf 1161938600137375748) (lf 3490135) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1319063) (lf 1099000915765919782) (lf 1319063) (lf 1319063)) (node (lf 114912858300559) (lf 8707809040083765051412) (lf 114912858300559) (lf 114912858300559)) (lf 1153054011731837136)) (node (node (lf 5033385995) (lf 7084252369413516525592) (lf 5033385995) (lf 5033385995)) (node (lf 26941189316623) (lf 630578717843881992) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134423) (lf 891813885987192880) (lf 14430134423) (lf 14430134423)) (lf 9150697582724241866934)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8707854069482969071624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 8707908141265799938108) (lf 942181) (lf 942181)) (lf 139104127525053)) (node (node (lf 12416393365) (lf 1004411577682149384) (lf 12416393365) (lf 12416393365)) (node (lf 1564855) (lf 9002956940865608237068) (lf 1564855) (lf 1564855)) (lf 7315742763) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 4362346525) (lf 134153237332016) (lf 4362346525) (lf 4362346525)) (node (lf 63227757764691) (lf 8117396144929766834212) (lf 63227757764691) (lf 63227757764691)) (lf 16443662515)) (node (node (lf 86321394720901) (lf 131951596797976) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446929) (lf 8117233999950018412552) (lf 62126769446929) (lf 62126769446929)) (node (lf 67626072694859) (lf 1044946171204288560) (lf 67626072694859) (lf 67626072694859)) (lf 136905641238713)) (node (node (lf 10182728842672787832836) (lf 138555109113976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711688377) (lf 9002677717688710758412) (lf 16711688377) (lf 16711688377)) (node (lf 7852630117) (lf 1044949476316086346) (lf 7852630117) (lf 7852630117)) (lf 2105567)) (node (node (lf 12550643867) (lf 1004413776973873164) (lf 12550643867) (lf 12550643867)) (node (lf 1867908) (lf 8117315071340380995604) (lf 1867908) (lf 1867908)) (lf 68727060930667) (lf 3326245))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 19596091396) (lf 1099000917242314812) (lf 19596091396) (lf 19596091396)) (node (lf 1089990970819895442) (lf 9002920925262728740900) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 139104933028083)) (node (node (lf 13892722831) (lf 116558702215196) (lf 13892722831) (lf 13892722831)) (node (lf 16443187379) (lf 9002776794681489833992) (lf 16443187379) (lf 16443187379)) (node (lf 1810525) (lf 1099008059235991600) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 1677910035) (lf 116560715481146) (lf 1677910035) (lf 1677910035)) (node (lf 102816351084699) (lf 9002776796880513089548) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 1062970472298020956) (lf 7047274567) (lf 7047274567)) (lf 8658067521)) (node (node (lf 51129237020685) (lf 990873288056496148) (lf 51129237020685) (lf 51129237020685)) (node (lf 126458200121478) (lf 1062930883168043028) (lf 126458200121478) (lf 126458200121478)) (lf 7449731119) (lf 3506487))) (node (node (node (lf 13745036271621) (lf 3408255) (lf 13745036271621) (lf 13745036271621)) (node (lf 126456052375686) (lf 122610312151132) (lf 126456052375686) (lf 126456052375686)) (node (lf 1810645) (lf 8117414160427787976742) (lf 1810645) (lf 1810645)) (lf 8121147507)) (node (node (lf 114908697043081) (lf 1753174) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098979476094877844) (lf 7453376393276635529224) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510733455517) (lf 8560280143281303289912) (lf 121510733455517) (lf 121510733455517)) (lf 114852675792889672658288700)) (node (node (lf 14429905047) (lf 138553095848026) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472891) (lf 8560136003903971360780) (lf 139101174472891) (lf 139101174472891)) (lf 8121032807) (lf 3219847)) (node (node (lf 121508719730837) (lf 860280998456541222) (lf 121508719730837) (lf 121508719730837)) (node (lf 128656686538890) (lf 8117459186528457113620) (lf 128656686538890) (lf 128656686538890)) (lf 62129722695729) (lf 3457353)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 1269911) (lf 105015306240048) (lf 1269911) (lf 1269911)) (node (lf 113813078204559) (lf 8707908119275567382548) (lf 113813078204559) (lf 113813078204559)) (lf 7986913395)) (node (node (lf 11476770955) (lf 116558433779736) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 8117197971152999383048) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16711868629) (lf 1062950674377408560) (lf 16711868629) (lf 16711868629)) (lf 66528306077753)) (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 9003074032256896827400) (lf 1515577) (lf 1515577)) (node (lf 1594336947366314084) (lf 8117477228414757322822) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 9445872513899808129212)) (node (node (lf 12416393353) (lf 1062972116733624328) (lf 12416393353) (lf 12416393353)) (node (lf 96718788228421268288241696) (lf 8707908114877520871436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7181262891) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 270361) (lf 1004423675128807474) (lf 270361) (lf 270361)) (node (lf 12470404365078758055954) (lf 936852087592419364) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16846315699)) (node (node (lf 85771571798154) (lf 95667980976156) (lf 85771571798154) (lf 85771571798154)) (node (lf 1378133375436873746) (lf 738665108900970504) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 121510733439179) (lf 120960238452784) (lf 121510733439179) (lf 121510733439179)) (lf 17249018041)) (node (node (lf 10182981046451145187332) (lf 116559910174766) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 936838891842076684) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 9002956974950468698186) (lf 16443580645) (lf 16443580645)) (lf 2056415)) (node (node (lf 12550627467) (lf 1004423672578670604) (lf 12550627467) (lf 12550627467)) (node (lf 5839118407) (lf 8117333085738890510356) (lf 5839118407) (lf 5839118407)) (lf 13429788193594314408036) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 160535408844804) (lf 990900775847247935) (lf 160535408844804) (lf 160535408844804)) (node (lf 51132995624981) (lf 1062963872275464228) (lf 51132995624981) (lf 51132995624981)) (lf 16980549875)) (node (node (lf 13892706439) (lf 136349911810076) (lf 13892706439) (lf 13892706439)) (node (lf 16443138213) (lf 891787497708060680) (lf 16443138213) (lf 16443138213)) (node (lf 6241869853) (lf 8117414170323392626744) (lf 6241869853) (lf 6241869853)) (lf 16846250203)) (node (node (lf 3691175955) (lf 138550948364346) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029082) (lf 945832893065068556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577798375) (lf 8560280157574954451026) (lf 16577798375) (lf 16577798375)) (lf 1056881)) (node (node (lf 85837127663781805736280084) (lf 1044957719029415956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 22012280840) (lf 6936804515414115024916) (lf 22012280840) (lf 22012280840)) (lf 16175194287) (lf 3506491))) (node (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (node (lf 1342130966160039946) (lf 1099000918718709842) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1745045) (lf 8707854085975643488294) (lf 1745045) (lf 1745045)) (lf 7986896951)) (node (node (lf 936828446616682632) (lf 2064508) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 7748542312855034740744) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510666338460) (lf 9003074058645175894072) (lf 121510666338460) (lf 121510666338460)) (lf 139105067245805)) (node (node (lf 31337759285257) (lf 7822257256844736544822) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559197) (lf 9002902897670079692812) (lf 12953559197) (lf 12953559197)) (lf 13282196226605860044900) (lf 3457287)) (node (node (lf 8117414157133615939732) (lf 1004403883113906214) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6241738765) (lf 936859783100186644) (lf 6241738765) (lf 6241738765)) (lf 13577380161132323242032) (lf 3457357)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 1237135) (lf 111063492804656) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 765702099828031524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7986896979)) (node (node (lf 13624369291) (lf 95667712540696) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 6272559592575707807752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16644751572) (lf 990895278289027120) (lf 16644751572) (lf 16644751572)) (lf 13872528070710259417144)) (node (node (lf 14161436819) (lf 116562057658446) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 6936642381429482881036) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 8117513257211776352326) (lf 1925351) (lf 1925351)) (lf 1056887)) (node (node (lf 1946378251) (lf 1004384090159480844) (lf 1946378251) (lf 1946378251)) (node (lf 869299194305118368) (lf 6936714443421567451156) (lf 869299194305118368) (lf 869299194305118368)) (lf 15906726059) (lf 3440927))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (node (lf 10805813401) (lf 114362028589112) (lf 10805813401) (lf 10805813401)) (node (lf 120410953392339) (lf 8117459195324550135844) (lf 120410953392339) (lf 120410953392339)) (lf 68727597867123)) (node (node (lf 3154255887) (lf 131951865233436) (lf 3154255887) (lf 3154255887)) (node (lf 12282388627) (lf 8560027915313891016712) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139035) (lf 990907372917112880) (lf 138003542139035) (lf 138003542139035)) (lf 8389615731)) (node (node (lf 86321931657349) (lf 138550143057966) (lf 86321931657349) (lf 86321931657349)) (node (lf 94902964506261946789871642) (lf 8707601870102859120652) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1941733) (lf 8707908148962381332554) (lf 1941733) (lf 1941733)) (lf 2023615)) (node (node (lf 1286173) (lf 105013292957716) (lf 1286173) (lf 1286173)) (node (lf 5839052807) (lf 828743699055116308) (lf 5839052807) (lf 5839052807)) (lf 1135039063399416036) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3244411) (lf 11208417415) (lf 11208417415)) (node (lf 56628003266567) (lf 1099000917913403462) (lf 56628003266567) (lf 56628003266567)) (node (lf 14832804051) (lf 8707809048879858073636) (lf 14832804051) (lf 14832804051)) (lf 16980582645)) (node (node (lf 26939175854089) (lf 9298113862040845713436) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443220153) (lf 990866690986606600) (lf 16443220153) (lf 16443220153)) (node (lf 8389369941) (lf 8560199078488010473528) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 10268893331) (lf 119859653066816) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 9002812825677532119052) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 9003074072938827055186) (lf 16040911015) (lf 16040911015)) (lf 17249050865)) (node (node (lf 86322065875085) (lf 1098983322371915796) (lf 86322065875085) (lf 86322065875085)) (node (lf 6107553867) (lf 7305757411287486660628) (lf 6107553867) (lf 6107553867)) (lf 16040911023) (lf 3350935))) (node (node (node (lf 79174032212100) (lf 136349106503696) (lf 79174032212100) (lf 79174032212100)) (node (lf 102266259726474) (lf 1099000919389798492) (lf 102266259726474) (lf 102266259726474)) (node (lf 134705007206549) (lf 936849888971784234) (lf 134705007206549) (lf 134705007206549)) (lf 16712130791)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 945870280084570120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 945870283574231100) (lf 1827035) (lf 1827035)) (lf 139105067049149)) (node (node (lf 10330428900450345582600) (lf 9298276037806919712880) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1135012671898730652) (lf 9002920912068589207564) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 131957033582820) (lf 3244301)) (node (node (lf 270363) (lf 1004411579695415334) (lf 270363) (lf 270363)) (node (lf 182525104832524) (lf 8707773011286746021908) (lf 182525104832524) (lf 182525104832524)) (lf 132507192107217) (lf 3457359))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 188431) (lf 1044940128051331110) (lf 188431) (lf 188431)) (node (lf 1504262753983447054) (lf 1062963871201722388) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 141303419314385)) (node (node (lf 2885787659) (lf 131951059927056) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 5460866824533992112136) (lf 1433647) (lf 1433647)) (node (lf 1540295949585891350) (lf 945853783786012720) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16577781975)) (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 8117513223126915891208) (lf 100617327796375) (lf 100617327796375)) (node (lf 193522637176864) (lf 8560280145480326545468) (lf 193522637176864) (lf 193522637176864)) (lf 141304224522429)) (node (node (lf 88520954912905) (lf 860278797419986952) (lf 88520954912905) (lf 88520954912905)) (node (lf 516143) (lf 8117513225325939146764) (lf 516143) (lf 516143)) (lf 7449976939) (lf 3293461))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140627507527822) (lf 122610311200816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131955422773392) (lf 990882084149395492) (lf 131955422773392) (lf 131955422773392)) (lf 16577896691)) (node (node (lf 1946296333) (lf 116558433779736) (lf 1946296333) (lf 1946296333)) (node (lf 35737416622097) (lf 7305577260705321746440) (lf 35737416622097) (lf 35737416622097)) (node (lf 16644735128) (lf 1098987168514752560) (lf 16644735128) (lf 16644735128)) (lf 16712130745)) (node (node (lf 15944596496389) (lf 138553095848026) (lf 15944596496389) (lf 15944596496389)) (node (lf 136902151184567) (lf 8117234002149041668108) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 9003056051943247773766) (lf 7315726437) (lf 7315726437)) (lf 2105595)) (node (node (lf 85232590957988797898440714) (lf 1004403881369075724) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15369674885) (lf 8560027921910960783380) (lf 15369674885) (lf 15369674885)) (lf 15772246187) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 12953329809) (lf 990895278289051708) (lf 12953329809) (lf 12953329809)) (node (lf 1089990970954121427) (lf 8117477209723059650596) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 13724918087124272316500)) (node (node (lf 9731956875) (lf 102265050841116) (lf 9731956875) (lf 9731956875)) (node (lf 12685090995) (lf 765686706665242632) (lf 12685090995) (lf 12685090995)) (node (lf 9224371956933029675162) (lf 1098999263142838320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114248065300118170422165562)) (node (node (lf 14295474325) (lf 131953610063926) (lf 14295474325) (lf 14295474325)) (node (lf 138001394393267) (lf 7305676342096147333132) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892455) (lf 1062964974739882066) (lf 1892455) (lf 1892455)) (lf 8658067577)) (node (node (lf 33537319477269) (lf 1004413777510744084) (lf 33537319477269) (lf 33537319477269)) (node (lf 126458200178887) (lf 945837291111579668) (lf 126458200178887) (lf 126458200178887)) (lf 1957999) (lf 3326259))) (node (node (node (lf 13745036271623) (lf 3539325) (lf 13745036271623) (lf 13745036271623)) (node (lf 100067236438150) (lf 1099000918181838922) (lf 100067236438150) (lf 100067236438150)) (node (lf 134705007206611) (lf 9003056033251550101540) (lf 134705007206611) (lf 134705007206611)) (lf 16980549845)) (node (node (lf 114908697059469) (lf 1572928) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443023509) (lf 9002839845076273135624) (lf 16443023509) (lf 16443023509)) (node (lf 68725718556701) (lf 8117513249515194957880) (lf 68725718556701) (lf 68725718556701)) (lf 68727329366077)) (node (node (lf 14429642899) (lf 117661971955796) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656265465884) (lf 8117396131735627300876) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 1908841) (lf 1157563659344281792)) (node (node (lf 121506840682637) (lf 990896932388569124) (lf 121506840682637) (lf 121506840682637)) (node (lf 129207314800843) (lf 8707709960891962720276) (lf 129207314800843) (lf 129207314800843)) (lf 62129856946225) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 1319055) (lf 105014769352746) (lf 1319055) (lf 1319055)) (node (lf 131405666967751) (lf 8560280123490093989908) (lf 131405666967751) (lf 131405666967751)) (lf 1153054011731804368)) (node (node (lf 5033517067) (lf 1245208) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 6936606350433440595976) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650887) (lf 909828284765110320) (lf 16577650887) (lf 16577650887)) (lf 2039929)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 9003001974662858768392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 9003056046445689634876) (lf 876647) (lf 876647)) (lf 9445872513900345131228)) (node (node (lf 101715631349897) (lf 1004418174752014344) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564847) (lf 8560280119092047478796) (lf 1564847) (lf 1564847)) (lf 7449960523) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 270365) (lf 134155384815664) (lf 270365) (lf 270365)) (node (lf 63228026200147) (lf 8560118002699601379364) (lf 63228026200147) (lf 63228026200147)) (lf 16577880275)) (node (node (lf 702640716170477700) (lf 136349643374616) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369155862660497424) (lf 8559955857719852957704) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 50033349713947) (lf 1062960569982206000) (lf 50033349713947) (lf 50033349713947)) (lf 16712114361)) (node (node (lf 10182981046451145187346) (lf 100067235512366) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16711622809) (lf 6789140486433576091660) (lf 16711622809) (lf 16711622809)) (node (lf 7315693605) (lf 1098992671844630602) (lf 7315693605) (lf 7315693605)) (lf 2105535)) (node (node (lf 14698127515) (lf 122609506287628) (lf 14698127515) (lf 14698127515)) (node (lf 15302557828) (lf 8707610881700160389140) (lf 15302557828) (lf 15302557828)) (lf 8389501035) (lf 3162407))) (node (node (node (lf 79187223900077411688054791) (lf 3375481) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 19596607525) (lf 1004413780866187334) (lf 19596607525) (lf 19596607525)) (node (lf 1089990970954113170) (lf 945870281963618340) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 136905641320661)) (node (node (lf 11745222795) (lf 117658213859356) (lf 11745222795) (lf 11745222795)) (node (lf 12685041829) (lf 801715503818473480) (lf 12685041829) (lf 12685041829)) (node (lf 6241869909) (lf 945870282903142450) (lf 6241869909) (lf 6241869909)) (lf 16980598971)) (node (node (lf 1677910023) (lf 117660227125306) (lf 1677910023) (lf 1677910023)) (node (lf 138001260109995) (lf 828739301008605196) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 1098999269317050460) (lf 7047274535) (lf 7047274535)) (lf 8658034801)) (node (node (lf 51131384569877) (lf 990896931314827284) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442438) (lf 1098959680723877908) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175194347) (lf 3522871))) (node (node (node (lf 1677795333) (lf 3441023) (lf 1677795333) (lf 1677795333)) (node (lf 1035927981531652230) (lf 127558315802728) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16443482325) (lf 8707755006783841157158) (lf 16443482325) (lf 16443482325)) (lf 8121147495)) (node (node (lf 114909770817677) (lf 1785946) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098981675118133396) (lf 8117459179931387346952) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 139103053766813) (lf 9003002001051137835064) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792889672121417788)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 9002857861673805905932) (lf 12685107357) (lf 12685107357)) (lf 66528037642341) (lf 3260675)) (node (node (lf 121508719730829) (lf 860285396503117862) (lf 121508719730829) (lf 121508719730829)) (node (lf 128657491845258) (lf 8560181044298291658772) (lf 128657491845258) (lf 128657491845258)) (lf 70926084153393) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 1269903) (lf 105015708942384) (lf 1269903) (lf 1269903)) (node (lf 8191291231262545068174) (lf 9003056024455457079316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8255348851)) (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 8559919828922833928200) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150809) (lf 891816085010481200) (lf 14430150809) (lf 14430150809)) (lf 13872528070710259515496)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 6051198665889813790732) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 8560199086184591867974) (lf 1892581) (lf 1892581)) (lf 9335178535360133824700)) (node (node (lf 6789122479188201341064) (lf 1098953083654234120) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96718788228421268288176160) (lf 9003056020057410568204) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16040960235) (lf 3490077))) (node (node (node (lf 1155205) (lf 3260781) (lf 1155205) (lf 1155205)) (node (lf 4362346513) (lf 891817741928415288) (lf 4362346513) (lf 4362346513)) (node (lf 12470512451469814947858) (lf 8117414159328276348964) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16309182643)) (node (node (lf 85771370446980) (lf 102265050841116) (lf 85771370446980) (lf 85771370446980)) (node (lf 1378164161762451474) (lf 7453223270889304653832) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 138003542139091) (lf 127557308317744) (lf 138003542139091) (lf 138003542139091)) (lf 16712016057)) (node (node (lf 86321931657363) (lf 119858445107246) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064487979) (lf 7748371178268217606156) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908965) (lf 8560280153176907939914) (lf 1908965) (lf 1908965)) (lf 2056383)) (node (node (lf 14698111115) (lf 1062972117002059788) (lf 14698111115) (lf 14698111115)) (node (lf 6912860231) (lf 8707628896098669903892) (lf 6912860231) (lf 6912860231)) (lf 139104396091627) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 15302172804) (lf 1004423676470984774) (lf 15302172804) (lf 15302172804)) (node (lf 64327135158293) (lf 1098992669294493732) (lf 64327135158293) (lf 64327135158293)) (lf 16443662549)) (node (node (lf 13892968591) (lf 138548935098396) (lf 13892968591) (lf 13892968591)) (node (lf 16443138197) (lf 909801896485978120) (lf 16443138197) (lf 16443138197)) (node (lf 6241869853) (lf 936857586492817464) (lf 6241869853) (lf 6241869853)) (lf 16846250171)) (node (node (lf 5838659591) (lf 113262583201856) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150619963546) (lf 990868890009862156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257863) (lf 8707854110164899299410) (lf 15638257863) (lf 15638257863)) (lf 8657969217)) (node (node (lf 85837127663781805736280076) (lf 1062930883168165908) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 180326886850568) (lf 7453313349478921994260) (lf 180326886850568) (lf 180326886850568)) (lf 16040943823) (lf 3522875))) (node (node (node (lf 84122371432581) (lf 1179664) (lf 84122371432581) (lf 84122371432581)) (node (lf 1342130966965346314) (lf 1044956072647655516) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16443416725) (lf 945849385739485226) (lf 16443416725) (lf 16443416725)) (lf 7986798679)) (node (node (lf 936836693155233932) (lf 100067235512366) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93694038668630720082395158) (lf 8117477194329896861704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1135028616763703452) (lf 7748542341442337062972) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067245789)) (node (node (lf 10330320810210796666888) (lf 9298239982621621616704) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980123837) (lf 7748542315054057996300) (lf 16980123837) (lf 16980123837)) (lf 136905372803303) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 860290894061338662) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7315480589) (lf 7748542319452104507412) (lf 7315480589) (lf 7315480589)) (lf 13577380161132323209264) (lf 3490125)))) (node (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 1564823) (lf 122609103093808) (lf 1564823) (lf 1564823)) (node (lf 132505178595473) (lf 801730896981262372) (lf 132505178595473) (lf 132505178595473)) (lf 7986896947)) (node (node (lf 13624500363) (lf 100065759117336) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 666607514862911496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14363033752) (lf 1044938474622779440) (lf 14363033752) (lf 14363033752)) (lf 13872528070710125199416)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7305577262904345001996) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 8560235114981610897478) (lf 1990887) (lf 1990887)) (lf 1056879)) (node (node (lf 3959660571) (lf 860278797688422412) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151800) (lf 7305649324896429572116) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943819) (lf 3490079))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 10805813393) (lf 1004423675531460664) (lf 10805813393) (lf 10805813393)) (node (lf 133605092925651) (lf 8560181053094384680996) (lf 133605092925651) (lf 133605092925651)) (lf 68727597867109)) (node (node (lf 5301739535) (lf 136349911810076) (lf 5301739535) (lf 5301739535)) (node (lf 16308953267) (lf 8707601867903835865096) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855771) (lf 1062964968028782640) (lf 138003407855771) (lf 138003407855771)) (lf 8389615723)) (node (node (lf 10537345173) (lf 102266795671606) (lf 10537345173) (lf 10537345173)) (node (lf 94905178124558541550665754) (lf 9002749775282748817420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676901) (lf 9003056054142271029322) (lf 15906676901) (lf 15906676901)) (lf 1958111)) (node (node (lf 15944730714125) (lf 1004403881905946644) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883271) (lf 846758097833033748) (lf 56630687883271) (lf 56630687883271)) (lf 131957302051044) (lf 3244337))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 1324114368627269638) (lf 122609506795594) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1745107) (lf 8560280132286187012132) (lf 1745107) (lf 1745107)) (lf 16712114405)) (node (node (lf 26939175837705) (lf 9298140883638609985564) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416491669) (lf 1062924286098276360) (lf 12416491669) (lf 12416491669)) (node (lf 6241820701) (lf 9002920936257845018680) (lf 6241820701) (lf 6241820701)) (lf 68727732084845)) (node (node (lf 10268893319) (lf 131954281152576) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 6936804511016068513804) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 8707908158857985982556) (lf 16577781959) (lf 16577781959)) (lf 17249050817)) (node (node (lf 103914386186381) (lf 860278799299035172) (lf 103914386186381) (lf 103914386186381)) (node (lf 7181295691) (lf 7453331363877431509012) (lf 7181295691) (lf 7181295691)) (lf 16040714415) (lf 3375425))) (node (node (node (lf 83572078723204) (lf 138548129792016) (lf 83572078723204) (lf 83572078723204)) (node (lf 128655344124075) (lf 1099005865245966440) (lf 128655344124075) (lf 128655344124075)) (node (lf 16443416725) (lf 9002920928561263624234) (lf 16443416725) (lf 16443416725)) (lf 16712130775)) (node (node (lf 1543675923) (lf 113261912113206) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 990906276358357000) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 990906279848017980) (lf 1827031) (lf 1827031)) (lf 141304224719085)) (node (node (lf 84122774184073) (lf 122610311200831) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 945870280353005580) (lf 1564735) (lf 1564735)) (lf 136355080093924) (lf 3293453)) (node (node (lf 270359) (lf 909832139229970470) (lf 270359) (lf 270359)) (node (lf 1495254456089526284) (lf 9002920916466635718676) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 132507192074449) (lf 3162451))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 10551816850932691550222) (lf 1062954526560845862) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 114912858300615) (lf 1098992668220751892) (lf 114912858300615) (lf 114912858300615)) (lf 1153054011731837160)) (node (node (lf 5033271307) (lf 138548129792016) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 6051162634893771505672) (lf 26941189349415) (lf 26941189349415)) (node (lf 1540295949585793046) (lf 990889780730806320) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 16577781943)) (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418983) (lf 8707809033486695284744) (lf 135801968418983) (lf 135801968418983)) (node (lf 193522637176864) (lf 8707854098070271393852) (lf 193522637176864) (lf 193522637176864)) (lf 139104664527069)) (node (node (lf 101715094446217) (lf 1004393985495842824) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581247) (lf 8560235083095773691916) (lf 1581247) (lf 1581247)) (lf 8255283307) (lf 3326229))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 2214830105) (lf 127556167467056) (lf 2214830105) (lf 2214830105)) (node (lf 16107839632) (lf 1062939679261065252) (lf 16107839632) (lf 16107839632)) (lf 16846332147)) (node (node (lf 9887580933094851559428) (lf 117657945423896) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62126769446959) (lf 7453151213295266594824) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 945866977925742640) (lf 1794139) (lf 1794139)) (lf 141303956283625)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297241) (lf 8559955859918876213260) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852597349) (lf 9003074066341757288518) (lf 7852597349) (lf 7852597349)) (lf 2105591)) (node (node (lf 10537361555) (lf 1004406080392364044) (lf 10537361555) (lf 10537361555)) (node (lf 1867988) (lf 8707601874500905631764) (lf 1867988) (lf 1867988)) (lf 9224444023324234301610) (lf 3260709))) (node (node (node (lf 4764852231) (lf 3309941) (lf 4764852231) (lf 4764852231)) (node (lf 864779649611399312) (lf 1004423675799896124) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 981902380739747986) (lf 8560199067492894195748) (lf 981902380739747986) (lf 981902380739747986)) (lf 13724936101522781798484)) (node (node (lf 9731956871) (lf 105563585773596) (lf 9731956871) (lf 9731956871)) (node (lf 12416606373) (lf 8117333079141820743688) (lf 12416606373) (lf 12416606373)) (node (lf 9224371956933029609626) (lf 1062977062656868400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16980599027)) (node (node (lf 7822122132367603810436) (lf 138550679928886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916399583387) (lf 936842190377009164) (lf 103916399583387) (lf 103916399583387)) (node (lf 7449944167) (lf 1098993771758911570) (lf 7449944167) (lf 7449944167)) (lf 8658067569)) (node (node (lf 33537319477261) (lf 114362028294164) (lf 33537319477261) (lf 33537319477261)) (node (lf 117661570228358) (lf 990873288056373268) (lf 117661570228358) (lf 117661570228358)) (lf 7584210991) (lf 3359031))) (node (node (node (lf 1140924423) (lf 3359103) (lf 1140924423) (lf 1140924423)) (node (lf 126456052433063) (lf 115462680231999) (lf 126456052433063) (lf 126456052433063)) (node (lf 121510330785941) (lf 9003074047650059616292) (lf 121510330785941) (lf 121510330785941)) (lf 9298276040563618513108)) (node (node (lf 114908697059465) (lf 1687630) (lf 114908697059465) (lf 114908697059465)) (node (lf 846777896962130068) (lf 8117414143935113560072) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8389369885) (lf 8707809059874974351416) (lf 8389369885) (lf 8389369885)) (lf 68727329235005)) (node (node (lf 12282159239) (lf 131955623329876) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 9002839847275296391180) (lf 12953559227) (lf 12953559227)) (lf 66528037642343) (lf 3162371)) (node (node (lf 121508719763613) (lf 1004423674189283364) (lf 121508719763613) (lf 121508719763613)) (node (lf 128657491869899) (lf 7453376399873705295892) (lf 128657491869899) (lf 128657491869899)) (lf 62129856913457) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 1564833) (lf 1004411579963850794) (lf 1564833) (lf 1564833)) (node (lf 114912858267791) (lf 8707854076080038838292) (lf 114912858267791) (lf 114912858267791)) (lf 1153054011597586640)) (node (node (lf 9597722763) (lf 100065759117336) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 936825697433911304) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430036119) (lf 114361557778480) (lf 14430036119) (lf 14430036119)) (lf 66528440393833)) (node (node (lf 12013707411) (lf 113262583201856) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 8707908112678497615880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 9003074060844199149628) (lf 942183) (lf 942183)) (lf 9445872513900345131196)) (node (node (lf 10805780617) (lf 990866690986729480) (lf 10805780617) (lf 10805780617)) (node (lf 1581121) (lf 8707854071681992327180) (lf 1581121) (lf 1581121)) (lf 7449960491) (lf 3277083))) (node (node (node (lf 1122437) (lf 3342691) (lf 1122437) (lf 1122437)) (node (lf 2214797329) (lf 1004411580500721714) (lf 2214797329) (lf 2214797329)) (node (lf 50033483997203) (lf 8707691955289546227748) (lf 50033483997203) (lf 50033483997203)) (lf 16577880243)) (node (node (lf 702640716170477700) (lf 138548666662936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369155863667154960) (lf 8707529810309797806088) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 12765696388745191374874) (lf 1098989367538040880) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17249018089)) (node (node (lf 10182981044251920580612) (lf 102266258800686) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184537) (lf 6936714439023520940044) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852564517) (lf 8117513259410799607882) (lf 7852564517) (lf 7852564517)) (lf 2056439)) (node (node (lf 12550627475) (lf 1004418175020449804) (lf 12550627475) (lf 12550627475)) (node (lf 15302557828) (lf 9002758786880050085908) (lf 15302557828) (lf 15302557828)) (lf 8389533805) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 160535408844804) (lf 122609506762822) (lf 160535408844804) (lf 160535408844804)) (node (lf 1744981) (lf 990906278237405220) (lf 1744981) (lf 1744981)) (lf 16712114419)) (node (node (lf 13892706443) (lf 119857237147676) (lf 13892706443) (lf 13892706443)) (node (lf 12685041813) (lf 828737101985349640) (lf 12685041813) (lf 12685041813)) (node (lf 761947) (lf 1098992670234017842) (lf 761947) (lf 761947)) (lf 16846315739)) (node (node (lf 3691192343) (lf 131953878499386) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 846753699786522636) (lf 138001260044443) (lf 138001260044443)) (node (lf 6912794663) (lf 1099005866386817128) (lf 6912794663) (lf 6912794663)) (lf 1056889)) (node (node (lf 51131384569869) (lf 1004423673115541524) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047012361) (lf 8117369114535909539860) (lf 7047012361) (lf 7047012361)) (lf 16175194343) (lf 3359035))) (node (node (node (lf 1677860873) (lf 3473791) (lf 1677860873) (lf 1677860873)) (node (lf 1400875) (lf 129757339058284) (lf 1400875) (lf 1400875)) (node (lf 14832803989) (lf 8560199068592405823526) (lf 14832803989) (lf 14832803989)) (lf 8121147479)) (node (node (lf 114909770817673) (lf 1966192) (lf 114909770817673) (lf 114909770817673)) (node (lf 1098981675520786580) (lf 8707754990291166740488) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 139103053717661) (lf 8707908139066776682552) (lf 139103053717661) (lf 139103053717661)) (lf 114852565098911132447113276)) (node (node (lf 13745439023113) (lf 138555109113976) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 8117459182130410602508) (lf 16980091067) (lf 16980091067)) (lf 8121032805) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 1004400584578973734) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173398212746) (lf 8707754996888236507156) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 13577380161132323242088) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1564827) (lf 122607894986800) (lf 1564827) (lf 1564827)) (node (lf 8781650092566125297806) (lf 9003074038853966594068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852679251)) (node (node (lf 11476787339) (lf 136349643374616) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 9002641686692668473352) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711868569) (lf 114361826246704) (lf 16711868569) (lf 16711868569)) (lf 13872528070710259515448)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 666609713886167052) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 9002920943954426413126) (lf 1925349) (lf 1925349)) (lf 9445872510601273245884)) (node (node (lf 1269787) (lf 1098983321566609416) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268019740704) (lf 9003074034455920082956) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16846266603) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 270353) (lf 1004411580903374904) (lf 270353) (lf 270353)) (node (lf 12470512453668838203410) (lf 8707709969688055742500) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 9224480056519836713138)) (node (node (lf 85771571798148) (lf 105563585773596) (lf 85771571798148) (lf 85771571798148)) (node (lf 1378164162030886930) (lf 936838891573641224) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 138003542139083) (lf 129756331606064) (lf 138003542139083) (lf 138003542139083)) (lf 9445854497302812360888)) (node (node (lf 10268876947) (lf 131953073193006) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487963) (lf 8117306059743079727116) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638241445) (lf 8707854105766852788298) (lf 15638241445) (lf 15638241445)) (lf 2023663)) (node (node (lf 14698373275) (lf 1099000914021089292) (lf 14698373275) (lf 14698373275)) (node (lf 5302181895) (lf 9002776801278559600660) (lf 5302181895) (lf 5302181895)) (lf 139104396091621) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 1062972120894373958) (lf 1368103) (lf 1368103)) (node (lf 64327672045589) (lf 8117513238520078680100) (lf 64327672045589) (lf 64327672045589)) (lf 139104933028069)) (node (node (lf 1187857) (lf 9297996768450533867548) (lf 1187857) (lf 1187857)) (node (lf 12685090981) (lf 114358336487432) (lf 12685090981) (lf 12685090981)) (node (lf 68725718605853) (lf 8117459206319666413624) (lf 68725718605853) (lf 68725718605853)) (lf 16846119099)) (node (node (lf 5838921751) (lf 116561118134336) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 1062926485121531916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257831) (lf 9003002015344788996178) (lf 15638257831) (lf 15638257831)) (lf 1056833)) (node (node (lf 85837127663780156267462668) (lf 1062954525352886292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 22012559368) (lf 8117396136133673811988) (lf 22012559368) (lf 22012559368)) (lf 16040943791) (lf 3178813))) (node (node (node (lf 684626317392527492) (lf 105562780467216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082649227) (lf 1062972122370768988) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482325) (lf 990885382684278826) (lf 16443482325) (lf 16443482325)) (lf 7986667575)) (node (node (lf 936836693155233928) (lf 105564793733166) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407855654) (lf 8560199052099731406856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135028616763703452) (lf 8117477222917199183932) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067180253)) (node (node (lf 10330428900450345598996) (lf 9298239996915272777818) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472861) (lf 8117477196528920117260) (lf 139101174472861) (lf 139101174472861)) (lf 136905372803301) (lf 3293449)) (node (node (lf 8117414155484147122316) (lf 1004406082137194534) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7315628045) (lf 8117477200926966628372) (lf 7315628045) (lf 7315628045)) (lf 13577380161132188991536) (lf 3359055)))) (node (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 1826967) (lf 13960208432) (lf 1826967) (lf 1826967)) (node (lf 16107839694) (lf 846766893926055972) (lf 16107839694) (lf 16107839694)) (lf 8255332435)) (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 6567707497755597504520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136353804877976) (lf 1062952873400696880) (lf 136353804877976) (lf 136353804877976)) (lf 136905775554793)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 7453151215494289850380) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 8560280150977884684358) (lf 1990891) (lf 1990891)) (lf 1007735)) (node (node (lf 6107144219) (lf 1004393985764278284) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 7453223277486374420500) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040943787) (lf 3522847))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 12953329821) (lf 1062972119954849848) (lf 12953329821) (lf 12953329821)) (node (lf 133605361361107) (lf 9002902910864219226148) (lf 133605361361107) (lf 133605361361107)) (lf 68727597867093)) (node (node (lf 3154239499) (lf 138548935098396) (lf 3154239499) (lf 3154239499)) (node (lf 16308986035) (lf 9002749773083725561864) (lf 16308986035) (lf 16308986035)) (node (lf 138003407790235) (lf 1098993765584617520) (lf 138003407790235) (lf 138003407790235)) (lf 8389615707)) (node (node (lf 117108525703317) (lf 105565330604086) (lf 117108525703317) (lf 117108525703317)) (node (lf 94905178124558541550600218) (lf 7305658327697637818380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2007269) (lf 9003074068540780544074) (lf 2007269) (lf 2007269)) (lf 1958079)) (node (node (lf 33537051025429) (lf 891817739512496148) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504854511622) (lf 891794094777827348) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 138554573168874) (lf 3162419))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 1324114369164140550) (lf 1004423676739420234) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16443416787) (lf 8707854084876131860516) (lf 16443416787) (lf 16443416787)) (lf 16712114389)) (node (node (lf 10035172900632860393480) (lf 1425454) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443187349) (lf 1098953083654111240) (lf 16443187349) (lf 16443187349)) (node (lf 1024093) (lf 945870283305795640) (lf 1024093) (lf 1024093)) (lf 68727732084797)) (node (node (lf 12282175639) (lf 136352327729216) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860061) (lf 7305739392490930634764) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 9003056064037875679324) (lf 16577781927) (lf 16577781927)) (lf 17249018097)) (node (node (lf 121506572230797) (lf 1004393987374891044) (lf 121506572230797) (lf 121506572230797)) (node (lf 6107521035) (lf 936852086518677524) (lf 6107521035) (lf 6107521035)) (lf 8855513644349823500462) (lf 3440961))) (node (node (node (lf 83572548509830) (lf 102264245534736) (lf 83572548509830) (lf 83572548509830)) (node (lf 128654538793098) (lf 1099005867393450088) (lf 128654538793098) (lf 128654538793098)) (node (lf 1761367) (lf 8560280135584721895466) (lf 1761367) (lf 1761367)) (lf 16712130743)) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 1044949471886901256) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 1098992670905106492) (lf 1827023) (lf 1827023)) (lf 141304224719069)) (node (node (lf 101715094462601) (lf 666607515869544456) (lf 101715094462601) (lf 101715094462601)) (node (lf 532543) (lf 990906276626792460) (lf 532543) (lf 532543)) (lf 136355549880550) (lf 3457297)) (node (node (lf 270351) (lf 945860936248999974) (lf 270351) (lf 270351)) (node (lf 182526178721804) (lf 945870280889876500) (lf 182526178721804) (lf 182526178721804)) (lf 141303419347177) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p24477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81a0d2c78f034905663c48158809b1dcc026400b8ee2002a3b6c76d00151d9e3b3800a88f300e423c83ac86770e0419d433d87020cf219fc381067d394611c8e509c770e2471d408189f6020270bc3871c2d38661c48e189c1f0ca47074df5846e37d26e1c7571b8537ee1228dfa9bd318d46f44daf8a5a36ba73cc0551b65372627d8dc89b1f0e346c74e77806a0eaa6bbc5351aed04361c4810c9b0b150c6c24d7589da35d26bec0391af90a761c6829c85470e34151441b89fe106a260c4fb0981105627f8414883313fc20c430b87160c2a187c38b061d0c461c5831086af0e241ab435187120d426b7c0971add124627e8490861b0e2c186436987120da21cec38707390e7e1c3839e87370e1c1cd44c989f61322262c4fb0989130e27d84c2898f13ec2634e53864e394a73ac53d1bc50dde11f83769b530e2c6d44e73806a35ea23ec03908f939c62e9860c9cdf03dc02b82688f23141440d885f0f220e040ce8d9f03aa02e404f80f09cdb05dc405c81d0f1721443c5429f84ca09ac2ad829e8f971f2c411880a8f9321443e44e6b8ba6181a734c24101ed399e0d581ee9ccb08fc1d04e6384860e82730c785108d397e2af85570d6d0ebe29d83ae9cbb16d42db852085331d0414c82249cb7017c2b083cc9cb31b3436382c29caf034406680189cab137411687431ad6065c0e88dd91c5d394e1c5867f02be0c32728c7570a09393e5e38c9b03922d52726c75709ba049c7178dd91c89392e36584ed0e2139261c680c91b1d391e2ab8de7001a09aa722c22b06b606740e94e43836a03141124e418a6215f23cbc7e50f2d31ae11c8c6a9c7f21d415588ee9c7b09040ca4e3b8d9a0d4271cc02f075938de27e849a9c6b155c2be4e338b9e173429043098716057c18446958e9e141434a8e31903a213e428884e9c5f08b426e8504912338b44488317111d38b618d831911f52a365468e2d039a073c5424e2d955607245494a8d95462a340e58ae69bff150c6ff49518c6a38b244bce29112d234e4a888d29c5b046c2244c6b8eae14146e3839497571694290495192be0d6c4a84b4397562d0c0e48c6a86a70e241a94e2b8412084c0ca4e29922e0c544834e278422087c0ca4e259c3608ec10981f29c4713f424f4e218586006413b81b306a9387e029826a888b13ec27e84449c3b157c2ad87409c3708ec0ca4e198d9a0d4a6dfc75b1b7d385e3ae839e8eef205c3bb4e15861e057c0b3807c9c2715541e44e118aae099a707c38704860dd41cf435587120d52706c3890d9a0d52705c5a5013a0a02150c38d054138261c3823f073509c604282709c0f0a74702c5db0bae1482701c08504e93806081802708aa36846cb812e8f0b205c3c247878fb61e1a6ffc03b04a92c266ff845708a62c226ffcb0508aa2c326fec5170a321b626b8c5611ae10a4629885571ba902ee2e38385055202ec1484dfb819203d21bbc3771bf31d741d04df78e960e4a6fac7530a0d37ce12283a09be314ac6f7c02104a537b6296858b010a36bc13987b30f4137ae6ea87590e811efe27f84fd07991ac635186b10e8103e642b87be81e703e410680f29bd3046c22642f987060be26f3c53704a9370e1bf8dc29bcb14dc6f1c03304a9378604a83e89bbf06b40d483e89bbb13f40b28019034e08923dbc8690f6d376e28381d11bb3206c6ebc85f0f2137563648dd38d8e148205bc0c901ed02ce059800f016d374604a83ea87470e1c3b083250745373e1c383a29b9b067c258441789fe035420b4dcb812a0fb26e4c6cf087e13126e3c7e11043208c4104dc5848a03da6e1c239072d042e018810b003137061c486d51b7f17343a04dbd80720eaa0fcc0c9048a03c20fbc1f7041207e2128c52904a136ee0d780188eeb1e8c42c87749b73174c3054db78f4209426dac6cd0e8136ce28a83c89b631b8c22b86469b5f00941294dad81d602c2419c84b106536ae37286469b531a240b5830c830b003c1d5417d830a05f41124da78a320eba6d2c5ff0bf21d026d1c455020604c26d0c52f04a5367e11682070a0a1e6443488189b3b185c6cdc103086d36660988d978f4e1e0e41b87828d3f1a7c35387409b2b05e434d8d938f1a208c4294d918ba2182a6c7c5d3054136363e388691099020636584c480ff0204006807e8d5f1a8435787409b17155c6c4c3010c1f016c13546098c121ca43074d878b4a02741f5410d8daa0d42085c10d021608926c2c5350a76318a6c1c7bf10ae210a20bc5dd082d36061c6829e8e2f13fc2ee841a8e2b1c5439287169aff057c418c31f03291fb627f84168fcf215c3f647698ed21f9a3f9c83d0fe51ece42b87b28fff0584112476f8ede1ffa3b5c76b10611f0e3b787c29afb11cc1d447af90b21eba23ec53f08f935ee29a83aa88fb11f41d6429b871a0a6a6bcc74d0d2d35de23983ac8f83150c29a8b388f5b215c3d647b58f82212c3da477f903e170e41e877e82cb05940b480188b7f170c28b85be82bb059c0b1801882b705740ad801887430e1c1d04d758d9606b42624d738c1614c43064d7180be09aa1b4c369047e0e821cac37f072935be14a827a83eb082c10981f49adb06a40d683ec9ad71cb43958d6980ae016c1124d67806a0eba543ca871ace00740108b149acf2a1c54c802515092a1e00f8023004e2a1a6b2c2390725) (q (ReplayFast.packedGroup 6 0x206440d87cf1bae0cec46b84e103a93d460ae801905760c327a7c2a10e520e841b38eb89e9b09147a683a10ec23cc47a44f4d9bf6024c06483671d720a0428d8f4b84d6003405a4f4992de08cc284881d0f923bc44a3410b8126042a7a3c09301693cd60ad8f2c90d70c6479a485d913e2224457819d045a21ac360885c9de30c640a7867105f509de13b8ef106a53d162b8892a9e8705ac2484f3b846605e279cc66f0d2d3cd60a78f349e67146c1404e21834e07ba08ac119022a08926fdc1f901923ce439482a100a61d8c1228f331bf63cec71083671c163d0c20f841b0ac212541e54f4381920a840298f3e9e8310ec25148dd89be138426788dc9e7f00bc03e4e2183f2032479c87290ec61cac39282451e6637ec1c3839b063a03241508e1f0a3a146c6b880531e7e09dc7a0822506a6044c0178e209e8306dc1f68f3c9e7f382c79ec41b083d3cee0fc8f390ec209140648f331e76382c1b3839b0652129279dcdfb03f2032479c87290542014c3b187610e56091479983870936107c252816108360ca403a82251ae236a404c82bb0031236e26f84e109b2236a79cc245019207e479983a11b9e0d9c194831d1e720a840298e1f0a360a04007807c9e73032414b8eb91e6f003c009807c9e6b1d3c6fbc2331bed3cce6c0829b0e52176c6e7831d1c3d3cae3b18df306ce0a0428d85170b363caa798c3751bf10a7e18e829f1e5f003400980b49e5b0ca40ca4f2b8afa39aa794c1ab06da07ba793c38903560892792c1ab06a93c8e39286d10daa35cc2904f218bba035420c4f0582ae3c1278fc0931dc7166c13f458186e23b8a05dc23501761d543db87dd072d15fe2bf85150b013c761e5841a9e37034413082a0815b00a40564f198086097a78bc73109893c262ee8f089e2b168c1404f13845a21aa788c7fb103d3c3e2828ddb0dd53c3617c8f0b8f9a20b2784c0d505413c1e0d581f28883110408e4f058cee0be220bc4171c1639ea75fcebf0ff13c0e0d8822490cb0674360886503a93c061da879a9dff0e043e78771067a0524158830c9dfb086c1874e7b81aa39ea77dc035075d3be66ed85049def085407b4ef5805e0ea2779c1ad04493bc608980189ddf06dc1a94eed90122072408c81110353bae40288190a1137ce3b18df29bbb02ac6ee4ecb833a3b2a774c1a7035200620d7c1af04493b2e1af8eca9dcf116c2524ee5829e05e26fcc2451bf13b8e0d58e0c82f71424405817a9dc31c9c39787129dbf1a043a04edd87b63b6e2e584028c5f18bc3a04ed9847e3b5e3b183a09dab1dac3d14ed39ada106a768c7671b6d3b3e0ce835b03a93b36114886b06be3aa2731c75d1cc53b2e360833e9d93166c13e4ec78a7e0eb2762c2390eae14223ffc4fd0ffd3b0e3b1860c9d831594735413b8fd6207a09ac13b026a006275fc809090d038603780e0817302e410185f69d7b08dc0378df78a12202c0bc4df58ea637dc6fa4ebb806a0ea275cc29b0542175c1404eb7833a07546eb881b0a053ad610d81949d671b0c1ed84b09d030e4c74081789d63030c2024eaf824e05da756c4c9098e10ec27c4eab876619dc0ab84869d530674271822d1036375c05281d49d4f09040784ea582be0c32751c0c701ed2196376879710c93a860af830e9d3f014c1344e9d8aae09a274dc53b074d3a660c9807e9c2b1744065860d1ae6385420c4e97835a131a6ecc56107951c761168dd88bef0cfc1378d808be317dc38e85f0872b0e5474ac7e110421422749c0c91b010e563ab83949d2319843864dd99bea37640ea4e8f819239f2741ce830be93a36299857c9d1700a4744c09501693a1e0ea8dd90a0d3a1636584c690831f8c4204e83907e1422740c78d0fc139fe1d983d4907f208441f4e7d8ba6360273dc5dd1b01390e2ab8e1e9c2b15542be4e078a6a0e9a6fbc6ed1bb720dc40d4dbf906e1bb26d8c7e1104239426d5c79f1031359611f8dce912f013c02882249123002c3c748738486373a438c207105121be2e8841890db004c03b486b8e9221a6271850490cf2a6422a8abe90bf174c14e485d867e1f563ea88248f2308b43c84299871a0a6242dc38b1c2921661c68e0690af08b46ed48518e9e1412425c52b1b6121162978daa907b13ec72146c98d9236fa411c891112d205e1bf8df6902b009c6d0439786fe0e5a17dc38305f50bde1c182f685eb0e0c17a4293870a0a4a3f2c37f1ac90e4e1bf83928f131f943c447e38fca1f8a3eac7e50fa91f363f287cc840f208c103479590461e523fac8230fe91f6e41188148f1b208c3c647ab8fb61eaa3e2c7db0f89002e40b800a8efb205c3be404d907a013241dc83d10751fee41e87fa8fd720f43f5480390a2200a404c85110111fa642887e8906f217c42e481190be20423f8c85f0fe11f4642f87d08f3f21a43cf477190d21dc2407c869101d201643488048fef21a43fb47cf90d21f3a3e3c8690f8d069641b81a482b320dc0ac482f906e21123ecc8370fb11b1642586c48f7b212c3de477b90961dea3ddc8590f751e6e42b879a8ecf215c3b347fd90ae1ff2391c86f0e4520b64398722905721ac391482990e21c8a413c86d0e451e7e43387228d8b216c36245139056144a3cec8290a251e6e41385128f3320bc289478f905a144a103c79d040d1e263cf82068ee71e6c10347718f32) (ReplayFast.packedGroup 6 0x2421c4fe789e21b6c2d985670c813f9636d84f09fc70f3c5f84fe189e20de42794fdf81ba2f027eec0dd177d3f6e4008fd98f5620527ebc2fd04d53c662a68f189fab0fd457c4c3f98aa0fd46258fcf079e30fa4b8c97110013f4e4008787025d3f46331870e9e871a247a14fcf8a2e145420383c900260faa7e4c109056e3f241294fcd909a1a6a7e5c52f0c32093c15a8fc981f21e824fcc9f910513f1e2cc85c0906b20bc41a47c5856e1f143cc4fc586c2254a7e1c4a9086d223e0ca8173111d3f063b387809f7f1eb412e4fbd802e00440584fbb8022005c0574fb78a323eda7dcc01701693ede28e857c9f6b0e2c7d9c38710453ec623f868d09453ebe1c5838703263eb635a83309ed70e241c68f6a9f571a4c3224fa98022005403e47b5866a1ed27d3c53308e20eb27d2c1031b46191c26b84369f471a343224fa18b3214c430085bc9f3f003412a499d87120e2c1c6827d133a09ea7cec38d070e0a9646f82a511c93e6628d85b89f2b04243b34f918a2a146c2de4f8f8056062403c4f798a36170276aced50ae53dae04982829aef03ac2134a098b4a027414149f180420942159c2b313e20e341c5851504cd281e3cd87a10499281600683aa940700441d649ff8a360faa4f8c2b313e20eaa4fcc0c3040d27d60808f7893e30e2c1c6800d04c927b600587a893d71cd410b845d08d613124eec56100be09b24dcc02702e63de24cec51b002609b24c2c5991b950ace1598d7d137125ce00980ae92e31eac129446589120f2a159c2b3089e25c4504845513fe3e3c50284650a320ea477a8011130a27e422449718a7e1192310c48908db01541e544659ed60aca1bec53f074d0ace7c88dff13ba009c7ca8a031f3e1e843d487a701f21e144178131025e3e746bb8a09056627d43848fa0856726747c88f9514063e7c3d080f90f4e20bc6ff89dd004e1ea43c28131025e3e746bb8a091f46281c4f587a510663e641c4837d071a0d6c1b085b30eaa11b44f882cb13da0acc31186210c3a053c4ff82fb08ca1f244b885c7104d11b67c88f9514063e7c3d080f90f4e20bc6ff89dd004e1ea43c28131025e3e746bb8a091f320e241c5831508da25ca4cecf911f2a280c7cf87a101f21e9c4178dff13ba009c3d48785026204bc7ce8d7714123e944fa81c91f2626727d2cf9905b60b444f889ed062a0ad26bbcf99045635dc323864506c21d2c18d89f5072627c43ef82c50f9227b477882b49f473e5450187071f433e446ff89dd004e3e545018f9f0f521e1409881bb08da13e27cecdff13ba3e5450185230a5e3e5c5044f959bfe27747ce8a09102a3e745048d771bfe27742978f91004e1ea43d38785105e3e527cecf911bfe27740138f6d130a3e7c3d48785026204bc0e681731f393e7e6ff8f5913b93e764fa82db13e13e5609886470db63e527c9c53f1f253e6e1af89489f330e1c4724f9788ee0e9a7cac1bb07120e1c0e6837b13e93e4e23b8d669aef18646bb89ec9f23040c08089ff1f1a27b27c7c44f1c0d3e361c4838b023618d41614f8b8a6a3d927c4c5351acd35de1c4838b0c22185c161811b13fd27f601c8d7693d7162c4fe89ea9f0f20cc2d947b58002000c13a87b5056d3e1629a84789f07107407b4f7b87120e347bd4f818076150c1d64f7f87120e347644f7d825e398432249fd87120e342c18589050602744fe477b8ef61e927bdc09304f53de60978d9704a127e624483cf13f13dde29f8e389eeb009c7b9c12f1b2e093a7b8c55507953dbe311810908693db629f84711c713dae22783a69ed3094c3228f67905e1e9a7b2c02f07553d8e30c86448f971f2c2434f618a6a38e2437c41d10dd3d7e1c086c10f3d3d763e387dc8c5f18cc3174f5b8d821bb27acc02704953d5e29f8e769eab166c2dc4edb81863b6a7a9c7270e6e181a7a7c66f02a2121a7a6c24307353d2e0db86d709893c3e3a48f0e818b031406380189e9306a40d38f3580ea01cc00c4f338eae37ee11b8508853f19dc0ab82fa84ef09141c380c91bf609dc6c0829b0e520e846e78373053d395627181d49ad7054442ec66f09091e4611384e70f2109de122886504ee2174481c329111923f63d5879891f30ac431c82ec90bb09144328277019237ec0498f4f04de027c7988dcf07361c9c395835906e60d9c140851b11fa217447c88b11ad6065c00687431e6a047c0a18e5510ae138c49148f9870e042c47c826a91fb00a40298f511c3d23e60af8f2c90cb0cac3b08dce8f230d7c432427791e209140648dfb01263d3c14b82770f22373c1cd872706ce0a0428d8f4b1e3600d47a848d784663caa3c8c245019237ec0498f4f063a1e443a4823304ae142440e87c91de2238213bc7910e9208cc12280c91bf6024c7a7829704ae0e1c05583731c120e8418e8d710a12207440c87c9101e3bc413b8197035a06ac705841b120623e447e84d11d6509de39587251ad6089413582771e651e4612280c91bf6024c7a782571e62235c3c883731c120c741958f489e571424778890d8f9a209246bcdfb01263cc412287430ea61d3c6e7832b1e5625ea3c8c245019237ec0498f4f052e095c137809f1e620e1c7a6831d1e36373c1cd87270e4a1cac1ac83671c163d4401488d7061a0524109890d117e1e4426584c711b9235e1ac823305620c1411281970a12))) (q (ReplayFast.packedGroup 6 0x3042418155162209443d487850262070c0de82070fa614322b4c42d005e00e4558810300361e0422784b7026112b6017842d07e612b2286c61f0c460cf225bc1cb095b11ac58644838aae1554561804b15e112066cc8dae88730f2c552442f8b3610bc7a58280885f1c2c1d2442d800a0e9a215c1c91b450eee36584c0874b166c2e042ad8b3616f20a9c6850a41020e0e480679b32094a020c5a507d9001601a802f007600e400d8011001e003421485230a2e14fc29d83a50a6a23a4020845308aa040c0a9806716262c244338999152e26544cb8daf0f421ea43d287690f0a1df441980830a22143c30d842b0c3e2c0c1fa8af907da0fac25b84070812100457883bf000a012402382ad0376070c0de84f9040e1b6c21742ad8256029c0b680d705ee109a041cb031b5e1e8c3b587a90f0a1e843fe899502060fd457c83ed07d6101c2538af10872152c241848108fe1e6c24d849d0b0a161c346816d0256070c0de8573077617a43b388290106081a033c00d001e004400d804108a611540a98067172e10a422a852308a62cf428b824f0f420f3c5b9851507921f9c1568511085a188c5ad8b830802145c7e78b7b07c602345a58281069a0d2c26488ec855b2e4412787a1079e2dcc1e5847f0f4a20cc3fe81030872129c1f68b7b0b121e6c27886db0ad216ca033c00d001e004400d804108a611540a98067187e319a033c00d001e004400d804108a611540a985170a46145415680671a7e0fac1e78d27080e3542033c08708aa114c6b081030036003412787a10f521f9c3fe87670eee1df40228d2707920f2c23f848d08020114693808715022a0c0338d51014e10340dd84f309f2129c286851107c50ab6006800f0022006c020845308aa054c291824f0f421ea43d287fd0f0a1ddc3be87bd10660ab2217c5b30bd2178c41442ad88aa114c28b85230a2a0ab41e784ad0a2e0fac1f6842f01e6182465c84b98bd62212217c4ad09f6040c2918fcf0816102452c8ca51a4617ac25b84b9084e03c4120823d093a12ac23f842e8973181c17b875b02da13e40dd812a895b03742568fcf19490ab625c82ad07ea34e225cc3f51a5912b606e8cb8855b0f3c15680dd07ea32ba156c3f5195e345c1e483cb081a11fc24685eb07ea298c6578a65055a0a1421781bb014e021413f8c7c885f13e427986db0a1a14442d941539abe358c6328b95162236bc3d48777199203746a7815307ea34f20a9ca7d14fe145c00d800f07da0fac25b8fcf08123494022807102da05cc25284ab19e21acc3a040418a2e01046098c15174a2ab459384511b5e30343d087a90eee1df41fa8bf907da0fac25b84a7164e114460683f517f21ff430b89d113a6300c7e7840902a62fb402282f702da01c406e8bc885ef1294255875f0e81054e4e889d3084e3f3c20480d717da0114038816d093a12ac23f87410872002417b404180822abc54c8ab1150a185c2288aab1b5e1e843d387a3105e1dac0a983f5085e2a9a0a9c51707ea2a9c1f683eb0972054a217c52315523f3c552854b0f3616ac2b8864082a7260c4c0852315523f3c2058aa50a9615cc3468693094a2a840c881830449010628c85170a46145458e804102a610bc5fe83eb079e2fc42038c06885f145c2918515085e2e7c5d08fcf173910be12787a10f521e943d1877710661dac2178bf308a21ff41e78be707920f2c206840f08fe123c2468fdf095a17ac5e0450d894e1b2c21c87410012001c17b44bb89e206b427c44ad97ee270c4e28429095a1d043a184bb0b661b6c27884f9035a132225dc9c3138a270430b850d0b0a161c2b9868d0d2612ea256cbf7138627144e086170d7212b42d9850d0b0a15cc34686930d2212ee34784a517aa20a40b681910fb601c41128007032e12c421c44ad9386271436d86e509e213e45ee84bb03ce0892217c24f0f4e20bc3d4877d0f421ff4228861707da0fac25383cf085e0014003843908fe0f2c5f5849b095a13e40dd8067014d12b634686db0c8110be12787a1094e1ff430b842f0ece10e423f824f0f521ddc24e816d014201c2217c24f079e13ec3d4877d0eee1144004842f17d626fc5f484b708123f7403882f702da1d04255c4a50cfa1272217c24f0f521df427d87770796101c20889c7180212dc246874105ee03745e142f7814e01c40dd816d09f21d64252415397f60fac1e78bef080e3012020c3d9010e0fd460b8ba70c2e27c43d080f9008214342c685910b262ed40a98bd102120adc199828082a7305c5d389f10f461dac3d3882f0f421eb42288c0f0c2e275421482b105ee010c78c876705e2054c1618341069a0d2c17784c9062610bc348868f1e1910be7f2864085ef305c4ec89d7175a10bc17b83cf0ae62fbc2f083c907963014247840f09e2109c27c823d1de50bde5d682b113aa1a4c348868f0c7e2f6441682fd0f9a0bdc4a3442f982e1b6c32086931fae2f62020c9f10f4e1f6441787a90efa1e843f38451181e185c4ea80870f3615242a3854b17de0f2420083e3094e10bc25684ab0ece010401f84f109e61b6c0dd8fe117ca0d9432080a7046a1d444384b9d879e2e7258ec5230a2a2ca458a8b2b04a211443d087a70f4a2c9441788331fce0f3c58e4fe787920f2c23f8fe7163e101c5904fe788021ff43f386170b121e6c7f384a707c6) (q (ReplayFast.packedGroup 6 0x1f143cd80031b6d0cf627e84ff07710b9628f85190b810b86049827e85bb1ab40c584751c4507b627d84ff012a0fba0f4c2e105ba3e4c0f482dd03da39d44ec41ed8b520b740f682e083d30b8416e81e909f613cc23782e085bb0b840f5899b05ba269423c89b5095a1cf439587391346181c2f582e50d6e26dc349892685c31ccc395833d0eee1f343bb833d0cea0b941708a8314f61ba421942e192ee1b8c37382e1149125de53b86e505c2291a33ac777067a1cf43958607095a1ce427d82e505ba1adc4bc8977145a19d450b497792ee17ac5418a3f0d2625ba4bbc97909f6133c4bb497994ee289453d8a3d0bd61a4c4bd4777867a07ac4cd89cf13b213fc27d8de107e2271219ec1eb067a39d44cd433d867a39d44d9433d85ca0b84399872b0e220cf4256873909f60b7435b8777134e26dc4d2842f0dce1a4c4d784a912f11dde77d858d028a02ca19ec33d05c212b4399872b0e7213ec52f8a4305ca0b743888a650d6e28e437386758d26133c4bc432f88be10e20f5c1eb067a07ac3bb832f0cea0fdc4e746758cea07aa3cbc79710590cbe25681eb065e276233ac4730ce9187e30b8644865f187c52b83cf132611cc4d441eb93a20cbc23781eb110911ee237888488670b8452541eb83d611ec21944f58a9a010c12e41eb83d613ec23d84f493bf19c43cf49d78b360a024eac9df1cb6278a4e9c2390eae36c41cb49c98b562722384c4fb08ee1c24219432f938a0cbc4e8472389fa13fc50283c6865f084410c809f0e4607bc235832f07ea27624e8c9d1139e0fcc4e249d1937e11cc44249c78056061c4e1c05300f9270627e84ff1416396c52d498f80720eba442c72b0e7222144c749bf88e211f443149a989fa062424e483f907e17ca431cf7710c6263a4cfc4fb09fe3782219cf930422086427d847d08651c2638484f08c37185c30d8da283db11ac0f64997806a11ac1d781ec8b571cf439584ff084216ac20f499587ce145c7b2476f8ede1db24c7c4fd0939260e119874f0a0a2606718869a92ff186432347bf80aa1efa0f6c7330e5613ec27884f303da1c3a442c18b10cf1adc71b48639c4e1ab471b486189fa13fc139482b8a2a3de23edc53b1ced1f4e22384450022369a23cc53b08f11f4629d846988d60e9a217c469085d1f3617087128f3313ec27f809d0b4a0fba27ac70909e91dde23586748e4713ec385c46b09e51bb67d184a28ceb13ec27f83e907ce003c28b83ac8cdb213c34d464189fa13ec6f4461f89fa13ec27f83c5078e146c00983ee8c37398432345f58e260b6c38645e9828a07ca2e4c3790e21161673a82ee896f120c28344ad895a161425b45ab8b1a181a2c2c5850b1b088c108853b1eca161e73b80f08b0b1cf439586068ad313ec27f83e707d2143628b8184896f13fc2108a6c895b13fc20f8a6c890720fc2fa41fd83fa1422240c28704b910be27e84fb085d10e63148444886707bc279442f8222111a1dcc9a91cb6267a19ec4fb09fe16641f3432f89f61c2c278427380aa0f1a12dc487079e1a6a0dbc6d7036e0d52083c4df020d081e121832f1b9d070e02f8dd882ab136c31f810790a238c434b40c186de3862026c75b1b6900162168273009a001401d802f00722a640818617089e006c0078107156a0fb4253843710021e1c0604107807600bc08340c19b46072c2174005809a09cc21680050182055430b844f005e006c0078daf09021e840e587fd086e129c1f6846b07ea2bd20aac01b000a09cc297842d089e03040418617005e205470087a10f521e9c3fe8785105e10dc21a8da30c8e19140a881c3037a072c3a286bf0cde1bb4430886310121f6c24384b1010e002c023820708d6263a084c04b04b9030600282730a5e013430b842d089e00bc01c801b001e094c3d087fd086e129c1f68aa709520552002c04d04e610b401c802f020614bc30b844f0036094c3d3882f0c8e00143738154800b113c30b852f003600e4017810304a61e9c41786470db6191400280c115421a4c556846b15561b8c55785b90c022aa2060c039005e040c0848a9f058a2a8a026c273085a00bc01c804d0182040c55383f302ab11ac55540c1885a09cc0268617089e00bc01d8039003600340608a99154e14bc0438db70a36160c3fe879b0ece10d423f83bd08710306139842d02aa3f640aa852f0b06185c22788010f3210d41dc800d0a3611fc1e5804d005e2bac1f980c082ab00ec017804d156a041e1f9842e818311ac576404d805e00ec2cc804d157a00ec0178432809b0304158801b007200bc22785a50b32160c30b852f009a094c08181070f421e9c4bf8aaf15361ecc3cd882f108a37b470186470c8a172436087450cda20ac3e8833c818300bc01c8483009a04240818a9e809b113c297800d003600bc30b85990b4a094c3d3882f0c8a191c3a285830f421e6c3fe851b086e10d423f86bf079612b41fb804d08d62b1a026c675010a37b43b383850b920554060825b077a013439144ad95922bbc04283bd0ecd120e01d802f0b322af4219c3f7085f11ac55c4273805e006c01c8ab1020600ec55f842d089e09cc58984b7090109ce01784ad15f200ec55f80391562040c4ca842d089e001400d800f085216641f684a70ad21ecc3fe843708661444285861101061484574842f1596021470182730ece) (ReplayFast.packedGroup 6 0x27d24fbc6710d3527d62a088ee93e70b240f749ef80aa384a4f1c875055623924e8ce310a1115062d788f2852f0a5c2a089e313a230bc1c88729073a23924e8c5370e520e744e88cee907319c42f7869b109e20e24f4c0c90535278e14b854313aa318a4ecc81f107617ba4eac6b50afd15066858537186d0a5e3bb8729052e0e742a08c37185e27461c888e48a83159439b87290a821adc4e7c8ef138f15c447849c591ca23cc4e0c35d11c526de06489af847a03da4d4c0930161268e4608997854e231a3f7cfc102611e76104821501e10a5e3bb87310e523f4414b45ed81d600a405842978a8630dc398872911e6269c4d188e306a60b2c3948543186e269c39888f31346238c1aa835311de17b46298c6705920a5c55e8997005e26a214bc8f3186e1b9c36f8729134e1cc44d188e306aa0a5c59d879d0f5f037443a479d967630dc5d381c91162184e11e81ee852f0a5c60c854d13d2145c29185c5013e024c1ff827f0fde0a142ee879f09ea239c6c386130f5e31241ee879c9353024c6d649a791e6268c471820903560e844c549a386ba0d7c4728e651161267e02a83c893371b0478542978a2e145414b499796762e9c4cb8999839222c24cbce6511ca38fc1ae80ef1cce238a4c9c23d01e1263608081ec931723cc458836111c912e606e84b8852f0a5c134801304fd261e398835106a60a5c04c827e92f7188c7e4417b846605ea4bcc7311e4525de2938faa923f114c4c34083804a020a0aac74502a9247601389f4923708b472a4445845a1112442c027049d043e229810e809b0e24026442b804610aa437c2431e5902ee15580ba90c7030c76e484783463aca41ecf93132d16ae73985aa8fcb1d5c3f247d3805a379a3e6c0cb10dd1f2e3ae8e0e8f7f13ec6ba47998412085407a4781806a3a223bbc5eb11dd0ad622a82b48e6712cc1f647239d7209ea384c5510aa61d02376c4e31be9186e275861a85f319c417c46758126023c6c0461f8a0e3c44202461b887617de0d684c48b4f1cdc39886371c65164e109820b03e1160e2ac83c88a8b01641124479847a031c11244758202019a237c2c9058a07ca226c4ff01960892223c5611ba91116269850485471c3c33186531c0a1d042d385210abe0a8a219c24f0eea01c2218c093050110be39487310e190fbe120883d1e6a13ec78142078ec2081a1f0c15b03290cf60cb82150bed0cbe1158ece85e31d3c79c42b5804e186a0f6c619056907a63a782331dd635aa087c1031f85019e013806681f72014426403b807603ec2278519088a14fc0f48ef503d903ee2278e39089e00ec27e84fb021e03ec0f6c3cf131a11543848998821f043c227811f10c607a60f48a7b08aa29c20f4c45708a629ca087c44f09fa13ec07dca03088d00ee0f6832f01f600ec29183ad01f6149c23889c081f7043c237856503da0cbc0f4801f067a113c2a183e1138211ac22e867501f605cc1f7872314aa261c4bb40fb867a117433a83e113820bc4227856503da0cbc0f480fb021e11bc00f812f0f021e1407c87fd108e10d4322869307de0b1c39982b502ae11e21f0c471067b07b47c0832f89fa13fc4ea41ed867a07b44e0832f0cea043c23780210a5213f42b2849d110a05b44e480fb08aa3dca19ec32f0cea07b44e08617021e11bc010852909fa15942278473139203ec1278f730f4e05b441786ec83db0cbc33a810f0a5210cc2b2842f03d627242a2833d08de008439584fd042213ec27f847505ba0fbc6e78911123e246c48e824f05c610c43d0844d0f360e442c183e103da2872217c11f085e113c431442f81f60cbc33a810f08de008429489b9085e1ccc4fa824f02de1e8407c87fd08f110be087846f01f626e416583ee865f10bc19789c0885f13f427d8de90e6610bc2c9844f0fa5164e087846f13e21e9c41780210c3214a427e864513ea1a340b684a2885f159421789c88a8b15944e4844f110a15940f5833d089e14fc6b344798c460ad421a829f0cee1f2a07dc103020203ec33a86350e65113627e84ff0eed043e08785151ec903ee27e84fb01f6040c226867485e313f427d86170c3219d46f48732821f1efc0878dff13c5043e17887330f9a14a432086750f7e10cc2b2810f141e11e419e899f149a164c2a289c10c2e281a23cc2f10e661f341f785290c8219d42b28025049e1e9c417854508f2270422786930c3d043e17887330f7e27ec02985650f3207ac4e4833d0056043c04980188f331efc3cc8a4d05e21ccc32086750f9a0fbc3df856512f2151430b89c092f314a4013824f0f4e20bc3d086410cea10cc3cd85830b12295c29d85210c562704349843988aa1912178c7bf13f6014c10f873905620bc4186826a85e31efc4fd8e1f05e225e44f142f19316040417889fb00a613f427d8529004e093c7e587a10f52270407c878512f618443118675087211342278011025e05b403e498b93f615944e389c88f9b1efc3e6473389fa13fc3994987839a1b9c30d497b85e20bf45178101056925e64fd8193005a270a4bbc2d71481219e7b3824e8f9b27ec0298fd68eef290472d89f68e6728bc72d89ee8ceb13f427f8a011cb629422a2c47108f31cac39c8f7710cd10ce2a585450aca10cc27e84ff078911be27e84ff1316396c4c344338b56293a1f7c4fd09fe28dc72d89f28773)))) (q (q (ReplayFast.packedGroup 6 0xc42547c06b167a02cc03f85d1111a21d44588a57014a10845474b458aee19745894b3d86e63b6258ec32910e5024e0498eb896271ca439b832b0d6d2c4626988ec9203053c0a88900961f1d2426d850496130c8435b4af99d7e1012578c4050cde081451b444d847a1132577c96d11a22bb62718361142d2bae277871095d3064c35b4acb862e27da243c151090d2b2615c80c090af080442b4ac785720304109831095870ac415c88e1157f053c17c4abb85620be255cc35b116101ae29d806a91af1d3c46b4487876619bc2434aad8ea61422552c7530a010cce3a683329513228444d82a7115527662b889d894e70d2c1124a5b8ce20c6434d49d98ea627642844a4b8eae37da507c11704492806338814f1b29271e6c9817892371d4c6fb4839850e31ea3facb0f15ee0fd454a47e19e8212923cbc46b1afa117460681031aa51e562358d1e8eff05ac187471d95122d141e78b488c3b11741d445ef9f7e1e82199c571107107667c387a4833708dc28480df8efe037a084c54f021101ae035819b066607621c9c7290656281a199c245140223bc0318729140e1d4c199819311190cce189831d14b107660ec88ee85f708ac1b088168533107c07941d980d6066c51780c90bba076414c8241083e03d214cc3130e521cdc4468a41149623c20ecca2f0bba2394064841f01ea090411e888d147e0d640ec41fb945e23ba0ecc2a31315066e035872911de066c50388e50eaa027c11c81d903f622c42f782991036375c19788e306de0a8a0fdca2f0192145439f873d047a02a405582fb054607741b882250c1e3ae20ecc8f311ca08e43aa809f0b5e137c283881b0fe20ffa0ebc1d703f607620cdc06b03360ccc1c945ef8e621ca426584dd138d0e4e04f88b10e5209141d0835911de1714798832b063a0d9c47988f111c2238c3a3867107060674360879712350cce394824506e60e8214cc5070bde137433088e8833723bc51788e50eaa0c4c04f806b0a2a066c1ac82db053222c411583930fc21e543fa833311c60dbc47985af09ce0ffa199c7310e520ccc1978a5b06f517be2838f13099610bc4794299819208f405481dd06da0a6475c43b98d7e209a17dc73f0e7a057479382251d72069c1308018833723bc15188f3145e01ac06488e50eaa0c4c398873d04720a5c11e80a90156066c12b84df1d72141c79381ab103a05740b283530f92238447582f585623c12151c7310e523f4214bc8b111ca23cc4c58a0f1e25066e4778a2f0bba01ac06488e506260a5c28b873f0e621cf4394823d015202ac6e8819b02b63c9c21882a3138a28b20cdca2f11ca0c4c04f85170e7e1cc439e8729111a066c1988a3f02ba3c9c21882a31389066e51785dd11ce239411c87550626148c39887290b8a1974190870f11c223cc0a785af09be141c40e881b103e20943e487f110761f8c17d82f507fa17bc40b85490c3a0f741ae83b880d70a5c03588ee833308040e9406b8e3a278c394806b03360e72035c1990cc61c744588a9f0bba278c291832900d51c764f1872904530dcc732419993c61ca40cc839d1b9e08fc0cdc359153e0a144f1836706ea23bc458887511c623cc2718f13033a1b0440c871d1bea1f3c6f68eca8333148c0cc819b13c60ca4195831d06ce0dd44778a9f0bba1714458887511ce23cc471888d11e2238411480bd0e8e0e040ce86c114e5066e291819906e6278a0ccca9f0bba278c398872907423994387824311de22c4035c32b063a21d4473888d11e6093447888e1017a1d4c27187a90706053c4358d9f00d601940cc819b00150a66398873d0e521cdc6c4829895431f2417c4a9f855223ba4f1c9e311dd2a6e53e805f0bba160a54cc3670501116e25284a308b612421a0c34105d52a1644a8915062a2412541c2311d012a0623583a894ff02540584a7d80be09a2049c0cd012529463a8823114a129de3388154891f017424783ca94e719c40a7887094db362c1124a658e9e298e119850892e700344b94a5b89961c3214bc29711dd2966470814f1bed0aa643a82a911bd295e0378874938f3a4447446ed88d63aea2a0c09103ba02d214bc543052e0d6439489c70a820d9c1ba83731b9e281c12186ec90db003c43646ed91e601fc29a86ed0bd62aec47188b110ea067427180dd0e391bb647188b110ea1b043764a4d949a257a528cef11eba0e4a527c45d1e85293615389388a8328bc47289e30a86271c14b8a4d149e223412088f101921cfc398873d0e521cdc2bf8571185a318c18b88e102be3a9411282d1059e38ac2a083ef1e921c2c3864a4f91e2290461785eb0afe30b2526c7290e6e292e32e85350d6d292652488e6827704ec28449d5862a23924e3c29713aa0dd41958541138e3612523c95f10d624fa4eac2970a8627541ac8a47145e177420f8c5094930ecc4754a47938e0c4c196888d148728fc4724a038e9e280a336c3930cda1f7a520c31b11c928fe1188a0a947b08e4501409381260a6a51cce6d0a1128de1d98486945f239415388de945b08e45054a2591c223c418c888c9403280450ec21b01e1285e7288a0f9b8e1f92505c7571d2a1f92503c2451b9d28161ac836706ea238c7ad88f293f71b0c6d5429793f60a5a501c9810a1127ee29f89fa9403145c28a873f0f3a03c422680c90bbd27ee39887290e1e) (q (ReplayFast.packedGroup 6 0x28be15e8e3293b31ca411484a5111a22c443a810705462a7c4d185d104661d3c3988729126638cc479865506ea1c4427084e90a0a206446f87f712d1268e39483671206259e10483a092671d3c11984e30a0a238c1af8ea911c5240e3988353057e38ca38dc967128a1aee0a788028c7b058424d42598546096451742a98cde3d7a12cc2a904b21ca44818a0685c31cc41b68f2505c207ba12cc2a30bc207ec12c839305510cce119815484b30a8c38d8333149a16ec58486710e9a0a8c2f081070e621ca41198259148618f44d18b9d103a213c1bc86970c72276231ec2a304b2290c0a7874d0bc2041c40189330cca2a6c1ac836f14820674119814f07061d342708f2b14b2367c145893084b308cc338814f07061d3415187310b8a2e7451c8f2b103a20643e4884f1ebe1e7c17c8bb50d2e1aec35e810104b218f43e24b09925a0a9c49f433391e20aa479887290552281c189871b0b8a23cc47085af06652c067af88e295ff06ac1b682b906a50b862cf82e095e338c422c4a9b8e621ca44ec4199844e141440e881b0f16375c0cc817694872584153893a94832524153892e8e370aa415187290e3524ce49982a712ad276638788058b2a16f238dc5e103f61a7618e8a0685530a8c154469b84721d5c18b85090c5620720bac4dd024e140c4058174818306ac06046998d3a121a315c84f02ae18e479c45db8e621cdc21e86550c6d175e21f84c08b7738b471444af8c6a1482151c2a30bad12160ef80b4884b0af418642c1863e3a92151c425054612142e981070bb615ec2ee87290e6e239447382390582125c4758aad103a202475588e1064e394c31586b68583109447282390eaa177447382a3090a174c08389e30b8a23c434c8aad103a2064404884f0fee203c56588e102be0b0425785bb14922bc447544af847223a4257849a8cef041c2904485890a175a326c02900f9175e2e988ee890b109444685d3020e176c2bd87290e6e381424288f10bae1934584869a8baf174c212888d090a23c44728231155a206440781071c0a278c474871b11c21274257c5d702d60b047a184af0c6a0d646d4831314150b062eb85db0bba1cdc54d83c913d20c4400982c1050112164728231155a207442787310e52171434c8a4113b2296422c85a90dca20120abc67702ae1cc439b88090f9212124c3c2bd1d4920161ac86390e1e23ca401c233024e39b4717471b8ba623bc21288e504621d540838e0513c603242eb87310e5227540a78a0b1bee28e41ac8063023e049c458864f047a03c405585bd04aa1c3c17682bf138912be39b816b1e8610a431a8443062223b44c384cd11c61b0c0d184ae884b2d1413b84248d3b19bc4028fcc8d37177444688e711c208cc556881d0926202475588ea8b773d0c21e8e04884b174c4468a5700fe0a8c08385db0af617742128aff0b761a64478864d16251a662b888ee8b77223403f84a50ba6041c2ed857b0bba295c2128aff0546175c47785eb160216ec3258b12890b12147828429056218da22cc69d0e361a621dbc36711c50a8e0838e04824719bc34d41078246041c03588f10aee1ca439b865d065a1ada0acc497149104a63a48a42824701ac0838bef11ca08e41bf85d10e9e05b42e987310e52171439b88df11ce030c284881d1032206c40187f71bae3b6c75883b114920edc1d981610922125421488e908b223cc2db866305461c341ac836f06f2132c51688e311620c5c197819d1c8a048c0438771025205643b644598c7e136c22c46eb86ba1b0431f86ea98072e943044bef820e2d163948b1c9487137c280496991ce132643188ec820f223403584c912d215dc08385b70e621ca4299870f06b21c3426588f114822a3a4b4c96900d6041c2db84c90ba21cc43948737168a1984387870d06b2132c2748bef0d6e0c4c5214bf38fee218a5f7c8f11482285c5ecc95512b608cc5ce8bd19e22218a5a2c06b020e16dc26487310e521cdc25286570e1e1c3435b835909960c4c547ca1711c925a603585d311bd041e08388f2887710ec25244c980d62d145478f3117a201ac2e8810717b210ee39885c50e6e25bc4b1874f0466142440e881910121fdc24388631d623b6c4b4896b07620f6421d84c917d3084c2484bd180d6174c547810717a12f660358b4509492f46798893a934f030c0ab89a695f30034009823d01692b0e77c8f5a94b30c6c51f49a7876619dc57c498b89460d565e884a4820f041c547806b0ba62b0c4788577111a1b6c28b87310e521cdc47287490cba1adc1898321147e29641ac898b138a018c4d3823d06aa2f56170827f012e03c2561c06b020e2d144784a058e9237da3dcc10300cd0e3e22e8490820f0e3c3dc8106871f0e3c08347b9911a08e436d87310e5229045ce8a3f103a0d641ae87c911c6269c5618352820f041c472463b863a2382083c729151e281c0358df301ae17442e985e10b8a223418983590a46041c31d874509be08cc280881b106e137c15788df11ce28143dc80c30c3e16b478041078e8a137c1198f0f0e3e041a5e8c43b1e852f0674f8e6e8f771eec3d141d7824e075a5dac931063628fc1ac835d06c224bc46081ab06a60ac415c8abf12592eb62768e96974b17442104b9d8e9e14225adce6d0a052a3e03585d3151e0a96152887496970ae46d44b4982d6) (ReplayFast.packedGroup 6 0x30b4257849d13461dfa0ccc2a90b9e1734151810706260afc47483930a4205d611985d10b8a239446f88e1066e23ac3ab8a0b029e14241ac8175103206643fb89c503d225a21c9c32b02910afe190814882eb239445887571005055e15482a3111a17440a485c502ae23840ba88e9057b124c19b88ea82eb0a8c470814f04660a943948a57057a05d41898d6511610af611982a514ae28140ba88f306ee22c20abc2a30552055c15285cf02921cdc19282bd18590aa615182a9057e07ea17cc3b305170a2c28442bf87260522154c2a3153d05260a488f085173c44758414985520afc0a483b905f10526145849502910be615188eb0b9e17442e681070b8a0be4290869b11c10ee60a4873705460afc2e782a5077201d40c98e9f10b50ee60a4815f05460afc14582a50482050c41843519cee03ca19bc8df134e239a185cd8d13ed0be6498895512b2269c49f428b91e2052415482bf11ca0a2c18b873702ae0b84470428b82920aa415f88e911ca0a2c17c830b020e0a8c481823906fe1d3c2e887310e521714470867102aa23cc1bc86531c961c44265850110321fdc3cf8969125e1b0c49a430b82ae0aa2145c1070546239411c82f911960c2c0ab828b1162238c26e835b142d0c2e2e785cd0a42235426e8a1706b20d6c0cc895285f3041c39b8e3305c30c7c4c342bf968a0522154c14905461ca458e81fa84b7054433782310ea20d8440b8a830fbe2024427825a85170dbc0cc425992aa0f6c4ad41998b9a1cc415f835082af173c2e686768293096415181070e621ca42e2869d02ae22ac44d88ad11421744719823911460a2c0a4888903321d3c1c288af0a1220643fb8eb107620ecc453843d0c363d0c454889d0d7e277a0a4c5d11146228411c874f1c661cc40a485d7115d052645082390e9e38cc39b84e315da14141898317103a195444e8809057a10942ed81488517174445188a1047222b444d8731114a0a2c15488af09b2214440c87f71db6218c1ec8bad11510aa645082390e9e136c428881b106e1bac481889e851722942e888a301861d3c71988a10e6e222471784dd103a202414588af0ca60aa450b8313062e227415e84251b5205262d38149114e10a442e42a98ca62224398872906b20d6c388889f055213ca145c74f1c5e206c41b88190f6e137445087310b8a1cdc57686eb06260c5c44f82bf113a0c2c186825704260a4c137835682af055c478419989de19442e4415782ae1cc4394819906f212943328aea83d3110c3df41998466055c34e89d904b20a8c08381990b7607a414582e11c660be4461814f0d362e7446788cc85f31844332844f0ba21d3c11986db05461cc43948a5906b20d6c38884cb09d2141440e88190f161f2442787f7066e053c33889f702ee0be434b852702020adc6c18646866f24b44a0886312850b862e8837f0e9e08cc39887291c66194c52c83590e22132c28284f3103a20943e482a905c2231446188c11192053c17c80c3066e1e22170c35b127a1aec4a542a9857e3bba145c37f0e9e08cc12c82a3020e24dc46889450e36053c3328a9b06b20dbc3f28a51129e1f74145819d0ee107a63a7823312ba231c584862b103a1384282419984b20a8c08387310e521cdc0cc81e90552199471982bd0c6e29641ac87110e1e119c2fd82ed1bc6095401680f285531d3c11987310e521cdc52c8359160238cc32982bd0e2218dc26584290a0a13cc40e8443101235ac4b2894d1c9a23320f4c2a303f506663a787310e6e24c44ae88c71c66194c15e8637085207a44ab81991c5e0c4c40e8da9101235ac4ac41e98ba210fc5ec4199918e1cc43948957024e200c26e8151033225641ac844309e61c420abc69d04b2041c3988233094a055c18d8e2d12ba25846098aff0551055e252869d13b2096415181e902ae08f40a282e112da174421d8259054608f40a282e112da041c1dc8e33187e0d7449e814f04661a6c5ce894d119f2aec40e42e183560b821dcc74f046625744b0862b09be2fba0abc1e9094a1a7412c82a3020e2bbc2e88157128e258446a893b12c60e0c0a780c31625055e3a785c512920dfc57688c3029e19c4719815705620afc17c899b1189055e71986550b8a176c2d388cd087e055c1dc88ce92931d3c11988c70c56138c5f741e9894a1a7412c873103d22bfc4b688f30e622bfc119810705521cc457f89c1187d0aa63a785c509be25247198505057a20642ed82a892db25744b6894f06ba30fe26f8a16887710ec49d4c2d861a0c2c0b3826883d3129434e825915de23cc08387310e6e304c5768e33057a19542ed8637119a10a40f44c138e9e08cc3988737118e38cc27182bd0caa14142ed8637103a256421488091ad52bbe577895c920706ac1b689029197232c0aa8671127e2bb446142a985522562465c95715da232a580c5cd0e620ae41a8c90306a22a860d9827e8baf138428388190fee218c76d88a907b213a42eb469d911a1a74478477395421dca07bc21b01ed268e53e8f428d3b09644ec869d11de041c2e28f31134623844798233173a20643a7867116012fbe40e85048d3b1ca434e89d8976b086c07a49d9854627641524abb8f922aec2ed4b138e9e08cc5ce8a2d147220640df87708c571f2449f8e33029e18ac17c89590562176a584c9570d7624fa4ecc9d911e1))) (q (q (ReplayFast.packedGroup 6 0xf9429041b183620062369cf6501e51b3e36786d30a4129b62e887ec94a314bc22886e7106128f60658418943b00e41d640af806a02540574a0b8b3214824fdc45d1d35104e209805883db040417981ec93e7025400c498f88e6263a4f6c75d07391dce372852b0b6503f607f80fd02021dca4efc02d00a601ea4ecc38b0cfe1d02020c09d008127560b083ef1cd1268e20e80c91b1e017e02f89a293a30de438a49c78aee15d429049c18cfa1ada083c1071ae526be6b4826c934715841e449638ba6363c4b1829c9337146c28b857c932f14bc7b4498794da363a4c0c013019a09ac6c74631998632a41fa8b548c5b18c4316874092eb1a043a0863109210d261a48f1492db1b2414049698a760eaa4b2c4631d35258e06682808c4f155c13546258c4e18943a0495b8ebe36e233cc67b0cf214824acc761065635924a9c75f1cba19e432586b6882f109c20b494f864e3a824a6c2ab072d25263b08a06928f1d4c6fd49458eb21c323dfc31b1b85188611e841d019603d44a2841d01961f342e887ed0eb6182c30689850aaa18843df4945883a032c4d749438ec6174420e80cb1ae6182c7e387ec92830db4792493f8aba1d022eec7090af111160e182a10bba111249ec0191cae014c150493b82be0652095cd97025524de28e8058926b14547cc492f80aa01ea48dc0390751241639887250c0d120e3a6848292071d4434ec2390d3923fe39887250c151dd62bb85751ba904ce3af860c80e303743ba8070825b04cc001812c91f715542bd48bb93da092a25bc753045a12da459c8b3132e22ea45ac35d116923d60e581cf1779235645b8f9b1231231e3a9874912e9205e0ad83ee856b14bc15a47f986322afa3c9c5cb1d610b8634182e08eff1b2c5d645f58d121dfa2a8c56114f901ae3c9806b0e621ca42fa85510cee1c342358f608cef198c40b45f58f2601ac39887290bea01d47b68a810e1917d62fa86770f261cc439487dd0ff2129242dc85b061e00a415e47df8bf21f7a460c0eb0c1117d603587930bea22960178a8090d301542c1417f82fe089241fc02d05c51f9648d8a4b12291e4e03587558a763d921a8c05310d10b8e29e825480d71d541a8806b0fca19dc3c982e3088620fc6be8e3c907f19dc23584a48fcb17f407947938bf603ca3aac31300d622942fd85f50996231a31ac31711fd08ae11585c48be71d4c41f8aa48ab7156c13342a791f623d415389048b8b17cc1cb406b9182227c3f287310e52171432d86770e1e1c342a8857b06b2132c03587928b8b230444f85c50292239447788f10eaa15c411c8e8285c71cc439487130e1a19941718634918f052446348c19e6205243f285f509960c4c46048cf91ca23c418b88e0919b090407880c917a9232e472888d11930c6c47848c79e622302462c8e1111a21ac47848c3829e0aa61168127055123064e988e4915b08cc5ad48ab847208b445b4841945a23922f9c8410be51986330895c914b0d44079489f848a0dd470b4891809622423bac7750495222e4458330913b0bbc445c2fd05d922262978cca90d3156c134485d80223ee2418c6170c8d205e32d857c9007154429a857a8fbb19943ee435186a21cc43948f571d761fe6235870c86a31f942fd85b706a11f9629d88048fbf1544298857a8fbb196c25247d5894a126c0b084908f2731ac47244158baa372c20a4635894a090431e411b8c6a046a3bdc77b04951c6e296824e8beb1cc439485f48dd708b475b463d8c7a06521c7c4a5071e128a330c66111a1120e556857109050e5e3aa83968be71d542f946bb8a6216f234ece951b851a6e4048792872b08e43ab83948cef1ca439b866d8cb61ada330c35b129d195671d8aa11c31167e16182ec88cf3c4c3ea8eca85e31d3c4e882f085071cfc39e859f0506119c04b822489d313a438641e9846e07a2328c63f09b63c3a0f4c0a503d118de5b080dd15c1097e025825e8c5705444e38f388c371d1443440df81be141a0abc74f02ad046e08d844a83fb1d3c0fe46118ce2175a2efc13d1c350cee15c833b06a5176e3388317095d01e601480788baf1d4451e43c3878601820cdc74f00de3af4102819a8b93373c105830e8527030c14945bb89c62b0a2d3c1ab13e60d4a233c09908cd04ee09d83d485470e0415145058ab20f3220ac0cb082912be3a8866c890b08e411682331115119e2cf8282888b15641e244438416287221fc515087d03de10580f6887f145c2ef44058cc210ba1d9c0cb083d07f633783b3080a1fe43fb8809103207f451b443d8e7e1cf421dc091011e0892214c1931b9d016602c83c8884b024424243b981e203240fd439384123bda19dc21306190cde007827e857f1d1426f8504857b082c5da425b8636096a154c4dd16b50a8e4fd84448517134c0cf8d9e83d313847434199845a067455687d50675056603e802901e9055e5ce866f13010526151814902ae081c15485d10b8a239446f88e702b208e43ab828a82eb125c475415782ae05d444682a90ba2052415187290b8a08cc0cc8a0703d106660a482a90ba208cc15185c5033207a624988eb11ca237c473875705f106660a483250552052415185d10b8a0af44704175911a055c15485cf0b9a0a8c08387290e6e066450381e902ea2754470417585460aa42e781070b9a14840ba88e883d3) (ReplayFast.packedGroup 6 0x259c70c41ff899e07fa2b0c213041607ca20bc0d50e2d0f5611d813d03e50f3615c8640864b0c941ce433d864a19fc186820b074509ce28a851d0aea12b209cc1a7027207ca0acce9b1aa904ee11f837303e50336119861b121a1fe2015c86102760e34066886904e60564015875f0e8215847248416805704ec0ac80cd10d21fac13980550056032472489a300be35c41ea87930fca1d8c3ad8817047a0bee4658296805704ec0ac807f031e00aa0acc55d02b2267c6b88f088057015403d800f0276033443487eb071a2184015804d12d900ae43a8861071a21a43f5805500f6003c4bc802b005201fc13988f311ca1fac79982fb042a2a0c4978313079a233a17dc8250fc620643e78161071a363c3ff8d71067a238c1828f27061a22c418982fa867b0d74360833c86830d0417749798ec63b5c1cc8dce925f28b4576835903de22c242fc23b1e4d15866b8815910d21fac2d1856090b700bc03d456190d21fac139838d10c215823f5c85f150636022b0ca830ac235c40b587eb050225e41a6834f157d1e4e7848d7102b239ec06a827300aa193401487928487090c3b183231b9d19461ae865084e7070c78482728fdb0c845a547eb80aa003c79b87938fca24ba20bc49700fd03360be80550276033478480d5038635c40ac8e7b0fca0c7c5a58416819b04ec02a83c900be160c28d8793053a033406489e306522a647a647e5871a090403a87ff0326026463e8ea48f273c242c182a08e031c0437b87408d0314e45394429848a0e8a09dc13b00fe2a7c1528763085118b6316844a87ab182c30685551c810c4615c831087a71074304417d80aa3cfa0acc55d0d1211b209dc0551e7e056447885510d0231944ea83d301d6032c03a824111de1d3c430805500c60ec42b8813b07aa1fac40f8501099622c41c38ee902fa07c209dc22d0ea615c409d43d393aa032c34083d304821e4c0ac805501ea26141e585590fda2e7428d8241019603d41f687e5070e0acc7b588f710b62bbc1438a10930b058412089d5019603d4340855110c23d9428b8c65070e10ec1f784290e522fba340c68110d209043c986090c1a1cb44ea80cb161203d404a87e51309275602a83c90a2a09cc24a8e38921f0d747ad43d380c60ec43ab83d290b7293449343d38472142440e87e907a5205e065841d01e91f9603a88168f2705642a880550afe15544f7899b10d211b42be80cb161210746b987270e5a1d6c3b187930c9a27546e54793819603d411e82410f26216c18982968f27208c14b41598f260564077886503f51e4e0ac8681883a39e47b242a789be1364491415990c201540ac875f10d218346b9860b0aaa27bc23680cb1612125c2cc864d1e6e03d4107868107d9056602a82a7019607ec103824502b10a9e02a855107622ef4139849700c6283c54482331952216c153814f0fca0c5454288f7121e2ab4788879299532a2418987e5029e0c8415348698ba221a22cac5950b2e1d02632cc6503f5329606185cb0c3d2e760148017173931f608b8018976b2ed41d04c6593c614160a48b12879b3c242fa8505079a0a842ae8efc96ab174c5aa41af852a06bc4eb4a739c0a14842cd8d80860b0c145394c639dd208f411280f501520572609c5950b363a4a5f7c3ed0fd90e661a483990e812f663fb8792973b015400c84c71739195e314844a8c97192c32b852097ab3c246c34bbd8aba19f41e64b47850e2d1a58bc59b162d2ed610682a0975b0dcc7044b9d811e1fb215bc619056d2d6e30481490b822d563ad860c969f19d405a4b49837e03fc0984b458e4e1cdc3064b1793ae09f404b82a096270324150442d885a0ea2584c0cb0ba210743f64b018b3610c2577c57112292bae0a4860695c321d4037888c95871a245a44abf844a0c34077818d00fd2aee203805e954b15dc33c4a7b84d6384402b8d8093ff3f3c20383ab001a003c4ff83c894e314d4234494f8966112a409c67f129d1fee18a8ee48d8721f41558918896307cc7c981ee8853090c214440389fa3b7a0ffc3db0d86068c42384b1102607fc3fd840294d7185c0818f7c88ef11dc763434386860b0a52fc23d03e529561c1814f0f11204626783db0963141c40884b094671d8c1ce4a0f848a21924f3c763140d26ce2ad8e110c190d4639b8351061d26563498b72932316641f6497d8a2a0f2a47ac51b0a2e15e2460c5510be9058e1c58163141e190633f830c895b38cc30342238d523a320dec8c100f1012e18f8ea0809323d458b81cd169d011e0428766807700ec6ff89e6807713fc01d841f14d500ee01d8035154a39cc01dc223132213ec27f803b132a297a01dc223132200ec2978f6d14f500ee4d98087044626444308a55004a093c3d480490c82002c025803b1eda011c53d403b889e00ec7b084ac80933e2c0f540479466009412787a7105e1ea43c2808712fa19040058f750262191c4cb8049008e089c0de87711032186a111c0630446084427f80f1084229aa433c52f10ce20c2320c10302021902519c6190c2e1906519864114e12a9639e872b12d2181a550c10308aa185c21b45ef8bde093a54dc7630c0d2a0e2a880d500bd25364a38dc7129927ce1168e86836b15541e241b1836a06c2263c02913e50f96367852107ca131a53ec55508d9282e29c8a0a8d031b3c3a087ed0d02)) (q (ReplayFast.packedGroup 6 0x2bae3ad8aea9ad71a4c5c84d6984ae0acc31783070b2a14826b3c65b0eb21c3a6b2c26b1dd205740f5493d802a24f2685c99b050133be10a8ccf841a07ca664c72f0e4a1ada0efc1e503be07aa657cb550b8129862db875b107a1bcc5304cad8a76170216ec67905b9189637e862498c7007c48f4b5b8a2a146c5ad4b578abe0132574c24501e9277617e89dc955b090407a486d90da063e0c0818f03d529be3278aee816310ec0584a6189e6148239ecee903d50af61c5830f0436059c07b82bd00521cf252eccc3195a0fcc5ab49d98df21ac24e4c06b05b926fe4a489e70afd26f639387370c1526d637486e71aa126be6c78803054126b63b18b1c93573a8440985538aa615f2025c8130afa154c02549a587121b5410841b3836636ea4c3c4791e5d25fe36986091ce63e2c07946d38fb614ec3694975883a364245ec20d1d69225e33487271d82280a3dfca651b8e1efa42fc1370282395a377c241019207aa353c31f0bbd05fe15c836702fd139631f84e50ddd1a8e02d805703d5175610a8ddf1ada175420c434b8046072c6d14305869607aa0b1c0ef01ce057c1938e5303d60fbc0b183051e9202640dc43998ba61d8c1c382451be6279c0648e49073207ac3958d891536145428d84f30df217021ccce8f13ce37cc2e98763070e0d1c04c839913ae0a0473586a313350fa61f583e90b42131201dc03b0d4d156601d855880ef00ec03b483d80762ab20d7c03b035d165601d85948c5b00ec31647418076217a380c03b0e010e6601d8398860b00ec182473d8076318a357c03b0d5d058e01d81628e7300ec4ba45dd80761772395c03b130d10ee01d843a8c4b00ec3124709807626ba364c03b13b111e601d84788d6300ec384404d8076013217bc03b05ed18be01d862e8d3f00ec793410b8076042a08ac03b022913f601d889689f700ec36444f38076387223dc03b0d610b7601d8dea844b00ec34f421f8076369210cc03b1b81084601d874083d700ec112405d807601741e4418580a63a7201dc9bf03d6061401d872b09fa1ce4235849b093a3d8457441eb830a00ec23584fd093a07ac18981850076087c27d85df09e507ae0f581850076084439e89c905ba11ea108c8bd030a00ec235811f030a00ec108821909f613c4279837903dd07ae108821f03d6047c0ca84fd12fe12720f5c9bd13fa061401d81eb107a26924bfc18508d600ea4b5c61905e626346c18976917b061441e803a908f11ac216473d830a00ec23584fd0d6a126a311c02110cd16f619a86228b5700944cb458d8a5e25fa2b4c5711179133626d84cd12d504ee0a2813a89ff00a4058839f802601ea0c2c39f0ad216340c284ff083e0fcc3ed89ac873f15a41cf85ab135516360c284ff083e29721f3c53b0b79061639e872b030a181c0c2873d0e56211c30641858b1a13fc27d818507ce39cc1cf860114b9163627f84fb030a0f9c1f9858d136a1804739839e936b1cf43958a608b1b0fcc39e872b0c0e13fc3ed858d1359061639e872b136a06141f98a6194c226b20c2c1850b3226d452e4a619ce618324dac185108f13fc2c6c58d084106163958185108e0e7a4d5ca6f07e22972423c5170a3e39cc256439f873e26d41f98a60873f0fdc1f889aa830b145c27d84ff030a0fa21a9c3a9074e00346d9433b8e923af2094c847101e2064094418d86ba285a0bfc31d06a60cec1868725073d01de0078013013201dc0c6817e95f32f0457c82688c9f19743278520940308c43a88a0094d705cc535454588ba381a02ec05d0a8932a677481f08b4b0d9c6f9409d813a169413f437183560dc452f4c7d847638ac0f74c6581a600621eac379035a13b41ea4bef8476084c0f78bd1815202ac0ad471989d606b438c498586da2612126c52f12ee3d9c1264bbd8d961c3a149c5cb05252e763038aef8e6e1ca435b46a78aae14cc353869f0c4a168c290493f8aae15ea2acc559127d1f1608086190f892b2e398860c92cf085c4b345bb845a16ea487c74b121d13a636584e8929b08e44a643cd86420f32192c76106490d0e08b8342957f00946d048858a5222124fbc47106f9231e3ab88c681bf08dc06f45bb8e9216ea20ac4151479169e1b685a68c37089c30d47eb8ea22b2a3dac6770e291a5e53283190d2e2072269c4d31b991c6611d813f03e5188e31187b512f50e7e105839e8de32b0c25046ef8de21c6437743538e5e1c9c1b387eb06a523e63a789f68d2f19c40a7878b0f92213c0bb87f90d2e047c47c412381963e0a07dc12301f63d3a556c5fb0c06189254cc75f0d6a18320acc159170a0fd469746d58da21b544e34a859a8e188c66748918a9e2242024c0491c9d2a0e11684e1014a037a526c16b0d12116a4d3c5cb134d1a763ab869c9023137c4084a3993821272336c7590cd928465e88508941f19fc18743338ce20cca4fcc671062e1a5a4f6c06b0c1520464878ddb1ca10cce18c83328ca31b0411c86508347068c40849d580d6181a428c2331471202e4058850857f08cc15f42f98b960be24d1c7631ac9267e1b68f06930b0ae417449798b9627e24b6c0cb0835259e10c8740925f00940438ed091fb14b42c488fd04a524363b0839c84bf153c12f48698e5e1c3a430c49d095612423ffc30304d51fae104839e8fcb1d3c280479386ea27b238bc75d06d6) (ReplayFast.packedGroup 6 0x30c2e581fd14ee23ac1dac49511d10c460d2818d06221594189831f11c2239430888f086232b2c30488f3031a23942d482411c920c4c57688b11022250478f85a6834b0cb40c64197987e23ca0c6c18d1c92065c798806b0eb6159418988df111a23947d6838b064223c40d2841d11ce29942eb88190cd21fdc10888630d9623b20d2c99b1f6e3cc447288f10ea20e2c46f806b0eb627b470a8e511cba239c32a86b10b960c420cbc313032e0c8418e888d11ca08c447988f10e8a392446f8297047a37d44738a3f05f20d740d288ea832f063472488df0d6a16920c6c197031a1d6c1c58e491bc20c844ea806b083a23c42db85b511be239c3a786830b962b1c108831191c61b2c0ff88ec831b065c0c68313063a0a5a0c6c61f047a048c0cb8e4906260c8418e88f111ca237c44688f311ce1d1411884df194a063452481a58622238a0cbc1971c92069446f888d11c222c42d2814f070a22341898de10656107447288e70eae28b406184e110a206fc6cf41a5832e39241bb86210eb6237c44688e7066223943ab865b06f2298c725881917e623b20cbce490626035c49c80ff883a002a045c209042637343ce406d87623292005c8df111a238447988e7070a053c3a4823314c6030c2e589a709be28144288819103623ac652806900da1fdc3b887f1076a218c76d819701fe23b41ec808b07ba002c3b3876d0ef206940dd819d1d5a1b5c47141a5834a029c7af83ff0ce616c43c745bb86be16ea49cce3f0c3f392449c8979083a187c0358e468c3f237c44688f311ce1d2406185cb14c608cc26f88190c3e1fdc1d8886311da0c844c549799bc224e447986090b522b2c189831d11ca2bb44088aff1161250e0e68066915322a4450493980c60c4c44688e1029e08cc5028a4b1e7623cc472878b06ee207445884e10a05169619885a51e62250c47345a5911a23840a7838511e20cc433885a51e622cf447188f311621b043a28227033a25e2496c9390c2224b2186c267061a0992307c5d31d1e183c4158b571601183e135860f1e5d39463ad860d13b2182a727c04d0501391e3ad87550c0d391631482ec9c8702a405580189b2b14c46ca4e3f8c121f6c079447989be25820b3c23d0716004c063816708f203c26c6c5770cfe1d7c1c58d8c9c7b156c133882b153512d625a84f09bb305a46ec49b39e5e03ca4b1c75f13663a3c2e9895b182639c46b9843312c536465848fc71b212606415860f847a3a3c0648e491302183c34f89d68e13390c3844e3b8da618226fac8170f9a37d409146558572195271cc35b1f8938de3ba86a91bd5284636582109153226c45188a90eae08e45084d938cfe364a389c7310e2522be26f88ae9c5f1d443a5896e914f08e43ab88a71c5e226a718c53b0b820eac365800f132138be17c88a2884b00d421241b3871206ca716c4a30d120e3a714c6890935158e34185629c4f2d9c1fb8cec9c472394446831511c1204647288e30e92204270ec9530cf619b2537c5cd0b9e29ba70bc25704ce383e15984f295872b0c2a88f429c131a744724e038eb636ec13342dd85ba39020d9c07d0366063a45cc4cf09c222e2651c2ed1e520b0a56dced504a11f0e3e18cc085830ae416047c395b60f3c65146798d0a158a219c67913490cde010843284ab145428d833704a90ade3e182b694d7007c5354df580aa193239cc5770aea1a8435786d104fb168c13e464f8b4608422efc75f04e63d4c30386b70b9a193a286c53f075512f61ca89188923197c1be430d8a2a3e7a08cc15f07161a247a18739042204641864305871605ac1828da8861b084c24a8491097a112a13dc27d0a1a09ea16bc5df1b990b3616682d706190c460b58689062137b64c0827c9bd71d6c38747098726095c159823d136e1c2264acc9d192a0f3c5684dbb8b6a16dc6ea8dba9bd31be42cb85c093db1d6c4f64de18eb601ac3064737861a378439387371ae5222629688889bc718bc4e34de18d060c326efc6831d49359629885c092c70a044b18557130111e611e81dd015611e46b249d98a62266c2be89d90b8137760628e688e13155c384437b85720dea368c3890422086610c86d09b43038c07480291e9202a46d04ddb9cbe1adc33f826c9bb302a46ee4dd38eb6181a6e6c43b016906460c8818b03e1371e0b284a2973b1d7c5ce49d58eb62752565c7251595370611e81f08e0b11747c044f788d613da37dc6fb0e0935fe07680e503d5217e106885f1afd36ee34182109b5b0e3414e8d8100ae36b26dbc05704d524f6009893c9b6b02ac6b24db38eb21b222afc38d04220a84341855f04d536c62e9838d0ebe19e41084909862a24226d6c4f304d536ae2cb86d18da2148249ec00d1279054e20181528407080c5414a39947212921d2c53b074904a626f81289b4f12743ac89c08e0b1c141084da58ab20f22343c53d05591a0e34386830a4136860ad81ea9b3316841084d97962e0a726b3c59b0a410d1e1a3809913ad18ce37c8703042100ee35286b3042100de6f380370a6e38d472385571b2e00ec3af867f0d92359c17489a50b461b3c31986d89b2f38d41908e469b2b304c2e04d679baa359a6c9c65f0d6d363e2fa84a29b1b16542e04d8b847607ba6c3cdd30b81361633c86b68c271e743094d839ace1cbc3364d7589c21baa3ffc55f0ffd))))) (q (q (q (ReplayFast.packedGroup 6 0x2c11c87570246239a094c00b0116279c4728757047238ec20e88e7018e061446f812385f205d2063c08b13ce239400588f3187e0d641ae836111c622c41c481ab027a362c5f78d7e8017022c4f380c71196048c2b280c70016022c4f388e5111a23c43a8812911c206dc20e860111ce01b434c8a2d11d60d642fa8a4d0aae1ed20dbc12911c2031c478808b13ce23943a8888d02461594005875b1c2a01b4473869911d61a242fa816b1b523d0c71a845b0fc2046c29884051ae504a644680c711e2022c4f388e50462048c2b2800b029e28043f585db00c6214c42683590f1a1f1c0bb87f9023e0ac417482e70cca379447486131d5e22c2091c0c70116279c46581230716031c005875b0116279c472888d11e204a420e88e7145a3b1434e881d1032052457588090f6e1fdc6dd848711d617d40c6c25704c606dc46f412981161d6c09441678b6e1d6c72e8dd50805048e063800b0116279c472888d11e22384118814f0ce2378420e812311ce292c12b8a0314ca0f3c724881917b2237a063c00b0116279c063877502ce388c0358db2818f022c005888d13ce2394118875b030a031c46f841d0eae239c17c88eb0cb62702063c75b0c1a031c30441859c921d6c73881851cd5059e005808b13ce059c2bb857511ca1a74516814906b238dc30085b514760b720c2c25705661d6c2db85b514c236120b3c00b0116279c472869d1c3a2baa094c60d0292323a063c5cf12a5002e04589e7018e232c063800b01923a3c04589e70252239444688f311e20a5c15f8c3f047a20741ae8df51012238c4738487060a23aa094c0c70016392412b8123911a03fe47888d711c1031e00585d30116279c3af80ff018e36542bb857511ca22344798975062a239c470867f025103fe005875f0ba63a3c04589e7018e15dc47288f3032e0d7447182790865031e005875f0ba6181c6098cac80db017c2aa85f50789016e70989ef1d45002e0b3808b13ce002c02d80c700da08cc464895f12c224c44aa874f14ca137c40c8ca50fee0ec476d898b04b101b6450889b115e228c1918e2f047201b2063c08b00160e2c0c687cd083a155407f80f701e60e4c4c388c10795016e091818d0116279c47288f3052e3a7461f835d047a031c02d869f11c5048e00581670116363a07fc1850bea29f2005c1670116279c06b882301fe0634005855704cd002e0b3808b13ce208c06b800b0116279c0b3818d0aca208c584809d0246018c6478c6918f60af4143892c8247022c4f38123047a0a5a133c1850e1226cc136418d82ce022c4f3818d04e6107402f8267120a0cb419188e511e623c418d8a59052e0d7457f88e2865b059c139841d0116279c06b88230015099e04589e702ce09cc20e818d00be099c19185a911ca23cc46f88e71c5e08c440882f9169623aa133c18d1056099a191c8a111520d5445342738c12063413980f310562be2139c609031a20ac74f418d831a0f4c13942bd948e22820c6c18d083a09ca0c6cb45159616a40b3808b13ce239444688f311e208c418d8297047a0af44708a7711d2051440889411e3e3ca20b3c08b0ebe06340b385571c2215dc47985510cfe363461687cd11ce0c8c2fe81298d921b4436788e3025223b2191ca2f0c150a4e07780e703d506363af818d12ea09ce473808b13ce2394479874b111a08c446f80d705f223ac2fa88e1062a002a0c6c167111a237c04589e711ca1d7c30085f91b1a238418a8a3b191e31a439c883882cf1d7c04589e711ca223447988df0e9608c40a9841d11ce0be447585df14de270433e85a910561974368881082a71d7c537860c8187054c108408b831a095c159808b01861d8c6f983230732156c1338e111c7a181c37c84f28187022c120897f083a063412b82b30626239411c80c30ade3a3c2e980c902ce1cac3008099034623c44cd88971c9d068e3ba847a82cf25fc20e808b018615bc2e9875b031a095c1598e6b0526304c747808b031a183c0c988cc81872394045897f083a063412b82b3062623cc61f835d06c20cb41ac88e31162030c0d5813d17de1bba045c18d04ae0acc0d1855704e637cc12283991d3a0614708800d0d46059c0454273831a068c2ab897f0c0215944468233083a017c18988e504e628fc7d683591c6e19dc478871502ae293447541a383463cc41cc818d063a38f20d1c97f111a08cc20e88e7031a095c159831311ca1a743ab8a3f1d8a052440c87b70fee06dc46f82730eb6181c60981a306620a4e1318dba834716dc3528db1009a1ae436588e3034623b2139c18d04ae25fc20e88e711ca22341898a3f1d8a20643db87f7036e237c06488f315da0d7445888e3047a1a7c1808d89066226043af8272836f0d641498edb10c609bc1ec88ed036e238c1ae835b11e61dfc458424b84ae0acc02983930d4507f63dd824a834b095c1598bc11d3a2b2c279418d831a26b40d2818d1c9207f420e856f8b4a1b6c189831f11c2237c47288f111ce0e0c33887570b9628b42eb8ec50ad615bc40e8819109e1fdc3cf89f91db6218c2c8861511da144c1ea85a795721b122d2c32711c2237c47389a702e90c4658488170246188474541fd834a0634189831f065a378447088e511e2159430841a5831a26b40c68e49034a0c4420e80c386260c7c47088df11e6239447888e70472) (q (ReplayFast.packedGroup 6 0x130a28fc69d1221144e18f807c8a1730d45cd81cb165d141608d8e45089501fe03f84f889fb002c3ad83fc89e7004c4eb44eb916e029443b44d3814a1baa02ec40f00b9132629b82ea896f1a0c75044b38d26149c0d2435d891a0d72243c1490c1511ee3af800b07fb300c303434d8d3a25820b4c34d07f9034e0b480d2878708cc34b40d381a60f0a22dcf7b0c9e10c221fc39511c9109600683ca883b38d44d544158a6a28720ecc1d9049d100e545800515b10ff62d186d887bb002c21043db9592238a1e9ce7d1d390f1643a88b111e63b34471439f81a63a721ccc637191d0e5e358852086ff0d9c519437b8aae29ea1aec2110ab21a2a1aacc2d1c210d4608982c2868719242858642865b0f641fe42bd84620e5a0a9c5c702a5079e29f8f9683c31a744ae41b59cb21c4209ac52f1ac503a610981b480ff079c0f081ea80fb01fc005807d026a03a203ec0e900fa01fc0758a1e826b0e1c15e807c81d30d0c03e807f01d204d4432832c868701f403f80eb026a19347c587db00a200a44e183431292283c7b68cc9191e1bb465b8cb9128a32cc371810a868704d403e807f01d2193427e8f6d00aa03ac02880e30052270c79786ed0fb6002c0ee869f035a39dc38a8093082a37f421f803a865b01fc03e800b057b0af43264135865a01f403f80e90c9a13f4212805100aa3cdc252845d071e1c9c39783a104520d9c3c084c102690cb603f800b00fa193415e88cb1c110c8e005850503f50c5e0f181dd03d504564a082c28227044c08a43158cca0bba188c6cd0d610c1639d872d0d6d0be60d684eb1b810ba6399851f129d0b5e3ac86b6857f1d745084141870e05240a042938b3a3662133c1491d2607ea0dbc3a915020fb422e84c482fb38141a841418c6637e2077c8f50d7503161c5867f0b2901f60db806302fa00bc03f81411e6e3ea47b289c3018a145c03e80ef04ce3c2414981fb07da21944c588c484cf01f40db841e80fb00bc03e807f1f5205040db8267057b07ec0a4893c8527052420d414180fe1d54017817d05ae3db477a8a8108ba11cc79b8fa91bfe3d9403e89c3057e031428b851900a20fb41f589eb057a102414984bf0076283c0a042bd8f320af216bc17d00c63cfc0288e2d11890afe3188a5d07ee0fc45a842bd9e2e10620ffc1ff12290aee106841a85331b246d6410b8216246214bce7b1c16105a105c89504162452143c51b0a2e15ea139c2ef06f60baa045c5a30692022c140426d9786115c65c4267818a2ba2042c619020202142c5889084b314c42bd851b0d75092e45888f30b76238a105c31b124d07fe2b88916837315a446841b7801601fa0dac20b03dd06be3af89a4834b1154535418d8b3238c20c2c75113f105d60af86a6802f12cc231851707da005c28c844a82c7095c70740fd870603f2038c02100e10586005829882a7138425b40978ec621ca03bc09700ed0506175834305dd04de007839e826b19347d481b909f904a609a8d8a824720d42d941198ebe17e46f14117924218d44884115822e07aa063c75f0d6d026606380988217242444c41078f3a3862063ce3911a9026645f88b5116d022e1a682ec80db0454316405b89be138446c400b818e23cc3ad808b13ce2394005824100b60e2c0af806b05c225fc20e88e71d8a207440c87e90fee02644ea856500da04a40af838b0482018c0738e7f03d60464475409987161d6c2db85b51cba1a0c187821104c61b2c26488de80b7022c4f388e500b6002c4708099062e107447888e7092e23ac7558eed1d89031e04589e711ca1d2c0058241018e0e2c0af810711e2042c20e88e709be1f9440c880f024604a649d8141026e031416b8ea682470904039807501ce07ac1f78ee911da22c435f83db09a5042e04589e711ca1d2c063810711e2002c0af838b0482042c4cd873705760ae4471865111d2050c0ca80751e6a031421d8aac8217022c4f380c7001618245a285a91d4a0ae440841078016057c1c5808b13ce239411c82410ebe204c7298107083a239c24b88eb05f2237c74780c904c21bbc0b18ea7021638aa083c24b034a174c1318db91ae635a2063c08b13ce239411c874b00b6002c470831711e2026420e88e709be141c40e88091d5605d204cc08b13ce239402d88e1062e23c43af815312c615dc72481850246237a02dc0990aca016c04589e711ca23c43a880c70eb6041c20e85fd0c02239c11c8a2d1d8a280c1ac881d0cd21c84427804d08b2238c31c81ff177a23b2083c0c70eb6022c4f388e50132016c00588f10aca08e46478a03020e19c471a89ab11c1031e479805b11e2022c4f388e50132159411c8157145a1844475835d11c22d2c471409980b6002c04589e711ca23c43a88e3b083a239c5168239018e240c284875b02922bac40c85b70b6a1edc3fb80990716057c3418dbb031a0c3a04cc08b13ce239402d88f10ea208e4284881d109e20242da88190eb628b4005824111c219c475589f911f223ac293856b02c204a446f838d1d1e3924377860f013223340d78f34825318e43fb86db06b20dfc2e588631db61e7c47683dd0c2a392c2d3851280b7002c04581290aee15d402d841d0bfa031c6ea8497149206d451a86ae80b704a400585770ebe0904045818500b6125c5248cd4830b002c12083111b21048e04589e711ca) (ReplayFast.packedGroup 6 0x4343ee86650e0e1bf43798329093609842fd85b5018504360f084270bf620f430186ad0a720b2c16d8421021a20ac2e0831d1dae282c1ae82ba821b0c4c41585c11ace04340cbc9c5032d09860fb89e30483012445841e18fb60782114c2a51c11078621382291afa17ec301853b12d237fc00687ff0b2a08446568de9088e1b3436381e10b3d08a6213831304520d64420832906562cf41ba83670cf108a66be853b08d210840fb8f091162012454682a506522b82002cb05000a2a4a0f0c2ed0bf6180c44e86210ac632b20d9c6a30ffd03264e9891480d701ac0648613019201ac11e800b0156039405481b3063a05746bf81df0d3e3ba438a809303f6271421f409384c2024a0d9c06b00b20cc41148743019209dc05480e50156078418681b30156090452f41e191c223c41e1888c819301ac11e837306f20164198836f07720d64189800b132603240f0436f81560394054815d062d01ae189800b080a0c7403581fb1c1109ee6ff82ec80d709ec1b784051bfe01ac44e8b12880b09ec1b780591bf20cc21b7cdff06de0c7413d82ed0562016445888f311e22384066888c86df09ec02c833100160bb444e82b9064602644e78c9c84f710641b7846f04f610641b7846f1c1601641ba833100d62c4c18186fb0812002c4e781ff880a07fa237c41906ea06441ac843e88330d6420c824506ce01cc04f88e31aea22c220cc05905f5102601a8b4e880b10141f983f71a7510165bc83f117250fbe5498b8d079e2dba1f0c6e510cd0d3e3a38790869b1c8450142a392fa0eaa147c3cf19410a0e006896883c318dc0f085c7069a16bc23c85f284cf31741e78c3a8483034c77441b380b2371c0ef40d380b2002c069841e82d318bc0b48210834f1ca4398870e8327274c4ab40e78ab20f2a05aca411215026e204809b01ce259a02cc0b500b23bd20c8c00b04cd0606005857e816b02d402c8eba82a735243168afc81eb259c1a7845a81e33f4c6ce40e7897e0fb2071c5f51026126a05bcc6b116e23dc0a98914816b0904039c00b016e03ca02cc241016a0164039819117a2039a039c07300eb150c7b2407380b201cc05480ab027e02d4238824102da002c24a849908ba39cc73b851507c211b46d080e301d61cfc20c80f080e7090405a805901ce01d4039813f08d632a2073c13f032211ac2c940599bfe11cc0c9818100b2038c03a8073016a11c412082eb03663d946e6885d0a320e2c16140598016064c7c58471048205b47b28dff0a2a050c07380f50932032c02c849508ba03c2073c19301ce3d9428a800b1f1601d4039846b092a12640d981a7050611b420f829704d223ac47188b1139e23c446f88ed117219bc6388c7f0e9e0a3c151428381ce3d9428a807500e609040058495030206cc0d3846d083e01042ad8282834f06044f583ee8327064c12080b50322002c24c857f01ee1e04235821308ba130c3ed800b1cee145424785d5080a052446e87c28327090405a8443032311cc0ca411d99d62b8c1e78cd6816b064c05a813f0482064408e8bd108d639dc28c8183042a11ba0c1c741058a07cc0d3831f0585047605a8191027e11c40c1845d1bfe16f417680ab03ba04746ee45bd816a06446ff87db1ce6060c09f847102da0394176846b089e0c5c396873513d61a2c38684d0832302d4235879d0321149627088b2887b14a4293852518cd0ece2c585bc83ff2e346ae83f51a6903c64e78a490d2d02de1d980f0816b0ca40c98183093212541898241016a090405b800b03fd02de00580b703f502d600580b503fe0ee600583b883ff22ac34e8913122e07fc0ab40b58f0200d40058e7701ca145405a841f1e5e10f478e4135849e1c6c09a46979a4a34745f68e0118791a2e4f28a31139a247453a467d89c623ca067c21b023a033a268c8ed09a223ca23cca2d08f119e644688b111e221d449988f283cb02cc0f280b08ac716dc2da85630c99065e0cb88e48cef39f46db829c86bb165c1ae85948cab195425b4203840607a202dca2d00b519ce6608c25198a32ec5e385270f7119566b48dde886715dc219464d871619322ecc5b514c116464b98590878317641e042bf870e0afa01bc99d006d193e11e8db485bb1f7c16e44338ebe10ca326c75b1b7508b645888f111c22234116874f0d2d1926230829a8c8718d40e781cd16310a861508d97042a386231bc69d126118d65e98cd303962d72318ce21194516067de80b30b020b0a04ecbd50139167e00880390b3d18b61e78d188c430e2c17f85948c3f0ad4658461180a6216a02bcd71082e015a136c26d1965183e54e8bc9079e2efa2eeccbb178e115466245db95ae32841e78cb485070a0c20d45d78a52020a2c8cfbb098d11160c9807c81a7034c25143c789461f842c840d591ea16e2068c44501a203541e345d581ca3cf22e5c6f30dfa17722d9c4190baa333a2a8c5b3178d017e02f85508b8b32cc5bf80dd15f916ce55580dd1649108e7848b130845156e73d8041082d12ee48c892b0f7e2262094c4bb025213e20b0ce7b02c10a6e244895080bf39ec02f8859126e0a6a132c215041a07ba02bc55104ca156c02b841a8b63171c41445a789be12f2067c0cf18c90f061e086788b4b1bc4198459d83922e322c8cbe9098508ae2e3822a8adf3d1449445698462171c2e24537835a))) (q (ReplayFast.packedGroup 6 0x2bdc23481e705422a0424e85151a7a1004006847f0912205468a84170f4201143b483bf0a9e09a46374187856a2de41fb8d3502da0e740c3802f1dea01d45fc847708c6311c69e8e011a610e7657b816d056a2de41fb8d351bfe311c2358469075210b428c8071802234c422484891a2a01140388caa856b0ad46be8bf8856b0ad41bacdff188d0ad675d80351eae34f4540845d1a6a34c4371831109aa0ad2188cfdb1541087e10f8b8084fb002c13e430b911a016443a43078cb22512144c19d0e8e0e146cf828908cd0bfe30682290c0d038e18380e2814b22c4052887485bb0a5c15042ad86161fe213ec53b05590986321863516ca07245eb42438b3614c42fc8f7f05ba0d1c2ab86cd1b2e09f2077c6b501dd090629d8fc683c7016418841b78042009c554401383c606dc7c58e730a6a0e9c2358c110026276c5e68c07084e0a843ce8443089a01cc78482450a49078e0db85351ce60e9c7c5801313b6155c2bc846b0d423044603842705421e74221844d03c6272446e41e39b920f920dbc013036e2ac40f18b2b1aee301a0f1c1b715621d5460b83a1036e229455841b7982a06dc59583cf17e21f6c60b8241180e2aec5fe86ed04c106de60a81b7182e14ec0f1839d17f9078e60a81e3180d06de1e78bf107ea0dd4603401380262ac40db8c1705fe2cac1f38c150c120f3c1218bf087cf0bfc59581b7182e29c41d0c3f718210bfe17f8bfd1ce606dc00983a115610bfe01a81b705fd0e8660a860903c70f3c4ff8bf0837b155c0f141b7836e2cac5e68c070c02180c21041b780262ac400587af1799004e3aa802f182e004c59583f715023042009cf650a2e1d5460b802f1f16002c4ed81bd0026013c028897303be30441f88bfd1ada24140db41bd9eca145c3aa8c17005e0ea47c5800b037a0e843768c108743276c1f88bfd180e02540578dd11b96102c0ad83170e310e761f9846918210dd64ff8bfc848309046ff8ba88483301c7f18241165600d44ff87db17fa0bfe60b8a8104c30fc460842419fc6301c1208c17048727fc1fa8bfc84832ebc2948969001e008412887a10f5a153402185ef050a3b8c5db84811799087e1fa8d2a83e300146a983cf1a35025e3008096835f07dc120414189c222c2062c215041a07c204bc00b012e3a6406285c510e903160058cb3012e1ad42988e351d322bf45348e410a6217e42ff800b0a361474415826115c20a741bd40978a6217e42ff800b012e05042ba80c50caa0e820a0c097043e338465985ff035e090c1ce8375028106be298841d1195025e6708cb30bf2002c1f38097119e0a9435081af05fd0f9e00583a180fa2b8457e421f99c2087c1d08b3d1c450e8610f8cb30bf2002c04b82a503560bfe17f8d96843f14c410f86a10aa5087e6708a690a6217fc2ca821f06d2155c2ba85c9096e232a1cbc51504d10db63af8dda83e714e41cb85ca83df00d453f41ab827a06ac11d836d03e61bb40f7437f8b320f9a1bdc059054a26b454f436b8c2e10e20a0c00b028219e21b4c5971b0d0d1e2ff8531043e1ac4552857c85ff189c279837a857f00d47d340fb8c2e040c3c1882f106204bc322874502e603ea148c52f1bdd095600f8866845b00a403d41e38d6a390202ec1e300ba0c5a0f4c3230549030e06180e683c31d743ad89e2828305242df800b0ec60da44588b1d02fe0d9c0d9888d11c22894519814111e106ce195837e828319c433e82291306159476140778eba0ddc4588141036601dc1b587170d9a0e8473182fd0412385c70681e1065608b20d9c14106ee1d741c3814903662c5c1b587170d9a2ed4731862f04222a7c72e82ff0cf609541164141801637e4477836b028106ce114887506ee22c40a4829d014a02cc46f8b47168101de43a8f9d029206cc03b81e91b02380c2ab842516b507a62db85b50eba052476482810026157c2128291159501de0a488751f3a06cc54f81e91b02166c2188281002601dc3ff8701057e2c442e241b38eba085410683a1036618ca0a0c1411e620c8a0a0c05900fa238c0a484330626050447281910b3610c46b7899311620d6c223414184ae0acc6fc8141048a1d7437c830303660d1c70b444791ca138450b443380b201f4471889f11ca0644137859b086235bc221899311620d6c0cc8a2d0562388c32088ca83d323bc471887513c60ddc3ae88b1033a1d4c114839d06b207a21a3c3471b5910962d488e30b7623cc0058875084a0d6c47282290f25109627084d286af36ac6b38d6906ad10860a487db0c0d069e0d38dd2883f2bc453244198b663742204c72710d1101647f8dea8313062403e41d98a5a076200ac011002a3ef465443dd8a6a38d21e1c3a70752145421243c18a6a24fa0facdd903e90e5e3ad85330de616d42fc8625072d0dbe41584ac86bb1d3c3a4896e862301f407941778466202c0bb430d804a1dec05342ed80b201f2171c7290e250b1e0058ba480f701f402c807a857718fc5788b0e85430f7420f42618a420c4421841e18b360b8c00789d70d0e14f4163838d0016078465785d3086638d41508d64845307841c68387062608a20f0c1e104b3180412c41e19d3204320dac1b505d9043608680b303c214e42138421107a2cf435682610cca176472e83c109350986189882b1ace39ec114410d83c21ab429c82df05b6) (q (ReplayFast.packedGroup 6 0x197432d80990ebe0b84354836f0442394c04c881302522274354875f05c219747198d69095904a633f832701321d7c24c8e5305aa105435b40998442204c19380590132014c09485570fa604dc7c782ee826f19742bd41298cfe0c9c33688130132014c1188059044212647c7822d026e04a40d740998462204c110867f05820c9c0ba84970386097c33680991929097e1e08812846301644f142218176394c167867f02be0b3416882e1064e08840ba827305ae08c427d89c684630c9c4098e5305a219fc0af82cd059e08840ba827307820b5a110c81300b2184210fc2310ff5087605d86ae84331cbc10c4217890615c41a6420f853a1d6c0268b171cd500ee05d803a834302ec11d873c82ef2cf445840cd9e26207442785c710422064271874d06320334338814f11ae296c7af8d79034205dc2a6856d0d7a1f1203dc02f00f502c605d80b080030cd429686e90b160d8c3eb87d90f661e9c13a800104a507a60f48be31ce62c6c0f48be30a6a083c2348be0841f06341fb8be483d32f7c10b8be1041e2a8c0c68be507e207a45ee421797be06345f2821717ba1bb41fa8b1a842f083c55181e993fe07a2107c02f031a2f945408be1041e0fdc58d420f831a2f945ef8f65005e2a045f083f117ba145c2b2827e83db14d447d418d8fb62c6c29d83a708e211ac5f083f317be2f740c6837f0482180c38841e9879e2f6a0d0c3850b61065656e8cc7199632f42598bca821314b42948cc681f70b1c21340f9910a1e9c417869308ae1b8c1a140c980de21e205fc173039604b205dc38d03d237fc05d80c9144e1a346be8195142a02fc51583890e7e1cb4107821707160e1c19882db00b2286425882ff0ae21982064c195142a02fc51582bf05b6268405f8a2b1afa083c10b84b106e902ee6be8195142a02fc5158389041e085c1c380bb0d560b6c50c84b111a502ee1598a270a9a27842948d7d1376065450a80bf14560b2c509802704a21e8c3b585730f421eb4080853f0442083c1c38f6d1eae1ab44c485871342010c27a891710f6011c05d40bf93c235f44dd8027056614bc05f8a270a9a09443d3882f01f228847c68a130c32032432284571446259451488fd043e286a064c0bf144e35f44dd8195142a1cfc396838701f6115c08480590ae20bfc06441099afa26ec07d845714461a3407c8ee7144103ee3468d7d1376278407c8a211f1a284c080852f032a28541c583871eea05b419840f993c202fc5138d7d1376009c12887a90f0a1e843fe861708aa219c6cd8da30db6129c26b81bb09ee288a05fc9e11afa26ec2978027032a285415985651f5e20544c487a10f4e1eb43fe882f017e284c7c68a210c2e040c22a886706d610d47ba874501f60ab412f40bf93c235f44dd88150f4e20bc3d487850f421ff407c87ad0566065450a8faf1312010c2b2852f004e040430c898d03da288422a88671f2a366c7b78da306d63dd43a281a101f6089c1ce80bf021107b61598195142a3ebc4c4804313c235f44dd88150f4214bc0138389071a11747c489a1125e286c5048047141906560f68195137507b617989fd144d06561798a271f160c4c10e820f023e06541c58fb31bfe0bcc5138305145627f44dd868d0566278429788150f421e9c07c882f06d628847c681ed14250c161798a270d520bcc51389fd062608741078f8b032a3ed2179c313043a0e241078217070e15941798a13060a0eb41688a190962026432d8fb51eda06521d6c56505e6284c18289bb1f1a288451585270d260dac42487ab110a37fc4f0430586260e2c1c382d507590bce1d9847d05660bcc2b28313071628ac1828693120d0ece15982f305620c4c4dd83b31eda28ac4b5844f1f020baa1d9c9bb06260874107838b111e26220f4c2b304ae07a21bac8b106ea26ea1d6c305119d07a61c381e886ab155c1aa40a781ba029a019c0331e8d0e861d081cd03962daa1d0c59d1a0903c608180f0873b295442a8a5a839307340e48b9086eb072450c43378dce303a091c52b0246191a03dc05500f50ba60db8ba1003e2ada15acdbd05dd09fe6e58ef508ba03ac05785f7120a109a00bc07107ee00f415a827f05d227fc6a48d43002e0e9a174cd1f043e347215ac3f7007a10b413fc27f13fe1e5213fc46b1a9101c60388dff167101c60388b80843f005c23183ad001e004417441878a5a25c2046c52d076501c6038827e8007000c1294071807a27fc5b880711dea2a5402289f7085a0ea41d38b95170e003c00885170a32005c1f58449171a100423f88150f421e9c3b4882f077e143c425407188e22e5440a807108ba2e1a038c7a7105e185c425846b171900f603883f50546087c01e81870b12023413fcd7d164d023623584691dea079c540842d0542145c28c8b95001e00445c384010896112440a84a709121e8420b87e707c6023413f871c85471bb401ec1870a5a01c41fa83f10b122e3401a8ebb1afa113c22e84710f2e30346a98d5f004e205418886170f420f7c3cd87fd0ece10d401e847f077a0a8c68f40079eea001c19b418780e20fc40c38dff18b9046e27784ed0235061e03883f50dda1f04234407186ea061c66d82b516f20fdc69a846b1afa11a477a8bf9150210b428c8af702e601c20c3cd7d1bfe2fe40c382b516f20fdc69a8d2b188e211c69884631dea) (ReplayFast.packedGroup 6 0x5e618981790a6a38d46c7417986262eb441141659bfe0ad209cc7750439000e297861714a212a442188490ffa1eac001843682331aa435082eb04e60462095c00b100501463f1882c803325cc02880188237046c14985a108162eac33f8d811c2d046e20d8417073d042635b8cc90cfe385a077cded050103a60068d7a81c734e44ff8d4c81a7002c060c001016502ee67e8cff19f6014c61940b188e211ac6b04053804e014a046cbcb197a007c046409396762ca45cb8a8700a62e22046c4cb04a22f2c6658053184d01566248bfb00a720543d487850f421ff44338aa109ae368a027c8150f4e20bc3d487850f421ff429781030c2e219c21a8da304b60daa016ccbb01ba2e12014c5e11966313c0fe82ae8033013c166401589460c1c24e400181a6005400c86650cb6194c1bc8dff012608ec09e800105ce0154029802d0b0226a4014863c80a704f411d83791dc21584677899f1c4a097c05d80291ea2014c187405586f204f4000823b002a006404987070ac202c47124001802a00643328efb00320b2c060831f06260f5409e823b02da0054332865b06f237fc0498377037601543ad86ff03c21584677813904be14140008e0b08621c8c28d88f51ae2387c036808d17323094229851e811b0424074860e80db32f465d83f1194d015600c82cb01820f5409e823b02da005433283791bfe024c1bb81bb01c60b8c7708cef00da116c02a8001811a03bc6118c99197a32140008c7481df04ac0778b99183e306c08d8c1c82572f2c64f8c8918f2046e2298335129503be29680e9177207a40008bb081d3040c095408d984a32ec6618c771936023464340e3802a3e4c00c401580321994331865b0ca60de46ff809306ee034c11d813d07aa362c73381f704ca06a437f86f501c60c4c00a80551a16041a00ac1f7099600540c940e3827a08ec73380e91c4231f417382c302fa038c0f540d38fba0062055cc2119062f0c136888908e901564f18e7d054900b649d815f0052079200cc0ab02f20de406980ef027a08ec6c581f704f631f41778e21035213bc08d802d107e00642048d8300aa1f52077c0ef028a02ac0698da7094903be05583791bfe0bba069c17906f227f453881f68157024c1bb80ab028a04f416480d30452059407785f9037a2a642d2416581a6024c114837702ca278c5aa82a482cb0c4c1bb8e0881a70c4c1bc809306ee034c0d389e31c11034e0558f8513a102ae0bc837903ee13bc06980ab1c0e069a055c0d306f205e40fb8dff01261bdc11485b5059e1d6c1bc827b03ee046c36d81bb0c1a052405540d386f209ec0bc81f7023637fc04983770db606ec4f18427015730845e1861f1971024e0f180ab02ca0de40ed809301a6161438a40d38cca3b1a049c16506f208f409c81db036a297c0d6837103c6390c0e880e500b20ddc198809301a6199416586571586127a069c1e306ee07440b281db06f208f409c8e4300b206d46ff80eb1116034a0dacdff0eb2196c19081b483b7078c1bc81d103b60aac11e816501ca07d40a2820082cb07440f184ef015602a407281df02ca080602c849c83c708f402c807d00e507460e881e283a70da410e41d19eae05e675d87db09de2742083c14913c6078417f404d862605240bc830b020e0aa40a888830d120c744408e4d15da21fc443804d13c5041e0bc831d061605b40bc81bb06420bec1858313001605e41548201044e137409383210a06206c6eb81d306b207ec19182630606064413e82110e2a132c0058179061605b42898127044e06ec18982a90a06080440d8dd703a2027c3ce8ac9020e1982108c1fb024e06ec18981490c720b7c32986630a42375413c81eb11a6198437f841f09ba17ac60741798626045618588c311c1041e0dd83130642144c47282fb06160c8c547835b024e02b417e835911c6027c08340ad8ea6215c15440a784e61702047c6b7199219fc08a405d83ba017203cc0eb011e03ac03c802902b602b40bc82a080f3015403c409181d617b4047c08f01220b4200ec01d014d063e2998605042208c42be4159831e01f204cc8cf1c11005622783a7002a3e0404c837d1dea14641bc823b02ea18c200ac44f09e208ec02c809907520e9c2168015001e145c28c844b07da13340ac41a18d262b6a058c0290161060e0c1827a8257009c095825282f3103c02a81a0813304fc48d406f80de08bc40e881f0f16170c0bc8205013109462ee82d3178a1144009413584a204d216acacf19220f3c64542d38bba114c22b8cbe817702ec1a842d1817621b20f9c0bb03e5017605d805c818702ec06142cf81760d1a0fac0bb03e9043605d810c81cf02ec073406b817601aa0b4c0bb02d1079605d81e480ff02ec03f41df8176077a089c0bb02250b3605d8316852702ec149406d817601b208cc0bb0231068e05d81a282cf02ec0b342c7817618ca15fc0bb0df50ace05d8dcc855b02ec32742ab817635fa0c7c0bb031d0a7605d89d884ff02ec6d242738176165212fc0bb087508c605d86b0844b02ec17b4221817618ba108c0bb044907ae05d8210826f02ec0f5412985560e52070c0bb0eb61b2c3584099845e038201bc207017619fc17088131ca60c9c02c822101321d7c094813713be0b4c45e86b70aee271c6f38e330b2a003401b83d2826f204c0948221113a)))) (q (q (ReplayFast.packedGroup 6 0xcc470814f001621d44788a250e9e3af2019c02311de05dc0118033006223ca019c1bb004623bc00586db02fe0f12018c31d0f2500ae13b80238046002c477802300560c8c12b805900fa239401b88e9092623ac762881d0f9200c42218033079a0132019c08f1162018c011800b11ca00ac0fd803711d23b1440c87cf103a202424988eb02a203440c8826f11c60a5c1ad819d11ce0cfc38f8a368063023c458802311ca00ac01b88e91d8a206c6eb88190f9e064413780df013e00c421888e30b463b2c19788f309960c1a018c023001607ec0a4803711d200ac047865f032219d45a780330062022c01d8340811f008c00588e5005607ec01b88e91d8a206c3f88149092603441918191052a016403e8001136e264c4fa88f3013e175426f832c809b388c14f88e0806f2394011800b00c6016403e81fb1d8a206c6eb808f013e00dc4db804c811f2394011800b0056018c19181fb03220a5402c807d01ae264c22188b11c9a238c1e68e23022900de4728ec510361fc440e87e9006d0136458804d09ba0e440eb4037813e008c005814909b20ffc1fd877707b20f441d885d48057018c01b80230016016446588e5108202842bf802b041208f404740a191ca008c005805900fa07ec4db8393011f22c417d835b07b5018e0118059111900de011832304ae03fa015c02b0046002c0fd814900b201f41dc8675013e232c1918191052a035c78d830b04c635f415688b1006600dc47788e9009b049c26e80ac806f008c02c88cb10820bec1ac83148057008c00581fb0292016403e83b90cea0c8c0c8829501be035c1988f1b04c60c041818d7d055a04dc03588b101ea01343b2866511d1008e011802b07ba0a9478482a100c5008e01181e113c60a940a486070b6a16dc01b864d04c61a0c10740378056008c08388cf13c607840a4860701a60004152803702ce023c141826a811f0344784808e806f07840a4860701a6000445880371e12083c342855d011f29240528b5e806f058c37c86f7131e0982015c02303c2278c0a481390c0e0bfc70e4023805623a44f1802300c60a940a4849301a211c401b808f043a1b5416e408f8ebe181c66483a5053100de3af86b505fd00ae47287570472278c011875f054a0524284881d10361e2c3f8887511e6136c01b88e10056023c06e80a10c0e16a41ff40a18ebe15dc2ba821d0cee08642d180ee811f136c3ab82390a12206c41b881d0fd21d7c0a4808f0c0e15941eb408f8eae16a448788e3035622c41b08202805700ac4464037889e008c01b89e3093a1fb40cb808f078900ae570821e804723940118e2f10ea23c447982350c7e0284015807d1196223417d862b11d623cc31f806313c60ccc20f819711c215945a58aff021a2412015c63f10ea08d44f1865109b62c3c471881d1036213c41b818511c20b04334872f02aa1a5457f83910aca22c401584e4814323cc0118a57111a23c431f8875046a113c3288b0f11c62074427818511c238a4160402b8b523d4a011c8e9004602840af811b0626050c05e8149054a3c6c03188f301d222c411d8e1b005608b479482dc81d321d40a1814900c6278c76688e305720b04184872f01d237fc08c411b8142239401188e911e223cc08d8aed1161046e24a88eb10ea08d409f82f1032e18e418f89848143028447288e1119e38bc01188e910ea23c447988eb046a2bb4458813f05e214245168639103a0d643e482f504f502861da802385f6232c57088e510ea23c44468e2f0376292c0bd819b0296053401180a10fdd02f646582e1119d018e4f1814900c62a6408d89e3054a04cc6dc8e41017a20aa099c13300c61c940f08168826721d4472823511e2018c189811b0aca278c152813310823b1424a8359103a23a442782bb08b223cc31c80bd080904ce472887511e223ac11a815680c7046c7c589e300c6121c0f088ff137a0a944ad811b0aca23944788ec5103a213c3f588e1027a0b040ba83c480c7046c4f18063029204cc0008139016602944658b60826721d4472823513c617fc2988565054a05246b2882b05ca09cc2cd8a730cd21a8442c8677042a232c4788357138a12ba08dc9e3054a0524565813316aa182408d88cb00fa05a443a87db073105a6198813d91ca23c444682fb14b22bfc4e2411b93c6018c30440df84fa0642031c9e3054a05240318b55027202f62db82431c6a3edc42c406380c60b9441580bd13c60a940a4860d0e862d142d488e510ea23cc11a84df0a0e206c41b890f11c60b0433b853b1acd02f6172882b13c60a940a485311ace29cc42f867680c720ac0a480630a62074c2be406393c605243068743135a0a940158f2100c616a443a88e701be02f4541813d1161037e43a88e711e602f454184df01be22c4408809f04763ca208cc37b04c605240bf82b90582278c17587271ea614e4340821506ad023e189805f0232177c189811900be00046ff853b0ebe35f465682e50922166c1d582eb0022023a08cc3131346232a074c18f099238d202fc9fd02f2017c29a83131ce611a42c98a0f12b2388a02fc1790aea1d7c29a8001062604642fe8e7301d219fc36486cf13fa11a42c98641044205a44e3805f02360a8208cc11901d303a4313411993fa05e433f83130ebe14d40be81790ebe0c4c6ff811882fb256c3058a2f06a9) (q (ReplayFast.packedGroup 6 0x122422e83c2800701ec6ff89f700063aec1d383a9085a246c7038a870a2a00341e58489009a014400b805b16d22df45c38b530dca27fc2f581d90b122dd202dcebb0b5210b41fa805b13fe2bec6a180f30c1212e4658405b8046329a028c0031d7610b41a983a70a2a0ea400683cb09121234247805b16fa0fd469484130822014202dc0031d7610b41a983a70a2a0ea400683cb09121234247840f081a014604782bf00fd01366a38b8b13fe0fd46994017966a31344ff83f51885000e6ff89f708d6000c00b8c5518c227fc1f88c4a802f37fc235800300a202442c4808b18ba11740268617089e30942f58017186a1b94091401788d637fc0018c4f05421034207808b002e39dc28a80350b52009a028c45d08d6005c001804d1cee145424785170a46022c2398dff00ba27fc2098dcb05d22adc6288ba100a20b3448f84b3015e0e4c6e2808100b501760018dff00ba0fc4620405d802e00d473b851500ba022c2d482a1081e1034013405d88ba11ac00b8003009a39dc29184731bfe0fc455a8b9f18c630c2028c2e91742247c619404d9bfe315c62689ff07e2310a001c0171cee145401a808b08d611cc22e844f0b5227dc02682a1081e103400180278a82123c02e82ab026e25cc1e5842715361254123400393ee113c22e847308d6022c00b8e77009a27fc2918051004e01b402981e914a2000c4248aa70f5637c2036c9ff1cee148c009810307e2250c67c4027889e0ec40368013161a34e453c8d090206009c7ba806702e205bc0df803f0ee22064281403f807e022445d406d8c2e01b40f48ae719ee3414522810313e2162412a87a10f4e1e6c37086dd0ffa20bc2a38549086a209c4048f751e9e0daa036c84510921eac6f88815155501462d4844f00a2354c6048d571a5e340401385890dca07642f5806c80a301441f88d3280a301441f88af280a301441f88d3080a327c43d2883300421b8c12787a7105e191c1a1851100a20fc467a40518ae21dca026cdff01322ffc6a38a6715f635046a186e313e203e43d487a70f4a337c3c2882f0fb220cc425804d0b1a144433586150d22333416280bb039a1dcc1b2812d0bc617ac02882bc813306dc73b85170a46027c1d88099013a004c6a78b03020626e4671824f00ce1e840e687fd19fe0b14542810f1b3634b42538dca813b0ec404f8e770a4602640db86e310cd02660db8afd1a9a300412782550c2e040c03387a10f4e1b947ba82270ffa20bc550843506d6067c7a7869b03a9005e235845d002e023e04783f107ee2dd44ff8b7c811f2e146a083f513fe34ba00bc9f71bfe11cc227801707e20fdc047809900a62cc44ff8b3281332e0c4ff8b7a811f2c844ff8b1e802f16a44fb8dff0762022c00b843d08e62a1c235844f011e0fd4071809101322bf44ff8af48133185c22785ab13e21e8443385ad0ad61e6a048cc4f13fe3112047c5a9087a2a1c5928b91166e040c30b8f75030e00c64cb816d006102367b2851508d9022e29a85551af615f400684931ee101f64fb8d511a9601f4227845d08e635140298c0480fb0e9c1d4842d0a2a00342328d4480ef00042df404b8a6a38d40258023135a0262032ce7300ee008c0328143082901de03b8e7300461f444fe81ae80ef060473985350afe17847c58dff004638d45708adf15ba2acc5688a8b1b5e1e9441987730b12162c56a809d1589019653881ae80c7023456e404d8a560d0c32286e30c2e350201dcc3700a6340a01bc1e90dca0cda019c52915b500660198f6d003100ce452863901221d5400c802b1bfe3bd422e803300fa05b47008c2b165a0fdc617403396c6339c1fb8ce480633ec421a401980622b9400c807505dd00660188ae50eaa33cc0198ced005e0fc466e8ef51eca145c7138dd11b9603ac03e80950b220064263840b0362056c11d8113088100c60198ced006233c47398b67006e0fcc66e403799da39cc5b383f71f4233ca018c03319da00c44ff8cdd006e1f6c1f88cf2806f0fcc5b3403380662294572403394e233c42358a8108d210b4008851919d211242448031879e3362015cbbb0047008c0158761006617840a4803111c210a41d1833d064a1b2454f820d047e0ac41ac83451b0222c4471826f033100c6011802b040e22340a7802300560cac3c9890d076e0e04011802b11e6081c446823300661d4c4ac886511620914789819d0cfa0d7c43a881913e603643b8402b805621d411b80330bc223c43a68a9f004605244a388190f9e00dc18e803102fe2eb447988e3049622c41c086c106be02e42f2819d1dfe19a43cf4037806600ac43a8947103a213c3e48825103208dc2f088f10e9a2a7c14288e1070619c401b8a25111a23e46bc886b1de21fe40a785e70ace019406d825d10a21e7c07e87890f620ce415b4037806600ac43a8947103223c43a6802306521f2c7a68bad11e60d9c471824b0bca3d7a015c059006600ac4468037004609146e7872707360d6444f88f111be23cc119837306ce22c447180cd033a19f430d86c111c20a2440c82051dfd00de02c80330046223418985e111e208cc4e78a030ce218ea019c02311de26b4446803311c2053c0058875006e00ec479804d06260cea026c0370076008c477800b134606cc1e2403b80461e4c4778023029201dc0d18a9a806f008c47789ad111a) (ReplayFast.packedGroup 6 0xa400380e50426000c01a8e77002606c40308517003a1a9435983210136015a014c7810985009e0128013000e39cc0018393004e117446d8152804f13142618731012a28f41f44025800e00d428687db004606ec6ff800b1ce635f475d844f08ba27d40318672802700d428680071bfe016400583131ce6027c0018025004e35f473b8ebb12d203b400e82a10a2e113c22e8321092621942ad8dcb12da10bc26880130376008c3394013890a1f0c00988b31512140c4638901103622b46fb87f10242049413383cf07f6346c5298d23007e0a2c1884027800e000c7398025004e08f40a08152804f03dc01384d102a5009e01a800105650096235870b000213c200ec007006a14347398d7d12d201aa00bc0a902ba0b32003cebb08ba1bb46be80350a1a39cc0018007016639dc28b87db1bfe00d400b842703760b1401180aa802f077448283fd0c1217dc39482a11b96106c16280ce800f39dc28c85170a463aec22e844f0fb61bb46be8dff006a143473980030166158400e80071ea60ff43af838e800f06ec38a8427002e0ba4003401d99de158411d8182802700f46ae4007800e02ec00984cf136a249200bc5f70a6e1cc420c4013989e30043dc8d40801330046708d4115fa35242598d4c800f30140098ba103d20f845ff40039bfe000c00387db0012314c376807c801300240038e770a2a148c75d844f0fb61bb401a804d1afa005c0018dff13ee01e4150840f081a009c00e8d610026343c0e68024803b00740148031005a2e9c0e68c5e80632abc0e68b0a805b185c010813510ce1e8401b87fd020600c47ba402980522e9c55780370c4500a63dc8c5f18c62af2012cc670f72004a00ecd07007607a2004c0170006001c3ed8008800f000c00b800708d610b474d8009804632f2003cd7d1bfe27dc012853b1d361d541d5800d000e002400e8041005a16fc22786030b8a2a1c6008d4d189e38040278028805b009429d8e9b075600340048041005a125441583ca805b009429d83ab001a27dc0048041005a013402385d10016010c1e584a30aba0bfc06340438082010a023c04d0542160c3064043891a029a00ec0250a760eac0068009003a010638186f901ce09fc24682c70ba22012016c9350b720f2c2468272803b0024012853b075600346be80171bd200742df82e51056130471983cb079212340f588dd0c060314536401d8b3214ec1d5800f07d610440068de904821c0c0614009800e00946ff8d7d0eaa2a1c74d844f009a005c00189f70012007401680410dce219a020c0130392040c09887830f4e3d62016c9f71bfe35f402680250eaa001c00180170012007474d844f031a040c0168b6d1a1a072c2948066805b113c029401d83ee007428588b0803b007458a81cf116100760e688b0801307dc29d83ab001e37fc74d844f000a002459b8c3513322e8a004ca87076200240c68d091a0a040c40a88670c2e14bc3d087a71eea1ff44178aa1086a0dac35f8f4f0d2236fc40340098012004c6af8b910206175a004ca87076214bc0048103003a020c3c18b8d0f4e27c2004c61703ee2a1c5928c0d0b560934348868f005622c443386df0db62c9455f87a50f7a1e843fe87b3139614bc0e381c106be0d844bd8bcf005a00240828041176609d4138858f050a21c44ee828d168501067aa85e100921544157402d964a14bc30b8437086a129c23f899103862fdc5a18043125d007630b81031b4610ac5a4812f074207144d8816f13e21e843fe8997154210d42538f4f132220345bb803f0f11001e00b80411a82005c0208b851afa30244fb8d571bfe315c0128e9b089e1d5429d83ab000a01346a989f10f521df429389ff1a5e00b465d8087000e00740908069125d010600b804116fa005c0208dff166a00943aa8a91009a2e1c6be8b2313e21ea43c28e9b089e0a842078047037604b40b9899304522d8a023c041002e27dc5c58dff166a00943aa8a91009a2e1c6be89f10f4e20bc74d844f008e22c4273858d06862d6434982c516c5011e5c58b3515222e1c59189f10f4e20bc2278b690dce07341a1868d0d262d8c114800b037101060128dff1afa1d5474d844f009a005c1f9804100a227fc5fa81cb008d01466268afb17fe14a40e589f100ce1ea4004877d003a32c2023ce9b089e1d546be80171bfe27fc5798c4317ea329c29480dd00ce002418640419a8627fc69840259afa005c00189f7004a01046ad804700f62c1a026c08b1c0d011e6ff8c5b0a5e2e2460584570396205403387a902021e1466880bf19ce22c416281f68083009400b80031bfe27dc216844f08e601040e1808d150e024c0238ba7157a319c60c86170086013462489ff18a5013608180870ede043a023c42d08e637fc227800313ee0094020808d002e024c543842d08e6113c0018dff13ee0fcc03e89ff008d01062168473089e009400b80031bfe27dc03d809313ee37fc0018025085a113c239807b150e01041f9804780aa34fa020c9f700060094216844f08e611fc6ff804113fe01f2020cb3b174e319c0818617086a20043c3834a804b005c0018dff13ee2e3c62f8d611aaa10b430b844f08e6022c6078d5d0206009423f843510021eac4424025820637fc62f8025038602346398b0b008620543d087fd008e1d9c5508c81010e129c0208d36802f))) (q (q (ReplayFast.packedGroup 6 0x3c0148042801f003c02c849d08d6001400b89f70946332400a82ed1afa11ac22e8003001600044fa80b1181e3574585811d09663552007c9f700060a8400b80590016003c20b83d9002612942558a3905ae1d0c00089f507f21fcc40f850080270bb40078023000e07e402c8493007e208c013400f801e004c249846b0006001c15080cb002e0bb402c8073132609140a088230239004e00789f7002e0164252804b1c46004a007c00300b217d40b58e2d09260ea41d3800d072d00164fb80048013311462f83f5166d00163e88009000e3a6c4b4845d00020012004cdff1d36006c0048755131e000c0038037089e11742358969001e00840008c2a80432a1c015802100023182015c001174500860108c59079e30e2010c173096603c462e84a709522644623401b8012263c00380371c0e15145388d7b1bfe005c227800f003631546268c2916662e84627817307e603c462084a7132100264fd8e9b000211ac0048037005600d40108d5f002e353201acd53002e3502015cceb002e3382010c6170a5e11ac2278009131e188c14886db0f4e20bc322868d00423524606803b02e63dd2010c46b0a76025c06a400980421d544c78003000e00dc2b28529000227ec74d844f08d601544b48035008a185c00482911ece25da004c2490056002405187b880ab0f3c6914045806a01141e78bea808b20543d0810309661d9c0228cd6803b1d6c02a801d053a07cc0324055802e1d6c30585cd0b9e0154538842e80ab192c74640378046007c01b8228807f128c0018a4e806f002c369803700aa00a413e8059062616a44f4805711dd00de01b803e80af008c44688e50ad2237a02ac2ed04fa3e440b0828304d100fe014827d062616a47978f9111de22c401f802313d2237c11588e4807f00fc13440538d260f3c54b405188d613e2027c2151da501360118017003d012e3b089c08093008c66540018282000415384df0092050426584d1035a04ec43e8919009a24a4025804f11322464189831b00be042c478875f1b25013e11b87570a1220943f180231b85012e38c83590095013648c887d009a226438c835902510136361891910fa05b425d84bd129a0c4c08581450cbe26144e240498282132c15384d1035a137c02c8899001624a43a98a63103e20ec0248029004627d42f889490add0126024804b804612f2024c23d06b217a2023c32900870c4c00940399ad600e2020c99516e100fe73d82a0806b00d40f8402f804610fa002c02f000900ee00b8796807301c45c94037801601da018c427003d00b60378dfa80530cac1898023004f0164005888d11e223bc1198216804b008c00fc01f089e009a00fc0290e0a007c5e1802d007232d46108031191e00942868cb8804b14a4014802515ae0a4434987a7105e3d8c1e78c830c923282018c01f178600e4014846102220b7c0c582d91972051c64b800112461b941d78cb6805b007c4fe8bc2803f009456b801f005a00a422e8f8901e60322016c02515ae32d46ff828f005a320c0148489196a009456b801f02e6323c0b68c21006214a4417845d09421a343568f63197100b601d8028803f009456b801f005200b43c1812f0202320c01b8cb5079e117414d8ca0806f00dc014802515ae007c0168783023e04bc0808c83007e25442458893092e21bc28f8e35062617d408b403f88ba00a201bc02515ae007c0168783025e04046418029006e00ee244845d12a100de0128ad719420f3c29a8cb4805b00b4018c7a70052009456b8c21006232e422f86290a7e27c465a86a91f4e15fc33380110446038432b403198421e9c40a402d8e0a00a6013802908e232e2014c027005237fc6108473102a2f0a014cdff184214bc0128ad700421e9c41787a90f0a1e843fe8cb10c2e009c227847308d62f0c7d28cb2804f009456b8e07196a0f3c0018ca0804b11147c58f6d197201d4610852f03122f0c647802f196a221434987a7105e0dac30e8cb0803b17e409c40179ce614d47b283ab074e005c00589f70a8a008c2018ae10932012a00bc57f002e096429a83ab001e39cc2b28427054204ac06581ed050e24fc4b683ed135e26fc4fb8dbd074e109c17c8029003a009401180b6803b007401340298eb213a2013c5a7004b0d640b2401d8846149200bc6b5002e060421340178a6a36f4739801703ce0b6c01181ae802f1ad403285350d6a15f4302823107560b1400585551c6a096400d800f1bfe3d946de8e7300460d240258ae115662b7454e8a8b15be2b045698acd158a2224042400996ca2d8c5b380531659001e00382ed09fe001e3768017000e00d42868e73000635f475d845d001200743978cc903de130c71583c6803b13042fb80ae8013000c73980350a1a001c00b8d7d0fb63aec22e80c11cee145c6e584d100122e743048f5301f60a8420d821b117a0e3a004c4270011005e0038e730006005c01182d4802f001c0058e731d7611743768d7d0fb600d428680030046176c0ca80e5054227d400b80010f020eea00bce770a2e37fc6e5855b12da1ca42178aef140e0bbc02c800b006a027c411820b05d6005c15c801d032a2a2452188b3069e02d200ec5af0ade0a8a003c6ed000d004e0118e08800f004c00380350a1a009400086cb0fb6251400e83930f023a12012c013004a009c75d82a108ba) (ReplayFast.packedGroup 4 0x3c00380050002003400482a108d6174420d821b117a2184008c225094a007425a400d8026000400289f71bfe002c0038d7d150e000c0128017001e178400883cf1a42349c1508a810d2600ac20b800d11e215341b68c6c8023009400b800313ee002c6ff80071afa2a1c0098005087a000400a800f07ea0f3c68b8be71a261a4c0d28a8108d611a44788d11002214643af89c1089100560058025001e001c00a854d0a962cfc02088f105421d7c20b8108802b001c2f0802b0066014c5b94013804a005c00d800f000a001c0058025002e1fd44fb80c711e21a4c54b8fd50091003e026801f1bfe003c6be8014801f0d6400f800f134600ba007c01306b2003c2e8801900a1003e0098001004a101c013800b000e0fbc0118395001d007e00985d1009a007c3af8030803f0c4c023801f06ba00a4011802d1119002e7c58445001500d66498b4d07ea323200ec65b0eb2007451c4027800a009a018c0050c0d00ae29381a0801f003c2754029801e21d2013c5d1153500860078030803f001402684fc803700147a9400f8046003c00f4019800a374a00ac9f705dd004e15080248017002c0038f65114a06240018517004a0a8407d8013018a013c0ac40138312009400c8f6d114a001c009800b000a23c400080a50071004e002847a801f)) (q (ReplayFast.packedGroup 1 0x3c0008007000a008c01a4001804a005c005800f000e00140018d7d000200f40ff82a108d6174420d842d117a00446ac40019afa000c6ff800b004a) (ReplayFast.packedGroup 0 0x118021003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24477 : (runProg 6 (evenMask 217) (s24477,get4 s24477 0) p24477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 45] [30] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h36 h84 h86 h88 h90 h98 h100 h102 h108 h112
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4189 u20 20) u22 22) u84 84) u86 86)
  have u81 := (R (R (R (R Z4190 u20 20) u22 22) u84 84) u86 86)
  have u33 := (R (R (R (R Z4191 u20 20) u22 22) u84 84) u86 86)
  have u97 := (R (R (R (R Z4192 u20 20) u22 22) u84 84) u86 86)
  have u38 := (R (R (R (R (R Z5199 u20 20) u22 22) u84 84) u86 86) u102 102)
  have u48 := (R (R (R (R (R Z5204 u20 20) u22 22) u84 84) u86 86) u112 112)
  have u40 := (R u48 (R u38 (R u36 Z2041 36) 38) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z6272,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R Z7154 u40 40),Z1977,Z1977⟩,Z2897⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4788 u22 22) u86 86),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6710,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2203,Z7484,Z2203,Z2203⟩,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5241 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R Z6867 u40 40),Z1375,Z1375⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z7719,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,Z3217⟩,⟨⟨(R u108 Z600 108),Z5958,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7019 u40 40),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2699 u84 84) u100 100),Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z754 79),(R Z6378 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z7208 u40 40) u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R u49 Z2930 49)⟩,⟨⟨(R u38 Z251 38),(R (R Z4941 u22 22) u86 86),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1180 u88 88),Z6736,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z7532 u40 40) u88 88),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R u108 Z3105 108)⟩,⟨⟨Z460,(R (R Z5296 u20 20) u84 84),Z460,Z460⟩,⟨(R u90 Z1424 90),(R Z6894 u40 40),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7792,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z633 15),(R Z6046 u88 88),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1656 u88 88),(R Z7046 u40 40),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2743 113),Z3488⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z789 79),Z6500,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2116,(R Z7265 u40 40),Z2116,Z2116⟩,(R Z2987 u26 26)⟩,⟨⟨(R u15 Z317 15),(R (R Z5073 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1274,(R Z6765 u88 88),Z1274,Z1274⟩,⟨Z2342,(R Z7561 u88 88),Z2342,Z2342⟩,(R u63 Z3128 63)⟩,⟨⟨(R u90 Z499 90),(R (R Z5344 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1478,(R Z6925 u40 40),Z1478,Z1478⟩,⟨(R u113 Z2576 113),(R Z7819 u40 40),(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u127 Z3263 127)⟩,⟨⟨Z679,Z6137,Z679,Z679⟩,⟨Z1808,(R Z7087 u88 88),Z1808,Z1808⟩,(R (R Z2804 u86 86) u102 102),Z3557⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨Z960,Z6624,Z960,Z960⟩,⟨(R u108 Z2166 108),Z7289,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3008⟩,⟨⟨(R Z378 u40 40),(R (R (R (R Z5195 u20 20) u22 22) u84 84) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1331 90),(R Z6822 u40 40),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u48 (R u38 Z2363 38) 48),(R Z7669 u40 40),(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,Z3188⟩,⟨⟨(R u79 Z545 79),(R (R Z5372 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1516,(R Z6975 u40 40),Z1516,Z1516⟩,⟨(R u113 Z2636 113),Z7851,(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z707,(R Z6178 u88 88),Z707,Z707⟩,⟨Z1885,Z7124,Z1885,Z1885⟩,Z2859,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),Z6290,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2006,Z7159,Z2006,Z2006⟩,(R Z2908 u88 88)⟩,⟨⟨(R u1 Z207 1),(R (R Z4905 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1132,Z6716,Z1132,Z1132⟩,⟨(R u108 Z2217 108),(R Z7499 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5246 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,Z6873,Z1388,Z1388⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z7729,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,Z3222⟩,⟨⟨(R u108 Z606 108),(R Z5974 u88 88),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7025,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2706 49),Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z760 15),(R Z6394 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,(R Z7231 u40 40),Z2083,Z2083⟩,(R u113 Z2946 113)⟩,⟨⟨Z275,(R (R Z4947 u22 22) u86 86),Z275,Z275⟩,⟨Z1192,(R Z6741 u40 40),Z1192,Z1192⟩,⟨Z2300,(R Z7542 u88 88),Z2300,Z2300⟩,(R u108 Z3111 108)⟩,⟨⟨Z477,(R (R Z5311 u20 20) u84 84),Z477,Z477⟩,⟨(R u90 Z1432 90),Z6899,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2545 49),(R Z7797 u40 40),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z646 79),Z6068,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z7052,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,Z2753,Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3849,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z864,Z6528,Z864,Z864⟩,⟨(R Z2133 u97 97),Z7270,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z2991 u26 26)⟩,⟨⟨(R u79 Z334 79),(R (R Z5080 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1317 90),Z6791,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2347,(R Z7565 u88 88),Z2347,Z2347⟩,(R u127 Z3152 127)⟩,⟨⟨Z512,(R (R Z5352 u22 22) u86 86),Z512,Z512⟩,⟨Z1482,Z6943,Z1482,Z1482⟩,⟨(R u49 Z2596 49),(R Z7827 u40 40),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z688,(R Z6144 u40 40),Z688,Z688⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7092 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u63 Z2824 63),Z3575⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3881,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z6638 u40 40),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u98 Z2171 98),(R Z7336 u40 40),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3018⟩,⟨⟨Z390,(R (R (R (R Z5201 u20 20) u22 22) u84 84) u86 86),Z390,Z390⟩,⟨(R u90 Z1337 90),Z6838,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2380,Z7677,Z2380,Z2380⟩,Z3197⟩,⟨⟨(R u79 Z556 79),(R (R Z5407 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1529,Z6986,Z1529,Z1529⟩,(R u36 Z2653 36),Z3318⟩,⟨⟨Z715,Z6225,Z715,Z715⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7138 u40 40),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z2870,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z6338,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2015,Z7169,Z2015,Z2015⟩,Z2912⟩,⟨⟨(R u65 Z225 65),(R (R Z4926 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1153,Z6725,Z1153,Z1153⟩,⟨Z2241,(R Z7509 u88 88),Z2241,Z2241⟩,Z3082⟩,⟨⟨(R u65 Z441 65),(R (R Z5261 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z6882,Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z7770,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3226⟩,⟨⟨(R u108 Z610 108),Z6016,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1617,Z7033,Z1617,Z1617⟩,(R u49 Z2717 49),Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z764 15),Z6434,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2095,Z7240,Z2095,Z2095⟩,(R u113 Z2955 113)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R (R Z5057 u20 20) u22 22) u84 84) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1235,Z6747,Z1235,Z1235⟩,⟨(R Z2319 u47 47),(R (R Z7546 u40 40) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3115⟩,⟨⟨(R Z484 u26 26),(R (R Z5316 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1445 u84 84),Z6909,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2568 113),Z7805,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z657 79),Z6085,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z7068 u88 88),Z1765,Z1765⟩,(R u38 Z2770 38),Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),Z6580,(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨Z2142,(R Z7275 u40 40),Z2142,Z2142⟩,Z2997⟩,⟨⟨(R u79 Z343 79),(R (R Z5085 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1321 90),(R Z6795 u88 88),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u48 Z2351 48),Z7621,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5361 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1495,(R Z6951 u88 88),Z1495,Z1495⟩,⟨(R u113 Z2621 113),(R Z7832 u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z693,Z6158,Z693,Z693⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44),Z7105,(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44)⟩,(R u127 Z2840 127),Z3591⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3885,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1044 u17 17) u22 22),Z6660,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u108 (R u98 Z2176 98) 108),Z7392,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5206 u20 20) u22 22) u84 84) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,Z6855,Z1341,Z1341⟩,⟨(R (R Z2395 u102 102) u112 112),Z7686,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3203⟩,⟨⟨Z576,Z5447,Z576,Z576⟩,⟨Z1536,Z7006,Z1536,Z1536⟩,(R u36 Z2664 36),Z3325⟩,⟨⟨Z719,Z6246,Z719,Z719⟩,⟨(R u38 Z1932 38),Z7144,(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R Z2882 u40 40),Z3672⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3758,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z750 79),(R Z6358 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2028,Z7186,Z2028,Z2028⟩,(R u49 Z2921 49)⟩,⟨⟨(R u65 Z237 65),(R (R Z4936 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1174,Z6731,Z1174,Z1174⟩,⟨(R u108 Z2284 108),(R Z7516 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R Z3095 u44 44)⟩,⟨⟨(R u65 Z450 65),(R (R Z5267 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,Z6889,Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R Z7778 u40 40),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z619 15),Z6028,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1645,(R Z7039 u88 88),Z1645,Z1645⟩,(R u113 Z2732 113),Z3460⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3828,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u48 (R u15 Z768 15) 48),Z6464,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z2109 u33 33),Z7259,(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z2965⟩,⟨⟨Z300,(R (R Z5068 u20 20) u84 84),Z300,Z300⟩,⟨(R u90 Z1262 90),Z6760,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,(R (R Z7551 u40 40) u88 88),Z2330,Z2330⟩,Z3124⟩,⟨⟨(R u90 Z491 90),(R (R Z5325 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1466,Z6914,Z1466,Z1466⟩,⟨(R u113 Z2572 113),Z7814,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3258 127)⟩,⟨⟨Z669,Z6106,Z669,Z669⟩,⟨(R u36 Z1773 36),(R Z7082 u88 88),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2800 u102 102),Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z935,Z6598,Z935,Z935⟩,⟨(R (R Z2157 u34 34) u44 44),Z7280,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,Z3003⟩,⟨⟨Z356,Z5147,Z356,Z356⟩,⟨(R u90 Z1326 90),(R Z6800 u88 88),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u48 (R u38 Z2359 38) 48),Z7659,(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,Z3175⟩,⟨⟨Z536,(R (R Z5367 u22 22) u86 86),Z536,Z536⟩,⟨Z1500,Z6965,Z1500,Z1500⟩,⟨(R u113 Z2632 113),Z7840,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z697,Z6164,Z697,Z697⟩,⟨Z1871,Z7116,Z1871,Z1871⟩,(R u127 Z2849 127),Z3602⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4777 u20 20) u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1064,Z6697,Z1064,Z1064⟩,⟨(R u98 Z2180 98),(R Z7409 u88 88),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z405 u88 88),(R (R Z5235 u20 20) u84 84),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1364,Z6862,Z1364,Z1364⟩,⟨(R (R Z2400 u102 102) u112 112),Z7711,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3212⟩,⟨⟨(R Z590 u44 44),Z5868,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 Z1545 90),Z7013,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R Z2694 u100 100),Z3372⟩,⟨⟨Z723,Z6258,Z723,Z723⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),Z7149,(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,Z2886,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),Z6278,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z7155 u40 40),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z2899⟩,⟨⟨(R u1 Z195 1),(R (R Z4793 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1075 u81 81),Z6712,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2204,(R (R Z7494 u40 40) u88 88),Z2204,Z2204⟩,(R u127 Z3057 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5242 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R Z6868 u40 40),Z1376,Z1376⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z7721,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,Z3218⟩,⟨⟨(R u108 Z601 108),Z5960,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7021 u40 40),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2700,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z755 79),(R Z6386 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7209 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u49 Z2932 49)⟩,⟨⟨(R u38 Z256 38),(R (R Z4944 u22 22) u86 86),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1181,Z6737,Z1181,Z1181⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z7535 u88 88),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,Z3106⟩,⟨⟨Z466,(R (R Z5297 u20 20) u84 84),Z466,Z466⟩,⟨Z1426,Z6895,Z1426,Z1426⟩,⟨Z2541,Z7793,Z2541,Z2541⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u15 Z634 15),(R Z6048 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),Z7049,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2744 113),Z3489⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z790 79),Z6504,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2121,Z7266,Z2121,Z2121⟩,(R Z2988 u26 26)⟩,⟨⟨(R u15 Z320 15),(R (R Z5075 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),Z6778,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2343,(R Z7562 u88 88),Z2343,Z2343⟩,(R u63 Z3140 63)⟩,⟨⟨(R u90 Z501 90),(R (R Z5347 u22 22) u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1479,Z6928,Z1479,Z1479⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z7820 u40 40),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3264⟩,⟨⟨Z682,Z6138,Z682,Z682⟩,⟨Z1809,(R (R Z7088 u40 40) u88 88),Z1809,Z1809⟩,(R (R Z2805 u86 86) u102 102),Z3559⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z961,Z6626,Z961,Z961⟩,⟨(R u98 Z2167 98),Z7290,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u90 Z3009 90)⟩,⟨⟨Z380,(R (R (R (R Z5196 u20 20) u22 22) u84 84) u86 86),Z380,Z380⟩,⟨(R u90 Z1333 90),Z6825,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u48 Z2364 48),(R Z7672 u40 40),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3194⟩,⟨⟨(R u79 Z550 79),(R (R Z5396 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6976,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2645,Z7852,Z2645,Z2645⟩,(R u127 Z3299 127)⟩,⟨⟨Z711,Z6200,Z711,Z711⟩,⟨(R Z1897 u33 33),Z7125,(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z2860,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3722,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z743 79),Z6292,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2007,Z7161,Z2007,Z2007⟩,(R Z2909 u88 88)⟩,⟨⟨(R u1 Z212 1),Z4910,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1135,(R Z6717 u88 88),Z1135,Z1135⟩,⟨(R u108 Z2219 108),(R Z7503 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3068⟩,⟨⟨(R u65 Z434 65),(R (R Z5255 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z6879,Z1389,Z1389⟩,⟨(R u49 Z2511 49),Z7730,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3223⟩,⟨⟨(R u108 Z607 108),Z5996,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7026,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2707 49),Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z761 15),(R Z6398 u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2086,Z7234,Z2086,Z2086⟩,(R u113 Z2947 113)⟩,⟨⟨Z284,(R (R Z4949 u22 22) u86 86),Z284,Z284⟩,⟨Z1202,Z6744,Z1202,Z1202⟩,⟨Z2312,(R Z7543 u88 88),Z2312,Z2312⟩,Z3112⟩,⟨⟨(R Z480 u26 26),(R (R Z5312 u20 20) u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1433 90),Z6900,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2546 49),(R Z7800 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z647 79),Z6072,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z7064,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,Z2755,Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),Z6532,(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R Z2134 u97 97),Z7271,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z2992⟩,⟨⟨(R u79 Z335 79),(R (R Z5081 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1318 90),Z6792,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2348,(R Z7566 u88 88),Z2348,Z2348⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z5356 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1490,Z6945,Z1490,Z1490⟩,⟨(R u49 Z2597 49),(R Z7828 u40 40),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z689,Z6153,Z689,Z689⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7093 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u63 Z2826 63),Z3578⟩⟩,⟨⟨⟨Z152,Z3882,Z152,Z152⟩,⟨(R (R Z967 u81 81) u84 84),(R Z6640 u40 40),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u108 (R u98 Z2173 98) 108),Z7349,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,(R u63 Z3019 63)⟩,⟨⟨Z392,(R (R (R (R Z5202 u20 20) u22 22) u84 84) u86 86),Z392,Z392⟩,⟨(R u90 Z1338 90),Z6848,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2381,Z7682,Z2381,Z2381⟩,Z3200⟩,⟨⟨(R u79 Z557 79),(R (R Z5411 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1530,Z6989,Z1530,Z1530⟩,(R u36 Z2655 36),Z3320⟩,⟨⟨Z716,Z6234,Z716,Z716⟩,⟨(R (R Z1920 u97 97) u102 102),Z7141,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z2872,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R Z6350 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2016,Z7170,Z2016,Z2016⟩,(R u49 Z2914 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z4930 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z6727,Z1155,Z1155⟩,⟨(R u108 Z2271 108),(R Z7510 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3086⟩,⟨⟨(R u65 Z446 65),(R (R Z5262 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z6883,Z1394,Z1394⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7772,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3227⟩,⟨⟨(R u108 Z611 108),Z6024,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1629,Z7034,Z1629,Z1629⟩,(R u49 Z2719 49),Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z6436,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z2105 u33 33),(R Z7241 u40 40),(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u113 Z2956 113)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5058 u20 20) u84 84),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z6750 u88 88),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2326,(R (R Z7548 u40 40) u88 88),Z2326,Z2326⟩,(R u108 Z3116 108)⟩,⟨⟨(R Z485 u26 26),(R (R Z5320 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1447,(R Z6910 u40 40),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z7807,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z658 79),Z6088,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1770 36),Z7078,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2775 u22 22),Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z6585,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨Z2143,(R Z7276 u40 40),Z2143,Z2143⟩,(R u90 Z2998 90)⟩,⟨⟨(R u79 Z344 79),(R (R Z5086 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1323 90),(R Z6797 u88 88),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u48 Z2352 48),Z7639,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z5362 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1496,(R Z6953 u88 88),Z1496,Z1496⟩,⟨(R u113 Z2622 113),Z7837,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z694,Z6160,Z694,Z694⟩,⟨(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),Z7107,(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44)⟩,(R u127 Z2841 127),Z3595⟩⟩,⟨⟨⟨Z172,Z3886,Z172,Z172⟩,⟨(R (R Z1046 u17 17) u22 22),Z6672,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u108 (R u98 Z2177 98) 108),Z7393,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,(R u63 Z3031 63)⟩,⟨⟨(R Z402 u88 88),(R (R (R (R Z5207 u20 20) u22 22) u84 84) u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,Z6857,Z1343,Z1343⟩,⟨(R (R Z2396 u102 102) u112 112),Z7687,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3208⟩,⟨⟨Z579,Z5591,Z579,Z579⟩,⟨(R u90 Z1538 90),Z7008,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R Z2669 u20 20),Z3345⟩,⟨⟨Z720,Z6248,Z720,Z720⟩,⟨(R u38 Z1933 38),(R Z7145 u40 40),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R Z2883 u40 40),Z3675⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R u79 Z751 79),(R Z6370 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,(R Z7188 u88 88),Z2029,Z2029⟩,(R u49 Z2926 49)⟩,⟨⟨(R u65 Z238 65),(R (R Z4937 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z6733,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z7518 u88 88),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u65 Z452 65),(R (R Z5285 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,Z6890,Z1413,Z1413⟩,⟨(R u113 Z2530 113),Z7783,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z620 15),Z6032,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1653 u88 88),Z7042,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2733 113),Z3463⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3829,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u79 Z785 79),(R Z6466 u40 40),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2110,Z7261,Z2110,Z2110⟩,Z2966⟩,⟨⟨(R u15 Z308 15),(R (R Z5070 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),Z6761,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2331,(R Z7553 u88 88),Z2331,Z2331⟩,(R u63 Z3125 63)⟩,⟨⟨Z496,(R (R Z5326 u22 22) u86 86),Z496,Z496⟩,⟨Z1468,Z6915,Z1468,Z1468⟩,⟨(R u113 (R u98 Z2573 98) 113),Z7815,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z671,(R Z6114 u88 88),Z671,Z671⟩,⟨(R u36 Z1774 36),(R Z7083 u88 88),(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R Z2801 u86 86),Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3869,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,Z6600,Z936,Z936⟩,⟨(R u108 Z2163 108),Z7281,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u90 Z3004 90)⟩,⟨⟨Z359,Z5177,Z359,Z359⟩,⟨(R u90 Z1327 90),(R Z6802 u88 88),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u48 Z2360 48),Z7664,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3177⟩,⟨⟨(R u79 Z539 79),(R (R Z5368 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1503,Z6970,Z1503,Z1503⟩,⟨(R u113 Z2633 113),Z7842,(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z702,Z6166,Z702,Z702⟩,⟨(R u38 Z1873 38),Z7119,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z2850 127),Z3613⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4782 u20 20) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6700,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2181,(R Z7427 u40 40),Z2181,Z2181⟩,(R u127 Z3049 127)⟩,⟨⟨Z406,(R (R Z5236 u20 20) u84 84),Z406,Z406⟩,⟨Z1366,(R Z6863 u40 40),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7712 u40 40),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3213⟩,⟨⟨(R Z591 u44 44),Z5872,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1550 u86 86),Z7015,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R (R Z2696 u84 84) u100 100),Z3375⟩,⟨⟨(R u15 Z726 15),Z6260,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),Z7150,(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,Z2888,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z735 15),Z6282,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z7156 u40 40),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z2902⟩,⟨⟨(R u1 Z200 1),(R (R Z4796 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,Z6713,Z1129,Z1129⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7495 u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z5244 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1381,Z6870,Z1381,Z1381⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z7727,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3219⟩,⟨⟨Z602,Z5966,Z602,Z602⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7023,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2701 49),Z3418⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z757 79),(R Z6388 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7211 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u113 Z2940 113)⟩,⟨⟨(R u38 Z262 38),(R (R Z4945 u22 22) u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1190,Z6739,Z1190,Z1190⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z7538 u88 88),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,(R u108 Z3107 108)⟩,⟨⟨Z470,(R (R Z5306 u20 20) u84 84),Z470,Z470⟩,⟨Z1427,Z6897,Z1427,Z1427⟩,⟨(R u49 Z2542 49),Z7795,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3248 127)⟩,⟨⟨Z643,Z6056,Z643,Z643⟩,⟨(R u98 Z1758 98),Z7050,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u113 Z2745 113),Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z792 79),Z6517,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2130 u97 97),Z7268,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z2989 u26 26)⟩,⟨⟨(R u79 Z328 79),(R (R Z5076 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1315 90),(R Z6779 u88 88),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2344,(R Z7563 u88 88),Z2344,Z2344⟩,Z3149⟩,⟨⟨(R u90 Z504 90),(R (R Z5349 u22 22) u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1480,Z6937,Z1480,Z1480⟩,⟨Z2594,(R Z7821 u40 40),Z2594,Z2594⟩,(R u63 Z3265 63)⟩,⟨⟨Z683,Z6140,Z683,Z683⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7089 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z2806,Z3561⟩⟩,⟨⟨⟨Z146,Z3879,Z146,Z146⟩,⟨(R (R Z964 u81 81) u84 84),Z6628,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2168,Z7291,Z2168,Z2168⟩,(R u90 Z3010 90)⟩,⟨⟨Z383,(R (R (R (R Z5197 u20 20) u22 22) u84 84) u86 86),Z383,Z383⟩,⟨(R u90 Z1334 90),Z6828,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2367,Z7674,Z2367,Z2367⟩,Z3195⟩,⟨⟨(R u79 Z551 79),(R (R Z5397 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6978,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,Z2647,(R Z3316 u112 112)⟩,⟨⟨Z712,Z6218,Z712,Z712⟩,⟨Z1911,Z7126,Z1911,Z1911⟩,Z2863,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z6294 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2009,Z7167,Z2009,Z2009⟩,(R Z2910 u88 88)⟩,⟨⟨(R u1 Z213 1),(R (R (R (R Z4921 u20 20) u22 22) u84 84) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,Z6720,Z1141,Z1141⟩,⟨(R u108 Z2223 108),(R Z7504 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3071⟩,⟨⟨(R u65 Z437 65),(R (R Z5257 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,Z6880,Z1390,Z1390⟩,⟨(R u49 Z2514 49),Z7731,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3224⟩,⟨⟨Z608,Z6008,Z608,Z608⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7031,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2712 49),Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z6400 u88 88),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2089,Z7235,Z2089,Z2089⟩,(R u113 Z2952 113)⟩,⟨⟨(R Z294 u86 86),(R (R Z4950 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1205 u20 20) u22 22),Z6745,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2313,(R Z7544 u88 88),Z2313,Z2313⟩,(R u108 Z3113 108)⟩,⟨⟨(R Z482 u26 26),(R (R Z5314 u22 22) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1436 90),Z6905,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2548 49),(R Z7802 u40 40),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z648 79),(R Z6076 u40 40),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z7066,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u38 Z2761 38),Z3498⟩⟩,⟨⟨⟨Z113,Z3858,Z113,Z113⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),Z6572,(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R Z2135 u97 97),(R Z7272 u40 40),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z2994⟩,⟨⟨(R u79 Z340 79),(R (R Z5082 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1319 90),(R Z6793 u88 88),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u48 Z2349 48),(R Z7612 u40 40),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z517 15),(R (R Z5357 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1491,(R Z6947 u88 88),Z1491,Z1491⟩,⟨(R u49 Z2598 49),(R Z7829 u40 40),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z690,Z6154,Z690,Z690⟩,⟨(R Z1817 u97 97),(R Z7094 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z2834 127),Z3579⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3883,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z969 u81 81),(R Z6644 u40 40),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2174 108),Z7368,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3023 63)⟩,⟨⟨Z394,(R (R (R (R Z5203 u20 20) u22 22) u84 84) u86 86),Z394,Z394⟩,⟨(R u90 Z1339 90),Z6852,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2384,Z7684,Z2384,Z2384⟩,Z3201⟩,⟨⟨Z565,(R (R Z5416 u22 22) u86 86),Z565,Z565⟩,⟨(R u90 Z1532 90),Z6991,(R u90 Z1532 90),(R u90 Z1532 90)⟩,Z2658,Z3323⟩,⟨⟨Z717,Z6242,Z717,Z717⟩,⟨(R (R Z1922 u97 97) u102 102),Z7142,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2877,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R Z6354 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2025,Z7171,Z2025,Z2025⟩,(R u49 Z2917 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4934 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z6728,Z1167,Z1167⟩,⟨(R u108 Z2272 108),(R Z7513 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u65 Z447 65),(R (R Z5265 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,Z6884,Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z7773,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3228⟩,⟨⟨Z612,Z6025,Z612,Z612⟩,⟨Z1630,Z7035,Z1630,Z1630⟩,(R u113 Z2727 113),Z3456⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3814,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u15 Z766 15),Z6458,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2107 u33 33),Z7244,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u113 Z2958 113)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5061 u20 20) u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6756,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2327,(R (R Z7549 u40 40) u88 88),Z2327,Z2327⟩,(R u108 Z3117 108)⟩,⟨⟨Z486,(R (R Z5322 u22 22) u86 86),Z486,Z486⟩,⟨Z1452,Z6911,Z1452,Z1452⟩,⟨(R u113 (R u98 Z2570 98) 113),Z7812,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z659 79),Z6096,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1771 36),Z7080,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2781,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),Z6588,(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z2146,(R Z7277 u40 40),Z2146,Z2146⟩,(R u90 Z3001 90)⟩,⟨⟨(R u79 Z346 79),(R (R Z5087 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),(R Z6798 u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u38 Z2357 38),(R Z7653 u40 40),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z530 15),(R (R Z5365 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1497,(R Z6955 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2623 113),Z7838,(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z695,Z6161,Z695,Z695⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z7110,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,(R u127 Z2846 127),Z3596⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z4768 u20 20) u22 22) u84 84) u86 86),Z178,Z178⟩,⟨(R (R Z1048 u17 17) u22 22),Z6690,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u108 Z2178 108),(R Z7405 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3035 63)⟩,⟨⟨(R Z403 u88 88),(R (R Z5209 u20 20) u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1362,Z6859,Z1362,Z1362⟩,⟨(R Z2397 u112 112),Z7706,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3209⟩,⟨⟨(R Z587 u44 44),Z5751,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1539 90),Z7010,(R u90 Z1539 90),(R u90 Z1539 90)⟩,Z2678,Z3352⟩,⟨⟨Z721,Z6250,Z721,Z721⟩,⟨(R u38 Z1934 38),Z7146,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R Z2884 u40 40),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),(R Z6372 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2066,(R Z7202 u88 88),Z2066,Z2066⟩,(R u49 Z2927 49)⟩,⟨⟨(R u65 Z239 65),(R (R Z4939 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z6734 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z7519 u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,(R Z3097 u44 44)⟩,⟨⟨Z455,(R (R Z5292 u20 20) u84 84),Z455,Z455⟩,⟨(R u90 Z1421 90),Z6892,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2531 113),Z7784,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z621 15),Z6038,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1654 u88 88),Z7044,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2738 113),Z3465⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u79 Z786 79),Z6480,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2112,Z7262,Z2112,Z2112⟩,Z2976⟩,⟨⟨(R u15 Z309 15),(R (R Z5071 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),Z6762,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2340,(R Z7555 u88 88),Z2340,Z2340⟩,(R u63 Z3126 63)⟩,⟨⟨(R u90 Z497 90),(R (R Z5340 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1470,Z6916,Z1470,Z1470⟩,⟨(R u113 Z2574 113),Z7816,(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z676,Z6124,Z676,Z676⟩,⟨Z1785,(R Z7084 u88 88),Z1785,Z1785⟩,(R (R Z2802 u86 86) u102 102),Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z6604 u40 40),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z7287,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,(R u90 Z3006 90)⟩,⟨⟨Z365,Z5186,Z365,Z365⟩,⟨(R u90 Z1328 90),(R Z6804 u88 88),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u48 Z2361 48),Z7666,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3182⟩,⟨⟨(R u79 Z543 79),(R (R Z5370 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1504,Z6971,Z1504,Z1504⟩,⟨(R u113 Z2634 113),Z7849,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z705,Z6170,Z705,Z705⟩,⟨(R u38 Z1874 38),Z7120,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z2852 127),Z3614⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4783 u20 20) u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6706,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u98 Z2182 98),Z7467,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5239 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R Z6865 u40 40),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7714 u40 40),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3214⟩,⟨⟨Z593,Z5938,Z593,Z593⟩,⟨Z1553,(R Z7016 u40 40),Z1553,Z1553⟩,(R (R Z2697 u84 84) u100 100),Z3378⟩,⟨⟨(R u15 Z727 15),Z6262,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z7151,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,Z2891,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z6286,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z2004,(R Z7157 u40 40),Z2004,Z2004⟩,(R Z2907 u88 88)⟩,⟨⟨(R u1 Z201 1),(R (R Z4798 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,Z6714,Z1130,Z1130⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z7497 u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z5245 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1382,Z6872,Z1382,Z1382⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z7728,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,Z3220⟩,⟨⟨Z605,Z5968,Z605,Z605⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7024,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2705 49),Z3420⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R Z6390 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z7213 u88 88),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,(R u113 Z2943 113)⟩,⟨⟨(R Z268 u22 22),(R (R Z4946 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1191,Z6740,Z1191,Z1191⟩,⟨Z2295,(R Z7540 u88 88),Z2295,Z2295⟩,Z3108⟩,⟨⟨Z472,(R (R Z5310 u20 20) u84 84),Z472,Z472⟩,⟨Z1430,Z6898,Z1430,Z1430⟩,⟨(R u49 Z2543 49),Z7796,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z645 79),Z6060,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z7051,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,Z2750,Z3493⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z810 u112 112),Z6520,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z2131 u97 97),Z7269,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z2990 u26 26)⟩,⟨⟨(R u79 Z331 79),(R (R Z5077 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1316 90),Z6789,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2345,(R Z7564 u88 88),Z2345,Z2345⟩,(R u127 Z3151 127)⟩,⟨⟨Z507,(R (R Z5351 u22 22) u86 86),Z507,Z507⟩,⟨Z1481,(R Z6939 u40 40),Z1481,Z1481⟩,⟨(R u49 Z2595 49),(R Z7822 u40 40),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z685,(R Z6142 u40 40),Z685,Z685⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7091 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u63 Z2815 63),Z3572⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3880,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z6629 u40 40),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2169,Z7292,Z2169,Z2169⟩,Z3012⟩,⟨⟨Z386,(R (R (R (R Z5200 u20 20) u22 22) u84 84) u86 86),Z386,Z386⟩,⟨(R u90 Z1335 90),Z6835,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u38 Z2368 38),Z7676,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3196⟩,⟨⟨(R u79 Z555 79),(R (R Z5400 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1527 90),Z6981,(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2652,Z3317⟩,⟨⟨Z713,Z6220,Z713,Z713⟩,⟨(R (R Z1918 u97 97) u102 102),Z7137,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2866,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),Z6316,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2010,Z7168,Z2010,Z2010⟩,(R Z2911 u88 88)⟩,⟨⟨(R u65 Z221 65),(R (R Z4924 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,(R Z6724 u40 40),Z1142,Z1142⟩,⟨(R u108 Z2224 108),(R (R Z7505 u40 40) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3073⟩,⟨⟨(R u65 Z440 65),(R (R Z5260 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z6881,Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z7732,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3225⟩,⟨⟨(R u108 Z609 108),Z6013,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1606,Z7032,Z1606,Z1606⟩,(R u49 Z2713 49),Z3446⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3774,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u15 Z763 15),Z6416,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2090,Z7236,Z2090,Z2090⟩,(R u113 Z2953 113)⟩,⟨⟨(R Z295 u102 102),(R (R Z4951 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1208 u20 20) u22 22),Z6746,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R Z2318 u47 47),(R Z7545 u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u108 Z3114 108)⟩,⟨⟨(R Z483 u26 26),(R (R Z5315 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1439,Z6906,Z1439,Z1439⟩,⟨(R u49 Z2550 49),Z7804,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z656 79),Z6080,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7067,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u38 Z2767 38),Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R Z6576 u40 40),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨Z2136,(R Z7274 u40 40),Z2136,Z2136⟩,(R u90 Z2995 90)⟩,⟨⟨(R u79 Z341 79),(R (R Z5083 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1320 90),(R Z6794 u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u48 (R u38 Z2350 38) 48),(R Z7617 u40 40),(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5360 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,(R Z6948 u88 88),Z1493,Z1493⟩,⟨(R u49 Z2610 49),(R Z7831 u40 40),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z691,Z6156,Z691,Z691⟩,⟨(R u36 Z1828 36),Z7103,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z2837 127),Z3589⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3884,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1023,(R Z6648 u40 40),Z1023,Z1023⟩,⟨(R u108 Z2175 108),Z7374,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3024 63)⟩,⟨⟨Z397,(R (R (R (R Z5205 u20 20) u22 22) u84 84) u86 86),Z397,Z397⟩,⟨(R u90 Z1340 90),Z6854,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2393,Z7685,Z2393,Z2393⟩,Z3202⟩,⟨⟨Z567,(R (R Z5417 u22 22) u86 86),Z567,Z567⟩,⟨(R u90 Z1533 90),Z7005,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u36 Z2661 36),Z3324⟩,⟨⟨Z718,Z6244,Z718,Z718⟩,⟨(R Z1923 u97 97),Z7143,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2880 u40 40),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R Z6356 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2027,Z7172,Z2027,Z2027⟩,(R u49 Z2920 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z4935 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,Z6730,Z1168,Z1168⟩,⟨(R u108 Z2278 108),(R (R Z7515 u40 40) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u65 Z449 65),(R (R Z5266 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R Z6887 u88 88),Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z7775,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3229⟩,⟨⟨Z618,Z6026,Z618,Z618⟩,⟨Z1631,Z7036,Z1631,Z1631⟩,(R u113 Z2731 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z6460,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z2108 u33 33),Z7246,(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z2961⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5062 u20 20) u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6757 u40 40),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2329,(R (R Z7550 u40 40) u88 88),Z2329,Z2329⟩,Z3119⟩,⟨⟨(R u90 Z488 90),(R (R Z5324 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1453,Z6913,Z1453,Z1453⟩,⟨(R u113 Z2571 113),Z7813,(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z660 79),Z6100,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1772 36),Z7081,(R u36 Z1772 36),(R u36 Z1772 36)⟩,Z2790,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z917,Z6596,Z917,Z917⟩,⟨Z2155,Z7279,Z2155,Z2155⟩,Z3002⟩,⟨⟨Z353,Z5137,Z353,Z353⟩,⟨(R u90 Z1325 90),(R (R Z6799 u40 40) u88 88),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2358,Z7656,Z2358,Z2358⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5366 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R Z6957 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2624 113),Z7839,(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z696,Z6162,Z696,Z696⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),Z7114,(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44)⟩,(R u127 Z2847 127),Z3598⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4773 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1063,Z6696,Z1063,Z1063⟩,⟨(R u98 Z2179 98),(R Z7407 u88 88),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z404 u88 88),(R (R Z5211 u20 20) u84 84),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1363,Z6860,Z1363,Z1363⟩,⟨(R Z2399 u102 102),Z7708,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3211⟩,⟨⟨(R Z588 u44 44),Z5867,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1542,Z7012,Z1542,Z1542⟩,Z2684,Z3357⟩,⟨⟨Z722,Z6252,Z722,Z722⟩,⟨(R u38 Z1944 38),Z7148,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R Z2885 u40 40),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),(R (R Z6374 u40 40) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z7204 u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R u49 Z2929 49)⟩,⟨⟨Z247,(R (R Z4940 u22 22) u86 86),Z247,Z247⟩,⟨(R Z1179 u88 88),Z6735,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z7520 u88 88),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,Z3099⟩,⟨⟨Z459,(R (R Z5293 u20 20) u84 84),Z459,Z459⟩,⟨(R u90 Z1423 90),Z6893,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2534 113),Z7791,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z622 15),Z6040,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,Z7045,Z1655,Z1655⟩,(R u113 Z2739 113),Z3467⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z787 79),Z6488,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2115,Z7264,Z2115,Z2115⟩,Z2977⟩,⟨⟨(R u15 Z314 15),(R (R Z5072 u20 20) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1268 90),Z6763,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2341,(R Z7556 u88 88),Z2341,Z2341⟩,(R u63 Z3127 63)⟩,⟨⟨Z498,(R (R Z5341 u22 22) u86 86),Z498,Z498⟩,⟨Z1471,Z6923,Z1471,Z1471⟩,⟨(R u113 (R u98 Z2575 98) 113),Z7817,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z677,Z6134,Z677,Z677⟩,⟨(R Z1791 u33 33),(R Z7086 u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R (R Z2803 u86 86) u102 102),Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z6616,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u108 Z2165 108),Z7288,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u90 Z3007 90)⟩,⟨⟨(R Z375 u40 40),(R (R (R (R Z5193 u20 20) u22 22) u84 84) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1330 90),(R Z6805 u88 88),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u48 (R u38 Z2362 38) 48),(R Z7667 u40 40),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,Z3184⟩,⟨⟨(R u79 Z544 79),(R (R Z5371 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1510,Z6973,Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z7850,(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z706,Z6172,Z706,Z706⟩,⟨(R u38 Z1880 38),(R Z7121 u40 40),(R u38 Z1880 38),(R u38 Z1880 38)⟩,Z2855,Z3616⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4787 u22 22) u86 86),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6708,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2189,Z7483,Z2189,Z2189⟩,(R u127 Z3051 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z5240 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1371,(R Z6866 u40 40),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7717 u40 40),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3215⟩,⟨⟨Z599,Z5957,Z599,Z599⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7018 u40 40),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z2698 u84 84) u100 100),Z3395⟩,⟨⟨(R u15 Z728 15),Z6270,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R Z7152 u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,Z2896,Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24477 ok24477)
