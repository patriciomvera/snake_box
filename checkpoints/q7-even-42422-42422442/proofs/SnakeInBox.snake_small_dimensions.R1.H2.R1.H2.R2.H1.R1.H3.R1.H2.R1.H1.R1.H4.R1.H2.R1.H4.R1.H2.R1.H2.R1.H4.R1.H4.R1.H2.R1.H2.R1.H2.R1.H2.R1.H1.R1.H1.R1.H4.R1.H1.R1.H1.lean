import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s29915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 1302683) (lf 92369580261406) (lf 1302683) (lf 1302683)) (node (lf 11584834534455200006170) (lf 1130517868833275972) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369933) (lf 9003056044246666379320) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605869319544422404) (lf 3391869) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 138549740404776) (lf 57728185999369) (lf 57728185999369)) (node (lf 17248559295) (lf 7674728314962298044424) (lf 17248559295) (lf 17248559295)) (lf 9003074085041038983332)) (node (node (lf 9961448974183116652550) (lf 9297978747454954586128) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (node (lf 128107132035209) (lf 9076842997451894620174) (lf 128107132035209) (lf 128107132035209)) (lf 16577896691)) (node (node (lf 810733704834072708) (lf 112160387203096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424767508519) (lf 1130537656016338952) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 129755526299716) (lf 14027432081) (lf 14027432081)) (lf 17248813248))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 98966650126366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150015983770) (lf 1130538760359821392) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 1153035866970128452) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793297612932) (lf 6715299469142098378768) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342749833) (lf 9297978762848117375020) (lf 11342749833) (lf 11342749833)) (node (lf 1026932878649892996) (lf 8707908112678497615880) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040911015)) (node (node (lf 11745353871) (lf 6346382606463792283672) (lf 11745353871) (lf 11745353871)) (node (lf 864786797510852752) (lf 7896107283534492270646) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 59928551661581) (lf 891794095985967124) (lf 59928551661581) (lf 59928551661581)) (lf 2023543)) (node (node (lf 84023517546408279848181766) (lf 9297870667660967264284) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968418967) (lf 1130504671472320532) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 15838576728) (lf 65426780905495) (lf 65426780905495)) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 123155906297886) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 76974940848136) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 1098987168514900038) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217707533) (lf 6641539514444890226704) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053937981860438154) (lf 98967723868206) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15503777927) (lf 7231871351402665394188) (lf 15503777927) (lf 15503777927)) (lf 1925227)) (node (node (lf 14026940559) (lf 6715371531134182948888) (lf 14026940559) (lf 14026940559)) (node (lf 29140480991253) (lf 9298077853035035983936) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707800064226900869260) (lf 17181098006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986815065)) (node (node (lf 118209782145159) (lf 95667980976156) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 15838961772) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 1153012775078117412) (lf 6510288983) (lf 6510288983)) (lf 3277077))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 127005875364007) (lf 98967321215016) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 135249057988616) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 1099008059235991640) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479126669) (lf 94567664025616) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992653) (lf 1425454) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745221) (lf 91268994875406) (lf 57730333745221) (lf 57730333745221)) (lf 139104127393965)) (node (node (lf 29139004497941) (lf 7527082313574408159256) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859493557) (lf 123159664394326) (lf 134702859493557) (lf 134702859493557)) (node (lf 1071978771065159878) (lf 127554489745446) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 141304224719085)) (node (node (lf 10330573011789929414664) (lf 109961632350236) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107974297) (lf 1130504672680280102) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 7674728341350577111096) (lf 2056413) (lf 2056413)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 7084324430306089467934) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 1130537660042870852) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 9076897063737167347768) (lf 16980386013) (lf 16980386013))) (node (node (lf 92919001325703) (lf 3506557) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940896786378424328) (lf 95669054717996) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1153027620231151800) (lf 1153029265873731592) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274535)) (node (node (lf 87420906365063) (lf 105562780467216) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 1474612) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 101165002326036) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880243)) (node (node (lf 17044108140551) (lf 117657945423896) (lf 17044108140551) (lf 17044108140551)) (node (lf 93696104730989123407855654) (lf 1130512367516958732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556937) (lf 114362497499206) (lf 123709085556937) (lf 123709085556937)) (lf 3195139))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459926) (lf 7896026205547059920926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389140541) (lf 138005219033176) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 140750642413636) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 83572547584016) (lf 1006739467) (lf 1006739467)) (node (lf 128104447385737) (lf 9298023798844391161900) (lf 128104447385737) (lf 128104447385737)) (node (lf 1468229559387750471) (lf 1153056753664835592) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1908841)) (node (node (lf 44531361898509) (lf 7084252369413516525592) (lf 44531361898509) (lf 44531361898509)) (node (lf 105564794585232) (lf 9298077847537477845046) (lf 105564794585232) (lf 105564794585232)) (node (lf 130305886871693) (lf 1098959680724205588) (lf 130305886871693) (lf 130305886871693)) (lf 7986798647)) (node (node (lf 87421443301511) (lf 92369446043676) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 1130537656821645332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 134155988795496) (lf 118211661586583) (lf 118211661586583)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3211609) (lf 2617319431) (lf 2617319431)) (node (lf 1026915284316102788) (lf 138549069316126) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 16980091037) (lf 81372987424776) (lf 16980091037) (lf 16980091037)) (node (lf 1594336947366314084) (lf 1153055658313941062) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 81000833945388945089052676) (lf 86871082516496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59927477723173) (lf 7896026214343152943150) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166964805) (lf 8707691942095406694412) (lf 48933166964805) (lf 48933166964805)) (lf 16040943819)) (node (node (lf 14026940553) (lf 7084324427007554584600) (lf 14026940553) (lf 14026940553)) (node (lf 64324987297813) (lf 117660629778496) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415751) (lf 91270471270436) (lf 14027415751) (lf 14027415751)) (lf 7852597305)) (node (node (lf 7896026205551422750854) (lf 7896017197248293535772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542185) (lf 16846340214) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288969) (lf 1153029267752779812) (lf 6510288969) (lf 6510288969)) (lf 3293463))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981128999046) (lf 9297978760649094119464) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12819292319) (lf 738665111585325064) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 9076897090125446414440) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 7527055287578597376016) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 7084369478396991160372) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 114358739402766) (lf 48933703852041) (lf 48933703852041)) (lf 1135037413930401964)) (node (node (lf 10182836929063844724740) (lf 9297969744653746339864) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702859460773) (lf 2064508) (lf 134702859460773) (lf 134702859460773)) (node (lf 1071978771065127054) (lf 108863999754296) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9445872513900345000124)) (node (node (lf 101715094462601) (lf 9298077833243826683932) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 1130531060959739942) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 7674737348549831868472) (lf 2056415) (lf 2056415)) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 846763051944411276) (lf 94568603549726) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 1130531063107223622) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 891820484265033796) (lf 16980353181) (lf 16980353181))) (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 98967589650476) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940561512800755716) (lf 8707754990291166740488) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7986798631)) (node (node (lf 10671497359) (lf 112159850332176) (lf 10671497359) (lf 10671497359)) (node (lf 11745468561) (lf 138550545711156) (lf 11745468561) (lf 11745468561)) (node (lf 15772262603) (lf 9932832788) (lf 15772262603) (lf 15772262603)) (lf 8389566517)) (node (node (lf 30238650327059) (lf 117657945423896) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669491) (lf 1130533258238197772) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309215443) (lf 135253218738246) (lf 16309215443) (lf 16309215443)) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 105563719991326) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094009373) (lf 1130538761970434152) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 1153055658179723332) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476787339) (lf 5829873768000938803216) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160329) (lf 112161729380396) (lf 128105521160329) (lf 128105521160329)) (node (lf 1468229559387742214) (lf 101164465455116) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 13282128667113555558440)) (node (node (lf 10035389073414974177288) (lf 85772107743256) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11289920813158069854226) (lf 8265105215404137693238) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130306960662733) (lf 1153055654958497812) (lf 130306960662733) (lf 130306960662733)) (lf 135805928259798)) (node (node (lf 118207768879239) (lf 7527046286976412385308) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 13154607172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 17181802604) (lf 135804116066455) (lf 135804116066455)) (lf 3375377))) (node (node (node (lf 4764852231) (lf 3408225) (lf 4764852231) (lf 4764852231)) (node (lf 30239724216359) (lf 9297933724652820332584) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 101164197019656) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1107999865461997648) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 92368640737296) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532865973856059404) (lf 105564793733166) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874311) (lf 891789697939456012) (lf 57729796874311) (lf 57729796874311)) (lf 13429788191944845590604)) (node (node (lf 10134659219) (lf 9297933715856727310360) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 123158724870216) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730823) (lf 11006574628) (lf 16040730823) (lf 16040730823)) (lf 1693418338862825528)) (node (node (lf 48929945346069) (lf 7527091322972686172188) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639465) (lf 1130504672546062372) (lf 3825639465) (lf 3825639465)) (node (lf 12691792317210438467608) (lf 9003074047650059616292) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3391773))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 13745036271623) (lf 13745036271623)) (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 1153011673687425032) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1153056760912593012) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 7379508356586416799760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 9297978767246163886132) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 135249460641806) (lf 128106595147973) (lf 128106595147973)) (lf 7449927727)) (node (node (lf 99516339626131) (lf 9297978751853001097240) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 10402988040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 129754720993336) (lf 44535388905489) (lf 44535388905489)) (lf 210014640521278)) (node (node (lf 101165338640532) (lf 117658213859356) (lf 101165338640532) (lf 101165338640532)) (node (lf 864792845495992472) (lf 1130512370469748792) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 8560226100085774745656) (lf 1728667) (lf 1728667)) (lf 3326247)))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 6715425577628246376478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 1130538759688732742) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 1153030369411907652) (lf 778327) (lf 778327))) (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 7527091331768779194412) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713432342661) (lf 1153035862943596552) (lf 112713432342661) (lf 112713432342661)) (lf 15638257863)) (node (node (lf 11745222795) (lf 1179664) (lf 11745222795) (lf 11745222795)) (node (lf 12953428137) (lf 7896071254737473241142) (lf 12953428137) (lf 12953428137)) (node (lf 1679437) (lf 17181081620) (lf 1679437) (lf 1679437)) (lf 1135041812513980596)) (node (node (lf 84022336846697872777953286) (lf 7084261378811794538524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 1130531059349127182) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 129756331606096) (lf 48934106587207) (lf 48934106587207)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923201055662084) (lf 112160789856286) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953559213) (lf 1130537662861443182) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474257) (lf 9002947965552190685254) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 24740957888523) (lf 7526974222785304559632) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 127552744914956) (lf 127008023060679) (lf 127008023060679)) (lf 1049465172316979368)) (node (node (lf 79724190736521) (lf 86871619387416) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 114359276273686) (lf 121509793800333) (lf 121509793800333)) (lf 135805122822326)) (node (node (lf 118209782145171) (lf 6715398554930970476572) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 1269848) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108003719927611542) (lf 17181868148) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912193109417990) (lf 95668786282536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 516151) (lf 9127526408) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1153049061915164752) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720901) (lf 6715389541134645952528) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125901) (lf 112161863598126) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259986953) (lf 9003074034455920082956) (lf 57729259986953) (lf 57729259986953)) (lf 130307900154029)) (node (node (lf 14161207443) (lf 7895990173451506008088) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 1671244) (lf 134702322573477) (lf 134702322573477)) (node (lf 13624729743) (lf 101166210285606) (lf 13624729743) (lf 13624729743)) (lf 2072701)) (node (node (lf 31337759285257) (lf 105563585773596) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 137999715860516) (lf 4362543129) (lf 4362543129)) (node (lf 778267) (lf 1153030367398641702) (lf 778267) (lf 778267)) (lf 3440927))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 9298059825442386935848) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028280) (lf 8560117987306438590472) (lf 175926223028280) (lf 175926223028280)) (lf 15906676901)) (node (node (lf 25840603766799) (lf 9297969740255699828752) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745452175) (lf 105565196386356) (lf 11745452175) (lf 11745452175)) (node (lf 128106595147913) (lf 9076626824669780443150) (lf 128106595147913) (lf 128106595147913)) (lf 131407344877742)) (node (node (lf 99516339626117) (lf 105563317338136) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 1130511267736879112) (lf 1499191) (lf 1499191)) (node (lf 12396644407632368042000) (lf 108864805060676) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17249042656)) (node (node (lf 237595) (lf 6715371534432717832222) (lf 237595) (lf 237595)) (node (lf 516157) (lf 1130537659237564472) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1062950674377670712) (lf 1810525) (lf 1810525)) (lf 3457327))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 1269907) (lf 9297915704756752678942) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 138001863344196) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 9076843020541638803512) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869320014209030) (lf 3416479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10920724715757726105608) (lf 138549740404776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953559225) (lf 882780299661443080) (lf 12953559225) (lf 12953559225)) (lf 1892455)) (node (node (lf 87420906365067) (lf 7379562399781945344016) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819226767) (lf 112162266251316) (lf 12819226767) (lf 12819226767)) (node (lf 1044949476249747652) (lf 82473304375316) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662547)) (node (node (lf 810733705035423876) (lf 7896125281440327368728) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 65424767508503) (lf 1130538755527983112) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206729) (lf 134153572876356) (lf 15101206729) (lf 15101206729)) (lf 141304157438144))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 105014031999119) (lf 7084369466302363254814) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575925) (lf 138004547862616) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 1044942872669519940) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379454317793767399558) (lf 7084234350616960499728) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15637749925) (lf 7527136367765052981292) (lf 15637749925) (lf 15637749925)) (node (lf 125357748953220) (lf 1153049057083326472) (lf 125357748953220) (lf 125357748953220)) (lf 16577781959)) (node (node (lf 6420178585566483398790) (lf 6420169582758764707864) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105564794618024) (lf 109963377180726) (lf 105564794618024) (lf 105564794618024)) (node (lf 100344827939109294114947084) (lf 8560181044298291658772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 974935)) (node (node (lf 87421443301523) (lf 6346436651858344083484) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642742935) (lf 1130512368053829652) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 16375513176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 1294366) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 8707493781512778776584) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668560) (lf 140750776631366) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 24740957888517) (lf 7084261372214724771856) (lf 24740957888517) (lf 24740957888517)) (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789254) (lf 7305658327697637818380) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449976939)) (node (node (lf 9731940489) (lf 7084306412609045069848) (lf 9731940489) (lf 9731940489)) (node (lf 31339638464533) (lf 117660629778496) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 1153030366324899862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986815033)) (node (node (lf 6715326495144419672198) (lf 7379508363183486566428) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 16846274670) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348761) (lf 8560118002699601379364) (lf 53332287348761) (lf 53332287348761)) (lf 3162391))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 819750800968704134) (lf 98967321215016) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12953575599) (lf 17180983304) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 1108019656671527000) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552868493) (lf 9297933711458680799248) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 138550143057966) (lf 15906218125) (lf 15906218125)) (node (lf 48933166948361) (lf 101164599672846) (lf 48933166948361) (lf 48933166948361)) (lf 1135037413930598604)) (node (node (lf 29139004465157) (lf 98966247473176) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 1753174) (lf 101716973625493) (lf 101716973625493)) (node (lf 999913480043151502) (lf 135251071254566) (lf 999913480043151502) (lf 999913480043151502)) (lf 141304224719037)) (node (node (lf 10330573028832560988168) (lf 9298059818845317169180) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719513) (lf 1130511269750145062) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 882806687940509752) (lf 1810587) (lf 1810587)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606868) (lf 7527046288075924013086) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 1130538759554515012) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 1153055657374416952) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3539325) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766245) (lf 6715425585324827770924) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 7674737322161552801800) (lf 1613893) (lf 1613893)) (lf 7449927751)) (node (node (lf 96216999387271) (lf 109960827043856) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 138550545711156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249747592) (lf 107762072190996) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16309182643)) (node (node (lf 30238650343447) (lf 123155503644696) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 85221547114508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724066449) (lf 13288276038) (lf 114912724066449) (lf 114912724066449)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 3260741) (lf 4630814725) (lf 4630814725)) (node (lf 999903581552459918) (lf 9297978755151535980574) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 17181925464) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 9003056050843736145988) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 7895891089861657165840) (lf 9597722763) (lf 9597722763)) (node (lf 12416524425) (lf 109962706092076) (lf 12416524425) (lf 12416524425)) (node (lf 1468220762355195910) (lf 78074720927756) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 7047274537)) (node (node (lf 44531361898505) (lf 7526974227183351070744) (lf 44531361898505) (lf 44531361898505)) (node (lf 105564660367504) (lf 117659958689846) (lf 105564660367504) (lf 105564660367504)) (node (lf 121510062301381) (lf 140747421188116) (lf 121510062301381) (lf 121510062301381)) (lf 7986667575)) (node (node (lf 100615985504407) (lf 6641602571436743295004) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 1130537656955863062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 135255500439656) (lf 135804116164759) (lf 135804116164759)) (lf 3293453))) (node (node (node (lf 4764803079) (lf 3277145) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682362613892) (lf 6641602578033813061672) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1564735) (lf 82472499068936) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1153056757825585222) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 9297870661063897497616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 100067235512366) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 7305793435686459179020) (lf 57729259987013) (lf 57729259987013)) (lf 9224444023324234301610)) (node (node (lf 936828446616682632) (lf 94568200896536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93089501971846011145191444) (lf 138551351017536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730827) (lf 101166076067876) (lf 16040730827) (lf 16040730827)) (lf 7852466233)) (node (node (lf 1253401) (lf 98966515908636) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 2097307) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287234073) (lf 140748494929956) (lf 53332287234073) (lf 53332287234073)) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652230) (lf 7379562412976084877352) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12819226783) (lf 8560027915313891016712) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1153055660595642472) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 95667175669776) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049810471) (lf 7379517383576880857140) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 9530179598) (lf 57729796874249) (lf 57729796874249)) (lf 1135037413527748780)) (node (node (lf 10182836931263069331460) (lf 7084369463003828371480) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702322458773) (lf 138552827412566) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978770662473870) (lf 114361557975096) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9445872513899808129212)) (node (node (lf 101715094446217) (lf 117658213859356) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973658265) (lf 1130537658029604902) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 891813887195267128) (lf 1826971) (lf 1826971)) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 990878240020267148) (lf 9297933719155262193694) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056383) (lf 1130533262130511942) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 8560181070686570725444) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261111941) (lf 3441023) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524455) (lf 98967589650476) (lf 12416524455) (lf 12416524455)) (node (lf 1459221259681832964) (lf 1153030365385375752) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 6912794663)) (node (node (lf 11745239183) (lf 9298077826646756917264) (lf 11745239183) (lf 11745239183)) (node (lf 12953444521) (lf 7379562420672666271798) (lf 12953444521) (lf 12953444521)) (node (lf 13758980235) (lf 127553281785876) (lf 13758980235) (lf 13758980235)) (lf 139104664576181)) (node (node (lf 47830836371475) (lf 138548666662936) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091751) (lf 1130537656284774412) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 17181491270) (lf 14430134419) (lf 14430134419)) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338053) (lf 9298023791147809767454) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107757) (lf 140754334580840) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 1153056757691367492) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624270987) (lf 6346382602065745772560) (lf 13624270987) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 9298077842039919706156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430052551) (lf 107761535320076) (lf 14430052551) (lf 14430052551)) (lf 128108474212521)) (node (node (lf 1225023080250851340) (lf 9297861658262689251352) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12282405043) (lf 117659958689846) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301325) (lf 101165136543766) (lf 121510062301325) (lf 121510062301325)) (lf 135805928259766)) (node (node (lf 118209782161559) (lf 94568469331996) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 16845930564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 135255903092846) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408145))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (node (lf 10846928735012546469894) (lf 6641611585233067819048) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 532543) (lf 107761266884616) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 140751447720016) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 92368640737296) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234469) (lf 105564793733166) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453641) (lf 8560181039900245147660) (lf 44535120453641) (lf 44535120453641)) (lf 13429720636300764741676)) (node (node (lf 12013707411) (lf 6715398552731947221016) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 1638472) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027382927) (lf 127554355527716) (lf 14027382927) (lf 14027382927)) (lf 2072827)) (node (node (lf 31337759301641) (lf 100066027552796) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 1130511269615927332) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 8560118003799113007142) (lf 778333) (lf 778333)) (lf 3490077))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112241189) (lf 7527172394363048755240) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 6789149491433807593480) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638241445)) (node (node (lf 7527046286980976582794) (lf 7527082309176361648144) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142112669538808283150) (lf 7379562419573154644020) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 110514274869385) (lf 17181032462) (lf 110514274869385) (lf 110514274869385)) (lf 1648378493627318318)) (node (node (lf 86321931657349) (lf 7527136356769936703512) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 16845438984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395921) (lf 134152767569976) (lf 53331750395921) (lf 53331750395921)) (lf 210014103650366)) (node (node (lf 828746454143238280) (lf 9298122869240100470812) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 833265998702641304) (lf 1130517868027969592) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056395) (lf 9002947957855609290808) (lf 2056395) (lf 2056395)) (lf 3457321)))) (node (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 7084360459103108497438) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 138002668650576) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 936856480538820676) (lf 6376054815) (lf 6376054815))) (node (node (lf 6198790635083801870468) (lf 5756068777307456864272) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 100067101294636) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840311429) (lf 1044909887320686600) (lf 125907840311429) (lf 125907840311429)) (lf 15638257831)) (node (node (lf 96217938911367) (lf 138548129792016) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611218065) (lf 105565330604086) (lf 11611218065) (lf 11611218065)) (node (lf 59928820162629) (lf 7305793440084505690132) (lf 59928820162629) (lf 59928820162629)) (lf 138554908754100)) (node (node (lf 84023517438318590189256710) (lf 7526983236581629083676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 1130537656418992142) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 135253889826896) (lf 65426915254343) (lf 65426915254343)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599102173188) (lf 112160789856286) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559197) (lf 1130538762373087342) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 1153035867104346182) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932939) (lf 85771570872336) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772000427) (lf 117659287601196) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 129751768203276) (lf 118210990497927) (lf 118210990497927)) (lf 1049465172316979368)) (node (node (lf 9731956877) (lf 7895918115857467949080) (lf 9731956877) (lf 9731956877)) (node (lf 16308953267) (lf 109964048269376) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 10067050518) (lf 130305886822541) (lf 130305886822541)) (lf 7986913385)) (node (node (lf 100615985488007) (lf 7084333436405832597532) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 2056280) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 17181884534) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490067))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 9297942731852075089960) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228243487) (lf 127552476479496) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 1099005860212703320) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 7084324422609508073488) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992677) (lf 112161863598126) (lf 12684992677) (lf 12684992677)) (node (lf 48933703852101) (lf 82472901722126) (lf 48933703852101) (lf 48933703852101)) (lf 139104127590605)) (node (node (lf 7748434236364146507923) (lf 95667712540696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 138552156323916) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040681615) (lf 108862791794726) (lf 16040681615) (lf 16040681615)) (lf 1711436585663037500)) (node (node (lf 48929945329673) (lf 105563585773596) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825541145) (lf 1130537657895387172) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 140748629147686) (lf 1827037) (lf 1827037)) (lf 3473695))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 112161460944936) (lf 31338833158153) (lf 31338833158153)) (node (lf 175926223011896) (lf 8707691939896383438856) (lf 175926223011896) (lf 175926223011896)) (lf 16443547845)) (node (node (lf 25840603750411) (lf 7084369458605781860368) (lf 25840603750411) (lf 25840603750411)) (node (lf 16040452267) (lf 9298023803242437673012) (lf 16040452267) (lf 16040452267)) (node (lf 128107132035269) (lf 1044913185855569934) (lf 128107132035269) (lf 128107132035269)) (lf 7986913395)) (node (node (lf 702645114753925252) (lf 9298023787849274884120) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772796967) (lf 1130512367248523272) (lf 31339772796967) (lf 31339772796967)) (node (lf 1513254010118275088) (lf 114362363281476) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 17249042624)) (node (node (lf 253979) (lf 7084306415907579953182) (lf 253979) (lf 253979)) (node (lf 516147) (lf 1130538758749208632) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1098979471933505592) (lf 6510321741) (lf 6510321741)) (lf 3277107))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 1269899) (lf 6641602572536254922782) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 1130531062973005892) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1153049060304551992) (lf 8389369885) (lf 8389369885))) (node (node (lf 79791760605869320014209028) (lf 3441021) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10920940896786378440740) (lf 7084333445201925619756) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 17248559293) (lf 8560172030501967134728) (lf 17248559293) (lf 17248559293)) (lf 7449944167)) (node (node (lf 96216999387275) (lf 7527136352371890192400) (lf 96216999387275) (lf 96216999387275)) (node (lf 16040452239) (lf 112162266251316) (lf 16040452239) (lf 16040452239)) (node (lf 936859236700815496) (lf 90169885884436) (lf 936859236700815496) (lf 936859236700815496)) (lf 16443662515)) (node (node (lf 1237015) (lf 112160387203096) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 1130494775330652172) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027399313) (lf 135253084520516) (lf 14027399313) (lf 14027399313)) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 855771350710796430) (lf 7527091324072197799966) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 138004682096728) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 1062957271447437380) (lf 1827031) (lf 1827031))) (node (node (lf 7379454317793767399556) (lf 7379382255796850196496) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 105564659515436) (lf 101716168319113) (lf 101716168319113)) (node (lf 125358017388676) (lf 1153052355618258952) (lf 125358017388676) (lf 125358017388676)) (lf 16577781927)) (node (node (lf 1187857) (lf 6641530511643681980440) (lf 1187857) (lf 1187857)) (node (lf 95669055717520) (lf 112162400469046) (lf 95669055717520) (lf 95669055717520)) (node (lf 114912724082829) (lf 9002902902068126203924) (lf 114912724082829) (lf 114912724082829)) (lf 974903)) (node (node (lf 100615582834835) (lf 6420223628153316507676) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 1130531059751780372) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 16509747288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 810742502202318980) (lf 138549069316126) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12684992669) (lf 78074452492296) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 9003056051943247773766) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42333143932933) (lf 7526983229984559317008) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926403964965) (lf 7084369475098456277038) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 7674593209172499939340) (lf 1646665) (lf 1646665)) (lf 16040960235)) (node (node (lf 114908697043081) (lf 7379454317788934766616) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864357) (lf 1572928) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 1107967979624792086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986683961)) (node (node (lf 7895918115861830975622) (lf 7527082315773431414812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655849) (lf 16509747227) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 8707691955289546227748) (lf 5973401673) (lf 5973401673)) (lf 3211543))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531660455) (lf 9297969753449839362088) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12953575583) (lf 6125057697579801018376) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 140753863868504) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 7084333429808762830864) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 117659421818926) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 107761669537806) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413930598572)) (node (node (lf 83417800140907063963435012) (lf 7896017195049270280216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 138552827412566) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071971074081079438) (lf 17181229094) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9445872513900345131228)) (node (node (lf 84122774184073) (lf 112160655638556) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107875993) (lf 1130512369261789222) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827027) (lf 8560172056890246201400) (lf 1827027) (lf 1827027)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606860) (lf 94568603549726) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 1130517868967493702) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1153056756886061112) (lf 16980353229) (lf 16980353229))) (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168335525) (lf 7084360466799689891884) (lf 101716168335525) (lf 101716168335525)) (node (lf 1459221259950293061) (lf 891787498916200456) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 7449927719)) (node (node (lf 9731956871) (lf 109960827043856) (lf 9731956871) (lf 9731956871)) (node (lf 11745468585) (lf 117659824472116) (lf 11745468585) (lf 11745468585)) (node (lf 1044949476249731208) (lf 108861583835156) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007157)) (node (node (lf 47830836387863) (lf 1245208) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 137998105247756) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085524113) (lf 127556637229126) (lf 123709085524113) (lf 123709085524113)) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 7527136360068471586846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 1130533264412213352) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 1153049061109858372) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 83572547584016) (lf 11476770955) (lf 11476770955)) (node (lf 15637881001) (lf 109962706092076) (lf 15637881001) (lf 15637881001)) (node (lf 1468229558448218118) (lf 8707538819708075819020) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 57731139051561)) (node (node (lf 44531361882121) (lf 85772107743256) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 1490998) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 9003056024455457079316) (lf 130306155323589) (lf 130306155323589)) (lf 135805995245751)) (node (node (lf 118208171548823) (lf 6715389547731715719196) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 12349300792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 17181769832) (lf 135804653068487) (lf 135804653068487)) (lf 3162383))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049348) (lf 94569274638376) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362592311) (lf 90169080578056) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1044949469739286608) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720907) (lf 6641584550441164013584) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068316684945203691532) (lf 7379562416274619760686) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 882782498684698636) (lf 40136939708425) (lf 40136939708425)) (lf 1941613)) (node (node (lf 1543675923) (lf 7895981166252251250712) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 112163608428616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027415695) (lf 107763145932836) (lf 14027415695) (lf 14027415695)) (lf 7047159865)) (node (node (lf 13745439023113) (lf 9297969746852769595420) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 2097403) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 8707908128071660404772) (lf 6510288921) (lf 6510288921)) (lf 3473689))) (node (node (node (lf 7305658333200028598407) (lf 3162479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 7527136365566029725736) (lf 1384489) (lf 1384489)) (node (lf 864796144030826654) (lf 8707601867903835865096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906709733) (lf 1153056760107286632) (lf 15906709733) (lf 15906709733))) (node (node (lf 6346382602072256233604) (lf 95667175669776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049810447) (lf 100067638165556) (lf 61026049810447) (lf 61026049810447)) (node (lf 57730333745161) (lf 127552879132686) (lf 57730333745161) (lf 57730333745161)) (lf 1957999)) (node (node (lf 86321931657363) (lf 7896026202248525037592) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 1130480481410842632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 12348751928) (lf 1712209) (lf 1712209)) (lf 9335178535360133824700)) (node (node (lf 828746454143238280) (lf 1277980) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288604825) (lf 1130538757541249062) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 8560181064089500958776) (lf 1728715) (lf 1728715)) (lf 3211559)))) (node (node (node (node (lf 80273610948740) (lf 3350935) (lf 80273610948740) (lf 80273610948740)) (node (lf 990895282651873428) (lf 95668115193886) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 1130534361642156102) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 8707755023276515573828) (lf 794719) (lf 794719))) (node (node (lf 92919001391241) (lf 3473791) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766217) (lf 9297969755648862617644) (lf 11342766217) (lf 11342766217)) (node (lf 1459221259950268420) (lf 936823495189987336) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 16040927463)) (node (node (lf 96217938911371) (lf 117657408552976) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745435793) (lf 7527136373262611120182) (lf 11745435793) (lf 11745435793)) (node (lf 1925323) (lf 134150351650836) (lf 1925323) (lf 1925323)) (lf 139104664461493)) (node (node (lf 47830836371463) (lf 6346391615862070296604) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802505339063) (lf 1130494775464869902) (lf 135802505339063) (lf 135802505339063)) (node (lf 133055269986450) (lf 13959364688) (lf 133055269986450) (lf 133055269986450)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 109961766567966) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107741) (lf 1130534364192292972) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401323098192) (lf 936857580050448454) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7453250302387237781643) (lf 6641530507245635469328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 114358605185036) (lf 15503794375) (lf 15503794375)) (lf 128108541542600)) (node (node (lf 1225023080250851336) (lf 6420178589958019465240) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12148170899) (lf 138550679928886) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 107762206408726) (lf 130306155323533) (lf 130306155323533)) (lf 135805928128694)) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 16845946950) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 17181818990) (lf 999917328870719638) (lf 999917328870719638)) (lf 3457297))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 10847144907794660253702) (lf 7379481348182792060968) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4228309039) (lf 108860778528776) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 9003056057440805912656) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 6420241635954756255760) (lf 112710479093899) (lf 112710479093899)) (node (lf 11611234445) (lf 9298023799943902789678) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745223) (lf 1044912086343942156) (lf 57730333745223) (lf 57730333745223)) (lf 139104127639757)) (node (node (lf 14161191059) (lf 7527055291976643887128) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 138551887888456) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040730767) (lf 135250937036836) (lf 16040730767) (lf 16040730767)) (lf 2056435)) (node (node (lf 48929945346057) (lf 7896026204447548293148) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953443865) (lf 891802896575283236) (lf 35737953443865) (lf 35737953443865)) (node (lf 761939) (lf 1153022670817132582) (lf 761939) (lf 761939)) (lf 3359007))) (node (node (node (lf 40133315338247) (lf 3252619) (lf 40133315338247) (lf 40133315338247)) (node (lf 31338833174537) (lf 109962437656616) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047702584) (lf 8560036922513145774088) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443613413)) (node (node (lf 7527046286980976582788) (lf 98965710602256) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11142328850567594852366) (lf 7527136372163099492404) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035271) (lf 828740402667782158) (lf 128107132035271) (lf 128107132035271)) (lf 16040943791)) (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 1130494775062216712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750363153) (lf 135252279214136) (lf 53331750363153) (lf 53331750363153)) (lf 1720439936224313406)) (node (node (lf 101165338640520) (lf 138548935098396) (lf 101165338640520) (lf 101165338640520)) (node (lf 864792845495894168) (lf 138001058037816) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1663131) (lf 9076734934150581715000) (lf 1663131) (lf 1663131)) (lf 3391789)))) (node (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 98966650126366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056363) (lf 1130531063778312272) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 8560226106682844512324) (lf 778271) (lf 778271))) (node (node (lf 7379382255801213173892) (lf 6346364587667236257808) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 7896026213243641315372) (lf 128104447402121) (lf 128104447402121)) (node (lf 125358017413317) (lf 1062924286098604040) (lf 125358017413317) (lf 125358017413317)) (lf 16577847527)) (node (node (lf 10671480967) (lf 138548129792016) (lf 10671480967) (lf 10671480967)) (node (lf 12953428113) (lf 9298023804341949300790) (lf 12953428113) (lf 12953428113)) (node (lf 44535388872717) (lf 882786896731209748) (lf 44535388872717) (lf 44535388872717)) (lf 134706416615604)) (node (node (lf 84023517546408279848181778) (lf 86871887822876) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 100617327796375) (lf 10403086356) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 17181573200) (lf 48934106488855) (lf 48934106488855)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370608644) (lf 9298077834343338311710) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16980123837) (lf 1130538762775740532) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095056) (lf 1044943972181147718) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 135249326424076) (lf 15503909063) (lf 15503909063)) (lf 128108541313192)) (node (node (lf 114908697059469) (lf 86871619387416) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089971177462849682) (lf 112163071557696) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898132676) (lf 127553416003606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986913369)) (node (node (lf 118208171532423) (lf 7527055294175667142684) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 15570526312) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 6789149506826970382372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 7084360464600666636328) (lf 100616656707719) (lf 100616656707719)) (node (lf 516143) (lf 129751499767816) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1108013059601662040) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787525) (lf 7379472327789397770256) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611185293) (lf 117659421818926) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874309) (lf 1153003977508569102) (lf 57729796874309) (lf 57729796874309)) (lf 139104127590573)) (node (node (lf 1220629) (lf 6715425574329711493144) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 117661435084876) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966907023) (lf 114360350015526) (lf 14966907023) (lf 14966907023)) (lf 1711436585662906428)) (node (node (lf 48932092846101) (lf 9298023790048298139676) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719541) (lf 1130538757407031332) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1153049059096592422) (lf 1810643) (lf 1810643)) (lf 3490079))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 9298077839840896450600) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575609) (lf 1153022668803866632) (lf 12953575609) (lf 12953575609)) (lf 16443547813)) (node (node (lf 25840603750407) (lf 100065222246416) (lf 25840603750407) (lf 25840603750407)) (node (lf 12819226791) (lf 7527172400960118521908) (lf 12819226791) (lf 12819226791)) (node (lf 114912455598217) (lf 1107963581578280974) (lf 114912455598217) (lf 114912455598217)) (lf 7852679219)) (node (node (lf 810733705035423890) (lf 109961363914776) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34638441930791) (lf 137997836812296) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 13154058308) (lf 14027432137) (lf 14027432137)) (lf 141304157438144)) (node (node (lf 221203) (lf 7379454321087469649950) (lf 221203) (lf 221203)) (node (lf 516139) (lf 140754334187576) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1107986671322464312) (lf 8389402717) (lf 8389402717)) (lf 3375413))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3424567) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1286173) (lf 6715389548831227346974) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 1130534361507938372) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 9003074058645175894072) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920940896786378440712) (lf 95669054717996) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 17248559289) (lf 8707745983091911983112) (lf 17248559289) (lf 17248559289)) (lf 7047274567)) (node (node (lf 9731956875) (lf 105562780467216) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 9298077846437966217268) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 91269397528596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880275)) (node (node (lf 17044108140563) (lf 9298077831044803428376) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633159703) (lf 1130511268005314572) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206673) (lf 17181474884) (lf 15101206673) (lf 15101206673)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 999886538786652302) (lf 100066161770526) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575901) (lf 138005084799064) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 1098986069003272260) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 7526956208386795044880) (lf 1138699) (lf 1138699)) (node (lf 128105521160357) (lf 7896071249239915102252) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 1153055654153191432) (lf 1630279) (lf 1630279)) (lf 15503777959)) (node (node (lf 9346855575561) (lf 6715317487938654404632) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564794618000) (lf 112162400469046) (lf 105564794618000) (lf 105564794618000)) (node (lf 130305886871749) (lf 1044916484390453268) (lf 130305886871749) (lf 130305886871749)) (lf 7986667575)) (node (node (lf 118207768879251) (lf 92369446043676) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 1130534358286712852) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 2097240) (lf 135804116164807) (lf 135804116164807)) (lf 3195149))) (node (node (node (lf 1543577607) (lf 3490135) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682631073957) (lf 117658348077086) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16980091053) (lf 1152999579059339272) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1153049061244076102) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 86871082516496) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 100067235512366) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453701) (lf 747674509863337996) (lf 44535120453701) (lf 44535120453701)) (lf 15906726059)) (node (node (lf 14026940557) (lf 92369177608216) (lf 14026940557) (lf 14026940557)) (node (lf 64325255864341) (lf 138551351017536) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 140747555405846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852597337)) (node (node (lf 7896026202252887867526) (lf 98966515908636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 16510050422) (lf 3825655833) (lf 3825655833)) (node (lf 48934106505241) (lf 1153022670682914852) (lf 48934106505241) (lf 48934106505241)) (lf 3277079))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 1035923583082487942) (lf 100066832859176) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12819292335) (lf 6789140484234552836104) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 140753998102616) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 7379481334988652527632) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 108861181181966) (lf 57730333810761) (lf 57730333810761)) (lf 1067481769849749676)) (node (node (lf 10182836931263069331474) (lf 98966247473176) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702591025301) (lf 1835104) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978771065159822) (lf 107764488110136) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9445872513900345131196)) (node (node (lf 101715094462613) (lf 112160655638556) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703145) (lf 137999850078246) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827019) (lf 9076680890955053170744) (lf 1827019) (lf 1827019)) (lf 3309861)))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (node (lf 103914386137229) (lf 7895981169550786134046) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 138001997561926) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 7674737355146901635140) (lf 14832738461) (lf 14832738461))) (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 7527082324569524437036) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459208065542299652) (lf 8560181037701221892104) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 7986798663)) (node (node (lf 96217938927759) (lf 112159850332176) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953444525) (lf 9298122882434240004148) (lf 12953444525) (lf 12953444525)) (node (lf 1679563) (lf 114359142055956) (lf 1679563) (lf 1679563)) (lf 8389566579)) (node (node (lf 47832447000599) (lf 138548666662936) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 1130531059214909452) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229187940496) (lf 134153707094086) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260675))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 105563719991326) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 1130537662458789992) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 1153052359644790852) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624254603) (lf 9297843639466133225488) (lf 13624254603) (lf 13624254603)) (node (lf 15637749897) (lf 9298059827641410191404) (lf 15637749897) (lf 15637749897)) (node (lf 12027736550504451858438) (lf 90169349013516) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7047028777)) (node (node (lf 1224988445433233416) (lf 7895909108658213191704) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3691421747) (lf 138550679928886) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 1153049057888632852) (lf 114912724033677) (lf 114912724033677)) (lf 135805189939383)) (node (node (lf 100615582834823) (lf 7084324429206577840156) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 16845832248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 135255768875116) (lf 122609976533143) (lf 122609976533143)) (lf 3244303))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 94569274638376) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 91268592222216) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1098992666073038928) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 7379454313390888255504) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856059428) (lf 7527136368864564609070) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852103) (lf 8560172032700990390284) (lf 48933703852103) (lf 48933703852103)) (lf 68726792233005)) (node (node (lf 82814444134824463330082835) (lf 94568200896536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025196665124454420) (lf 112163608428616) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14966988999) (lf 114360215797796) (lf 14966988999) (lf 14966988999)) (lf 1693418338862825560)) (node (node (lf 31337759301653) (lf 7084369465202851627036) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638497305) (lf 1130494776941264932) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973286937) (lf 1153049058962374692) (lf 5973286937) (lf 5973286937)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 105564391079976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 9002749773083725561864) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1153055660864077932) (lf 16443580645) (lf 16443580645))) (node (node (lf 7526974222789667537028) (lf 9297942718657935556624) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61027123585063) (lf 100067638165556) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455614661) (lf 129751902421006) (lf 114912455614661) (lf 114912455614661)) (lf 7449960495)) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 1130484879457419272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 127555697705016) (lf 53331750395977) (lf 53331750395977)) (lf 210014640652350)) (node (node (lf 84122707067016) (lf 138548935098396) (lf 84122707067016) (lf 84122707067016)) (node (lf 864792845495992488) (lf 1130511270958104632) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056403) (lf 936849883469054008) (lf 2056403) (lf 2056403)) (lf 3309863)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 990895282651873420) (lf 95668115193886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 1130537660177088582) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 9002902928456405270596) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749927) (lf 7084369473998944649260) (lf 15637749927) (lf 15637749927)) (node (lf 125907840344261) (lf 8560226073697495678984) (lf 125907840344261) (lf 125907840344261)) (lf 16577798375)) (node (node (lf 10671480971) (lf 123154966773776) (lf 10671480971) (lf 10671480971)) (node (lf 12953444497) (lf 105565330604086) (lf 12953444497) (lf 12953444497)) (node (lf 1663115) (lf 135249863294996) (lf 1663115) (lf 1663115)) (lf 138554908754148)) (node (node (lf 47832447049751) (lf 6715326497336932417564) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 1130511268139532302) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 127557308317776) (lf 1761367) (lf 1761367)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418941878276) (lf 109961766567966) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12953559221) (lf 1130537662727225452) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 8560226107782356140102) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 7084252365015470014480) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 1409068) (lf 11745468587) (lf 11745468587)) (node (lf 13490512007) (lf 9395961868) (lf 13490512007) (lf 13490512007)) (lf 128108541542568)) (node (node (lf 1225023080250834952) (lf 7526983234382605828120) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16308936883) (lf 7527172407557188288576) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 108861718052886) (lf 130306960629957) (lf 130306960629957)) (lf 1112522164304265398)) (node (node (lf 118208171532435) (lf 9297933718055750565916) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 16846028880) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 135256305746036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490065))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 10847144912192706764806) (lf 7527055300772736909352) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4228309023) (lf 114358336749576) (lf 4228309023) (lf 4228309023)) (node (lf 133056612319460) (lf 9076843033735778336848) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112711552835723) (lf 6641602564839673528336) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218155) (lf 109962840309806) (lf 15906218155) (lf 15906218155)) (node (lf 48933166964745) (lf 1062926485121859596) (lf 48933166964745) (lf 48933166964745)) (lf 139104127639725)) (node (node (lf 12013723795) (lf 95667712540696) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 138551887888456) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040681671) (lf 17181212708) (lf 16040681671) (lf 16040681671)) (lf 2056427)) (node (node (lf 48932092846103) (lf 7527136358968959959068) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543145) (lf 1130512369127571492) (lf 4362543145) (lf 4362543145)) (node (lf 778315) (lf 1153029267886997542) (lf 778315) (lf 778315)) (lf 3408159))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 109962437656616) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926223028284) (lf 1153012773199069192) (lf 175926223028284) (lf 175926223028284)) (lf 15906676933)) (node (node (lf 1171471) (lf 98965710602256) (lf 1171471) (lf 1171471)) (node (lf 11745452199) (lf 105565196386356) (lf 11745452199) (lf 11745452199)) (node (lf 114912455614601) (lf 8560117990604973473806) (lf 114912455614601) (lf 114912455614601)) (lf 16040911023)) (node (node (lf 99516071190661) (lf 7896071238244798824472) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 1130504670667014152) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513262256791060552) (lf 17181376568) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 141304224555201)) (node (node (lf 101165338624136) (lf 6641584558137745408030) (lf 101165338624136) (lf 101165338624136)) (node (lf 864792845361676440) (lf 1130531062167699512) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 1044936275599753272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457325)))) (node (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 7896017198347805163550) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056347) (lf 1130537660848177232) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 9002947964452679057476) (lf 15101321431) (lf 15101321431))) (node (node (lf 7379454313395251101828) (lf 6420151563962208682000) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416524453) (lf 100067101294636) (lf 12416524453) (lf 12416524453)) (node (lf 112163609419908) (lf 140746615881736) (lf 112163609419908) (lf 112163609419908)) (lf 16040911047)) (node (node (lf 11745222791) (lf 5829873772398985314328) (lf 11745222791) (lf 11745222791)) (node (lf 12953395345) (lf 109963377180726) (lf 12953395345) (lf 12953395345)) (node (lf 59928820162573) (lf 8560172037099036901396) (lf 59928820162573) (lf 59928820162573)) (lf 138554908639412)) (node (node (lf 84023517546404981246148614) (lf 86871887822876) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418983) (lf 1130494775867523092) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 15570108504) (lf 65426915254295) (lf 65426915254295)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 95119098552453) (lf 117658348077086) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 140754334679156) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 1062958370959065158) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 42333143965709) (lf 6346391609265000529936) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772016811) (lf 7084360467899201519662) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 17181016076) (lf 14430036103) (lf 14430036103)) (lf 128108407095464)) (node (node (lf 9731956873) (lf 6641584554839210524696) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 135249997512726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913337)) (node (node (lf 118209782210711) (lf 95667980976156) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558569) (lf 16846225512) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 8560036937906308562980) (lf 53332287348809) (lf 53332287348809)) (lf 3195157))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 7527082322370501181480) (lf 100617059360903) (lf 100617059360903)) (node (lf 516127) (lf 134149546344456) (lf 516127) (lf 516127)) (node (lf 7047258149) (lf 140753058463832) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 94567664025616) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218149) (lf 123156980039726) (lf 15906218149) (lf 15906218149)) (node (lf 44535120437257) (lf 90169483231246) (lf 44535120437257) (lf 44535120437257)) (lf 130307497500845)) (node (node (lf 29139004465171) (lf 7084360455804573614104) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447573) (lf 138552156323916) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040648847) (lf 11140792358) (lf 16040648847) (lf 16040648847)) (lf 1711436585126035516)) (node (node (lf 48932092846089) (lf 109961632350236) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974313) (lf 140754334023716) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 7305793459875714990136) (lf 1810635) (lf 1810635)) (lf 3522847))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 1376296) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744825) (lf 7305793433487435923464) (lf 141300197744825) (lf 141300197744825)) (lf 15369543845)) (node (node (lf 9961376916589078724614) (lf 100065222246416) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11745419407) (lf 109963242962996) (lf 11745419407) (lf 11745419407)) (node (lf 128106595131529) (lf 140747018534926) (lf 128106595131529) (lf 128106595131529)) (lf 7986896947)) (node (node (lf 810731505810817156) (lf 109961363914776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 1130531058946473992) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206733) (lf 127556503011396) (lf 15101206733) (lf 15101206733)) (lf 141304157438144)) (node (node (lf 1286299) (lf 92369580261406) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 1130512371275055172) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 8707908139066776682552) (lf 6510321693) (lf 6510321693)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p29915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6622886171e2d3e5e1ed83d712bd3e5628785628e3f1c7c6888d6d039e34ea38fc71f1a12075c681471f83ba0744699471b8e3e193c38d46eb8026035475446e98dd619343744f938c02030478d86cf05a2221c3fbc8730fed3e463888b46816715a42b080b302453e3e36286f888131c0438c422b8812100c311822a9f1b045c00a4f8b872a0e442104f8988d211ac1354f8788ce0ea27c2c15103893e0e3258e938c9a1be26f9ce9305e9219e40a88669be337cc72a8e4d0e9637c27c0c023059608e26f9cdf31c9e1d246f74df38e9a1d1c6f94f7f82a205fa7bec0ab02453dee05580f08e731d4c3be47358e6a194c39c4eb984023ae42fb4f798d4a09aa7b9c5db1ee53dde3108f758c7a3dce2ef85608c8b181c25242298c5208a2321c6450bb6190a7b8c8991027100441188129edf0e2c449880790f2201a7b6c67b09493bd62358ef49ed71ccc39883a70b69085e0ff82169ed3188c31e4f67815603ba7b2c2b900293d0e0258f4290630e0412b47878f3e1e1c41884ac9ec71a4c2564e099c12398e3a487471bf93826704874d1cc53d860f583f69ebf015c2574f5d806612927adc33308413d6639f873d1bed3d5e01e817a9eab1a8432b4f5384ae3d463f5879e9e9f18842b14f4d80b23c827a5c8f50e22246a7a4c07f0fc71f8c7a3c87d0f413d163f588609e8712b403f8f41906221ec3cf4f3f8066128a79ec70b08413cee32b87550e0e17da79cc6950d6d3cde1e383d916253cd6770823c9e67113c23948778d5e29c23cbc79710ed3cc643d88309e5f016c04e475b885e1d6a792c7551e493cb635788d29e57197426e84909e53143c29f4f278c4218f2792c7030bed3c8e1a1865f004e08ea790c2b70162048a78fc15102f503d60d68627045903ce079800b01e93a862348ea09e2f3c5c3174f1d83f6115c0c5821e9a03113c6804f1b88661b3c3af4f198c623c5e23b8f1590aa215c40f4f0d840208a23b5c5a5108a1f62152c60d0ed5060e3a987690ed61c0433a865682fb05f40068182814b00c433e8365054a092a051c0a50012028a785c05b0145356e01e849e99f7164c2a985b48f171e843c4c0070f161e22292c0af0a4a03c267bc63119d31dcc673ce85109d1f2e43c87ca99b719c424e4075872e0a6c1344071808e01240258045008601c46738d371ab60bfc7888d8d00ea1a946c887431ad20a4c1cb826280eb3c446c68f1504d635a41d387431b2101ce32f823880e304b4023804500e234e42a98cda80e304b40248045008601c46748d5d05fe1a9c7888ef31e2a365c1d38cfb1ad501c6039807100ea012402280431e161a9c78a8cf70aa63c447868cec99ef1a9c78a82ff19ee3c36675874d19c533de35382ff19da13d414b8cf71e193c56149839704d133de67b82689e271a6c1344f118d360a5c133430781620c1c0914f0f86761082786c4f51caf1a642614df586660eaa680c42908ed33f667e8def1be21d046fa4cfd99f639343a28e5699f71d343a18e5099f305440e34cf599ea340467e874d19f133de0d9894499eb33dc67d874319e933de3a2874119ed3c2e2a98ce09e1312942be84a29e0f19dc29b84a48f7f21f43df486d90f621b22a7c5490a9e16a42fb4f058cfe00fc250482d909a20b2781c87d0fc51fa60a984208f2b1e543f440b5840a02d2780c2fd05ee108277fc52114e53bde05f80c11369212e438884a8fbf181c287857f0a7d1e763ef86310f3a21623eacef70fa93bf635282689df705440e14ef98b1218f273ec60b1cf93bde447884e9deb18a4100812104553b960ff8ee49de71a9c13547a990ea1ea2771c1ff1dc51f0643887c090d321d44344ef18e021c5a777c7530ed53bb643e88269dd71a9c1344ee98fa221423fac8830fe93b9e4408850908f215c42348458f2e211276dc1ff1db53b963078ee38876085a770c82d109a1f9a76fc60d0a892126413887d109139fe3078e7e9db7184476d4edd904e21f44314edb8892085a566c45308ba2b3276cc711085e1d7276bc6c50dc92236446888f0ff93b5634b86b49da7192c39946bf8d7e1d1c3a48d6c8d7f35bc3a58d9e8d7b1af432586be9da335cc6d1874d1b513b3e3e988889d9b1a743994ecb9d0a21fa75ec42d1d793b261d98ec7882a0c2a762c0e7042d3b0e39f873d1ad93b063a984470dc21db275fc73d0e76367a75ec6050e221d723ccc7990f6a04ca75dc8190fa3220c3e847b79d5a11ca3cdc79b0f6d3ae60ac82288fff220c3ff4eb781d2090c1734eb586663ac2759c429084e278a758c2b7087e1082757c1f90c0a082a756c88110313aae220817504293aa610b8213088205fa753c32f07153a961f281f49d4718143ae4ea1840206ac1144e9f855a0ca274ec67b09453a6e3f087eb90f61faa74cce8108f13a5e44c8e9588e620863ce882090b71e1c42d86489d271dcc44a87f990e61fe2748c15100293a3e100822a9d1b0904159488191062202745c8171d13223c3ea4e87912e1f7642b87dc9d0b223c4464e8388ee3a06446888f102d39fe0ff80eb1cfb111410b4e7b889e39e621381f908ee02f440f820d0fa71e6c3e94e7782661f4444187b288f7195432684490c2208543b681750e3908560ff821488f311ec1fc84789ceb07e42ff8427041539ce0fd861708a2087a31ac09903ed18ce31a85d30c65) (ReplayFast.packedGroup 6 0x425602f8e56a12719c42515091909a1592289c51301692f565ea8bd70bed3b262338ec8a11f18a4113508d8a3a124280fd01f0921422e33686b8a1133b748415087a106197401488631dda124a842c5170acd420e32e86b0a0f71a7c261506b8986192c2514fcb9f963f5a834c51d1e55419633b84a09ed705447b550558bca17b42b1504b819a005280dc6231d1d40463058212a00b3c9c31090709fb30c047e9c6a104cd3ebe3108f949f271f040034f6b838a071c2348f598c523a3a7a9c6a709853b4607d87889d8b3c9c31090649d530744802488f8d4a3daa441c29320a921f60248fae90f709d47a9487983fe3aa243ac69d209521ce3458fd290e3015c808485f88663e4a23dc75708f51afe35f8ed090af018c83d485580b241aa426c695205d210e3368fd8907b015c80d48398e763d62105c1f9041508860fd82209047183c762420d83f20832104c1f90411087e0fd821e843b07ec10e481589c241a23dcc8230f71053e42b814e9023215c42a4793902a1e4a3d2c8150f491e464268790901f213441c47c9909a1f223d5c84d0f552036439883c8fe721cc3f947b590e61ed2400c87910011e3e441878e9007223c401433190e20cc2405c87510851e9e43e87a68f0b21ec3c2464990be1922200c81108011fee40684008f77203c200478f90161002198c7fb0661053e3dd814e800f1e3c003478d8f1a001a3c2c785000d1e463c880068f271e4c0034fc18ec219d47e04ffb80a23fea7b4c60b1ed13f5e02b8fd69fe7135c7f94f818cca3e027b1c0571ec503d610080f4854b1d4c1524f2384fa3c8a183c063060d39f60ff8e7c82b7080c0ad421183fe0842109c1ff042508660ff82188d971d5c36547698ea61da23b3c7530ecd1d963a98764844f0804113422d840208b2112c20104491db63a9876c9d4710d475143a780ce0e9a818c6a3206101d603380749e23018c7884ef380d63bca760c60d1d81420629784a0a0ff105420783aa9e170a5409f8f0aa0fb068c00a507b852a04fc04f50798286026a83bc103002941d60f482ab1e1540de14c9036a0e7017414a82ff04cd41c62ef8566a0df19ec2dd506d82ba07c2835c2ab027e026a829c4e120a541a60149052a0cf176c832c5df0ac53ff633b8ffc9d6b119c75a5063867e05fa3f8c8150fe1411e13b9046a0c317742d950158bba405282fc38d08413d1628785429dfb3d143584cf78c2a33da1d3c3a71df93f0e7e186b0a0bb1e24419505b8bda16f282cc6a504c9415e2878560a0ab09a4133838d1e011bae30786eaa0a719742495051852640da827cebb08e141360ac8594a0973f1c398436180d61a9c1498eeb04ce0e3478083610ec61c6a824c2f104a9411e34490029ff31b1c7fc504588861082821c293072e0fd27e9cffb05e23f4a3c3c6870f0d410603383a71ef13f8633a8fe0a07f1a1c256503d8036076c040503b8232005281cc59d095d40de1cb8eea90cf1e9443386b0a06b209c040502d829a07440cf4f3f83d640b22d6c5ad1e7d40ce2ae85f6a06301a42d884c290bb1bcc324886f10fa2172817c2af0d7115a615786bc8acb15942f385688f5b21ec3d6502d805e0282815c039094540a605381009013223c40484009fcb1a647f250278e021cc2812d00d1ff5408e80e807ca023167480850218cda020a80fc647095940763d28815107612aa808c2750d26404480dc37f1fad4066017809ca02f0794050500180ae400280ac5db0b65404e3378f38a0233f2c257500f895a403608087af1069402e33790098d2e1ada803c5ed0bce16ca7f5c69b053a13fc7f5500580520534249819f104a1f0e43d87c2a0070dfc12b4ffd80723ff21afc2e90de50d4e1af8353084140063478fcb01093f460258fd101013ffe2878566872b1b0c369439187220e54170422984523df2788c2ff1e213f2e7e588389ffb14ec2504fe58ce23f9279fc5a70bed1f1e3e388711e7d3fee34584ac9ff30be416b8ff781620b027fac1b303e93fce025868e9fe31c1421043a5873e0e942104fef90fa21743244fed8d3213c47f5c6710d753fa61b3871c9fcf3f4403e483180920216348883081071b143734001810600040424fe589e21ad27f1c01f092533e60f38cf89f7f3efc3714fe18e021d8438b45af8b5e17da7a3c7d10fad209e7a388269fbf007c7de4fdd8d220e1c12b4fdb8d363f6614b86b69faf1a4c12b40758d3601d27a9c1d306fe3d4c0414fd586f2165c39b4fd390723f2c12a4fd18f4a205441d8f628d1f1a3c2cd84ae9f9f0c0478842e185c20b542104fcd9dda20ca7e5c84d0fdd3f2634e8ecd1f8f195437c4fc585c614ec0784fc39e6221827e0c6e51f7f195438b4fbd8cce124a79fc837095516ee2798f3e8b7316e42f285ba9f771c0433d86569f7302043d1c84d0f453ede35183b180be130a1d7c3af081a0ec27dac02d02723dea3d7c8750f5d3ece006800903853ec600481c49f5f09d412a8f5101013eb643887c686ef161c793437386ee10141b94fab83f6185422f87711d0e087a7d4c625096616ca7d3c61f0c793bae0358eea9f4b18843204afb9f462bec2198a8c9f4710a4211842515293e867d08d0903b635b27d0c1d903be34427cfcf9f1f42354c13d8d6e9f4309fc1408d4a9f3f316c628827d18993e766dc8d57069234627cdc0370489)) (q (ReplayFast.packedGroup 6 0x84a90fc8030ff947ee30491faa43b17f476c521b8e222d5290cc2b510bd485e2c9815aa42b12fc7ca5213805e027a908c43d0eee4602907c43707d21222906c06304c5482e06382d0a41340c47a983aaa40f117c30e8772a40b05dc00a52038a2e02d2900c175042147fe33c8248a37b05748de51fd8eee1da477787c38cea1f0c37351fb8eee3bba7e3c6531f8d3dc6392832f1ee21dc28fcc39700ce3bea8fbc709217946d63048777236947d621b8488a3e719e412351f18d3a1be28f7c67d0cf21db28f6c0e11dc947ae2248eee9e37180478d51e98a1e14f2260c4c10ac9476e28b91daa3cf097c7c348858c3222128f2c723108f114c3b845a5908e16928f1ce8523c318548c851df888a037c108816d02e6463c2ef8087002a3d9409f80b4a3bb036c0678014a3b7041c05a51d986660dc28ebc67709451ede3db875ca3ab1c840c283aea3a718748c851d188e6473e756875ea39b18243b451cb8c1639f410a803501a605b400a4801885e20028e4c60b0429471e7f78832910b1c8c3b84801869a2004442875ca38b0fb404481f4a3873b6c30882e31ddd47060ba8370a37f037c76d51bd8e1a0dc28ddc0df042146e6197872504a20e244038893232146de2c38642a36b161c7d251b38c3e18fa8d8c4bf036216e28d7c6210c7d46b644488110c5946ae1b3871aa353188c75051a78b8218ca8d2c45f0ee2468e7438220a3433c9438e519f82c2082a8cec8912337220476c51998d9e27d28cbcecb0eb9465630590a8a3271cac3b8519188b21c943b84847908e225a406c67d048d148e443880d0a45463e06f8216a31b00f4832518b807609128c4c1850e420eb266cccc919ae1d2c66c51878ce6091a8c2c60b1dc5460e3058216a30311841f18488a2ff1ed43ed517d8092135c34980811e8212ba8bdc1e51f0945e6339917780620922050d09509f206cc050509589f242528bac02b226e3b847de4e9180c23a428b9c71d0e2e41161999044a17b054c19e430980c60c2217ac65f003a1e843cf8f030fd601cc11d90bd08560ad417a47bb8c4e3c32038c08100e2000217ac689009242f412b832f08aa0bd43fc87baa2e3007c0ef9035a06a3ef28b7c6730d6d414e00d903d104e414a8b6c1251e853f4e0318fd2a2d719cc79c4ed1806a412c0c047c38caa1c72129c01b09c6124a0ccc79f0f861fac3d0837f029a094c7688198a2d312042105167868608da8b2c7e3047544fe01d913ea19319ac86451638c4e3a3a8b0c0090495457e382833ca1db19fc01f90eca2bb00ec33e836b049514e629c915b8072127a8acc67f007e12928abc81908e9455600f8080a2a71954326871ca2a30a7c1b2824aa29f0064342812d10cf219c03f514d8cfe00fc25150cd807243328a3c487228d452e17890bca293077c000514785260caa7e1c6851f85420633884fb2101451601f90eea28700f474e5081807242028a0c4f1094543be14890eea0671564819513f854e19cc89ec363049544de1a29136a27719bc35a51398cd61242892c68d0032049c89251378cd208ea846c66b211944d627d86b88a231444365513386660eb2898c4c50d7944be0a88f0ca25b1a3412a512ba1621e7a894c06b1105449e346804902564496178807f1ea20952891c1470655448603390eea23f4474441864b049609241a882d31e0210841c98262a23b0b6c1ae8244a2371a9c133511985a6108274fc30308fa3a7a88bc019024e44560228ffb1e8201f2889c05d014125061bf89409dbb124476e86b0a22300a41a1823aa007014c801510f8cfa092a886c33308ce0eb2885c5db0b6d44263258248a20f19cc27c86bb8d321aea882c1a702b5440e02d81e901414406154803100ba43ba87fc673049143f633885baa1f7179431e50f9905e1e5411d50f7846e43d685887e08b5f16a42d750f38d2a1ad2878c66b04723b8424950ef8d3619cc876c26904ce092c75a8248a1d719fc12550e9806613f404f50e78cfe0922872d09b0ac9438e019849ea1c30b7412450df80b607a404d505da0ba20fa86ec03104891e4e3c9883b0961436e3128ffea1b33c0c1de823aa1af017414a809aa1ab017c27c809ea1a718a478650d1806613fc04f50cf82ea11043078214a19b14bc24f50cb8056197c35888631dda3c0c24882390a320b0c7da50c98056418c11d50bd8d1209e412a50898f421e7c78187eb047608e412a825708560d0415a84550f1e20141c550398c561e022a3c04904f240f22a0c5410bbe151a247c029091d0c2618486a104d5407e0a890771f093f4e1848fd2908342248344199829a073c0cc483f80aa40e216cc2d90d8e42f22bdc0250a3a15ec420883f1dda3cc480f50c786660db2862c6a504cd430e15f8656a18317ac2fa85629f9b3f347fd50bf8ca21b8a85ec0ad058142ee2e685c113213d662328f58a1731a5485b4f2b8a363caa84cd0990af542de33686b6a16b121c19450b38fa239d21c7c38f038d411e0299046a0f300b483c4fc39f8612b2858cf311ec542be7b18f3110c2420a834c02520d11e363c68100a15b19c425050ab80ba0a5404f50a988760852853c465044942962348224a14702bc07750a1866a056a84fc29d00ba027a3c6c7af0f1942762f3863ca1370a5402e8fd8a133202c41450978c46089a3c4c0a90f1141ae019805f20d5) (ReplayFast.packedGroup 6 0x11da9a5c1ab22bd4d2633e8716a68f3a2c1105345882a101c1b74115822a00529a1c16f00294d067868eb9038d4cfe1b78371267b00ec124533b866a005299cc17100291e6e3cd881ea66f17b42b04ce1857a0c2a66fcce119be09cc6765333842a4ccc10b50c3a186108299ac03721fd4cce01a80f0a6633aec23c532f866e1082996c0f904411cde327864b0e6d0dd619b8374a6574c541ba47e590d21f9288cc43f06a24462994c60f1b3a14d410b532780ba098a992c35108414c8e1ec8d76a6430aec288531f8c36088242fc57d1e890ff62148f1b10be222c1fe931d904211da98dc4690841438601b90e0a63320845c653178c0a490a98ac41505cd4c4e17382b706514c462208214a61f18942b35269818249a20ccc053033115ee263857aa23f0a3488f52cb804e4b2a94dc6892535474621491d0a5030124940527f89ae49fa93ec02324f9414e2709052a2531a9c894502580a240927e1c4d11f8544861489120908313744205125809e449243dc04910f51bae00586eaa4a319ec92844ad809612b28e0c4412381470e22391c2a33f10b48cf4071803201c22a3c4ed0a8d459e0139166a26b19c489a514b8092452a846c023211943c601590f09f8b00a4249438f82ae0e3a0fec0391f89053e0fe814ea4eb10c493a52ff8c3a4bfa8c9c45923254be631092f8a5df188497752dd886a4b7296dc60725b54b2602f92c8a27300ac89c4f8f8d3a3e3a958c297256149de33e92769fbf138c7ef52f780523ef28fcc1e723f145ee02d917aa31f11148c7511d853e4472704c465203537ee704873b0e861d046fd482383fe208a8afc62925ed0d6e1ad915ea58f19ec96350e7807e439a8fdc43d23f548ee308923aa2f30aa48bc4f5380d63d4a986c75303fe11243b686db0daa17dc2c88656a613117c7448e8526114c2e232925ea613187497f821f0e4206142db52758c0649d2983c60308ea3aec93a53058bfe10b42e6862f1dd249ca981c21724e203c2980c88b1042340297fc45f0ee146f621a86050fa2220410591bd1d454bf612d8f86a32718648c952fb8c32114c391922317194be6287857f0acd494624e860f24a10e0e30e8e891d0a087c1c18770a5a3180c96852f788d6048411645a78d46169c26152f58c2a18ba8e5c44523954bce06f9200a5e3184c2ff862e971b0f6423c4b8b971a2e2c2fb50a5837e4292977c6070afe18ea3b5c76b043d4bb60548f9380423e4a975c61b031a087a974c11102954b9e31492e582223a3a971c62f25c3339c3b852df835611a41d452dd8c0a083296dc50f0afe150a96cc67305cd4b3e9678566a5af00f48eb52d58c1e085a152c6e105494b4e3ce8220a5a302fc10652cf9efa01942b052cd8bf618c229bc031054247fa293c5270a6e17da7c4cf891e194b2e1a48168a2bf054c8af52c989ee4a8a864cf0321914b1e01e84a4a58b00ac33584929f7f19d47df4efd9dfa0952961c57d1f29402615690089dc319ac77050f98cd600ac87c4ee180563b82439c05710e543e67de834921f14b06015866b04714a0e14882e49dc3124477082389f7313ec94147e7a22207647dc87e6a22319ac888453b8cee00e429d84a4a57f197424842e5806e0b9295ec7612577121c3bd52b9807647fa95bc03f23fd4abe03192ae975b2eb41408bbca56b19dc24e52b3836607c2958c69b21154abe102820105fe048a956c1e501350b9633c82e50491210e34d88428d7719b435d51ff85be47fa955c8272079454633e9150a553209417487eb04a94a9e33982a30d714a96426856a91e7235c06388f2895b133425652a3828a00b404f4f498cd600ac7a48238a54317d42f582050402048c182856080030a040e98000a53f09c403f529d8c3a088294dc65904f21ac294cc605086a1d7a94bce8b08e9446e035911aa29f13ac32f827f229d4a5630e91d31d0e3c727c9cf9302d121c626b8870a52707542ce917ca5231a6c35b51a58c3a4692947c69b05361ada946c205040216140915237807648da942c67725094a2e33b928aa01f0144807528b8a5a020a257c04b095d4a2610181ff007605ea943c36b03013d563628f54a50719dc94152858a5a1272941c52d094149fe025827b24fd4a0613a927f83be020293ecf810fce1e8c038524b8c2e492a93dc69b04cd49e62288474a1db1a9c03590eca4ef0d941235275818e08328e8c5fd23a11b263ab86c90bed49ce2ff919ea4e33b6c01a9226a4df06dc0de8014a46f0dac91b526d8e261c5432b526b8c2a4784673862ea4d301dc09b526788d2189c0df8f0ca4cb194c325871ca4c711a40d58224a4c3189c0d68226a4bf189c0d68f0ca4bb11a40dd8224a4b717fc92152598bfe490c92bcee90c5d49562ff92431dd218c2929c63302661ee63dc8858a4a319ec8a184a3249f039c10c524d8bda179c2db524b844249263ea862ea48f3a14744845f240e088437680f70ad5416e312905b0ad5491639081851f55490e21880bd041949062328780a47f143c2a2523d9c3a325c2668e36a47711243b451eb8c2247aa913c611244d48e62c08f28a46f19f4126522b8c2248aa91ac625097e15aa900c441240148ce12d83aea4630f341e08aeaa45f06c40fa522d8c163aaa915c175244d48a60708edaa44f112410a522588923b6c29a82a4a4473a043b8522181c2))) (q (q (ReplayFast.packedGroup 6 0x525e0b9821087430e84a4b549f8062026aa4ec0130022048aa4dd0b90a8152661378d4ea92f055ca4ac7090679524e1de8e0aa917183c0b9948aa8ab0694a2a54919d2e464a8fac3e723e9523e0d8805903e946e61dc845d2371434e23290d2a65b1174996548d845e355aa45c0e7042517660df915e833b3a140ce85d923214fde7c693f700293cee3518f3aa9131c44a43c71b1b71521615a842b0f1d502e22f940b110951163129445261d501e005801302fd4dc6913927102fd4bf6233825b08be187497e937107551f6e76b86c528d10bce3eb87db0f1e1fe4196940705e5520e314860f1046143c75c9388854b111c1525481888e1082a3fc5551e8951f633d871ca8f719e4371533981ae0b9a1ddc3ff065a4ce4179438b87760e2a385c70b0b260cf2a3cc3b708e141c62ed9070a853114ca14547789ee0272a38d4710ee551d600980ee911b22341a542eb8846519a0d0c42708ed067619782ea800b0684002819ca8e712cc2855379884e4de2a38c43511222264a37c3471d2951b63918dbaa8d700b407754698c961be2751c33907590bae39282ea8c0b1814751546788a6515aa32c81728c73a14442487d89ae1a4c43e54618e021ccaa2fc6990cad517631484031d1d516e38092650e65516612d8ec8a8af0f3423a4347886a0d1aa2ac33925f9514e22c872b1ede464aa24c67304953abe17b907e9d47512475e43478fa2220475783471d4551463258718a89f18148ce91d2a89b1f4410550eb807e43aaa25c66f0e31512644487d3233d511e006801101354fce9f98d6e96631c945985409a812205a167c425059d51162b594438966163aa20d22308f150fe004817aa67f110c99f876ca84b3c7ca12543d86e200ec1b7543b801e002407854398e6a3832a1bc60d0a1e217c2518edea6ef09049bb54358c3a117c10f438388be0e0aa19c02d21554a7622f929ca8635094018836c96a346243e7498b9316173c5a853a588c64e92a17c27718ed50b615e80d50a2511c62268470a85712cc9c9c625272550a674b8772a84f0af4901542586da504412446e58cf21b92a11c6f50dee195aa10c6ed240d507e0dd81b500290e1622c861d25fe0e1410f532f8eaa4cbaa0ecc5b189e09cc626524f8c1e1104927541b8e023b4c38b541987d60c82a0bc5930bed4e263149388a82b109423b54138c4a4f1a99cc24f07511bae22081ff0c1e433c41186eb26724c428c4c61d08be3a247429188a8230db433e8370a81f1c842de538b8c524e2aa06c44102f20dcc01b8210a6370ccc98d533f86de19e499f517fa3821034907412fa2fe04baa05c8970fba4baaa04ce8525fd501e12783aaa80b1f4440c880388a611da175c4551d0a200c1758808a807016404d54018a3644e29ffc4651d1d4ff63518732a6b318a47504c758fa6225a3c5c78b010131ce9ac931698cb31cc632827d18e94eb69d68c511ab209e46b753fb8b1e36723b5c61b0ed54fe63c08eeea7ef06a484753f58ada140a9f9c2731ab14fc674291d2a7df06bc8f353ed88ca12229f5c6a10df14d969b286f8a7d3003c13153718e4206149b853a98d2e4ea439953e7817e08229f2c5e727c7034c05a53e1886a4b429efcf8d211d4f7639191a4a7b710d4757536f88be18749b79206a7b335941c08d7696631c8c59853d78996322a9eac33307514f4e31493d19e1a018474753cf887e05e40728210a79b026c9e5802f042108a6100822904494f2e016809aa7933e3411253c78a1e15aa9e2c05b03854f0e25993c18c4a15829c8c02d0139311607c8c44a66f4e4463b4bfd8c4a4cda5efcbfd186609f45ef4bad975a2dc29dfc6a500c6099a9dec89123254ede02c93b701354eee34b8732a773016404f93b78016048a9dacfb300b6026a9d9c5950bed4ec630d845f2326065c9b753afa75e09ec13a8d48a75f313c1378c4ca75b4eb413b827518b54eb66b08281189d4eae22e8884a753193c35b43db80ee0f6c62853a7866a10829d2c77909114e6e128939aa73f0ccc96fc1ab273e4b7a9d1cdd518ee09ec6e0537f8c523c349bf8e8ea74309f46a4539f875a1a94133806304491dd63908774a73b0174134539b878a35629ccc02f06e53a1e7439206a63b4c7444553978012098a9cac60f1e894e4e82a85b4a0b34164779826300ce16e29c8cc7104e6328a9c7c1c7066a05441b6538d88521d7239cc73917994e2e206833527133e34747538785ba4df29c2c7811aed0bae175876ea70718947a95315887e4c541b6538187c24aca9bfc1a31f194df6287854510be4532260c6f7002a40ec2605337a66e16d29bdc4b30a094de69a692d0a6ef05dc1b65375884e4b429b9c05900c207ba0b5c4b30ac9059e0d884bb0b71000e0b5800302cd4dc697f936f9d0e087a8c4d2ff2312087a9b6c5dd0bda15129b5c3d708f14da60d6915ea6cf17e475553658eae0aec210532d8c3a4cb23cdc79b02694d8e1c18e94a6c3205c23b507d835241f29afc059013d1e663cc87da9f1b04747c6438983ee07c402d809e85d70ffc1758388a6bb116c110503b823e40ea08dc605086a4d641054115823604529adc24302ee0dca927c179249d0f0e1e1935aa63f03e422d931ea6b709446ac53599d9e3a8a9abcef106dd4d567be80091ef54d4e0338266a6a31c5c1b8534f82e205e400a534d9d76) (ReplayFast.packedGroup 6 0x2dfe14f8b7eab6b30243a38c029fc719742728fe2a94b1d543a98365294948c63aa87310e66165c1bc8fca96ff56d41518bbe962713145bf4af3a4622c4c1de8af29f973f2c7af545f8eae1d54a2f55b9806e0b74adbc13b1ef556d65d787550ea61d343a49349184d56ce3ab85f3083e17a42f08c0b1e762ffaad8c7550ea61c5a943c03f250d56be3728c12ab5b0064096807eab57148424846e58eae1d4c16f86e4ab5313148a6515589ca45525bfd14d16fd2b263918ac8ab4f56945be8c0f099a300aad2d5a516f2135c5ff55a58992138c5bd53bb8eaa4eeaad1d5a31806137460d55a389c2139c60055a18cfe16eaacfcc210e862fcaaced59d09961354601559d981e13845ff559b8eae1d5433f865696ff304460284cd16fd196e32e865b181155be21e956e851f0174018828f013d244648e86cf1221566621d8210ab2f19cc15182df048d1b4e36182cb0da556561b18f9a9dfb1a2477e4d49a83a09fc13c8d48aad3114c2fe9568ab27114430b8f18ab230f04238558f8c4611947865589803e198c24944958cd6125280bc05b005e405aac3d5872b12324aac6c41708220ea2ac5d58b2b1a390c2698e52ab1b135c2748e3aab17327c64c84cf19254e8e9d1827504de31c2abed57d1c76386426d8e42ab1338642718e42ab0f561c64f84cd1c51561e26484d7191155f6abe8e29098e394aabec4a7099e55f2ac2c0590139560e1519334a53f007494f558185ba439a99ac2dd266955fe2cb8f5ea05f14048174f5f8d263d7a154c2a905c955f671084c91c7555ee6a58d5904e23142abcc02b0479488e9a68e748c33114c30c92232a115346a688846aaef2adc3678b58a96753ec486856f12214b86a5992129e6b185497044959e6a1252a1fc011287d55d653b894700f2234aab9c5cd0c6555c60c584571b7d55be3bb8768aadb3d1c10f556b8b063c9aab4c42925ea4b8c4288859110220849c6d38d0e7e11d2ab3c4751e2a18ca288c6d50a215596a9291a6aac7117c44254578846515aab0c6130b8218baaafc42d04155576031927aaab711749715559848a091c004864b04d14f9e30193e6a2ff0fa48bf527f803a49faa2ac3e528a950ce0a19432aaaf10ec9f6528f8cde4a3a939c42d24e5509e08c9426a113009c84442f584f20bd2986c611261947f630491fca48f18749234f7188b23dc282ec05520b9407e030901ea41301a490455559672172c4ba555388b22b12827c427209d33a630a8ce90c5d320e64184dd193552f62e694bcaaa310cc3ae4013802605eaaa7c4310419553663a8e749447464c511554ba4d62a5aaa4d275152d413e827820ca20b05bc88255479d0a4eaaaa2c0f929853b3e7678f1aaa871144975554180ce3e129aec0f926b911b62368420aa7f17a42f98566aa7b18942da553ba58e4d12a5dc5e5297554e603484c28fab1f5431855378d4e195aa9aca9727622a9aa99d43b042d0e9e1d385b2a6574cac24f5531884e3c62a97c64b098554b6221876ca9a3534444b52e1a5c218c2a95c615108d54a630a8453084a3c62a93c61508a63c62a92cf1508f1548e009800d01e154862908cb4aa3f05540bd551d8c221db2a8dc45319ed15862f485f30ac1281e9358a06aa33139470d531b84024c6aa8bd14d05ba1502a8ad4fb29f9544e213820caa231f4440c950f88a611d2a86c5fb1679542e2fd8ad8aa1310a440151058b264412a83c425100554162fd890eaa0706cc9ea55019e0a12746ad867b06e54c0e3088edb01564c0aa7fc66f0ce60dbaa7ec6150c6153ee2b98575169953e62fe8b469a8b1c9c6a254f78bfe17ec4f2532b807e4caa51fc5c1147d53d62fd926aa60f10c498354f3888649b43b652e38c2a4b8a9d9c5ff11750cd619a8419066e4ecaa78d0410b6553be22d8dbe9f131a948208f88a9db02fc4ca54eb8c2e1e7410e40dd81ba0052a74c67922ed441619a9104a9cf09e4a6e54e5884e3e62a71c5fd0bfe17ec4f449138bfa17ec48953f3a7e6352aa70c00b0012048a59bc573166d4d0e2fe85ff13dd4c962e489dea49300d49a149fb9c6a393426c8c9493f327ec1eb83c113f126de2138425085226da75dc44f1d753106094812b1881374e02f8031013d1f563ea821e9b7f185c924821e9b7b030405e899a98f300c49af4c6b86ba4c92633c6130c5d31966358c7918ce09cc13f8c6498f331ac140827718c9319e63382791b7931ae6358c7904de09ec6324c799ba609c463c4c6b9b8636fc13a8c6aa9bf05dc0b78f8ca9bb17342e48944a65710fc01c803d2655536e2e08b42a9b3130c3298594a9af06b42da54d580c2018c9ea49af817e26baa69c5fd27192d062fe85fb168153464088630a99f172448554cd8ca6192c38b54cb8b9a24e298ec429263a4e3296ac0e125a9532630b845125a5531e2e68974a98b4a5c11054c388b6492a4fdc9fb078a288aa60c5c9167152fe2fe85fb16b552f62e0894ca97717b42b554b986e21c049a85411884a10a4471479b8f3611e29a8d41126a152de1e388faa96b044493054b3802200240c054b18222498a75dd2751d76505274bc4531d2e2212a57c46925cd487e90f834c9d273ce434a8e92a5cb18a423292e4a95b0cbca4254ab835e097c1d754a99f36462c10854a7873e3c02a52c67d0e311f9e00f87e6a9470c1c1d254a181ca)) (q (ReplayFast.packedGroup 6 0x2c4a245c5cd2ad1107e3728bab2b7e107c1af848b0a8a30145f4801f0cc6146c0248491105220bc40587a50a7a01fc13a8bf70ea615e43158c33090e1dfa29ecbab2b7e107c1af856d0a7a04ac0968b992b722e3a2a2c6e5083e0d7c2b6853d09162dfc3ab86590a8a2f8c13c929b0cfa218417487eb0d06147c5c390e12b72192c5cb914b0df2301a341cbab2b7e107c037835f0ada14f42458b7f0a1a29ca2a2c35f0dca2eac20f848b1e563bb4431929b2b75107e20f85452b7e2dec8bc82c317fe19cc1af856d0a7a122c5bf8ba521c2304c5c486630a36196c41488690eae1d541ca8c150d2a195a20fc545176a1a0c5b7835f0ada14f49a4841f0e8e2e9461b441f8eae17cc20f85e90bc2308c61386790e763cec6144b6f8d060d7c2b6853d174a30b2341c68317652c4e7ec82ff2a7d1a0e1af851b06be15b429e8b5886bf0d7c372854509162dfc5898bff1822198c3398b6f227e52945d18c1725ee209435b86830d2a1a5c60a8c190d861bec42d4b6f8a8a2fc46078b6f0d2e1d1460c4b6f8ce61d5c3aa865696270d7cae0488f8ea64aea1afc35f1626223a5b6c05b25592c4e5d58551178519f613c80491df90d7e4478b6d1756303434286e516de0d7c7768b790dca19642a2848b170a0a04358886110ca1fac3d18b13181219f4a9b95b310622f8a589c6590916007c32d92bf1716309c33e8b129717122c00f92bf0a320a040ef8815250245540228b8b172656e45cd4b8b96fe19f48ae8bb6970b2dfc5f78bf517f220548ae8ba096f3223c3728bab16da30345b7835f1dda1d245f78fdf17e90d7e34286c30cb2122c5bf886310de1ac494d828106be2f825b7cb770e924d245c04b6d9756303434286e50d8619642458b7f184a218c4308eed0fd621b4a528b8b170a2de45c0865b25ee2db45ca8b6e97172dfc1afc35f22352e16a528eed0dca19642458b7f1716452c5f18beb0cb64bdc5c28b9f172b0b74aca4b8b8d0a2e5413c804904ae0de477686e509162e2c9fe958918153096a5286e509162e2c6128747185230d45f3929b16f930965c08c3d253630d45f54b8b8e822e2a606c545181a303c612874d17e130962a280a50e8e305a606cb7f17212e562a98b94976f54dc5cf4bab8a8a2ed2372c5452b5e56fc5d586e518592eae3728c230e8e4d2461b4b9189ee570a447c545181a56fc60e888f0a8a3034adf8c1d0eae17cc20f85e90bc219f479d94a52b3d223e60f8747183515164478b7f175645ac5d98c250a3614742a2853d094e17cc2f48ba5176e2e42612c5450a7a129c2458503169d2ede01b82dd2b6e158a2bdc051025215ea5d5c4a70a8a15825d4c051207d2e963ab875328f5223e2a28bb68cb70094ad5458d8d2e48c22a2d349184a56d45dd8c250cb61514253848b16fe223c53a8509006230ac3a386870ea62ea440a88251e6230fc3bc883f0b1a437c5d5488f9fde309232dc545111e2eec253865b0a12122c3a99349185e486c3a5873d15fe2fdc61883631749223e32d8bbb094e1d542f485ef0e8e1d049a48b81187a09e44478bea8cb74d242a28bbf177600c42458b7f0d0e196c63c8c091fe620fc5d58c3b1fdf31e47f78bba9fe7122c4198eed1f8a2ea46158fef8e9a2fe2615cb7f029230aa63cc747177530ee0a490de9873012c00d81d901012c4e5bf85f30bd217842f786e5162530d63aa86a507321cca5d2cc05174a4bdc4128f31186a1a947b18be8986b1d5439887330b2e0e647af8be8985700c41b181eb288e05fa589cc2321c22c4a612c545177d2e2e39d8b8a98071d5c18093ea974f00ec89e4b8ba94a309a2a2c67316fe1b9435b86972b62151461b8c230e7a36ba2a2c6732b6215143728b7f1e721adc34b8b8b0d061b0c5d38c091806302c3308ff30df6471a5d3c6c30ce62dfc35b86970d064a443a98663174e309c6148c2b17ce1bec3bd8fef090e1fb44188bf4974f19cc5bf86b70d2e1a0c9488c25187a2fac5d38ff3227e20ec5fc87f1106309d44184c259fbe30064128f3109592e9e2f484a70bde16cc0378753187a30fc5d4859b0ef6076c4c4848703ed2e2e2458b7f180e309461a8c3b003e198c7f988331dda3ef47e28c3922ba2e9a589c521171515162a28673094e2dfc2f985e90a024a940a48c790ad515163398b7f0a8a2e0435b869716fa1cf45c145458ce656c2245c4c5091630042a28f052b4d1516262914d0a8a2c4a952c6950d7115165bf85f30bc21b9499a85448a7b2dfc2f985e10a7e0b9429e4b13a54a30042458b12ab3b1d4c3bc55818292028a600cc01254b122c262914d2b3930065df8c0100b2122c26285f30bd219cc9524c0196fe00c4262809f091613142f985e10a6e05240a185431e0a3004ac08c0f098e306aac0c4db09923032600cbff1802133c601448b898a2dfc2f985e1091656a4ae28dd32b0214dc0a481430a863c14ad15581ab7e568460252b796fe17cc2f092b72b02150aad4d5c92b7e122cad48c04ab93122c26284ed229a300aae2c48b2b522de28eed1dd23b5122eae084e109ca122c26295c52b45571e3f88258ab8b2df45bf95c38292374aae0cbbf2b7f19cca2f55bd808e074c8aa4f2b803e3caaa9bc7570eaa54da80ed01d01014d263aa8753269156ee5f387570be6107c2f485e10e822fb479d867d0e8e2faa9fec75527f9) (q (ReplayFast.packedGroup 6 0x480c10a53318b2606dc2db53278b864bc297ccf150c5d4bb622983d9110a3a048b152ab8a1e15fc9675203ab1e309c70451cf8c2e4d728cdc429239e11da075c50f089218443708ec101d6217c9288edea31b1194a415149896654f2877c453233543b615b80d30232480a873c84f1d0a558a60ec427183943667448e72a193188c80d8e911e1940062c186429ea3137c4134eff872e4c9a61ec6970e12195a614c09101160052613c0ab006a3a4260bc4e322912fee7478bf98806085a5fad0e729d215025f6d33124852fae3048623089208548c1927120363c340558e9083071a7477786c503052f9e362869f0cad2f96022801916f12f766cd8cf1025631825edd3db25da4b725eac61d17a92f5e3e7887f17ad2f6624c80e70a7d2f5e96e9299016e1b3496d4bd588be3a24742929d0ee603dc37692f897a71a84180839304c92f4632e86850a423b7209ec13d1ef514ee01c853b094a2f3e33d876c977f137ca004bbb8d12012413d801d1776095c5df83c701012efe32f90d90f412eee024865f04f600743f687ef1e061e8c11d83d301012ed617195b69767139477f42f580920bd494f4baf82563d0a5c8c03b21dd2e0614590ec96fb0a845c84b77a556094a575caeb18aa13246294aeb89c6135c6bc488fa18a0eb413147e3803a011c04045e982a2079401790c88b1b14b48c643818702223c5dd874d175d15a61868311013d0e065df8569070114f65888a930d9e2c121c0cbbf111e0e0435e8b7d16ee0d7c3aa840b08261d4c20c82970b1a2e04a25913b06da1a5c34c91430756569429e458d96fa1d2c5bb4381977e223c35e829704da0d7c1c08bd90bd22ed42c68bda8bd30d7c27184d717a62f5c338945e8b1b0d7c5e7804917a217cc2f485e10bde45c45e9867128be2f54800858d17b90e065df888f0d7a0a5c136801d17662ed45f28c1717d60e046148bfb0fc62fb21c0c01d17ca305c5f5841908260eac1af840b06de2fe45fa8be7068a0e045754bf98e8a2eba5f5cbf9184e2fac61e92811ea220c260bc413083240c41d493ba97cb2eec5d7801d269a305c5f287e3a26e1f8c940534d803a012c93f87a10f3e3c0c79891370d1e2fac2c68c3c976b4d345df4bb397662eec26b8bb497672efc7f28bbb09c62eca43ec1df10f9209e84688272b59444e14a9112a53f012494f546787ce1c6a77ec2f1009e3bf2447c88f17994ff634b8730a7af0aacac053af828a4e429a6c7550ea619bc38b5349805e016c0f2809ca5af192c3984eb982aa3ae42018214a097114421385ff204b4d341064c2f879630ba52ec54325ae3ca206ec0a92049034606880dc92870364825493f94ba250c1e6893e94bb0f4c1ec8a5ca66b14eca3e876c9f6300347d85319830a416a975c3e12219479630a91e4a57716846c552b7884e5642956c333231148c698c8858986317f4618522187b2471a90dc7810549471e2ff92f51e2a458a8d6c3d92a4a55ca859d0b310a1466e211919a97e33a247428e7317e2211a8cdc3cb08e945e62148f989733189c5cc5163884e543a3f3c27b0fcd3fbe2308feea2970f746fa513d9ac636cc1788cf097c718545f150e18c2a3ab282fc5cd24d52f865f091e09fe715b4a7e4fef87ba44ca79fc45f25d53cee99b827104fe37725fbcbf71aad3b3e2e092589d973b642e091ac9d5b17343174e9b8c2a496263fc4d109d631fa74acecb1e353a2e08790a49c1b05fc10c4e0b88b233da603cc0724e530fe6448c3f19252e660878b989b03147428d8cba9a6f1144a0a4c7998f234dc736873f1c0934de39d87491c1931e67058e710e8639aa61fc4cb194530ee2278476986f35eca908d98986b0c5c3c04c33861e1e020d0c451034130c62148f16985f550c7459278985b17fc2139592985717f42149592984b13646404c239e2a11d2610d19b10a1307e23481ab22653076a88820a91170f3438884291db2200444583fb1d29306e3bc8db098333ab493c4c158c1e038410c469188a61a42609c44904310dc621b83709823183c9104c0f899a316a348c42328ca519a12cc69104b11ede21487b6981b189ca6b4c0b812e07da1b8c33307ba0dc2604c33307ba11841d44c079dd218ca602c45d19d12ffe22992e297ef318c1388d6497e7368c6b683451aa12fc60c28bef8e4216e25f4d3af2af52f8e2b9863097c3339c3164bc38c0e15fc79345eb8bd618fa5dbc6831a752eae30f85b4974b11948b14ba38c46182c31f4ba18bb608525cfcd9f099635f224ac02b09292e6e6be8d8b099a31623eac61708ae1f525ccc46b1d1d2e5e31085f6972b3a6c89b4b9389ca4f5a5c7cecf24e92e2e1f095028e9f1aa4391874e9713147c6c04b8783663b325c2c26f22e92e0e28086bc87270e4c82f4b7f8c9619443734b7b80ba3cfa5bcc12700f52dd6022812b09d601fa590c04716412dbe32f86b0964300740e9827b01012c4e0548127204929ce0198e9c8cb7198c32d46e58d5e2802341c6831a6e167c6c846838b3a166c69f457989fe19c442645458d8a51a4371441f8c1255ba1afc41f0a8a306c1af959b16fe43ac3418bf306ca307c3a3873d0af11a0e3a2874d0af3308434b8c1c8a8b0d7c01f867f1e1114f62f485ef0b662dd45c18b7b16fa0e042cd8b20883f15b41af92b722b10d7e5bf835f0ada2eac20f911b00d6) (ReplayFast.packedGroup 6 0x44f233eccf10ce219f484084fb254a3fb465e8db31b22135c88b467d99e201bc6cd8bdd09d206647f68d908333011403e879f1e623d8c88a8d631f9e36ca03dcd171b4a076c00d806519e20114037800900f634fc03480671b22358c26b8693033219f45ee8fe68cfb19c484084fb254a32f488b8db28333135c00d804504da0ab4151903d175e35d46aa87a11b363c0c8408fb922ce32f41658dae80f7345c6d281db00360194678804500de06140f7867d04da0ab414b8d751ac606645f2807b197a42045ee467d80de369422a8d550a4e358c03682710d3213c44a2913509d2366a293ccf1008a01bc34d806b226a36443418bdd09ae408a22ac06f1b4a33c4ac18cbd024e157403685b90d061a6c45591350295019668b84550012018402c806500c634fc6308d911ac6073400d867d1aaa0a8c87f94491b4a56fc26b86bb1e823d7a22acda5178e11546aa855d1b2245146b1803f1a2e149c630801b03b6135c15190ff289244ac35dc049178e4a0403e8d75024a3a7c88c455d89e24532293c4ff2299115668b84551e22358a22ac2f518c209c442a8d9109e2395c2af85531b66366c2ae813b197a1f946d786bb055a35d422a852690ab0bd4630802710aa3f0c26b8da49f8709c47e8485583b636923fdc69305ea3184138855d09a645b233ec2f518c209c400e806100ca34fc6c892931b4915761648dab05ea318422a82c91b5619f41568d7505ea318400e804904e21fec040879f1fca42c46c8452785ea318400e827100921fec04087a11e0644dc6db879f1e621fac3388bc71792165c7af8d9109e2450c2af855d1a2e36cc1a1868d093a08ec80186651a7e36bc2d485268ff7077c6d2467d859236ac17a8c6104e200746d28455009219f43cf95ad010256f465e467d859236ac17a8c610cfa13c46c88455216119f61648dab05ea318413884550ce2233c096902b197911562748da485eb016409f82af21a10b2617a8cbd0592318422a84e71b49115602c813b007209cc344865f0d62218c4308f030fd642c46c884f3013e02741558d751e46400c7fe42c985ea32f409d80ab03fa36bc13986890cbe2f14024801d09d64a6c33e886310c2219478187eb0f4601cc11d825701020b24162832f08aa1fec403838b03aa369217ac0f7178a2154630804909d604b48a782f490ab09cc32f8059027e00ccae68d9100ae3f0c6d983052682369485a88552b8542d66d280990e9a35d485a8dbaa68300cc9a055cf8e9236daae6c033027e01642799341813e49de15591469ffb345c0f28d3e9cc7157c6784b9b9ffa36ba406c5511b351c3e342826d09ba420c4318eed0cba2e6c89c801f1aaa0a84630436984da398c3878db724ee20341b483591aea50c41408c608e1f1a1432e870f0c91398e8ae918b1b6e0d8c73151479aea3d863a68da486c336941368bc717921d343a38dbb1aea36dc0528d5504e6358c1b086a9090e5734678909b1b6636146d284c51b22140c7fd81491066451c7768f03058620549a08d17067e3d82ae6c13f05fe0ca2ae5c13f2b9357143a687471b7635d46db8487014a0cac6aa82c321e1571615595c38e9a35d2ae0ccbd184e345aadfc06100ca1a0aadec1db03aa345c6138d3eaa3b1124a8e55bb87c61cd25fcc227044a176c5fc5035803e138c81a517189c645c2adbc00d0012071a3f2c51f0cca3e043f286d2ab6b170c67455b3a4e63ba4993547188a61854a3855b1a83e457aad7c4271e2d56ae1e68c22ab53109c40b88191d121f4473981d1041555e637695a68aaf179c2ab4bd98c1e2f62617c423185d2e061af8b8097230d7c5c85331850256f25c9c4dd17252f7e1af8bdea28b0d7c8a2512186be44825b6c02f16d9452e313933096f711848a5429985322dea5c1c2af17052ea62688ba8a68319acabc421d8c3a0872880c35f22014c8636c932087f74f449a043bb87f60eea8fec43d23f94cae95a932a866b105c19a551785be545a88cc35f2231447e1af911e98d70d7c635537787d64ddaad3c50f0b024c3aad2c57514ed469e87391a6a653112499491eaa90317f45404c23984618ba7c3c339034a3e1a9a3c3bd268d514e3a99480a68f0cbca294e9987823a648f051e3a3c6205a616c42708a2185c616847702524d1a911c4272445155e2f685570b65568e21692d0ab43110c38e559f996e32cc2708cb8ab371c9459655958846512aac4d1cf01f21e62abdc1e90b6d55ce2138603041555be2438d648bd7178c2f54df587be37d260cc5fd08520f3460c8ed8aa873b9cab0553f8c2e1734a9bc5fd0c5d549630a8772a63b17f498e4c138c22304a5cdc4dd1db92bae5758b9aa83b182cab54d499a9250746b082711aa5455e3c79156a5f34be423c5521824e318a730c46f064d37e620183a887170cbc1c54df584b637d239fc73f1bf21cf4703473f8e7e1d14730491192222382a88c6e10ef103be007800901dd4b0e31284b325853a9e0cb83bd0e4e115c7535297a52e087a8f3c33323cd540e30180bf209d14466ba8d6d0e8235ba15fc2bf0a2153a62c08f44a9af06342e18dbea94b1bb467b54838222423aa3ec5fb08a21b3c8cd547b90b251a64109414a59b15cc966545f8aea55caa25c5730bf6564a864c46b21914eee9c98565030a1bb49b7534d8cde3bc23dcc7b90269480e21d860b2306))))) (q (q (q (ReplayFast.packedGroup 6 0x31840648dab007e3fac6b1403f807e03246d58da50002318427f80711b22093c02b8693029e405c69f868305ea15e4323913d2b0207ac2588d7510760dfcae3414f819236ac00080ff855e3182064c0711b220004630803f0f0e13140648d55029e066441a87af052233c4028829f00b607945b69079024a32f405480ff043645ec77d859706f20b246b182731f950b260388d910d0e1e1c262829119e20004630814f007e0a7c5b6812500b6079483c8cbd0152403c1748eff228d0a7e0008c610f0e13f40388291053e43946b1429f80e2000463087871b4a1a0c69f819910761fc40a780c91aaa13146c8803f04e6411c7e587471aea0de46db81eb06ce0fca148c00118c2053c01f803d00b204fc04d81eb228d06660a7800118c21e1c27e8d9b1b4a13140388d910d0e00fc41f8ba91a7e33c409f8b6c829f000493b8c6081931e1c0008c61007e151c6db92c7246e0dac8ae8e7f013205f2038c00118c243f427987871b5500060008dab03323554038855d1b2101c601f80011b5606646aa913f1aea2f1c01e82911a7e44846b18275009236940ef815d178a135c14f8cf1184e3a4465e80a7003201c43c5887d22fa1e843cf85990f4e1fac7eb837d06f6053c8a6915909f614646cd812d0192032c21882b508010a7e0cc8d55000236ac5e3803f007a0a4469f91211ac61a4c6d284d7227e35d413a88731b661a541519583226a32f46cd801900f50a4601f80011b5636940cc8d55227e35d40ef806f178e06140fa829f1b2221c46b18b910522018c22a429f807e00046d581991aaa44fc6d28d7509e2450c146c74b1b6d066601f80011b5619c401e8199228236420ccc01d000236ac6d2806f09ae0a34136827104f6358c6ba8f110d3601d467891351a7e2f740ea852703310a366d284d70096129c00e828d1a7e1a0c0ea901c851b0a7c6b1803f000236ac6d284d7003a01bc03a80671aea077c1468db7228613ec7888cf117ba066214fc03f000236ac338803d053e366c27d84a2853f00740008dab0d2601ec3fd8cf0851b19a400e927f068a09ec8b24001807e19f414f8d6309de36443c384c500de00fc24b82c91b3619fc6aa8397051a018c0338d7519e22f7469f8ba91e82000233fc29f1ac613bc6c8868704fe007403d8cf100c60e5a164c787098a00fc297852d1b4a32f46d782c91aaa09fc93e81cb03aa213469f42c98a5614bc3c38497053e358c037803f007a0e5c146801100ce07d443c817a853f1e1c33f84970fca00fc164829f1aa90b2616487a310ca09e43448787098a2dba33fc03f0cfb4b1c35d42c9809209e43c384c500de00fc33f8d55003a4a7c04081cb059236940ea8d3f0cfa21360a8803d0a5e14ac43c8f1e8593366c1648bdc8cff1f9401f867f053f0a7c5d347e58f0e131401f8d751776355442687e5197a0b7491b95ce909b00fc3cf87eb208e1d2469f8db702a24b1c91b8e7f250d1f9600c84c50fc74a046d244ef80d613ba146c28d174d0e5e01f803d178e0e5c140827f1aea447c6aa4397872e1f946d9439789de3644343806f0f0e1314354803f007a2f1c6d2850b0e9a35d4149911f1aaa213465e83971a7e075441f8f410fc50e5e01f803d02a247e41cb826305d204545898cf0909b369401f852f0cfb4b1c33e48379ff633c2277c787098a00fc5e384ef1b4a366c3f28db30d0a2e046aa827f003a2dbc43287a316ea33c417f911b052635d40ef8b2100e234fc6138cbc8fcb3d843f28d748f0f00fc8a186bb9b6e151e3a38da4895f1a1c41b8d9080cb36bc7e08dba807f01946d58da50f0e35d401f80651b5612bc6c887871aea20dc6d286bb18c2345c00d8bc50cbe09fc4268d630092151c84487a10f3e061478187eb03de08ec12b833f06f20fc42438dba909b01946d586bb18c209fc32f84af1b221e1c6ba88371a2e36940ed84ed003641441498d3f03de251488d804709de0bfc5ee8866906f1a243428d631b6601ac3f2c2931fb11e1e0328f611b5512be68b8da50d7631840328dab09da012c2578d7505021e1c61c44af80ca36ac68b8da50d763184257803f9aaa00fc8a8867c895f0ed40258687094e076c276801b178a197c13f80810f421e7c6dd8f031e62121c11d84af107e0cfc34190891ac60a4c1cb83ee8d7736940328dab1a2e00cc3f28d550cbe213435d8d910d0e1d346ba8dbb055621542438833106e20ec3df8f031f5a1fc445288ab1a7e07a482183f51ac60de41398fd69157009c0a6805503a21674816905d06f2029c1fa83ef012e0cfc11e8165058602e410380ed197922966d280651b561d1c5398db690ab01946d58687006620fc69f910321be13f409f8d9b175233c235dcda500ca1aec6d5484d806601946d584c509aa139c6c88d9b00be0524ae2809e8fcb01946d58da52b86029433e47939ec6358a35dd06f0cfb1d1c6db407b89a62eba032c06519e219c468b8da500f6318487e803309fe0abc4268d911b66014434586472102052465e809f004202a402d8d3f0d0605343c94647a1fa19c427f909080f736940328cf11a2e01bc022801b03b601ec33e826d055a0a8c14b8d7503ee35541a186471b362f74274807d03321e846c88f0309e208ec45286651736052a323cd6319e201148408cbd16f21e843cf8f030fd608dc11d8f810586191c6d782552516) (ReplayFast.packedGroup 6 0x441c6c880cb007e358c0008d851ec620cc776848f0a3614746d782a9197903fe6ba80a722ba0a32065c0a7000236142628da50992364434c80cb1aaa19cc35c40cb814e000c63080011b0a36942648d9109b6366c9648cbd098a1a648458daf0a420b2c0a4902f21aa19bc0178db71a2e0d2424a40a7800603fa050cb831b3501c615886bc800700046c28071014235d401f8d63000236146d28003014e345c0658d550ce60a9c79c40cb809219ac1388b76814f000c6d280a11aea00fc6b1913f1aaa0ab406580a7217236ba065c2ad2025029e13880011b0a19ac024801f1b6e3f7c81a90f1105e072c0ea82cb0f2a34fc65e823b02a200d483140039b4a02846ba803f1ac601240008d85000636bc053813b227e19bc6aa8db704e23f7c81a90f1104a075416587eb1a7e32f461380ca827736cc0018daf0d8600046c28663007e358c3468da5014235d4024801f178a029c89f8d5504e204ec6db8fdf206a43c4412882f03aa1fac42d879504aa095c37e823b05de5214402838a827702846ba80a7055a3fa432986b6814f00fc6b18da5000236140018daf0cc6345c12988251e6201245bb82711aaa560c65e801f03b620bc3d2807d024e33c409681991b35000e6d280a11aea00fc6b180490002361400f80a704da09c46aa913f05ca565c16f8d17197a0cfc1b281db1b6e4bdc415882f0f821e94001807d017a04944a580c987d20caa053cda5014235d401f8d63009200046c280a71aaa44fc68b8b770cce36dc1b29596814f00fc6b18db30d1a36940508d75009200046c2801f178e2f243358b77055a345c0538d9b019232f48928cf10aa63fe40a08d91252634fc0f3813b058643d411c413b80c20c9419582e90606120c12a84210fde0e3c407957e81930b8c01a9123028e14d4192813d08c6338407840a79b4a00fc6b18049000236143358b771a2e02846ba82ad0d1a007c4139127197a33c4171813b01924aa419240a1807e358c0008d85003e028405387ef0f461f8a050c0a11aaa00046c284c5099a364434c92a6814f00fc6b180011b0a007c053820f105d029e01f8d63009209d40008d85014e032c0508d551b4a3f7c6db824f1a2e2ddc24786630a3236bc16f9020849f0a8c8ae40a7814e36440508d55000236142a98d9b0546560c65e851d0cb6123c6d792b91a2d029e01f8d630002361400f80a71076083e3d287e2814f00fc3c940a18142029c3d080dd9dda03720ccc553029f3d8c6c840dd80024b146c240cb9ac636cc89e912c819300046c291390a3200fc6b18049003e209c5df8cbd1b5e00d48108bb51b66449c67840a7807e358c0008d850142007c3f140a180023614038c4e31b4900fe14b80011b0a00fc68b807118c203246aa8f1119e201140508d7522621f9a050c0c91aaa02840388c61007e345c03a80a7251e34fc4158db7029a1f0496540c9819201c46308f112b0633c40938cbc819302840388c610002361401f8d1700521a6c7888cf1008a03243d08eed1e06029c6ba80cb22de3552065c27b22210326898807c814301c4630803f1a2e07640e68d7500ea34fa038c0011b0a00fc68b8029178e440402e8d5524f60ba40388cbd1e2233c40548b831b361474094909b1b66028406582cb1b5e4ac426284f901ba3642050c51d0cd61eac3d4886b10521b4c8468daf098a4ac2038c05d01423c4403840a18a024a8a038ccf11b3601c40508d9109f250ca050cd3f009a00046c28bc722023554335869b273a0de401f8d17094e131c6d286831d5101c601680011b0a2f1c8808d550cd61a6c9ce805d007e345c0508d91098e3f144128f311ff6019684d8db2807f1a6c5e38bc9007e165c0328c6100ba4e7401790951b4a49ec233868302a207945b6917b073a005480f8e8f057a179c21080b5041e3c7a032c0711b3600046c28bc700de007c26f80c91a7e011c0328d55227e2e448ae8d7500c636dc0e98bdd0cce01f43d08eed0922146c28e8daf250632f2032c07100c903260388d9b0d362f1c0a8807500ce4d4c6ba8b9105d203246aa8da503be053c0008d8509be007c022812b1ea2020465e879f006a1eb4814801480e300fc34d80011b0a01c463086bd09ea36946c88683009601d49a98d75019245c46db866f0d6d01c601f85970a0242546d290170d0500fe01f8071033231842808298833300046c280751a7e029c415884b1b4a138c0ea85d10c5636ec2438780814f00046c2928f1b4a3f7c6db40718002361401f913f1aaa00ac03a8d3f00e2318414c84c509f2364402a84ab10663bb47de928f1b6d01c601f913f1aaa01960a78d9b025600046c284df00e2146c84c9400807f1af401f8c611aea2f1c26280a71b2213d4035911b1b4a2e440648d551e2200046c291751b6e31846cd8cf117ba011460b8f490f420b0c7768bbf00c903265e38bc904f6355401d90ff28920bf41ab8eb0814f00fc630804b098a35d40008d851b4a12ac419883b1dda1e947ef927f1b6e45746aa403f80ba00bc93d82e9007e405c0a88b6d098a13e400a8125020a36440538cf100a24034255403f80ba49ec34d939d08ce2f1c8808d551a7e44341d6803f098a140427c8d9b1b220154064414f9e2233c2064c0011b0a12ac4198eed280201c64218dae807f00bc02e869b273a0ce400a8415213e3b448ed40018002)) (q (ReplayFast.packedGroup 6 0x224cab144af886e3d6a256c453056a10948ab44979c0a328c13a8ddc892b125471684cd1c8d125627284d91c3112461b2848f9dd2568a246c60117c511562bf8fae880317542e987230b450eb65c18c58874f0f041e383bd12bd0e8e6b38d6f099635a2146c6090ed9095e12b828c872f05b44a1408584de0212050c057099202843474395806613fc849438f806a51d40bd438b8c46507c786437f8bfa46748f0437d88a610a4ab485fd08ea1d143a591972a550dee314850f0c1e3e341b5841308163c34748821486d707fc75c85f686d310ec8c643658bf62f8a1b0c44926050d7622282168693103476343038c4215fc82b42fd9a120bd657f897d02c2277a177c145005a01647b391cb275d0b9609c93ca8597014c7ee42c99fe21da2154c2110426100c151c5db1e190a7e22e8df2853356843b242958e4e0002148c5cd1e2d0a3e22092d4851b3604659427181c2183c314811117f509962c080e12729095e61b8d81171109569d18dd51b8e09c463e42539b5a09cc6b2424f84de3772124ce051baa09cc6e342479bb6372c1388c9e84773cec99b8dc104f2373a107c6291ffd032e7428e890c3a032c10f41d98e4a00020ccc7230001053e22687b68277465cab140ff830a503a06ed1e11d024ada065d1d525fd02966799521197d01fe77583a680d718343b6406584864cea024c3a3073a1082023c73d000101160a6804d0f09000e02680a90f1900060008d85000636ac02284e11b4901160008d85000636ac0328c61003e01146cd80471aea01243d08eed257e3cac83485191b5e32f46dd82e30dd21d84ae74049808e35d4001800100ca029402285071b363614630801f00d636ac32e8b75266233c469f807f0092358c35382ff26a603fc1458db31aaa1a14387851d0d6232f44318c271e063c8c68b407f80060004032804518c2011c6ba8d851b564cc469f801f00d6366c5ba8cf1010256b40ec95c0808f000c052800100ca01142838d9b1b0a318400f806b1b56032c02380dd10c6219477687a3257e3cac834807f0a3236bc65e813b17b9037600180010196361403590831b5501160328c61000236140018dab008a03743d0404580ca318403580a5000636ac0008d85029e154c25984b71b4a33c4022905322aa345c0e581d51ed634fa0a7c06518c2000c6d58d91009640fc419806518c2000c6d5800101ba36120a0cba11e1903fe0228e6280cb01ac0008d85000636ac32e80ff1b5e05046cd851b00ca1ac44318eed091901960018dab0d121a140328d62828301ac0018dab000236140a495c91b4903fe29b8d5501fe36cc0018dab0d761b140008d8500d619d46dd87611dae1b8c16185191dc103fe0008d850a6e3554015806b000636ac32e86851dba1ac428c886310c23bb47818f3110da4b0416180ff1b36210465e802d0286432ca1d8cf11ff63bf46c88d630d4e0a549ce90d71b4a099c23387471f8a0ba46db8d170de619d40f585e90d82195c38283ac81ff01ac05280031b5600046c284f71b4a3644ae5883680d701ac6d780ff029e318207fc0ff1ac609b40018dab178e2f24140827f1aea05046aa414f814a000c6d5800106c103fe0018dab04f209cc63085371aa901ae0528001000636ac0358d6304f203fa035c0a50002000c6d5806b1aaa09fc07fc36118c101ae07f826d000236140018dab0cba2f1c0358fd91b661b0c88f8037197a196c2908829105a21a41ca86d105860da207fc003228e36aa035c26d000636ac0008d85178e2f24007800900c601740358cf118c236441408d75223a053c16e82d3197a2f4c07f865a829f4474122824906a2192c3268f0104ca0b041c941418cf20b7c8ff8247001600241ae835111063c0432882c10726098a09dc0011b0a000c6d58bb5006a421c68b40a78ec23efa052c0a518c2000c6d580011b0a029c06eceed1fc5029e0528c61000636ac0008d85106621bc053826d050209e413f86ab1aea358c6aa80dd178e2f2488d912905d20c0416d835d1b6647cc37986c31b5d011e02480471ac6414469f40dd895a3642065c003095e36aa053c8630f4200046c280031b56197435886870d0a36446d980011b0a0294630801f000636ac2af8cf116ea2032052c0a7000636ac0528d630002361484d94331b6632f40128bd11b5e36943a38db70e9a35d495e8dba814f36940528d63000636ac0658d5504fa35d414c8d17213636cc0538d910d0e00046c28815104a3cc441f8ffb1a7e33c40f48f0a8197029c6c880a51ac60a3c01880011b0a50cc42b8149197a33c42bd8d9a814f02946b18f530b2e1a9c9c1805d000236140018dab0cba0a54a1990731dd6446c6788379284e36940538d17102a20bc3ca80cb006235547918d75206e34fc0268ea881970174889801503660ce490b40a7805e405c00a81550b6d02960538d55000636ac06582771aea029435d40cb814e355406585371b5d032e0538d55000636ac34480011b0a197435888631dda196c65e80cb1b220a840a18dd2819700046c280031b561a2485740a7800636ac34480011b0a09cc06e8863210502864198eed258900fe32a86e6800700fc6b180a11aaa032c0018c610002361496288251e62029c27c814e81ff3f346d940a181423692053c0a70d7902860508d17227e03fa050c00318c202840018c61014e) (ReplayFast.packedGroup 6 0xfc435587590ea618449b88593036e089c8198bd68eb31df499189688d570fc431587590efa4c8c4b1416582a6499c313801b0c560cfc0b286ab0ea618449b88593036e0dac113855917af16f4a2d8b1d8f0248ea355c33f07e21df46bb83cb076e25c20b2c33f0eb21df4a444153a4ce006c73f94c702a61aac58e927102ca2bda355d2670eb2218c315877d07e21aaa0a9c01b298e499c3138e7f03fe18ac19f83f117c62c743a98611244e3b6c938937117ae034c2c981b702a6089c81985bd28b6490491d4b1da97e49ac58e4be3867e18ac3ac877d0d571c6c5f141658c4e1a9c35593df182e010e20793d11ec900a61b28b3c804f17ec51c401b97f22c840e58e7f040e18ac2cb8cf1143a48ac0ba910524021df468c80d3002a010c0d88d41029a066c3e287bf02ca006c013802918c6355c6c3808b1e0933c673f8a2f05d6207c40883651471338693081ad0d4e05d437e9200997b069c00a4c61923623d41bf88fc986f0054614922e985b0054069835c98432c84755910524021774069801503621c3a431c6a7279e4f7c7c681bd24de3d944314c1790c649ba355c6a70d552fe65908be5a4be103493081ad022e4fdc2cc921697c72c5c57b8f9129252f763928f6f23c10cee19d93fc807f0d6c85e951d0c9e00fa421c3d1045e210a5ebc011001205fa5eac6ed29752f4e8c4884e8453119485492711791054e00a815102a608a415b9452979318a48979388978f48943214bc588a639e25dfc0eb064d2eee376872104be3b225dac46b17d52ebe3c887ee975342ec6d34ba1884e40925cdcf1525e928a62e69220846b039400a4233846608d45144825a44e05cc4128eda833f067c5c8cfad000d1c1e22985ff1cf1078e383904c80ef01dc1e781e297131b7436b8656901f03a44074b81a8124ada58cc72516312de63928b3296ef11ac15b844516420504112811520fa4f947474141834605b40a04b75885a08325b7d1cf1d12213c30b92cc96c300cc0fb48838e6a220c000470588a61c12590c44529411c162148477102e3a14382931c96271b7c38b4ac9aaae0fb41924a9d81ce3b92539c0d30bba4fdc83e815a94531e44324496d8bfa18c47738f1a85e71184179495f8e4a2a723fdc6292916183c1bd908f0ff62fea4a2d35d1e8e496a455c281285d22963888b0c85b70b4c16d842091071c94564479d8c2e1e748e7448da7c21f44428848c90fb05cc072959890e7028c6324869817e21a2438c1d912d91d563aa8f0e90df056c00a46478c16191a436c77b1f4921ae96d91d70fbd095e12b8c3690d339dc96e47998f324a72382c6150e0a55a2433c4290bfa549a432c1152859218e28b93e290c317f421a885b8c2a114c148485590aa2d8242bd32f0e6121564c487790b9a369a426cb0d24e627c2425d3d30dd52116616904a9087121c6a548418b9a496241fd26b14510bce22f81fb265a03e415a91a50e420bca41bc5fd184254fa417c725145120b62e685fd0da120ae906826300ce429a414cfef2a822dea1c5c60b2306085401a8469071602ac80d4827a44e309c76d42a3a79e3aac90081750bba034c83e82a3081a056c9fb482581a61662407c60d1d82143c37085f70e064db47a2867b1e1200342ca480d8c46198a1b4c4650ea618a41b483611d1d201691892f48ff7035483e47e7889e3c6223ac817109e21fc23a95370e96534a1c2c45f03f63a24742838510111f4e44b80f70fba4a721efc33307be4bf208dd43502364a720ecc73503b11e262438db882371c4402686051d7a046c444814d02c61f4c0cf92dd0f121f123f2c721030a3fba3f1c943292d150e30685428f8319ec24e47b78e421e823d7c0b70d9a53a23d5c629022216047ff47a9889e4de23aec73d0eb91e9e259850f0afa4f022c5c60f0b1607fc287862525862f642fb8107021a164c00a47a38c4e07fc2be850f258617dc5ec85931f191ae623286270d722e92116c62724de08b23d0d24d261d1e5634b87938eca1ada3c6c52f0a751e1e0d887868f17022c3c3c0e71db51e163a981ff0c22143c2fb85930b22112425984bd097e4c3492880e718263b7c0ba86750e39039e06a80e700291d96337866d2a391c3e25f953c8e0b1cf43b846fd815607bc9b9802d00291bce0ba91052402250c0d8808703dd149e3b887730e421bb4293437b822e0dea371c56d0dda03dc86d46d3888a46ea368cc210c5d0d0e1a18d6c8d8b189c35846c1897e416a35dc627174a119476d92270d73309c78646b18c2204441138bfb24e2033493746aba79e3e32353c593036e05c485041af834a06bc4a1468f97f21a2608490768d0f11949bf422588d6045411246858212497233fc5fd2a863b6229dc4490c2214ec609803d258e129433b951c8cfb017c83d46798c42198a334cbd517ad199e25f809c8cc718243bb863e8cbb167c97f465ba4de425a328c3810bed191e2228e7d01a6085407290c8852b0de414a45e98e6a00022f3c49f093a0024a9745d3ab3600022d1c03300be02722ccc16d27ed15ee7d386430af318243bd455d8c16111473e8c2704290a5639a82948a8f0f648b1453789ee03dc11091a50fba1c8444b94210b06149e25990072785148674487dd102e225c93c8745108d14763038ef88a37025c0a544f789664eea277c42908a24e32200c401108a))) (q (q (ReplayFast.packedGroup 6 0xa94480801b26d203d411f914b0e4214c42ba8be324c103d64809369040212cc1c084bd008e001481c82a50a1e006c08c87210b5a14ac7e380f50aa614c42ba85c91ca514c69a18c61159a4b8c44c94c110423acc23b40f581d203d429890708a5703a425e86d9181a03d21f7c0e900aa4db2094c5dd0db203a407a936d28fe0fba012cdb1197e00946798553293a3674096856918c5009609481271b3a318c2a8852b0ad22e0c1948db51b0e36b4136802509c22f42630c615159a1dc211fcf8d17dd03d69b4823f01e9303636c80e90aa6157c2a083efa642126c32b423f8806103c173823f06510466074862511f616dc1f7859109361b6432b8f450aa24c82023c01b000a40e415293431202165c0d981a7036206b46d3871b1b72011c6c98c0d18422fbc06b8119197e31840408328981b369c0748cbf181a31860c285c915e635dc0f48c63024e04b4a758a34808f16c40234c0d8afa1264048850497c7154c6ce47c78406505a1f7c8fb0b6e48fc2c886d880ab00cc01e81ee800b24040e5801b0b2e53dc5f184c5096640e41f783790366364c6a08bd7000a01543e343efa0722f8c25989010036165c63091490b26369c6c9808107de3032630c4b30b2e069c6d38d9301020fbc6bb87450e9636eca2d8db8810313140e5826d0132318c02584ab10761e94040903d002e060468c4c0d83ea07c4048818097c718aca59858f20723672480c01b0c5605f44808b8d0f023462480cc0d0966006c3158c6124ce2f8c3d386ed0f02369c15294cb268624049b74be3803618ac630926729ee1e046d394c729962f8c60bc57316b1303600d8c0d003618ac6309267182e486c0be862b0efe369c68c955505ea15d42e5898f185624e2630c62b07e20d749c247e7884e1f9a60bc17d0c5652cc2c78d951a1e0bd42e5892d12c612444c04c0d82fa533c5c68d1097df360406b8014971b22ec454816111e92c76228945695d3111400a802902e608624aec3d9296d1e8e30787a29143163c450491385e2357a450d4b31b291d6630b92d28daf41542de40e58362069c07243678dae454ca8e435d86ce0d721d3c7471b590d9e1d383d9079a25721aec3a712d60f4c574425d9f222bda11ac573167d03960148eda8037039473f853b003654143158b1d04ba533c6db8235104a231c1ae81b30eb10d76a67945b11fa12cc36085b90b22061438e87d50eca4fd211ac6110e2605d411a80090362059c25d808b03e637741f0873284bb006c73f891304ba541497a885910420bac47a425d81ca48ac072862b163a244c00d8e7f2a0a4bd442c882117fe1c843088445042a0d740b8836700521c94450875303fe3ad40e083af04ba0ca2450cb8d1141244e00d890686c7114c427936310b10396072801b18190396072801b1cfe07fc1b19261182e31842598bef1225305e25980e503fe006c73f836324c2244c3908167202a08d2489c8c712263eac480c18517ad08d62228175220a08d247dc5dd22150d8e315877d12260d8c39c88fb1d6a21ea47dc91306c642946db86150c5e231c4278e851d1236cc39084b3286a481c0c28c1686c736dc30a862f10b2208493588fb06fa2402072cdc701ee18ac3be801b01ca0d8c43d4ce18efa369a072c4b300360394606c62b0efa533c6d34363803639fc48994cf19c21854317884f1d124a7446340e581ee03946e38e7f0036376c3138c0d1d4206b41b18b210b22164c2dc80d30e6630a46ee4ddb918e469439085b918c306cc6304363981a17741ae40e5898a18ac3be801b0b2e376c06980e506c6371c8828c210df937763258697094a14226e3c62b0efa006c6e34ddba40218ac3be8dc79b4e36de2e688a890f71c6c6db4363984e4d3c6c98d4100b2018c6318d650d263d7c43d883b1aee1e941b1929f1aad36de7a58db89b672ffcaad88e48db31b7c36c86569b03360400a4dab8bfa246a6d2c72f0e5a195a455c8ab092d1ee63dc8632984b48f45c98c251c1d366e22e95529b233e342c990332a7936162ee85931c1930fe2c885b6892b125461f4d819eca144a59bc575166d35d62ef80b49adf2e24a8e4d63a06616f26aad4bb2a7934fe0d992ea9a2f27e423c4cf1884651e265ec8591042515a610c1b119792f8e31286150c56546ca648631109e1bb407b93090bda51123acc4b317ad08d610c802981a608d200dc01b1cfe00a43ac8c21185a4f3c5f14c219cfe3084616c5fb16b1308673f86ab0c4a1b0498484b3109e54525fcc33928a51d66014801b08be18ac73f94c72a1a36fc925818501ee1e043ac46c18c4a54f492285b28053308459084450036185c73f802917f217e42fd835d042a2c0c069816d08460f3417580152852205c0d886ed1d123a1494e92ff01ee1c843604c178dda416a5fcc01b00522c845f1c45f0c2e39fc5f1884f29fa15b4a7d84f70fa71f4c2934be38c4a185c9848bf10bba164c25f8c2c80532c8473f950d0052489c76d816d01a600540d884bf17af18942dc953d0e4217b48d2924701ee213c7f99392805339fca86862b0efa00a494e943501ee06143acc45f1b4e530425984f72a7a15b4a5294ba8d5711142ee859306ba0854072817e82a7017ca3b40299d12213c014401b82a6006c73f8165945e532c01392f510b220845c6893c82a7054c00d816510c6499c31381ff0c56) (ReplayFast.packedGroup 6 0x499c11b83c329361e9a1e1c573130a32041e18b26846f3574a4c8d6a82f73adc53f40199d6e337c025823f000a18ac243817b00322fa45cf87790ae62ecc1ed898482f712cc312930b0a164deca4786711e7202ca025c625241a499c52a4019800a12042438cdf047e3adc315801914f629644a387a71cfe173437689a90bfe301200cc4b30c4a13142cb8d8918ae35ac02584ab106620ec78187f10f4a30e4687877900323c3469c8a55107a357200cc2c3184e05444138cb5003205f40bd833f048608dc6a74cdf847e2fbe259851494b74564a9d4a55a2363f4c03180b294a7193c7694a03a14a4e5c11642638c2a520431888511102098c90e8a5b0f3a280a131ca530f3a27da11fceb7000a08fc1318543a7724c2c051426384c608fc07b862b000a163c2b68eb70d7a121c21c877917663e7c66f85428f7329543ce89fc8a875374aba87b8847f18ac00282630b1e143c3128481090e3adc21c854301461de43708ec11766009404f90ab047e017c91a8fc71f061c745c58fc90b71150e00286250c56098c2c7850f1d6e1af424383810a861de4760860d17661f1c7cf802517de3a7425f804714ed009637080e9004a05dc98a4cdf8dc218940fa81f7047e05dc01245438c560014131858f1d6e1af4243877917663e7c2a14bb38c1a1b849c34543a9ba55d462c42639d6e001435e8481090e18ac66f80f704c64ee4a708e0f1ad6365c62b874d0ef2494c05b8bb30a1e1b842a14e0f8d7a383a5d9c6bd1b2e35ac140849f1af62ecc6cc80a71be1383e70794b284c7189435e800526164f4493380a304c64eb4ad294dd1b29337e3128eb7000a1af424393ff19be365c7688d6a99bf189435e85752966569451b8ad71f2a03e4a8b911b19bd3b463a68d948dcb1b94763c79d14b11a86350905a9d733dfc9134eb786320012759d26b164d3ac62c8873297ab532c3608bd526dd3aa625985b922923f24a5d4e9f897601b273cc6251baa159482a85bd0e5e1b226eac4b320cd145631285650ac6401c28a91f09b9f189478681b71f19370621085ef292a16da6b0c4bd0d2a4f0227fc4ff00b23df42a04d53a7e6354c13b93a09aa7354c1378d60915700cc7b6424f85a60b746e9914d00624db42898c212a790926124824f04ee09f46e04497892e22ac63e82791ba9093e1278dce9cef318c65f812d1b39398e051956f1b5a369ca738c629c1f15b4ad295171f3d38366cb8d6b04ee3572702cfa1189231440ee8c589be72e9400249a594f626926eecd6d18b209d46af4ddb8c9642fa6e3c5f10bdd2e7e6b58c5704ea35723eaca150faa2b1a52bcd9f04ee357a2ddcb9f1b1514ce31290db1f2a3e0c7e3805f0b762f9c299809e934b538c500879d134a296c2468a569b7749bc2dc47e984061fa24c3cef31ef216e2385c5fd0bf6261a2a5c54b0bed1b2636486f88bdf17bc38584209b6717cc9e183809b03005401480b480934eb47cf911b06be0b4c02485bc8ccf4524333953c990315cc56d4c6186be10e41699168981f06e47b28048981b1854318884f1d12473c5214a7b8ae629ea5f1c42f085a27725e8c4ed09c2320219ec1b7067914fe29f8dac800b00145a24b1f887e3ada589c7c7207524060f48c62800b001448c40d781ae30a2430c49d0cf64caa00dc4b317f90016002801b108a290a401ce852a490cde9379216800b3bd440192670036109c480801b000a205c7428861120642941f083369207478459648618c561e04152886091431a642dc486196d221844c648038036109c40188a10035240623b844d089e2b1a450c8190fa24dd45ac46df8f4e0c149614337822e047421f910529be005412180e926b60db498a83370dc22c4a36cc60d29e5006e00d89ec8d1715cc4f24681a346149a2b4c5ff13b114fe2658d928a6703a42a045318c2a5342296d58b006655f2254c5c91205126e25994cb0c2e11443e993ba8837499c1f8835d1aed0fbe0be8b8d1a310e9e2b9879c86c736246cb84cb09b235ec0198c56861300cc83241198c560462028c4ab1ec612a40288d650d1633cc1848db4800b001448c423f834e06c46108f65267104a631588a0823352cc9fd40818b222e22023c0470102132c60740819b1a139462a40479af235fc26c8c52804b03a428784470dc23b043068edf26fa126c173871d08363c92002c9010c4a006c2cb80052072011c01285b50b26369c6c981190f4e4b0c0408305065104660029039054a1c6c00d81191b7209740128d931b4e011c31285b50b2616e428789010252060429981ef01121af41d34129854a369c2c885dd268603a402a83ef0a7e361c36c856d09921cbca7e8eb3163e0d8c51a4119808e189401285b50b2217c42f785dd0b720014480823f1b2204a408c869d0f4d08fe31293c7214a3b3208cc90126d2011c31280250b6a16442dc87210036001481c82a502521a7434b853117fa04642968495011e0ca208cc0e926da00cc2e48e43193e03d626c8e5e804b001481c82a50e36011c480801b096612f425f80f51b4e36e408c8533004a1b7c11f453383022fbc0f881ef05564d7a012cda709660e0425f850f0c4a1f1c01285331b3a14ae2ba8b52823336e46d380550232193c11fc6b5074d04660748cbf0db230342a08cf30aa2049c9908c630cae2e0c018868081eb12cc25f80052072)) (q (ReplayFast.packedGroup 6 0x369c3a38db880e7001400c80231d6e018c039930b0d7a10e408c40739cfe0a949a1843900e6026c8c0905881371af40bd4073a6161af41f18dad19e6318c82c956f04f204ac37287b880c7006401182a500c601cc9a18da70a560f0a039c00508ca006421c8ba50912001475b86bd0032398c933920c80c739fc01140519d6216e2011c0050632014400c84390c4a0294031854300b212cc011930b1e9a048c05982050a0202d48c0920d0269008e0028319014a018c2a184b300b2014400c84390136527ca70802f08ca499c24483f300462e0c9e190070d2e01ca011c005014a018c02c83190136538423280190872527c244926707e60cfc17280228477357c1398d5080e71ccca308374804736b46ab865f0045018e039800500c60294788930b29c2006411f4063800a01cc98580a500320c6421c8a7f00c60f8c9068dad18c609e46b24063a9c2125c5ef920d00c64abc88d94a3181e16e2039c0a5000a00640398f110476538411f4237846e1ada11fc3191796318c6b28a7f04ea2fdc6bb82d3289211f4635423b800a0c6403986bd096613140528f11003210e4161846524ce373c24483f3002e0cfc1218d651b262fdc87b8d5680e702940028019063210e40398119979608ea039c0a5000a006418c8439058611949338dcf0912483400b83f30486352408c8dad2ade355c26284b300e643d46c9423b979a318c6d68a7f04f20a046b28d77241a0c1c1c940a5800a014400c8625063218aca2285ed014a1af425985650a0254f42d990410d2e1adc32786730e660e6c12a8a7e814b014431594450a2e17b4052823b047e163c048824b9842452211dc0a5000a014431594450bda006431283190872028ca2384b32a7a16cc5d293c508c20e6c24440a5800a014431594450be617d42f68019063210e453f80a505ba0b54312823b20b20e4c1d28048847f014400c8565096604620e0c2c91711039634984b080a301442af8555000a10e418c81c126165384072854300b23d347be823f1e7242e496c423f8a063e0c25240b587c60fa423e81e901690396002831900a215542af804b01c9070600283191d26014400283190abe15540e080a300b208fc04d41c180a2157c2aa8f83038108fe0198502838300640728507094a00e473b40e580320462028c00506323e0c79c8051000a0c647c18f391f8e039400c843910fa46048e1871720b245fc12581c0816b17bc8a44065816a019417340e5800a0c647c18f3901ca014602882dd01de3f640e04051800a0c647c18f3900a2118423e9059000a0c6400c81359aee36b46b2827714fd01460028f830632006421c805109122f2c6798cbf2232092c093803118c5014600283191f063ce47e3805108720b9c7aa81c081cb001418c8f831e72014400c80e508c2470c82c8545026a0b740e04135800a0c6431293ff08720844173803b026a092a072c00503fe0c647c18f391f8e014400c843901ca0b7417191eb038241646018393074a12bc38c8c788383001418c80190373355c1298a7e81cb07fc18c8f831e7210e407282e706be10840e081b9047b416488d839f073a1e920e0cba72b3106e60ff835f08423f1c7c181b906660d647668c788373092c018817b892e29fa072d1c30a890146207805105aa0ae420a8019000a10e42448cbf023233cc0938c6303d607a490b8c2880a30b4c16b82d50576001418c801927d6039419f8f830df23ce434e8b7b1b62008c32c8dac80470b0c2cb8cbf1aae046401184c5096608f46c987e11e62014209ac0050632006477193cf197e33cc2ee812718c64ed433340e585a60b5c15d80050632006421c8f830df23ce425e869d01ca37cc09a8d5704a6269209ac2d305aa0ae42078415000a0c6400c8439026a0ecc0e081b9042204649e68015007a141c6a4856d04c504d631282d5000a10e42dc85b31f663612072d2650ecd0066002830f000a05ec98580e5293a538400c80f7047e15f42b68eb7087218ac24384812b3a523c9468f211efa10843bc8a7f1db653dca7e88530f6a04d403781f503ee06cc0c0835720b22fa2072c23f096605ec0028439090e120407281b3256607d48a486a527aa00bc04585ed0b263d946c0818081cb00642b6800502f64c2c11f862b0ef215f4754818501ca53dc25543c38b9a0f6a0bdc62b003256740028481090e08fc75b817b07861de4365920d2aba018c957926704ce5384790864b013612bc1258f9e8d9712cc24384390d96018402c870f0b722fa49d685dd20160b7c3b646cb890e15342aa8439251a1f545f493ad05be0b4c3398c610d961adc61e86531f5217743b683590e391f56280949f1aa50f0e0bd823f0966006400284811d6e10e41e1905909721a923d2d05920b644cc7ec8f8322c11a9631285b90b6a35541cf86a50be24d9225cc4b30c4a41040338fd9297616ca1e1c62b0ef212cc312959d000a1204243843909723aa42dc85b51aaa0ea439685dd0be23e3c7c18415078512e60028ba5096606145ea83ad9ada357c52b8275075912ae60687d487b7532c3ce8956878745cc3b6423789721a5c2dc404b8a1614143388f388033337c00c80591d6e012c11f84b30c4a0014315848702f60f0c98580911efa02cc11b8c170ef23e0c3709436846f38348b582368787016402582e50136527ca7080331aa6) (q (ReplayFast.packedGroup 6 0x4b9425985a30a2a03dc025845d08be285a025c5cd0095168e30a858525ca17ec317884f049e290a2ccc5fb0c2a18c442887d10abf284493a899e8aaf4964544454588ba24d22a1ca172ae22b2a299cda70a4717342e4897c8a0f15cc45644ff884a10a455944c5839e42ca245c48b13d112e67b28d80896311645ee44af801a1f8a177c2ef1f6912ae0b98598894b17fcad441359f8e04d21b4d2e506d1069e0d387868937118425742958b2e0a521f7c42317c50f6e00c8b62878713cc83543b389e6168a1d6c4671be90e962289296873b18545f8439b9452266a002c00516b1012e49e86170d010016002804b0b9a17ec402439387b20dd630b92f886b33a142934005800a15b4025856f0bf60d644ad897f089e24f424d80b486b300142b988ad022242944b78e9900950c1e2fe83068523109414843578852109c4f4430788520a42172c5ff084e308a16ac8910fae4bfc903943505aa4a72127c45f049d0b7e22e955b19d2492c16a8dbe85af189436b42d58dda03dc0c287b684e7173405a424f896618947448e850442087c07b818502d6415437687750b7902d69258ce901ee02d211ac5cd19d10376221926d0ed1012e59e800512f2012c11a856f0bf62cec518890915a6116c2e692951b7e492c58d818501ee0372025c235167a189c2b6856f1676242408884b3009605ac2b1869d0aad09362ff85fb1379001600291ad168903762598585218239e2002c27312f2037449e86170c622164410936b128e185c31888591042541c4a7831b000908fe4b98f1d162905e62c2816a81bb092406e91ad047d037606e94bf047e219c08890a512e2185431888591042549c678842712d205e4499423f81ba2d041278acf15aa093400c88e5150a08fc13ac96d1e361b3c2eb8522849b04448528ac51b360932131c97312f625b44a4424f849203745a08111214a117479a82d7049d037606e82630492189c08886b1214a114c13a85cd244226f4a7a89b884eb248c4a985ff0499037606e824884e717ec4c040dd8222429431386b104c646b406e892b124e1c942fd853081bb17fc06e861504e9098e1318acf0bf6185431888510fa20b54542927504e626ea16acacf0bf61854318884f1d0a001408890a523c22b12131c26304910b4e3a9878123d648ec33a86e70caa1b1c8b94267818e236a131c111214a189c35882d304ce044485286270d620b4c13185cd0bfe18cc42788511d0a1f4416a926b16290b568f082c885a7098c4b989490bf6185431888510fa249d449482738d8a0922133c9d70bf6099a131c00502224294169827305aa275c58a85ff04c50b562fd94c7000a044485282d485af173416ad26b16350b4e4b985fb08ba093c79a42c9aa92273a13cc5cd07b2559a13ac7e7124d09ce8df800484df109479941798c4e1a9c0bc80d9019a1a24937822682f3189c35381790d1e49bc344823c82f311040bc821084cf273c131c5cd04a718545f0424f8e4a25aa126c7251e69092600c8326847f2a140608ace847b3a3c2078d7517f50706126803b006e304a0dcc625234104d67c18be6825715b47054019800a0c3c00c40739de601cca9e41198d3216ca06bd20d023102d6376816a809317b46b140259bf6396a00cc019026a3adc0028439016a00948c090590032359498588d1009212cc0dc8dad118e09dc13c8bd7120235da024d4cf0149009631280b51d6e001431587790ea60094259812b0092143ca888ec10c1a1e9c2be90130f8e217c06b850a825710e482c84610381012601280192a0a06e475b8005016a4c2c46884b3090e354c8ac88c70a06117c360856d294a04aa012c62b0ef2189405a8eb70032001435e88d3047a08fc82c83e300922ecc01290aa847f006431587791d6e234c35e8005090e2ecc6a9423d8c5652cc2c7890d0d5e365a0e0c1b320b2446c35293bf0b7106e605a84b30c4a3adc749812b229205ee2d981b3275104ae2598005016a4c2c00c85ed29764f0c07b856d0167232422f80b2816b02d400c8005087205ec15295051b6e04ac23091c309120f741f7417b816a006400284391b5636dc095846109120f7443d412b8032029205aceb70256446c82c926702f6028c02e93b7097202d20bdc0191b6e00142438eb7025605ec4694049a0b2499c3128481090e1d4c21c8f9f05be0b4c5d68c61074a12bc11e804929c21774887876c82f735b462c828104f6367c6a886731fb504d69d98e7f2a0904ae00c8eb711a236dc00284871ada357c095827518b104ae05184b31ada0eb46af851504de500c0188d50823342949f48a02816b4314350826681671d6446440a5a4d623fa039cef329e1012e25990c10095018e3b286b4809712cc312816b1baa41543644019800a0c3c00c40238ea647ac30881c080333adc03180230f4e4b0c7e984b30afa001400c843900e64c2c0258f4d01164a847be80b5014a3f1c53f824905be4df42ee9149170e3ea2052d0b909fd01ce75b806300461e9c9618fd30afa0064039940301d212640188541217206e2039ceb700c6008c3d384b30afa012a031c0230a1e189475b800500e6150c031909b223615aa031c0a5000a3adc039854300c6008c73f930b0d7a006415285330ada02cc12482df049d02ce9a18ec7140102960028eb70046018c00c82a50d7a026e1f48dad0e36) (ReplayFast.packedGroup 6 0xbdc1ab8a0b144a10941acd1e32b210d5e085823f07b24a5454c84252a1e09e440b856d07a90b4e085823f05220b4a17bc44d08a22892169c61508a60c1c594929514790a460c180b5000a18ac169823f02161854229830716b508fe05a810b167d060e11f818302160a4445c868b23590a460858183047e00140eb8ef50bfe00644628bc5141508fe05a81830032042c00289051546275c2ff92430fa2214477a83571459075e21385ff0c2e11440eb862f184613146df4183800a042c05a8183021e4294188839a830702d40858183047e53dc1ac8356847f08fc42794f706ad08fe00280b50c561ce43c0823f08ce117c30a8e891d0a088410f92ff0ee603dc0c287210dda516476482f7052108fe22f80b50c561e0430a80050216538c1ab884f10b208fc7448e851042088410f92ff0ee603dc0c287210dda5164139910d076a2cfc8b1848a86af185c756423f90b220844278e89016a042c30b823f06ae0f6493c439b873617fc4eb89d113620f6421291e11d02543a1cdc6151d5a0d6642c88210b9a49ac58a854713a1060e1cd8a2c816b12340028ef5021628ec0c185cd06b215b4a598c2d01690d6631583590c651236085898082373af443f8e89023502d622f80b485af109421188d684c73bd4002410b800a3bd408541798ae654a2085c179021624f20bcc617021617ec32c81790032141c318848d003218ac22f826319ee11243088edb06c21bb416b933282f3042c2a1884f0cb2001431587811d0a481c37681790a65196608581830a0e18ac0c185fb0c2e18c41acc359109d168e3e393708b1f058c0af80028a87185c2fd80050c6215b42b7897f022613da277c425289512961649370891b216441088510fa2123493a8d371251123644e8921108a2522131c45f0c2e18c479a826310a22164440882109de34dc4a8443d8ae625b216fca110d9e2922085c10b05be290a085c10b14850fde12d82b28217042c427862b06b30d641eace8525fe1c8490386ed1d124a7407b9435030a1e821acc5d70b1d0b5e05794448593119c7ad40c79162031c45f429197964114139410b82160b5c2fd94cb25e9042e085885910420b5c164800505220d641e7c42507b2543a1acd1bf14210a462fd83110c2a114c14883071425042e16b8183145d0416082810b00290b5e2fd86171d5a0b5c30b884f1d123c7459642d785be48c4164818305ae001431582d388ce07fc18882d285af060c3158783298e369a0ebc42705ae129493c87cf03ae436216bce75084e12940ee92788593060c1ac82d714860b2416f42d7948600142338359030618ac3c082df109e214442c87d110420b5c1998315079e276c2288479282a0f544d143cf879e49d48b18aa4879f0ed48c443598622001216fc6170bf63ab216bc31504e50b2642887d10b9a4a5416483d90c2e17ecab8862f10a221643e888210592458ca878425135909d6212899484e70fdc6bb893f079e3e5a0c1c317000905e6089817882d715cc47641338966116c110821f01ee06142b28dd503060b5a060ca0124d22842024c45d295900160248adb185a01244c08049000a243c2e686150c5e213c744935d1472499c759404b86b21f3a002c04915b230b400292e5009228ec024898500920014025845d0c2a2d7c2e6926b087a4b8ca778b270e4206147f78b05260a279c30882df028e085a025c005009211742e6926b2a7e4b8ca778b2710a21c840c288811fde48745824049818215cc48c8049009600140998ae712b63c6c9728889142e2044a9f4133809203042b7856d009617ec002845d25ca09cc30a8f1b10fe220474282d50a4e28da05ac1330169012606085730ade15b42fd82750032235446e889d08ba189425980190b9a08d4aad80b524d61bb439088bf11b236cc0b593c31ee608040df804884eb001413a831d151109d6060856f0ada17ec002845d25ca0c7413a427396ae264c1398a4884eb2ab44a78273142104ce30a85a28183012c0998659091a030457385fb04e9123632c81330a86012c24688ee8cb304cc2a18019150d04ce002804b0a8604ca2fac5cd1295123678d8889102236dc3194133803217ec30a8631109e214474288810bea1e742f78627091a17ec31888530f6a0304099448d8c561de455e848d243a47844da8a93165a0f74aab45f5923a3c6c47045f3818253b22f7ca491e3628422a1c5430096161431587791b39175e25980fe8b331614a1545438a46369c315804b0ef104a64a78f1b1325012e0258523009604a402585fb000a4b942a1856d0ade2b5c16f8a368a87150c76d81471b29150e2fd800525ca16642a1895a8b3317ec30a862f109e3a2400292e508ba33a418e831f0b3203fc94e911b1225150e319884f1d0a3a244e08a170a86301ca1a92ff0fca2b0a2d1d4cb09ee117c3e940b38b2e0c741ed404b8bf6001402580190c2a02cc2b68573115a23b42e6845d0c5e02d442888c90fa21aec28a40b3896617ec30a8631109e03fc2d194cb0bf612cc30a8631109e03fc0598a168b47168c2e6898c81ff3a147448625248e50d497f85ed01fd02ce2fd804b09661174aad8cf70e421bb460686150c62213c74480b3119203dc98c94348b47012c00c80050d7603cc2fd86150c6221443e885151dee32da28ac8bd24ea2382099c13301ee4ffa025c585000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac79a47d58bfe39ec54947b993de109c61d88171d0a54ac8c98721183e2cba394d19311f91bee1b287fb160d1b0e4db93431e2d1a9ea839529102e15cc7429193164919862ff95ae88e30014353924f000a1bac0de93de829f185422684290bfa4744238814f2852198440b86c31d0a54ac37d872910b91ebe21d94a88f4b02340f5886e834b0694751478788ce462213fc79f0f0d056e202815a84fb003400481c884f71e9413f827b04fa328213fcc7b04fe37fa3d2cdc51b9a0a04636479f8f3e2f442af479f89b6139c2748c8483ab344468181d518911e4664b89fb09aa322a3c3cc8319291dd601e84a0838b01a40e2476d82a23d5a127c61d049d197e95a865e8d13103c20a83e50751042683e85dd0bb63c34113840d02121a24924815a8ed7023483e472783da0254a1846ff880a37e2378c3dd066653fc35b92910d2e2dea377c04911211a9630686a488f70b0416c847a82873b6c0d7814303e91ab60708c148d4b1a3c09ac1110c52160409a41bb8222160431494e9026b3ffc09a8f94821f043c852862922be143c2c08567037606d47ca80d120f6509c79484992b611a3e22193f8859f0b3c3d782cc870b143c1c246498e4234fa2c5c0f72af10e163e386250b02569c7ca8135097e0e1225cc45128ca505215fc3eb03d9098615f826124d90e160688f4481c3038428785810b162972116c517045905c6308868502e21c9a0e0c4490c2247bc0e04331812e07d2178c73516620002081c103012a1d740f642ed879a4c1a142c0df0d121a3c0d484b885074b9ca41840f034606a48ee907c8463114ca48407d8f021c9a022c6031741001e213861d08a611dca0288171032207435295731d123a143f980bb018a50d4110920725fe053402680450de21bbc17682f10f22001c3cf878f070a1bfc324833104620f2414282830d5a01f23b4ce9103e91d9e8058fbb1bc918d61f586348ebb05bc90247598c223aac393d1eb0f8648ea28dc5850a350ae615c91da8dcf0dcc3b093148daf160c36b46e58c3e198a2a2c45f0a891b76388842f02751b5e2598f731f4d1b4622f86c88d97090c00a46c99d2a2212363cfc70b291b1674382208d831c8c4ac46a1a7561a8235dc407057a4cca358d469113105c6220931102e2250c10b44ad876e0cbc25646a58c06544a350d435253a4bfc0a680fd0e4a067a340c88516c519d62c1937a8ccf1c945c0465fa2b20b9a32cc4470dba19bc3b645a599b62baa2afce1d1c9a138c64b4547856e119c5fc45438a1a1a642824533829a2f6a283c77b1b6113fe64088e8898b27940b08b0288b317341ec92f8831f170c30a84590e56063c2ea92e2830f11940c340c181822d62245c4570e4e1daa0c7d193031e122a252c5cd0da112361ae83f11a650ffe1178cae879f0f74863439387f24b421bec00517510c1eabb8b6885a70af416440c1818217ec00283ff018217ec1be82d30182001448a83930bf60c1c2fd83cf12be52f45ff4393818200142fd83070bf6541ca578a0f297a0e4a169c2d3018217ec002837d122a46fc51489f085a7030400282d30bf60df2169c2d312290c1e40f881121c10b4e2e684530c2a11bc3158a29060e0b4c4f943ff8ae62d8c391853086fb170c3918bfe86970ffc1a540c1800a03045b181898b8618ac0c4423391b649d445b422988d2061a0c4c7811b4d061e9388bc9244d03060c3818904661844114848d06fa00145b185fb04c60d944278e852756285c189836510a61ed42b980c086fb12341b2884f1d0a17ec0028b63275600145b1826306f912360028b630bf6098c1199271244e23242328bc889171cac2d24233800a2d8c2e1862b0ef2369a0c4c18704660e6c2e186150bf618bc42887d1031215cc28a4189873608cc2458189091617ec30a85c30c5e214c3da89b524d2213c74293ab13520c4c4e0448b8bf618542e1862f10a21f4428a41898bf618542e181890c5d08ce1cd82330ae622f4993884f1d0a0c3c246423384663bd41cd848b123112369d588ec891718542e185fb0c5a213c7428189275627020c4c84f1d0a21443e88188873700145b14233800a2d8c2fd86150b8618bc42887d1109e3a14131823286fb0c3c50a4233933e23240c4d2d107f222120c3cb4506fa4b9400281870bf62cb422c81890b861cac97141898bf6291c85d9570830f0c7418b85fb000a0e6c76d80b7030e170c131823f142d061e30a8a4715762b9485d81fb08be0ad4aad94ef298618bc6748721030a061c0c480fb10a21bbc3788fef0fea2c342159485059a1bfc119439b8c2a17ec31586e90736170c131862f1dce17ba1cdcabb16d61b3c60d437d87360df497285c30c2617ec317884f1d0a464c1ead4af16350e6e0028b4925ca0df600286150bf60df41318a310bf6170c31788510fa2098c18e855e86fb2d241be85cd0bf620fc2fd957116650df630a8a470b9a17ec31788510fa2213c7428e89286a4bfc0c287211fde21321abc6ed20e10bde9388eb885a746fc67042918e6a0662131c45f29ad08fe391955a800b001424641838852114c30a956906fa11d440c8e8511021d74a95400584c60a4400c82f7000a18ac05a823f05221ce400c818303fe042c169861108923b6c9999523057a1292169c01909fe52fc42d4291800a2e640c1829105a646fc17bc10b047e) (ReplayFast.packedGroup 6 0x2c071818791ee259c30a89ed10822a4a071c01b00162bdc21d824d16c6038c4b485c10e4617f4aad40e38036002c57b80c100cb18a421d882306f64ffa025d0ff17d1002e00d804b00164b94071862b0f0252d439a8065296a536c73340658e462c62005c04b0036002c0c3930b00ca2d8a0c3c907001611740c3820f07b5061e22e800b030e2d8c107c5ff08b1061e0059105035a0c841f5818708d2498c9e494df0575061e58b8aa523c231d492d400b830e083c232920f26162d8c1f482010c560efc18c939f10561de49d588930f2e17043438629001605dc9ad8243100a1c34373946b134e1d3c63243bf87d20c9434381770577023c0fb423fa41e18ac3bc420f88ca483c315922b0ef1061e4ec82a3016b05d498885db1d4205c4220925f17ca10349bb83208097006c02580b525ca083c060828f13b102d6025801b057608fc05a818712590aee4f680b5047e030473f8368847f25e405a89db177e030205ac0b512ea02d41248b630b9a53e411f410988ca10dc31493ff1e1a4f4408b934f2b3256e4863938e816b10dc08482bb016a085c49642bb96c624b485d82bb11521c2c30a93ab112e20443f3862c85771194425424d842e02d211ac46507ba535492e4109818218ac3bc810913d9085e30790a90d72085a084c4651cfe47d4192404b8096006c08480c1041d0426025801b0212083e97289748213012c22e85ff0b02042437682348097012c2ff820f2176556c39183db1575083e30a90bb041d012e00c8ab70c2a012c107d2591231012e48c861524aa15b422e861524b6012c29140658b8217fc11f401b8036019456141098222083a00dc0650036042412681a91395093600d810900ca146c1df410980ca006c084824d0182259a126c44f049a48a44e5424d849a0aea084c0650bfe042400280c112ca103e2e0823e8353044431492e72906100c0d181a9128612bc11e93f6877f52c4a5a8427160a2c345778ebb077e2a4c18d8a62850b1b4c8c78b2102da177c142437da5ce103ca4192e923b61daa15dc271022218a42c08fff139a24944e486ed0bfa56d2126c62704e204442c092c31ffe273449289c30dda17f42e58ce88213113c032801b022218a42c08fff0dda109c126896280cb006c03282bb06fa04244df437d86fa03044ab42bb86fa0aec07194b511050aee00280c105761b044ac437d8a360a3c4df8a2912ad0aee4ab85c315b90196032801a8453173449641aba4ea2532032c06501c652d40b8c735026b08a400041038b8227aa071c4690666498c1f081ab25be1a14081406580ca04d400280c12176038c8df94f72ab61c8c4c840e38c5601942378781026a001485d80c101c624c40b887351cce08a63918b78826b0aec03240e381c600142e094bd1d76260a071c615089e1982032c065297e060c28f4065845239fc03289310452113c07181110c52160409a8fff29d21bb42fc823480cb08a42278064845311bc315877d06fa0a3c4db82288a3f03044c942bb88de18ac35241bb8dda0a7a022c4270bfe01148cd851f1e310196071843f08de0444314850f0b023ffc7ca869f026a06ec7c18fc70df20c6c2a085e10576488c98d8b1f02ba128c25b806507ea4d4228dd4b5022218a4a4181a30352146a084ceab2402036406681088a3716047ca80d11ffe146c83d42298c520444227850f0b02159c3768228849b17fc30a8ce9285254940ee954c845311dc40188168037006c560801b049a08a2360c6c325e1093673083db0d8248ac237862b0f72093440746c19cc20f6c2e0801908de18ac3dc80c10d8225542fd8bfe8453006c73083db0b8255a4571401b8452006c47a422980361bec23787d51cc20f6c0758825018225842b9956504520d72407c6c32ac11f5622787d507b6184c2e0866113951f563ea89c68df7006c37d88f9089e3d2c98e46fb8036113c37d83db0c26203c2e088270ff652fc78b84291615209e41d88591042340423c83d912d1203e309844f0b82198461889cc8df7006c407882708de2bec61d881f10221c1437d48278036209a41dc6130b8254dc585482788de2bec413885b0bfa2c2a413c70512d1203e00d880f0e0a2732407c5ff1cf6060c54a48058ea6203a361c6c3109d1fc69d986611e2e109445947e58b822d8a00dce6100361f94915862b0fe253dc1ed844f08b11fc623787b88fcb1f9473047e78ae626023f2c01908de1f8e315878117511ee630686e10d1d11c655b870713d91166ab09463109d006e238801b1cc20a8c38283db0c2622bc6d5845888e3006c48d93b30305006e238801b089e11bc3dc931d0e1a0a8ca0c87e28f733aac2ed8ea1219e52fc900846f0c560a8ca1d877d06420fac3f1941b299a000413593d9154205e4594401b88e2006c1ed87b9089e17f430984290fcd1ee63dc83b508f2205c361ce8523c9006e2388705089e26dc23b88171d0a006c8f28b62803706b422789b708ee207c40888171d0a18543b986ed268618c42b685750036278c73d8aae88e31b0c237862b0efa11c45d446c38fca11bc315844f0efa1b0c00c8ba88d8718ac4db8477102e3a14361888510a91b0e30a89b708ee205c74287730dda00143d393250d851f9e2e08f168fcb109c2ff844f0c2a1c1c78b8477102e3a142fa888507b50efe1df82308fc74704a06938a8faf)) (q (ReplayFast.packedGroup 6 0x15063158171067e30d40dd42ffa4d62a7a147c113258509862a092c282e30cfc0dd862b02e21e045d48da70dbe148a0b8c2612176369c0b883dd0666098485d862b067e06ec2318437043e56743bc860d06261bc499f8bb91ada1c543899173066a3c0452b8eaf030a1c847d58a0082e305c4130c21f067e06ec31586df0a460e046d38779090e098436f850f0c4a0c4c3bc8487177218342fb87c7051e166417f83011dd652ea147c6251f6616a481d828f1f2916660518d6d18b2357c69d8ddd03a625022abc04b27590986306831306664cfc38a87130aae0c0413045578666118c21b8b7b0e5e2ee486145418c4a143c589452da89a214228fc4d31c7914560338f128a2709049cc44978b2e0a4212ac49721fe09521e2c4310bfe082a19ac333086e3c046044321a5ba553c471428f8c1a1d4c287854f282617dc37b86f50b221b6436d865680a301442da4277857a144a10fc33f1dea06ea0cbc1971a8906ee0dd898c825304a44c241bb800e002ca058a42832317ec22c4007800e2d8a085c8bb171e246a06cd25724e902ce2fd94fd0ae6231a003cae1051e001c0c880b3043e146408583e904ee036421b862b0ef2460418f9059037509de28c821f0dd217ec1d3862b1222306a10fc0b30a32042c915845b07d209dc4f6821f24ea2ada10fc6170bf61f3c3e88e8910a2087ca7e81850ade07d404b8b5284ef17ec1d385190c5614543e787d101fe510c16a41bb837609dc5c78a9f2736293a13bcb3527362a0a0ddc5190dd227d44da89a9165a1b3c1e28d708323001c0dd828f15c214b41908b5908b60fa406c9343066a27b418e831f0b0210dc31587790d7a46046bb8d9d1b5a41640c88d6509ce09dc53a432187d2036422d854129ee0c846df81852ab649ac3908fef164d0c861f4851f1816025c2c2832117dd0e4e2e48b5283db172455541918b020fa48828617249618bc07b884f10a207b415f8e890fa203440a5819117ea05746a993db14a107b642887d1109e3a24218954f041602dc1c940d9a20a05d490080cd01b2250c610808703d914b6003828f0376002c570852d0032185c48c89ed128a2ada296c0190c563aac86785df24024d54a228fc71f0648ac3bc871722fd06ee14781bb000e2b84002858108b614b400286170a461f4c961452d800a47b425780f7070a569c9a1852c895f116c227924a83772b8400281bb08b612ba0ddc019000a185c6db85230bea03e43d382b5037512be25789190c2e4d74744884f0a5618ca257c617095d15061f49105070a043408380150eba02340fb45338182260a296c6ed1809147e2e48b4c854710d430b924b1b7e18bc77482a289ff4d0c4db8f98895f4b0c3d380f70dda1b12245c5fd0bfe268213acf170cc209d223ac5ff1339075e2fe8b6881f717f452240e1a99a44ea003cae10492038414780071692116c30b8475020617fc0eb8427244611dc40b88191d121f441108e732a2603ec07e814d1f2511d65a4845b0c2e19844f540dd818225da003cae1051e09240708007168a03744f6842708b60c6e30b85c916d22d4c23a8e89044239cc07b81850b31037606e85ff29c9037638289f4800f0a3c30b8ae1049203843158b4513da03740eb81fb024a2d6475d8ab70636001c53f40dd8c4a1d4c22d860d070a160428787b901ee043408387810d1e1f1c11080d1002a1b547448f2901ba205c24c84bd2a0e14b4556444f8bfe27b21c2c6250ea618341c2428f8016290a070c0e1089e0a3c97980c113210afe3128581242903865b182bf091611040028c150b020382227d2f3089d0afe88281752402036406689431842021c15f832281c3183c07082650fb636ca245d22b089f0a3c002424984922d8a1fcc5ff077f439cab0439382ba06420b5c16b09fd06be199844102ea48040d7872686f715bc1294335812e0fa460592c3064305dc083876885470134299820a83230fa421b821f0442061407b81ed0e4e021c04684150a264cea0c7c6171d120e0c7398221209e30740c8818e846b065c24542178c1e1d4c22486ac831f0084001418797a618ba084c88f181102d62fe917880371684000400b8036002c0c3800b0036042405a818f157d02d605a818fa6164d6444140b58c2a23940c78acf0ae617ec05a801916c61704316884f10a23a143e882a3110a0e4c4dd40b58c2a23940c78acf0ae62a1492a80b51375063e5688465241e18ac3bc846526160fa40c7939f1105063e306930b086e18a4343850f066a4dda084c01b001604240c3d2e515a104260058ac30642002c0c38005018225544ac889f0bf605ac30985c104a618b44a9884f10a20f7474287d1021222141c98922830f256c0c382171cfe0dec1ed88510fa2213c7428437137e17fc0c7833307ba46f444283f904160834571815d016e1834370937d218d063e0c78ac6842f23ac0c38235042e0dee4e0932715c9085e42887d106f626fa0c3c8eb0b9a00640c38437042e26fa1bdd25b150d0c86005801b15a508d637582351105061e30a855681c7194ca28400b80164b940c3400b80160f6c0718019049b4d64148400b81c6002c0c3930b064209345b1432181c618ac56483690ef10aee05f80bd151d061e005801b15ed038e00580e3030e0f6c126c45d041e272a0c3c9671cfe0302071c00b030e038c1b4832681c7) (ReplayFast.packedGroup 6 0x53e422f954b0c924b8a080c1292456029677a8101141a040409589b3014a053e2e08ab4814b040409581ed014a110c3a98129220a053c19983e127de019c16981b3057a00520a7c1011536199c080814f154905c61df8aa6825704ac08089b2825704ac30b85ff0c5e21443e88e752a2600844278e891ce6053442282e9058d04ae30b85ff0c5e213c080812902e204ac0a7953482e3029408085ff025205c40a7954a82e3110c3a9833307c2119c033823f286207da080cef5148605bc08084510252505440b8e8523ca478497f89eb0c92274a0b4c5ff108a11440c7410182de0ba419f8129039621142ff84510c2e5054911881710323a243e88e730442553c026814d018602e40b481010f5a1ef20b7cb45029f0c5c189804a82570ccc1f08786822710947cc40a58256044c05293430306237c18b8aa482572ae4089d3430226060c0a7831702563bd4517414f8256029477a88c6822704ac08980a526863bd446583171466185413a412b8256044c9a180a51236185c317885910420c5c69b8b468257044c9a180a508663e6448c83171689044e0898ef5148a044c05293431dea231c18b8183145d044e08980a5268622ec4f7831703062762089c0a512321f940858431022604ac228831a825753042c284f682170c5c189810a814b0494052816f024a04ac0a7831306e9053e0948125025605c4992809907d605bc174831313ea07d419a814e82e31f940b793432486185c22b414f93b6053c596416f824a3bd4094804b014a28fc5228a0d133a31cc92d87cf1d0a05bc231823f02e105be9a1874b04d1029602580a504aa05bc30b9259268618bc4278e8508c604a4ab18b63047e474c4e9423f84b62e2a0b7d34304aa012c1ef82fe814b4d0c05286170c5e216441083751a6e0e0a052cef50c2a4d0c31788510fa229144ce93171419012e094810b02de012c915827702de012c08593b302521d4c221823f01490b1ea1a8003253905be094810b245604a4025816f0fca44143f285c9058e2d4a1bacaa5108a26ca0b7c129021648ac0b786170252042c2218321109e3a140258753047e240a0b7c1290096042c3a98443047e3bd423a816f1dea281a1b8c6170642439c5b14321889e18ba11fc33307c2122a085c129047e1104095810b0c560dd4483423f825608fc025812904ef533c19087e4825708fc085804b025218ac13b844106e20dd409494db29f2530458b9105012230a425986252076145c2b585630dda04aa13bc04b047e09dc1fe81290c2e1f9488282c7264a496c22bd2550fa215b416a43fd825217045b181ed06434414163c0911852509c81d92c301e508fe11f82c70252433c37489111b410b1e11f93b3021604a4483843707d20ff430b862f10a2216448d88bb27661f44190888103f610d48de9299065a0ccc46f82c71026115c47e43fd9dea231c11fc23f065604a4220862b06e90dc60ba844106660f84a18423f821609dc30b837107fa118c11f81288917019ca1843fd93ba4964554437184ee185c085838306e24d0c30b862f27e2213a1b8c46302520fa421b8617268618bc4288881109e0ff492c95510e1a274c199837106de0d7c03343fda55a2a6a1c1caa524b227621bac3e9274909de77a8a4284ab3bd4506816f9d362672085cef5021605bc46384510c2e5044a678dab2b2611dc2b688171d1239cc110818501ee50ac3f2410b84aa05bc094810b02ea110402585c116c6441413b85f90bfa52fc10c80e70b92022c5aa42778252441430b845106ea2ae42128d372b26205c2b68e891ce608840c280f704ee493ca16801500be4e4a1bac1290c2e1144615842908ee205c7448e730442061407b90cf04ef15b4a1594fa84ab11bc77a810b0252433c064416f84aa042c0949367016a0dd47cc83d702dd0956094810b02ea1104237804b1dea09541da89f9066650c2085c04b02520e0c24583fd0fca44142288617276626dc45d88df299e042c614890f08ee205c40c8e890fa20884a8980f7016e09da245c383136e0ff430b8451108a512c23b88171d12088407b85c116c64c9496189e487fb3bd4245846f13fe0f5c134438389fe185477a848b04eb114c13a42818be636f450540c9947229145178a0d07fa231a025c1290192012a134c99d145e28345f688c684ab03ec5cd847882ef17245aa416f884a2942025cef5025218ac0fa81f702de05dc53f82550ef21d4c2218067009606c42ab82690c961a6c99e8f9e84ab29fc09481f702ee07d46d38c631aee095419a828107050cd60d987e480cf0ccc9f782d30eb9012e0e4833500ce012a1c1c5151b590b4e10282d2866b3e7c9d68067039209a40069108857b02440f9423384662412094c129067e06ec188812900320cfc0dd862b057a1ce419a8eb521762ee219ac129092e0f6a15ec129067e0c3c0dd421f818204a421f833f03760adc315821f0ef20c3c15e83db0e72125c5e582c8857b04a419f83110375087e18787b8829f54240a78383102d05c68f08a26825305c410f80c10e160e6cab08851110204a210fc171000a1f8c221875302e2001410f833f03760c5c189854106660f7485d8bb909360cd415e8fb1284a03c476d4541892e0e6a299c49710e106ae0028533035624ba0b8c1710a4615046d341718a8205c419f81bb051e2ea22cccf1f23b1))) (q (q (ReplayFast.packedGroup 6 0xe5c0b38451027a08cca2b84bf01fe205a119c5fb084a2bfc2e48f9882cf03f49138edb072e07cc93880cd184205b40b48175006e012c09e8a1d146a0f342e4856f0c66213c42c8e85104209bc50a810523c2114ca92952b1776289a09ed2271db60e5c0439271019a30840b6853b02ce30dc25d85050a1204f43ca829b1d3d05a6025803702ea01f451c8169160508c62b98a3883e7012c31581f300fa1df438d8db9114a2d9203ec17501fa012c315807c83e7012c0ba8233006e08c40f942338bf61a445814231884a17047cc41f38c2a009c51f862f10b2208440782eb143d05d60ba8b4482ef0f941fb4175956e1c1407e816f02ea185c2288d37102e3a2411080f7103e204474295250dda07cc1ce92c30c4a1e140bb41f38c6615b486d417589722d8a095c1831489040e30a8453184503f65a280fd02de185c07b845104423a2440b950728ae06a2080c037141903f601b804b025603f408185ff02ea07cc50488db15462a3430b8573020107ce01b812b01fa040c0ba80f3009607cc30b8231017a49546558b370ae6310457a8099012229b412283fe8463185c2ff82330f9e1f4474288510c6218bc2b684a92ac613dc5b141f38096286c4618491145905d607e8aa5020603f409581750c2e241c92c92550aea2cec96187e482eb03f40f9410393b603f608180fd006e1c1c4228a0c81fb05d4081812b11c2012c47b84510c2e109c2ff8f99244611dc07e816302be205c40c8e890fa239cc11080032a2505d60958230820700dc0818235133e1a2c0ba842529ee564a0bac04b135656544d84103936605d430b8d37103e2044081869116c64b0c9928320847f1a445b14235825622f2118c037118d08962e48afc84333a2416341f98bfe17ec4cd41f3806e28ba095c12b168906be7448e850cba50d20d4c04b152105a660c8b5a81fb05a421385ff08a2185ca839405102e488c1068e891d0a058c0af80b91ce608843b8859f01fa061e5c8902c82d307ec2568cf102d2205a0b8c451197904ae55b816f025627b40c7845105da2d62095c16f0256061c0b8842708a24d8422886171d123a14739952b0ee6167c37695a7156905c60b7812b031e109c228861703f604942c081a902e22b820d4c4270bfe114430b82e91a6e205c40c8e890fa239cc110820b0b1e08320c7c04b1611061e21385ff08a2185c1728dbf0c5e0ed40c288510fa241b4105412b82de114430b8103136634dc40b8e891d0a1604739952b0ee6061439086ed0f4204aa0bac037133905c6a8382b5102e206491188091d0a1fd41a0877306ae0b3a0b7c0371485056e211861508a656aa095c69113d5040e02589c68203123c31840c9916a1a4445b4049877a0cbc258403782023bd40058103025652fc0ad8615006e11949858b630c524d647868185009203242b98eca81930dfc5924049a68e2cba01bc1031dea04ac024810102b6012c38d800b0c561df40648b63035a00da0adc00b11be243c475891b08ba0dfc36488fd24ce2d8a064c1031dea04ac30a815b0016012c9ac816f154a2a6c7d180c882df52fc3538b3d24322d1a0adca8715b210f4571403797ca05cc15480371f39050600681730dfa0aa2095c0490206012c315836900f9044ea4581130346219483e411388d60894786816d028217940ad41038ff60122080c1a90091029675e8b46809327b4052930b1dea012430a8471154a2b4492d925508ba1f3c2b685751d0a149c59c404993da3bd4052930b0bfe012447588df120e1174a838615102e1fc4a988e850ada149ca6740a593da029430a8101156a1f9492c4101a6b2040414a8a9a8203185476740a59dea002c4f681f9009223ac48a80a511bd03ee1f29232809352bc07d8ef525ca52d40fc800b0a3601245958ab515ba12b45a1404983f201240808a9b158e3aec5924101a3263a0467840fb9dea002ca5789d301f652d44f540fba32622644108cf101f5012677a94af15a22c5c02493bc81f74b944ec40c9876e08c2052d35911fa1bbc3944049954a012458b404b867e012c00580070c26032405280fb0b2e28fc080862e814b032409480a526ce4d0a064c33f0096002c08180c9025248ac4ce410381920cfc025800715c204a4081922b014a15a44d995072a8e205a085c0f927b9040e02580c9025248ac227833f000e2b8422d810b08c20ccc2cb810302520fa430981868217165c08184590baa08d44e94101909e3a149d58ae0819317fc19f804b000e103c57040a5867e012c00380a515c102d62ff80a588b61162025c129014a012c095810102de11bc05a8ef501920c5468b40c9825205d46088819110217bc51d404b9dea02d408080fb02de04a405281750882012c1f5810b022611340648a0d28f628fc6338b62822703ec0c18a2a81933bd405280b502de11bc080804b02520fac064910502ea1104927860f043203540738c210225042e19994b9075902d605a810b0fc904ae1f081ae821702d40858129014a1bcc02583df02de10941ac8b2c822702240f9410b825202940ba814f03da1bcc31a804a816b02940948113025604040c7810b016a05c2095c129014a04ac089c101021608fc9b38112847f185c09494f90c5e213c7448e8508be4b8ca1a8721030a4bac8c88b2c8257040408580b50255063e2fe8ab8816b02d455c412b8252) (ReplayFast.packedGroup 6 0x170420091a50ada129c07b800110ea159203ec003009a030422f807d000604a400280c1011a25843488982811b000c00280c1131217ec1df804c80fb25cc0c880dc809b01f418b8003009a030449b85fb000a24ec2a2845880fb000c0b2804d8006001406094af0a65012631594af0f020fc41ae87232871000e01b83110005001e216885128de2162001c037063a001c06580370c561e04026800315c201240678af70bfe109c30b81831f32564c588808d0ada2c342238132800701345a280cb085a185c0e58125163a0f34010881710320e943e880028093117c024404d806e001c2c28a430506036c1be4049841e032a010c61708a20432003c037062200dc18e8007159a18ac3c080cb0bfe00dc0108459019e17fc22c8b3b160201240268b57054a2d3a010c007019628dc59d842706b252bc5914007806e0c44003831d006d001e0108615019617fc01b81cb0b9202ec03e8ae1000e11741518661169502ee2e485ff0c2a18bc42c882110a2220417580a48043185401b862b0f020a9406585ff039604942e480bb0c5e213c4288e850fa2001c22f8dbf2496558c0678003028e2be2001ce851d1217fc5ba955f015200840af8002800f185431788591042213c7428a3105d647940038a208177172430a80cb0bfe00dc03e862f24d6216441082eb07a9013633385ff08b2109c30a83cd209e30741d294c5020602ec062815f009a061a0a3c5ff084e564c7cc856f0b7e033c11240038d42000a086c3cd2989032e01b831d0195037e2c9824a81972d144f6803701be1114108816d231e17e459091bf25e6477c0a38037029e108c0658015021a052c2b69592829f00dc0658015021a052c2b68c2b1615051e4f6803701be1114108815d231e17e48df92f3050a28844458a4880cf0f8403340dd800a03720a1d15b0cbd008e2228022827b0d7c16d412b8a46262a08dc10d057d0416101854681fb072c10f40d5867e06ea067c33f000d032e06782b88183072c06040b984023642046c61d0a41008e0ff802280fb0c440054049a89e046a01fc73f1b5d00de55b804b0c5600dc38d8b0916d21c440244037831e10ac07e816f0c2e07ec01b807d244e05b476d804b038200fc2b685750ae62d4c5ac878b01aa039c25b808d15c20ad47b88b2d07c60bca046d22702da49c418984c1207629fc3c985650602352201fc07d006e03f476d816f016e5624308843b007e18ac22f8799234e03dc5b180b90626032c999950b294a0232065d22702da3b6c07381a7238902e601b807d009607040c780cb01721d62065d3290173210c53f4037806e290c07e861713da496c92c80b901961f3a07ec03f12310366585822f1501032e0d785d716c502e62959254812f1894028408d8a2e5112024c7791b7100fe03e804b009247b4046803f0e361ba404b83ed0f5e2da4584957701b1025e03e804923da012c05c808d007e1ba438d809703ea2da458495770e2217047038b63077a06cc596403f812e10ec8f681ff0ea6489c9388edb0a761d640b680cd1286032c1f183ed03ce11fc01f842108f6041425b850900da1a6c3c940cba44e05b476d89430a76025c0fa8069028e1412046c39301710126024818f00fa02341f183ed0c2e2cb453f91b9012b0c5c570408d80fa01244f680cb031e012c22f812b012a023407e8461256605740c083c506722d42095c61703ee07d40ae81852ada0f1207ecb2d14fe08bc1dc8d4b2ab243748c393ac8093032c0c780b900fa00dc2e48a35012e10ac024833103de0ed41f183ed02ba289c4ff832f23c208bc4464049830a06cc0248a2681971f9405c40c38c2e14b431740b98186032c03e804b0c5602e48f6843b062e52fc3bc831f23021ebc07e812b291a0dfc533412b8c561de4095809720b2091c541412b8c561de4a468a7d14d20dec53c40fd8c561de4374804b0a7a36c2061c07d0196012c05c91ed038204f4584831f0d7a04ac2fd8b5314fe1abc2b7822f07a2094c6e183e3165902e60b786170196165c0e5818f0856113c4f6862f109e214474487d124d650d494e820d0416013405c80c302be067a06cca7f0e2208bc6e840cb82de063c06585fb01b21b745b140d996d200dc02580d914862c245b1807d2ac6224c4038ea701fa2cb206cc0cb02de27b430b85fb01b1032e03e80cb025747b45ac40fd87c6050a065c37102dd02ce57893b1161d01f60598aa5016605d4025862b01fa01f40654101aac628ba07ec0b302ea2cf2065c6e90f06032c38d825d1cdd032e3678b4a816705a407e81010c2e02cc2fd80cb02e204aa065c5fb01fa040422886170166012c46b8573074e18c4570884f10b23a14410936b1496478454583e504b6032a095c6310ae6238207ec101016603f40d48c19157103f607e810108a2185c0598175156217ec0958423029e04f40f695aa829f108c2288617029e56aa095c0b30351040608080b38166185c0b485fb03e604ac0258179084a2c7440f88110c6215b422888171d12088407b8e73030a3a141e694292a561bb43db417989de23d2059c12b02d200dc025817905d6207c40880b282f317ec0bc88c0846706cc752416786960b32095c16903e6012c0b3812b046617ec21284510c2e0f3418d8c22846751f4585412b82ce05a42fd80370255059e07e816903e605d402592271db6)) (q (ReplayFast.packedGroup 6 0x8c0468569185e11d201bc0050033000c0324007804603244944005804600149a1800b0c2a18bc42888590fa2208400c92732abe001c4c78b8d068e4c5c8b1894b061e25d2003c023000a4d0c30a862f003210b4005803701d601f42298103000e0f241868a8080fb008c00293430c2a18bc42880191102029200cc6150046001400c892d105a27ba00cc0232686002c01b807d0846040c1e4830d003101f601b802300160c3c4ec402780462762002c615000a009c1ed8045004617fc31788510fa249ccaaf8b8d24b2252a032c023125900163488615000a009cad988a912ea4964032894a804f008c4f640058016001403e8107006d006601189a6800b008ca7b86150c5e21443e880190d22008ca7b86150c5e21443e8800500330304011804507b606aa002c019000a0a4200cc01901d6008ca7b86150c5e213c74280270182558c49c40eb80fa002a00cc02329ee185431788510fa2213c74280c10016241c00c934b020101de3a985a2804701dc01180fd161101de07580770846008c1e580c10c1e07fc005861528521bb40868a430c4e143c8af81210f4e159ca0983810a9d043611f807681d7008c30b80770796108c93c88171d0a1144a6280f7074a061423780fd001618ac3c09429108e1bb439081cb04e635dca2c83f080ef050401185cd00163bd4521810d01d6008c03b8b6300460304307800b0a1e051c427945f0c6615b45b48b530ea62f6413041478c4a008c060850f0c1e175c07f8381097e1f1c54e407780163cfc0c687d90f960c4c03b8a7e821b03ac086891881d703ac0a0c16f004503ae5a3802303122d8c76d80230182183c07e81ff0c561e0491d91eb0db614a40dc402380462632013cef50015008e011814701d6114c005803716ee009c22c8044823728b45118ce706c903ae005803716ee01f45184023828e011405a85fb27622c9405a85fd0bf6008c5af40b5877e0112011c023001501f61878036804700dc15b862b08ce01f43258c33004501f68768611056e11140ff8467020a1d54a298ae92846097c08f834880cb0c3c0054045806e000c1ed400b95c202d402280c100fa019430a800b0b9a0c82005c0b5008a030403e8065001621443e8927313d901f6022807d024a03ac30a80b50016032419085c30491032642880c910b103ae02280c10a1e072c05a80eb0b862d8c291857d0f464f0c9618bd909661d5c37c869d022e36ea075c0450c2a03ac03e80c1024a18bc2fe8bbf16d103ae05a800b008a216441090ef168903263e8882124e643bc4ec407d808a185405a800b260a011406080b500fa019497288bc80fb18ac3c08045039602d4005833f01d601f420d89ea80fb02d4005833f00fa0322075c045018202d40058271029e092206ac71118e6252a022c98d016a011401b935901aa04941ed930b0521035602280b525ca046a022c98d01aa011407580b5001604940a040eb824a00dc1ed80b500161a4407580371696041e315921a81d7049401b83db016a002c3488125006e0f6c22e820f0322275a022c0d5016a002c0758107008a046c3d586ed12ea51c4496411b81aa03ac454404588ba185402688a711360114451410781aa03ac30a80b50016041c08d8423115a1eac37683cd2851046e00588a312f60124088838512ed041e22e804d000a05ac48a40eb88ba000c0b2803681ab02d40a5898c816b02d452140d1800624e205acae101d6000c06a80b501a205d402685810bfa098c5b182d50fa2467c58440d1816a03ac0ba800301aa20dc4e385fd04c60434068842915ed034602685810bfa043413286cd0ebe220498082d5168502d60758179030e17fc00180d5009a02d42c080d1131e2d8c16a87d1233e2c2a068c04d0c1a1d4c2ff800301aa1604287817516c60b5408d8625070a1f443e380f7020e467c0688015095e48e42e5849915fd061e0bc80eb0006061c0c789eb13de1894026811b0a1e1d4c30683850f8e03dc08380d1095e005491c85cb0932277a0c7c0031261061e496844f04c505e6075810d000603540268179030e063c5b18199042e2c420ccc45b0c2e013421183cb2852162ca62418f809a000c4c882171325061e0868179009a2d0c10b8b4682f32d140ba8c2f161105d6001898c8283050401b41719336265c2b987d682cb05941ed416f8bfa1854252416b818206444534169a04e06620a7c691120d03ae5218ae11232053c0b491cf0fba225c90386ed1d12213c22d81d7089e03ac01b898d28be2d4c3d3868082d324643ce856d2a8a473c3ee889708b6185c0b4852302d6149c5b1416b8b8626320b4c0370b820f6a0b2d3b308b1053e0a78ae1000a03e45b791a50e462d720a7c005122a053c0b591a6829f541422d800508b22452033c43f07c20b4c0338333218e4fbc365414b801e00da0a3ce7f006d006649495a312e500160028019006d050633f83da82673afc000410da3da013206ec6251aaa1bdc02840298d360eba007c10d02da12ac06e800f00510436590937f081a11141088a7304290376314817302da12ac7c6823c81b726bc55140cfa4c22f940d6814081971f445ba40c59f36462c10940bb9aa20d0c6884049867e4b942cb8003009102362e186130c5e216441095b304c643bc4cc407da95e125a026c07d062e000c1cd804d000600141df8723234e) (q (ReplayFast.packedGroup 6 0x3554243948e8023001c5b18005239606c4005860b1e4e39fc30f930b10fa4714a0e91b1097e0e0424f8e7d016e15b433181ff08c20f8c17082dd03ea0e7c0378011004f2da43888b0880432a043888a6080231af438d80210096013400840218d7a1c6c0138f2d0023391471584c91cb5002e00291cb16420044005903b000a001c5b1861f0c1618fc3bd800b16ee0adc002800716c6182c73e80b7239606c4793856d088a08540ff875306ce50748d884bf01ba1cbc396825f1f160c340318d6f00da457403780210096018c2228753056e07fc7c58367008a013401b83d7079a298a026c6af14fd012e09b8d530f6203fc4fe4045888a1d4c15b81ff1f16011443b803714e20f4457c40459aa629aa010c909004e3cb401080379bee1d9c2648dec804f354c4674021879a0f5c466400b800a002c007c60b000e2d8c30f877b0c7d002e0038b63000a472c0d884450c16085473e81ff0ea60d9c00791b10e1e1644005801928b60b64146400b800e2d8c8e581b11cfa1c3c2f691b10ea607fc6d28f83246a0e44a4740078006001c9168b66800f001c002800b004210ec231919502da05cc305859703fe5074310857f0702143c81d8fff0bee0bec79e85948043001c002800b008a46540b991850626480c013860b00420314a1d86e90a7a00dca0e91af0d7a027c243827a806f27dc5258a650da2297a010c007061e002e01380070042044c025800b143a39fc01b400b809600140108e7f000e044c0138edb0382013450284251d2e0f041eb8a19001627da026c0211cfe012c0e080051db6009c2cb87232ac6000444c87351042002c69b936b1495012e0138af6806f1c8c30c8451152a1ac4ab14021804e012401080370dd214f42834037800a182c2cb81ff0ea611249138edb06c24ccc0b6943b015e18842fb94d90b2a52ec327870301060a32010c049004e0014003864715ee2874025877b0c1618843208597070200dc01080b280971d4c0028621000e182c2cb863d006e0a42024d41d000900de31084670c1607fc22282b723961d54210801104be047c2ca854b0691009e0138007000a01148ca815d240600dc024842f0e222cb4521832f077a487c7534049948a558c44988071d4e2cba01bd203006e290a022c77723f6107c1878bc70f8500de0fd919502da05748c2831324220c3c1f18037085e1c44ab1845f11221ffc440875b2aee2a749f7832d069e1e3c1a682c507a2293201bc0b72ac622443fa87ff15722a0421580d907a2059a013c6911689002e003859728aa0f9400580e701124fbca55833b02ed002e003945508921d4c233860b0b2e07fc35d93330eaa02bc2ca8b96800f001c002922d00162b02010c4291d2e0f04576400b8016165c126400b80160014916800702162872005c005245a23d4003c00700160082011c3bd0339008600180070b2e4d64178400ba352125a003c69115c2290c48c8005168a461422d80f90c36001c0058ab7056a1b2414f8b590dda1884955400b885e39fc5ac87110c0204ea003c691168a001c010800b15c62d140038021001629140108b45000e002c48d80f903f611745a280070042002c73f95631122224c44a8897100e1fe43ee8ea7043a06145968abd08c20f8c1dd94848017183c854816d1dca165c0ff8753001500860018adf000629040858020800f2d140028b69067e1ddc00340218006245a00cd0bd08d9002e28786210afe17dc36392ce800f470c8fe400596ce000e0058ef5000617f40c18007000a012c005830f1461001e0018005025217f405a400380320014025800b061e18ac01080030f722922001c0050252001c2ff80450046000c1188b2d0e5614c2001c0050252000c4644023800a04a402280030096002c187811b1185008600c800502520fe402240078016001402582b702520c3c21f862b000e1dfc5e58bcd059100660028129008a000c025800b061e008c31580191342266445880070f72114c0fc817080330014094804527622cb400281290096008c00589f5000f1d4c0828066800b2c240248019000a001c01085cd0b820f6c4c780d5115100660028037000e001400c8753009a42ec306800b0c5604ac2878625096609843d392c30f8e002437b81210386014200cc007000a00641ed8027009a42ec005862b1b6e17d4095925b0afa17643e7824f14850136060898c8093001401bc04d0006002c31590bb051e04aa003c0070009009e00c8045000a008601182288033170400240078b820112002c00500160c5c00c85ff0c2a18bc42887d124e6001c002926b000625ac1ae91c68033001400380190046002c013803700422e6423a402183b2008201bc00b0046417c010c99717320a444ea4019800a049400c861700160ba42ff842d018618bc0b1815f109e214410c80ca803300140038019252a008c4e94007800a002c17481250c2a001c2ff862f109e21443e88b752abe058c0af821924e6000c068804917322622003c0050042001a013c0030046002c48f8049173224ba010c3170015001e0108615000a000c011934302b6001c31740218042002c18b800480430194002800b00423a2c03e402180ca001401b804d0042008c23a815b1331008603e845f0c2a0f4c013842304f20084371942880fb008c4f54065800a002c18b8005006e0134306800b021e) (ReplayFast.packedGroup 6 0x15401c8f7310d9012e24e95010c9e014201cc0050c4e01540ad8201000a189c786901b0a9a052c6e786d727a24b9c9338ef500aa10840118303131a0e842d58f890bee18e401c80a30d7a38141ad86be8073540412081630072506c1b9403984da15b44c6815d071e0d6c80c832705860b9c366804b015600e46b440ab83be313c0558c4d170a317a025cd8b18b235446be804b1abd058ea80898d02c64064ac3416386e64d341d185bb03ba343426a8d1282bf132c68e414b8402108402a814a82b71dec0a7414b8ef60014313814b029f418431f414b800a1b5c3138f0d24ce0c0c011820107421c244c6873314a61a5c24e83f506a20d4c1aa826d055612540a58d7d1a56372c87c8e648297052c3a38d2f03b6328a0a5cd3103b6329a02ac0050402108418180550dae052ca8092b506aa0a320a5c6271e1a001480d86d725ce015498d8beb101a18240118303131a080405c854d0bee16ac0a3c0df00021c94591410788a6540c4f040df81be25741ec83c70b9e273c0678b1481bf15b407b891916b201e42e780cf0f36276a067c0bf15d60bbc65b40b9820e001205ac57116b10296136887280ab080421086270f7606fc1d08dc70b6501460df833c804700140d680df0172051c04781f5076a029493094df016a4da48d4925f0896033c5e18055296a4c2c31380fb0aa616e40288697008e2c8c4f0842708e6052c40b88e7004623c20a5d5031699051e0029261035a4c2c3138f8d19f603ea052c0b924be103493081ad03de485c05240df800a4c2c2c1857a817352d49b4930b065102d69b481ad000a46a4930811d130e045c92f840d019e2f0c02a94b5261602d40f7921700f63e34614808f162e2ce405c80df14de094456840df9982331c26d84c9198a154c66140b9920e2cf405f89d8816b4da40d680052352498406780552616189c0ae94df017207d41da8b1715ee19d405a85530b72014434b8047167102d61978f270bf2182412e83ef10020d3405a8ad48173001493094df24be104c8d481ad261607ac01780b911f61824a2d825d162e35cc1de8af6814b023c7c64055835a015493081171f1a037c93380a52295050635b85430d7904fe09d84d1193504ee096813309ce133c647413389d613a428f412d8f2227ec27684d71c6d04ae2ee90fa8253182432c410b821630945c98c7e82430a343bd411f827e419c33e9070821f043c002411b8d7a011208ac5870009044e0ea8113039a076c69d411398b20744625410f86ee18248db831d0ef5043633d828c8217309408584df098e323a085cc8509a6384a083c6091e4d01ae8eb849f1d3a01aa082c5df2139040e47d8f26820317742f280ff8c7a001207ec59302fd03ee32185790c7903ae39294408107160c04140e780021c8c5b140dd84063e1ca5381a481b3080417c93a70229035662e8cbb024e33ba068c60723d1032e1898ae081930b7c51d40c5aad60012061c41906be0db2060d203000902d601187fc816707a43d240ab98923174629858d18ad000e27088151092000a052ca530945000e00185d08143015424f408d94a63b52041c61d0a6d0196099806480fb000457582f51a0a342c6868d110142341a03dc0ab027251aa036c0ef2545003e3058eab001d019e6ad803d10d5018e30f851c809b34a469284d51a5900e66288d4b003a09b46ac82b30d26018c6b3803919c601ec02640399a96314401c804d9ad613ec942804c8073000c349801d09a63d8c7a18833106a04940968f03101632c401c80ab03fa35c4332823905863dec28c857680c71334335801d09261a4c600404d9a9635c48408cb118a2013426b8d6c809b43d47c0404b899a43d496040198d064aec000400f8032003c0024037943a1c44522402580da009200cc00716c649c45f2800517860014913804d03d6079401b84491db6182c0038b6303fe187c3a98f27001649c429285f70b224cd41b09333015a018c00c806701ba16b45a2804b165a0f043928dfd1bce13847014025804a37ec70087451cd101b638688391bf639743a58e0280cf026419540638016001c5b180050c3e489c02681e506c23b6ca1d92710ea6182ca0e809f1e4e01bc0ff8525016e15b403187210b5a15ac376806700fa114c036876e80fb01b497f8a2e80db22543da813680cf002c0029227009a07941b08edb287649c43a9860b283a027c7938525000e2d8c483845300160b5c305861f03fe018c39085ad0ad61bb4741876e80c703ec193404d800e2d8c0ff80050c3e182c3a98f2700163b6c93885250bee1644224804d0eca1c74146853516fe5074031404d800a3b6c30584490016001c5b18f2700da0a3429a861f16fe01340ff875324e214942fb859100cd01966d180651b5101b6002804d1db6182c0038b6303fe187c3a98f27001649c429285f70b224994033c0670e66174a033c3e50655013600284491db6182c0038b6303fe187c3a98f27001649c429285f70b224cd40fa804d036616ac2d4804700972bcc2884037800e2d8c91381e50eca00dc02540658e820002026cedb24e2489c0b68c37015e18443a981ff03ea16bc285878d0a11012e0318ed51141011613f879f008a157c26f8e22808b13aca8c4037813208da008c0ad1b81002e005830f0016001c5b180050c3e182c8e5863f036212fc8d880111f92))))) (q (q (q (ReplayFast.packedGroup 6 0x167c69e41878c1255aa0a2c145030e387c0a38e4e830f053c0a18e26828b390470b81171c7104ae71581171cb5033608f8a00810f001400781eb0c1608542029011028a03340958086830707a400286231e1a11ac089417f9ea6374c11d417989c62d4a0bbc4e516a505d62708b5282e715c45a941718b9e2d4a0b7c4df16a505ae26e8b5282cf13a45a941658b8e2d4a0b1c5c516a5058626c8b5282bf135c5a9415b89aa2d4a0acc4d316a505562688b52829f133c5a9414b899a2d4a0a4c4cb16a5051e2648b528287131c5a9414189da2d4a09fc4eb16a504ee2738b52823f1abc5a940cf87ba033a038c149023d013e2808070809b013c0264133824a003a098c5ab03c5030e20580c2825b01d4a96411b8c1640440178878822f136c5a941138646043c194411185323bba00cc019176d01e603c8b5281b719147d340d981b2036a086c1f71c0a2632085c15502b2035e0f780d682130504022c0450a1a2d4a083c11b16a503de832810d094103d65a9853f1b0d029628580a516a5011e0238b5281c71ddc00240e181c639ac0708e7081c7038c39d87471ccd038e736873d1cbd03863a08e6481bf46d400240db916a3bdc4e240d9857623ca063c281018e231205ecef713ca02f455840d782262632055c0d905f24c6cadb4077890e521a020c1ff0c4218243a98863015601dc35590330ab60102067c33308c2042205ac437079d02ce3059011042a4e4402c822a8157189c17b8226808711a498d8f0d036a010a043c08701650296096813b026604fc646408d8c9e4b5a03ec0e3204d01d6304800480a32d6452786cf150501363469048807300141818039008215942c186270ad611a4011900714a602345a9898d093a0292020c041000a00e436b8223004626345fe811327ae1c7a020c00500721b5c1118111008211a42328403060600bc01e8035230616e4026808d008d0136011898d1e6e242c0288b38808300e42068075009a010203ac0050c4e15ac28b865a809b189c01c82231f1a164c2de8469000a294c08e86d70606356c0118111013a1194209804d0c121f1c76a854d02162d4a028c107169901363bd8a531daa12545a940398072373c01c8627045a15aa020c117066e3e3201dcef701b602f44eb40398072001401d8f731f4a02d49738ef5080e1014100804080774b9c77a8039080e10140028201007601064069453064d00ee01d80050dae2d4a01dc051000a00e436b92e700460c0c4c6803b018210dc21c817d008200cc2418e04808303cc0be871b009a1ad43398b83008100ee9338009000a189c786901b0dae4b9c011830300764d249c88033202201f201dc0050dae0c0c3bd958719b600ec6314051800a00e4313901b0dae4b9c933802300ea014405583030c9612744c680b5101a110c22480df02fa0fc41ae82fc816b12143bd40518dae0c0c325849d0bba182c30486390b661a5c03e8437087205f402682f51a310136079817d131a0144acf804d1dee131203ec07d131901d6002862724ce01d42ee8609283616ca03ac03901561d8ca664073961205844f6405180a2346c69184e11a4101460288d270992347a028c4d502bd00ee01d8e4309da391a01dc4d701e900e600280730b06161c3dd81bf007210740118303131a189c80d811700a200ec03a877b029e294c24e807d81be2d4a03ac005040215341818587022e01442c181bf0046263431386090bee16ac0a38055893a4ad45e7403b800a00e4039901b0f76373c1818587022e014477a803b0b0606f40df84150046203402a8075016a4d2401880cf05ea1c6c03e40cf87ce0db205ac0b528ce1c6ca66826b1d1902d605a817d07ce50f205ac98d1c0a0f9c17a807d9a2634443a38d1480eb26345c18cdb016a01d415383e702fa023403e40b59c0a05f4070943c80ab001403983030b0601545c185a480ab001403983030072406c6e7803b0b06008c4c68055006602962e785ba809b2e347a5804c80ab3bd402383191fee193424e403b800a01cc2c185870f7606dc0df80230606028c35e803b07ea0fcc7048ef510563e34192824300aa218402340558d7a015201dc00500e6161c01d8ef5064900ee03987bb037a06dc01c82b71eca06fc06b80050b061af42c3802301462634702803d0076011c0528a7680e700143138f74807300e42b0804b800a160c1c04039800a0c0c01186271dea499c973901b1e1a1b5c08b80510072012c0398f731f4a050c24383190d7a028c82c810b275a29da039c0052036189c78692e724ce3bd41008421004626342a68073015617dc2d5831901461af42438e0506b60092039c6271e1a499c10084210bba18e42d98073028612241d0907522320c6435e804700ab352453b404b800a0c0c973901b0c4e3c3408b805100723bd4100842100963dcc31c8489029e0c941f383a08097001418192e72036189c786811700a200e402a82010842012c24380ab800a189c31f404b800a0c0c973901b0c4e3c3408b805101e6373c36b8ef50046263419280cb016a012c5ac8919015615b437480f700f23bdc09887b30fa2033c4d985cf2332335a067c0cf27ce077465840b59dea0c9406580050dae008c181898d009602ac0a5890f016a01e41b182af18ad052e37480f304ad02ae48c8b5916ae486455640518c1615749994039800a) (ReplayFast.packedGroup 6 0xc649088ab716d24864065405d801e0e0402e945505920602083c0290466023c03890aa80bb24645ac89ed168a1ea4570402980e206cc01483e1270207d4909805d23ce30240894029800a2f0c03881b3005207d495992e12426182c007800b087654ca014c005178601c431281b307c6000c0f78d5b020e00a402385510aa60cac08982b708ce0c2c1cc838d002e16dc3bd85f128a5041e0028bc30366000c0f78d5b020d00a635e83e5003a00a20cec14102f238b20b9c19d193d00a609680290d69052e1f28002825b1af400e8ed4825315542a980388047008c4c640e59a86167c72540d5803a1af2068c197193e336c0e640858eee003a005d22d0015015e1608ff72109013635e801d21e500fe7a981a8805707fc21b84610666126c17080ad2665007e0b98b58803b075c068803f055a19cc338866f0d6609b41578297003e32247188dd71b92007489b87e10fd63cc44188e33005638642a9855120620354717402b8c96193c7eb8fd501c9007e33786730ce2007c0a581d5036e31c4649802b226e015c3f087eb1e6202147eb80e519520de42cb8736803f19bc33986710aa61544096801f02f236d42a9866f0ce633fc6b2804d0252355a096cc4703a231da094c7ed1e0644dc6dc40d58d1a01348018cdc81a300fc0688d9c81771d2c6c7403f800a19b406881d91b3202ec310866d03b22f0435986710c9e15fc2c380d5232a461421d803506321494078943b038602b401f8bc107020abc24081b50842395c85e823301f900fe05d866d0ce60ab40ec8bc10d660e0433781db007d03562c3857f01760764338866d0d660c6407982af036a154c06a8918807f294c01f40bb83b20ab406886730cda19bc35987810ef604b43b2828d025210142018d990afe161c0798cd901b200fc0468a5303be26340be81710175077e11981b3053a0ea20eec07101e5076e9a2849a83b307640ebc6b3055a19c415781d683b30ab433986710cde1acc15781db03ba077c1a281d883bf31bc3a58c6883bb07641a28bf302f235320edc66d0cde2c24096877b063200145e18306836f07340db8d7c83ab0754653414b9bb2052c63b4195832a31646be814b1b1506560ca817902be35e20eccd8318be05e46d141d79ada31440bc8d6683ab38c40a58e4883a331f46528ca7191231c4026802b172907360e6815f02f238620e6cc93028e3222090ce0904560482072c05701c9070e31c865081a31acc06881c196b205cc0dfc0711231034633880050cda15b4068406780ce0012038c0050b0e01c400241bd9a9200820ddc621000901c603880fb0bb60dda03fc2930c3e3bac03f8baa83730ddc00241b78296364a0dac1b5192232740a38c86836b06d4712815f1c2906d60bc814b1c7d04360868d5b00890446329864b16fe04420d7cbc30009056e62c815b18a904fe72f813f1ca505be0d78e291ca605bc64f41af835e38840b38c88835f045c0bc8c988337316c0cd8c58835b05c46d3409587ba10dc19994ff0d7a3b5414b8b7a8103064431c8081012906ae65b8cb302ea32e20d4cc0920622dea0cfc19f035235fc0a18d8c835305ac0aa8d78834f182c00241a58c520fea0cfcd891af605246cb4199814606620cecca302ea32220cdc17518a5066635e8046832f327c651815b1925065662a814718a5064e0c98cd519a6051c6674193832633340a48cd08327056c0ba8cca83135334012400180023b0c6b987451b45060e00085110e8a1d0c6cf4007800e2d8a0bfc6211f2a428c7a7414d831e00f45b040df8132000a04acd7f0332367a038c07101be2da2038c17f029a2d6404a82b50d9e3c6c44387f700e2001421982d1016e46144f6417f821e2ada0a6d2e5000a04140bf8a430eee05320bfd1ed13d905363348b68820b4bbc00240a98c16001c8d98b62810f160c259850280e310c490540538caa3fda001c0050006009c2c184870c85009e0f480050006014c37283e903d64654ac783e31612009c5008a671352513c5414027800a000c1f480530dca187c35e83e3023e01c4abd8a530812009c6d440718006001402985dd090e46ca029c0030d7a00140f4958f07c62d8cadd816300a61c8c72e405382c6033408f819714cd000e0c1818700e2000c0f481eb076a072c0668d131b3e34f40a680cd00de28bc4ff936b103a206c3f9879702260a2414382e900a6021c0b1819a810f014c0a687c50f921efc3f792cb0ea20e1c12c401791f646ca001c187000600145e190e28007000c0c38087000a01c40c7801700be41ec96486211786041403d856680e3061c35e40178006061c00281e9002e01c41bb4017831e3edc0008b63031202042a980170b3e05d469a401780be027c00b8fb700023d4c69d8ceb1abe05fc65b8193032a02a45d782ca831f063c6c68d9f028e35fa001c1870d7a00145e190e303220674001877a810302040b581751b2902066be813b1af5000e09281cb03d6165c0c386bd000a2f0c87180030702187c04386091e4e01b4040818f097a374c2a485f70b220cac2238b8926250206092806d1b3e35fc65c8147017a363422384bd1ba6152498980810bed0676002877b0c120ddc48c4199822e365a001cb9d17622ef40018bb88323369c6c381751b59063e0c7815b02ea35e20c7cd8b029235f20c3c0052002061c3bd41899b3e)) (q (ReplayFast.packedGroup 6 0x2dc0e180a700be169c03240b797622ee40ba8bbc81134ad40c74015a56a063c00a92b500b5005695a8087094e009c00a80890986376c3b084a7002a3edc0324087808a067c05b805f098602e46ed4081a56a021c04081b88003007434c92850001013e7d88f2e800300040278194800300746ed87610cda3b54000405b80b605140cd405b8292066a013c115004e1ba4071832a804f1af40139285003e154c17186bd033606ac08c81271231009e08a86bd00b605340518027014e04c4012405b829a0c2435e818f0146009c06984a70a9200540e18201082e1044904805a829b028c01383090d7a07c4909805f031d05260a081771af905166cf81791afd050e0ad814102c2362a02ec0a3013a0174047898d02e2394439d8e4c810f021c00e40af815e050a089c69504062e0c34a81e319b60652080c1010d79016e02d827d013d040608082af0329040634a864b0d7a0ab415781f703c61dd205dc0970122022c253818b020216d40d9818b01fe040428181b714a616ca04bc0990116129c0c58501020205ec2da408b802a022c04c808f035e127a00ac0bb012e022c00a81128257060ca3086be802b0aac02580990112023c00a810f032100562a4818b0f8e005410285ad030504666728ceb02ea33b2089c0bb011602640c740bb855e022a04bc08b0132062c07f82af0101022e0c5808b025603fc03a81190202000c04b804909f216cc9a68d8b017635a204bc08b025604640c580ff02260202045c11900b6017c0458029012e063a095c003025600bc0f88091028a16c40c181478d3200720a2c0910d7a000c048814c82570464038809f0a02012208cc12b00e204640018d6882570e5403881191b1a1d341ca8071023200cc71e81451a420794a9e810109fa3a740954145831601c408c83951c7a00cc001815d0712077c455812b8e92390208cc03300be13cc04f40978b721a5c04b40db8ce2036a089c103003a17b46b0410383160074096811880bb0174095813b02d6389a06fc01d025a228205bc1a900ea033406f8215016e051c0a440df835202dc0a3812f008a07ac0f281031fc21afa05bc1a9019a01d41088215016e04bc10880df1fc2060a05bc21101be07c40d480cd036a01d410a82130a06051405b874b022508566ed90b701320072109c5b10049037e0d480cd036a000c06f82b1010108460d480cd04224ad4a398211035219dc06692b503ee04040c584f1201216ca108c1a9019a01d402281498cda376c9bd86b4828f00f478340b78292051c0a780b6828f37840a38de8828735f46c581431b290626351818882ab3edc0c484c2829337ac6f781431bc5044e0898e1b1c2205547114113822638d40a48e4c8227050c0b58e3c800b044c0024085810a00120e1c1c300090486090800480ff01fc002408181020012054c0a90009005e00b800482ff05fc002420fa0020012106c6790009003e007800480c7018c002411b8236001207bc0f70009082e2f5800484073ddc002404180820012059c0b3000907fe40680048207040c0024083810600120fec6e50009036e06d800481f703ec00241fba3660012099c133000907e636b800483e719d400241ed976a00120f4c38b0009079e331800483c70c0c00241e188aa00120efc51d0009076e7d3800483b32e8c00241d7a32a00120eac41f000907468028004839b3b1400241c59ed200120dbc645000906a6793800483331f7c002418b8c3e00120b6c589000904e62c18004826f15fc002412f8c860012092c63f0009045e31d8004821f18e400240d38c6e0012066c607000902de08b8dde815f02bc6c481471af502be0a781171af1021e0878b7e80df0014303923902721152024c0870009011e8e4800480573e94002401f8a12011a00ec6bd003a1ad2004ce57001242b2005c011024a03040029185232a02dc0ae800b131a01240158b6302ca05b40c6806f03c2032c3e680a30f6a312c09b8151038a06dc00f402b809200140058011024a030409781a901461af40668125014626348ca9185006a182c0088b731896062c0158e7f01a6007c62b80af0a92356c0cc40af8c3e1f1c00a915b097e0662015c125014600445b99195230a00d430581cd01e202bc0158b2c839b028c35e861f0c7a14bc0cd41b781461af462d819918aa14bc0aa8c56835300148c280b70022032c0b680f9035105b60608a42825f00140249195230a004409280c1184e4d2409780cb188a290a097c125009200148ca93490c3e182c00881ff0d7a2dcc62d815b0a9e18f2066c0cd18b503f6046935680df03e4097931e801700148ca9185006a182c092843b03fe002c054922d000e3c9c0b68525283a187c2438481038600a48668dc7015a308400a81f500be2e0c0c74011800a01bc092919501fa263405481b7039a11fc0f380070c163c9c0548637232a05b4916800b230a10ec0ff8bc32ad64ccc1c08010839b03f44c6812500de001c3058f27015206dc31b9185232a00d40058525245a10ec0ff81f5184202b4ab581c30902371a07ed41d00f100ae30f9185232a00d430581ff0bee00ac07e41b7800e0f8c7fa41b58cee3d720d4c12f2539044e22391cd1dde2e243808c3e820f007c48c405d9caa387c0ba8e4e805306cc01483e5020e1bfc344958d000a08cc04792b3178601c448c8b5900ba) (ReplayFast.packedGroup 6 0x2d8c03c8165011e290c0598c58811f06fc03880790436063462c804f1a75022e062817081131dec0ec408580e20c9a041c1bb03bd01fe03a811080fb000c414405580ea015202ec05d05ed01be02e937080db04dc7a24069802e07ba033c003167901960018132801f01c4001800e80bb01c404280a880b311ac0554041904a0102028c07100be4e4201bc03718bd00ee038803b01ae243a017cb690c0a27b2016c01703e9009ea058b62803f117c0414015884e0142004c02d025e00240e593d70396007c0978071002a0024013802f02a603d2013c0271a8100b600480171319009e6bb81cf1a3100560978009006604dc24f4009802a009c0b78009005a016472c8167194501660a0813b193100b6013816f001204fc64f40098012062c08b80cd19b500260828008802b007c00a80591cbe00b464f816100ba390a02cc01f00b201940cb814102be391a032c05d0029016600f8015005b0194070401f803e016406f8b63005a04b47334059803e35042ce80df16c5007e0a380df16c604b400f403580062632009c035002603b2016c5a10b36351a006c00d005a046a01cc04d0071015e019806e80a310d45a5404580e2028a00cc1291eb1005e00b8019094e022c7a98fb7026a052c1d74019808a04b42dc801916c501160d780a1031d005e00b802580ea031200bc0030ef604bc09c812f026e005a00fc0e51c85005e00b80a10321005e5c1812e800f1c8c4174003802e007c0388003000e00940978481090a2d8c0d781a90bc201140838051061e03cca138c2901ba0a42028c01f035e01c402281070132005c02b8068808b00940d485e3035e04bc2428481015e005c00f8071000e000c028802d00f651ac0bf80ad03a2425434f804480a300940d7812f090a02bc00b801f000601640e881cd212a014467e4059804a06a42f185e1025e12142408017003e000c02c9427060a0be410184210786425403380b880b301b401281a9035e02bc00b801f00e2000ca70807d0132015c02c82030a063e0c0db4059803e016401281a9002e01c400180af035e01b403e809900ae04bc24084850bc6048c05884b5008b33f442b804480fb01649dc90e3055e05540cf406d835e00940978481002e007c03880031dea4dfc04780910066015c08380b9033d01a601280af003e000c00b86bf030653348134025841a04e4012406798521fa40ab81f0804b019c0d7802480cf007c00b909501aa04048174025804a019c00f80710aa6016400b8007037e02f418c90e9031d019e00f8071004a154c00b800700d2438c0c9402580ce007c0388017000e01a45b181bf000601b40c78fb700be2df47a983b11bb601fc03e802480ff3d6400f800300e2005c04f921303e209f4230907f07560c2c20282e7064901f67ac83190196031c07c8cf480db438c00f4067803e15445c1806680a301b4374869d003e426c00b800300fa118c18982fb0e6a023439891770eaa01445e0407d802e21d2036c017061e21d2034c0f3063201b2033d0e3031d01466a9805080af42545c18e930405011667e807d1be100960b18cb6803f005c038800700ae06bc00f80c50272083c2f085e3008a029424384b703ee07d40a8803d0d0e06040e48a5b0935007e0dd81e7002e015c00f8f5300ce03fc0928553090e3d640fb81f502a240c403495390392194c3258b7b0e320092033c0170376079c0d780570bce0114087806703ea0624a9c406780ae06ec0f3809a803f005c0d78057014a007c03f810f0a721f0424e806703ee0f8c39b80e080ff06bc02b801f0376005c092848703ee1dd48a180d280af015c00b80e700fe04e4096407f802e04b404695bb0a0a07dc01e808880af005c34c814709e213d4097807f0e6a023439884610212195418c81bb018a178c24283130eaa21d402b407f802e039a03bc487025d005e00b80770206037c00e85a9020101de00b807707da025c07d81f880ef005c04b81f7004312cc09c80b6802f046400b80210116129c0c74021835e438c27e80ba80070fb40014017821a0fa41f6801721d60f8c0fe848703f6177403f81bd03fa04341f48076802f04340fe811503de46ac3c4810d07da0fa40fe8021022a07bc08683e307da007c77583e91a92121c23e918b0416005c8fb813c822b043400f83e903fa16c438d848701c10436098810d019a049c0fd410d83ee07d40d881310eba081408a81192a02043400a413183ea07dc0fe81af0e3604646ad8213003d049e0d781f703ea06c43ae8205022a0464086d501021a007c087854e823304e405d9472822b178402581a88227050c62d8d9f02be3632059c0b3005e4d24ac2908e81f71a5400e8f390ce207ca06dc1bb01f5035e13388b681a7023401240b9808a3edc67e40b7814a141401e80da815f038c097406f80de4e440cc40a780e20abc0514089836e06a2043c11300390206066813723d1019609b87c080bb04dc8188d5b01ad009e013805d1926053c64c405d82ce057c71d40279ca6327c0ac8e42802b05cc0ce8e5f02ee38a2000d2b50002038c3748ddb003a020400a8045010e0c6405140158002038c3748319004d000695a8015003a000434c80ae802b029c04480150102041c95a8065008a017c02e8fb7031603ea032c015131a4ad40b88d7d00ca367c0bb8c5880cb02242a480d3256a))) (q (q (ReplayFast.packedGroup 5 0x10a00dc333287a166200bc0890036003400b801d038a218c09c8090803b006c00681ed0109006e00489ec802f000c52180170ea601d40e5801d089207a40238edb24e20174037940700aa423c056855900822d8c39a835d07e2123400d8d68803b007c00e4017802e003200fc1cb02fa0f6497d8b6324ce0fc40398d08803b00244ec40178106072c028801580f205c462c400f828e00e2006c003148500265a283d9001a005423c88190fa2025c004400d968a00341ec807525da114c5b1809b16b2018c035400d968a0f6455b809d0c0600260d78b58800b03340154003800a00244c6800f001a2d8c00189c1010e4f72001c003001a2d8c00789db2ac64ec43488899165a2c2441083df26d626a2006c017001a2cb200bc00f0006276c22883c10c3a03aa006c01f0051002600289ed0016069c0628079034e022c0e58c59001a00b404780bb0012017c3bd81e1089203dc0c786a9009a52ec0b8801d0206367a002c005002e06bc10381dd004a000c027806516b1009610381dd004e00ec02780670c06015c0348891112e1f443ee8209286a05740124069aac64bfc5b1872500522a5a02bc431012e1f3c742956325fe2d8c39280291635013e0e0806d1969009e02b8b58804b06140344005800a005e00b8003131a007c0134017835e005a002c1af002e07040028003131a01e40128319061e1af462d811f16b229645418087017100960018070800b005c0578025002e000c4c6807901c6001463180030436013c00440058146038c05080050101028e001898d00f22dc418c958081430c6435e40818006044c038c3190089005e00b8b4480db263403c8171196e316405093ae802f01c403683b50342205c7448017286901b6228806c80e311444c683d900db026c5ac406b8dc201b40748081088e01aa015c16d0055001625e80750ea6153c002405788a6028a028c057014a014202bc1e1023a015c05d405180a20662009c0710025013e038804e800b06ec0024011802206fa005c00b037d02ee0389584817321a40df407980f206fa05bc07101b1010e0dd804281670a040df40b180e2500a056c1bb06d502ae0389348815301c41c740a580e20eca051d379037d028603880ee813f01c45b6409d97da06fa04dd503037d0266038949e812f4b440df408f80e20272043c0f9037d019605f81be80ab01c4078402d837e01c4032800d1e5d00765b18165011d005e0c2802c800306ec07f81250ef600042a6854928ba0154043818e800306ec1c082010bee00042ca81a3002e042a000c1bb024a000407f82010c9e194c792849d003a04842a9818e812306fc0388065131a) (ReplayFast.packedGroup 4 0x63a00fc0090182004e0e5817c800b072c002817d002e004c0044005802e002400280138022318a002c01f000a00241ee81cb287e33e48698006800b06b400281cb001210dc9f6801f002650fc7c28025061e033c0034025803e072c0548009086e4fb4a1f8f85004a00b40ea4013804e002421b93ed003e072ca1f8f850052004c0158025005b01fc003902700f900ae00281ac80530c640044027801210dc9f6801f035a072c0ea8319287e004c7c28005004b000c00b80b301921ba46568c4303a6332200fc1ad002e072c00f876d03e5007e00b801f007a07ca00fc1cb2a3e452200bc003002e290a003c5e90006001a00bc017001207fc060802e802f005c0e580510106005e0048f59018201ec00b80250382007c0048f59039602ec01890d3015607fc1f380b5014e144cadb8019283633f2012c0170012030486981ff0396024c78f8025086e0f9c15082af218e0dcca66812a804b005c0048f59018201ec00fc319001207fc06086e90049005e0048f59018201ec23293d321a607fc0e58045013e02c404c8033003e1ba400b80258a7a02dc65d401780123d640e5804521a6027c058846527a6026401980b52b6e3bd400b401f8012434c0e58b09061e02d4adb801780923a4c0fc40098006290c004801713d9007621f835f0486)) (q (ReplayFast.packedGroup 3 0x24006926721a63d640ff8201000a072c21b83dd016a0ccc061849b00b200740299350800b001403c8171002e3162002c0170042002400280e3001e00440098009000a003c008800700fa023419983dd001610dc07181cb287e3bc47c2836f18124a2414594a72189004e21b84190bc20d7c02581db000e0f7407e807c8017002c00440118012004c00880030012003c00280e3002e1c6c01b400f8012072c060817d0012001407190d3039605447ac8061001e071c1ee8b63086e030400d94cd02d1003e00780170041003e00490d302a23d6403080c1002e072c00f876d004a003c02d40258012072c0e3803f012a) (q (ReplayFast.packedGroup 2 0x43c0008005030d0026004873528da2d8a004c00326b20032001c0031319001e0018022800b00d4001c0031486005c0028083002900160048017000a381403b800700123d6400b81390aa6043c03c80d0800f00242328f59000e072c0d4804b003215340d24007800e003400481ff000a075c0178b08800f) (ReplayFast.packedGroup 0 0x1000e0032000c00d000a000c0d780db0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29915 : (runProg 6 (evenMask 217) (s29915,get4 s29915 0) p29915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h80 h88 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4657 u42 42) u56 56) u106 106) u120 120)
  have u81 := (R (R (R (R Z4658 u42 42) u56 56) u106 106) u120 120)
  have u33 := (R (R (R (R Z4659 u42 42) u56 56) u106 106) u120 120)
  have u97 := (R (R (R (R Z4660 u42 42) u56 56) u106 106) u120 120)
  have good : Claims4 f s29915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5204 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6540,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2337 45),Z7720,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z165,Z3874,Z165,Z165⟩,⟨Z1009,(R (R Z5401 u42 42) u106 106),Z1009,Z1009⟩,⟨(R u88 Z1641 88),Z6840,(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2574⟩,⟨⟨(R Z323 u39 39),Z4847,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1181 88),(R (R Z5613 u56 56) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1863,Z7161,Z1863,Z1863⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z510 u106 106),(R (R Z5022 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1369,Z6020,Z1369,Z1369⟩,⟨(R u103 Z2060 103),(R (R Z7448 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z748 u16 16),(R (R Z5243 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),Z6624,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7747 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z191,Z4739,Z191,Z191⟩,⟨(R u88 Z1027 88),Z5452,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1761 u97 97),Z6869,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u103 Z346 103),Z4906,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1248 88),Z5666,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1943,(R Z7258 u108 108),Z1943,Z1943⟩,Z2999⟩,⟨⟨Z537,Z5071,Z537,Z537⟩,⟨Z1402,Z6192,Z1402,Z1402⟩,⟨Z2209,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2209,Z2209⟩,Z3352⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,⟨Z923,(R (R Z5293 u42 42) u106 106),Z923,Z923⟩,⟨(R u93 Z1532 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2485 u80 80),(R Z7779 u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z263,Z4771,Z263,Z263⟩,⟨(R Z1091 u81 81),(R (R Z5514 u42 42) u106 106),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z1810 103),Z6961,(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2681⟩,⟨⟨(R u88 Z389 88),Z4940,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1315,Z5723,Z1315,Z1315⟩,⟨Z1973,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1973,Z1973⟩,(R u60 Z3060 60)⟩,⟨⟨Z558,(R (R Z5111 u56 56) u120 120),Z558,Z558⟩,⟨(R u60 Z1420 60),(R (R Z6330 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),(R Z7500 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z980,(R (R Z5345 u42 42) u106 106),Z980,Z980⟩,⟨(R u93 Z1580 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R Z7824 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z288,(R (R Z4809 u56 56) u120 120),Z288,Z288⟩,⟨(R u88 Z1135 88),(R (R (R (R Z5568 u42 42) u56 56) u106 106) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1832,(R (R Z7069 u16 16) u80 80),Z1832,Z1832⟩,Z2780⟩,⟨⟨Z471,Z4982,Z471,Z471⟩,⟨Z1346,(R (R Z5838 u42 42) u106 106),Z1346,Z1346⟩,⟨(R u103 Z2024 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3195⟩,⟨⟨(R Z587 u16 16),(R (R Z5153 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1442,Z6408,Z1442,Z1442⟩,⟨(R u109 Z2316 109),Z7689,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),Z5211,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),Z6560,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z7730,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z175,Z3878,Z175,Z175⟩,⟨(R Z1015 u24 24),(R (R Z5427 u56 56) u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1655 u80 80),(R Z6847 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2579 49)⟩,⟨⟨Z331,(R (R Z4855 u56 56) u120 120),Z331,Z331⟩,⟨Z1193,(R (R (R (R Z5634 u42 42) u56 56) u106 106) u120 120),Z1193,Z1193⟩,⟨(R Z1868 u108 108),(R (R Z7191 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2934 113)⟩,⟨⟨Z517,(R (R Z5036 u42 42) u106 106),Z517,Z517⟩,⟨Z1382,Z6068,Z1382,Z1382⟩,⟨Z2067,(R (R Z7453 u16 16) u80 80),Z2067,Z2067⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),Z5252,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1504 29),(R Z6648 u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7753 u64 64) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4744 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1031,Z5462,Z1031,Z1031⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6883 u64 64),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2628⟩,⟨⟨Z357,Z4910,Z357,Z357⟩,⟨(R (R u88 Z1252 88) u120 120),Z5678,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z1960,(R Z7275 u108 108),Z1960,Z1960⟩,(R u63 Z3017 63)⟩,⟨⟨Z543,(R (R Z5084 u56 56) u120 120),Z543,Z543⟩,⟨Z1407,Z6224,Z1407,Z1407⟩,⟨Z2230,(R (R Z7476 u16 16) u80 80),Z2230,Z2230⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z932 u81 81),(R (R Z5308 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1536 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7795 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z269,(R (R Z4780 u56 56) u120 120),Z269,Z269⟩,⟨Z1113,Z5526,Z1113,Z1113⟩,⟨Z1820,Z6987,Z1820,Z1820⟩,(R u113 Z2719 113)⟩,⟨⟨(R u88 Z398 88),Z4955,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1327,(R (R Z5739 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u103 Z2004 103),(R (R Z7398 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u60 Z3067 60)⟩,⟨⟨Z564,Z5121,Z564,Z564⟩,⟨Z1424,(R (R Z6344 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u60 Z2259 60),(R Z7530 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z986 u81 81),Z5361,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1591 93),(R Z6799 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),Z7840,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z4817,Z292,Z292⟩,⟨Z1148,Z5587,Z1148,Z1148⟩,⟨Z1836,(R (R Z7074 u16 16) u80 80),Z1836,Z1836⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z483 u42 42),Z4989,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1351,(R (R (R (R Z5848 u42 42) u56 56) u106 106) u120 120),Z1351,Z1351⟩,⟨(R u103 Z2028 103),(R (R Z7435 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3207⟩,⟨⟨Z599,Z5163,Z599,Z599⟩,⟨Z1451,Z6428,Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z7697,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),(R (R Z5218 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),Z6580,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z7734 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z182,Z3882,Z182,Z182⟩,⟨Z1019,(R (R Z5436 u42 42) u106 106),Z1019,Z1019⟩,⟨(R Z1735 u33 33),Z6851,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u103 Z335 103),(R (R Z4872 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1230 88),(R (R Z5648 u56 56) u120 120),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2959 60)⟩,⟨⟨Z524,(R (R Z5043 u56 56) u120 120),Z524,Z524⟩,⟨Z1390,Z6084,Z1390,Z1390⟩,⟨(R u109 Z2121 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z898,(R (R Z5264 u56 56) u120 120),Z898,Z898⟩,⟨(R u29 Z1508 29),Z6668,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7767 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4751,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1035,(R (R Z5474 u42 42) u106 106),Z1035,Z1035⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z6935 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R Z2651 u56 56)⟩,⟨⟨(R Z376 u24 24),(R (R Z4917 u56 56) u120 120),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1278 u17 17),Z5693,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1964,(R Z7291 u64 64),Z1964,Z1964⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z547,Z5093,Z547,Z547⟩,⟨Z1411,(R (R Z6310 u16 16) u80 80),Z1411,Z1411⟩,⟨Z2235,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2235,Z2235⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z941,Z5325,Z941,Z941⟩,⟨(R u29 Z1556 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R Z7801 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,(R (R Z4792 u42 42) u106 106),Z277,Z277⟩,⟨(R Z1119 u24 24),(R (R Z5535 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1824,(R Z7002 u108 108),Z1824,Z1824⟩,(R Z2755 u56 56)⟩,⟨⟨(R u65 Z434 65),Z4964,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,(R (R Z5769 u42 42) u106 106),Z1335,Z1335⟩,⟨(R u103 Z2009 103),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z569,Z5129,Z569,Z569⟩,⟨(R u60 Z1428 60),Z6360,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2264 u42 42),Z7558,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3452⟩⟩,⟨⟨⟨Z146,Z3823,Z146,Z146⟩,⟨Z992,(R (R Z5369 u56 56) u120 120),Z992,Z992⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6805 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),(R Z7852 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z296,Z4828,Z296,Z296⟩,⟨Z1167,Z5596,Z1167,Z1167⟩,⟨Z1847,(R (R Z7080 u16 16) u80 80),Z1847,Z1847⟩,(R u63 Z2805 63)⟩,⟨⟨Z491,Z5000,Z491,Z491⟩,⟨Z1356,(R (R Z5970 u16 16) u80 80),Z1356,Z1356⟩,⟨Z2043,(R (R Z7439 u16 16) u80 80),Z2043,Z2043⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5179 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1462 u124 124),Z6500,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),Z7706,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,Z5235,Z722,Z722⟩,⟨(R u93 Z1495 93),Z6596,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7740 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z187,Z3886,Z187,Z187⟩,⟨Z1023,Z5445,Z1023,Z1023⟩,⟨Z1751,(R Z6862 u64 64),Z1751,Z1751⟩,(R u113 Z2604 113)⟩,⟨⟨(R u103 Z342 103),(R (R (R (R Z4885 u42 42) u56 56) u106 106) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1238 88),Z5657,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1924,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1924,Z1924⟩,(R Z2994 u124 124)⟩,⟨⟨Z533,Z5062,Z533,Z533⟩,⟨Z1395,Z6148,Z1395,Z1395⟩,⟨Z2191,(R (R Z7463 u16 16) u80 80),Z2191,Z2191⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u17 17),(R (R Z5278 u42 42) u106 106),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1528 93),Z6692,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2475,Z7773,Z2475,Z2475⟩⟩,⟨⟨Z255,Z4759,Z255,Z255⟩,⟨(R u93 Z1076 93),(R (R Z5492 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,(R (R Z6940 u16 16) u80 80),Z1799,Z1799⟩,(R Z2677 u120 120)⟩,⟨⟨Z380,(R (R Z4930 u42 42) u106 106),Z380,Z380⟩,⟨(R u93 Z1292 93),(R (R Z5710 u42 42) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,(R (R Z7299 u16 16) u80 80),Z1968,Z1968⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z554,Z5103,Z554,Z554⟩,⟨Z1415,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1415,Z1415⟩,⟨(R Z2239 u108 108),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z962 u17 17),(R (R Z5336 u56 56) u120 120),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2523 49),(R Z7807 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z284,Z4801,Z284,Z284⟩,⟨Z1131,(R (R Z5552 u42 42) u106 106),Z1131,Z1131⟩,⟨Z1828,Z7028,Z1828,Z1828⟩,Z2770⟩,⟨⟨(R u65 Z447 65),Z4973,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,(R (R (R (R Z5798 u42 42) u56 56) u106 106) u120 120),Z1342,Z1342⟩,⟨(R u103 Z2016 103),(R (R Z7412 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3158⟩,⟨⟨Z579,(R (R Z5141 u42 42) u106 106),Z579,Z579⟩,⟨(R u60 Z1432 60),(R Z6376 u108 108),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2305 45),(R Z7604 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3463⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨Z999,Z5380,Z999,Z999⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6833,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2555 113)⟩,⟨⟨Z308,Z4836,Z308,Z308⟩,⟨(R u88 Z1177 88),(R (R Z5604 u56 56) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1854,Z7126,Z1854,Z1854⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z502,(R (R Z5008 u56 56) u120 120),Z502,Z502⟩,⟨Z1360,Z5992,Z1360,Z1360⟩,⟨(R Z2052 u39 39),(R (R Z7444 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5196,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z6524,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z7713 u108 108),Z2329,Z2329⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5206,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z6544 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z7721,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z166,Z3875,Z166,Z166⟩,⟨(R Z1010 u24 24),(R (R Z5413 u56 56) u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u88 Z1643 88),(R Z6841 u108 108),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2575⟩,⟨⟨Z328,Z4849,Z328,Z328⟩,⟨(R u88 Z1182 88),(R (R Z5618 u42 42) u106 106),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1865 u108 108),(R (R Z7173 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z511 u106 106),Z5023,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1370,Z6024,Z1370,Z1370⟩,⟨(R u103 Z2061 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z767,Z5247,Z767,Z767⟩,⟨(R u29 Z1501 29),(R Z6636 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R Z7748 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z192,Z4740,Z192,Z192⟩,⟨(R u88 Z1028 88),Z5455,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6873 u64 64),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2615 113)⟩,⟨⟨Z347,Z4907,Z347,Z347⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z5668 u56 56) u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1948,Z7259,Z1948,Z1948⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z539,Z5073,Z539,Z539⟩,⟨Z1403,Z6200,Z1403,Z1403⟩,⟨Z2210,(R (R (R Z7471 u16 16) u80 80) u108 108),Z2210,Z2210⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z926,(R (R (R (R Z5294 u42 42) u56 56) u106 106) u120 120),Z926,Z926⟩,⟨(R u93 Z1533 93),Z6726,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7781 u64 64) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z264,Z4773,Z264,Z264⟩,⟨Z1095,(R (R Z5517 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1815 u97 97),Z6962,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u88 Z391 88),Z4941,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1321,(R (R Z5732 u42 42) u106 106),Z1321,Z1321⟩,⟨Z1974,(R Z7369 u64 64),Z1974,Z1974⟩,(R u60 Z3061 60)⟩,⟨⟨Z559,Z5117,Z559,Z559⟩,⟨Z1421,(R (R Z6336 u16 16) u80 80),Z1421,Z1421⟩,⟨Z2249,Z7516,Z2249,Z2249⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z983 u81 81),(R (R Z5348 u56 56) u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1581 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R Z7830 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z289,Z4811,Z289,Z289⟩,⟨(R u88 Z1137 88),(R (R Z5570 u42 42) u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1833,(R (R Z7071 u16 16) u80 80),Z1833,Z1833⟩,(R Z2781 u120 120)⟩,⟨⟨Z476,(R (R Z4984 u42 42) u106 106),Z476,Z476⟩,⟨Z1347,(R (R (R (R Z5839 u42 42) u56 56) u106 106) u120 120),Z1347,Z1347⟩,⟨(R u103 Z2025 103),(R (R Z7421 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3197⟩,⟨⟨(R Z590 u16 16),Z5155,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1445,Z6412,Z1445,Z1445⟩,⟨(R u109 Z2317 109),(R Z7690 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z694 u16 16),Z5213,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),Z6564,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z7731 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3879,Z176,Z176⟩,⟨(R u88 Z1016 88),Z5431,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1712,Z6848,Z1712,Z1712⟩,(R u49 Z2587 49)⟩,⟨⟨Z332,(R (R Z4861 u42 42) u106 106),Z332,Z332⟩,⟨Z1200,(R (R Z5636 u42 42) u106 106),Z1200,Z1200⟩,⟨(R Z1869 u108 108),(R (R Z7192 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2939 113)⟩,⟨⟨Z518,(R (R Z5037 u42 42) u106 106),Z518,Z518⟩,⟨Z1383,(R Z6074 u108 108),Z1383,Z1383⟩,⟨Z2069,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2069,Z2069⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),Z5256,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z6652 u64 64) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z7756,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z4745,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1032 88),(R (R Z5466 u42 42) u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6886 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u60 Z2637 60)⟩,⟨⟨Z360,Z4912,Z360,Z360⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R Z5687 u42 42) u106 106),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z1961,(R (R Z7277 u64 64) u108 108),Z1961,Z1961⟩,(R u63 Z3018 63)⟩,⟨⟨Z544,Z5089,Z544,Z544⟩,⟨Z1408,Z6284,Z1408,Z1408⟩,⟨Z2231,(R (R Z7477 u16 16) u80 80),Z2231,Z2231⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z933 u81 81),Z5314,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1553,(R (R Z6764 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z7796 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z270,Z4782,Z270,Z270⟩,⟨Z1114,(R (R Z5528 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1821,Z6992,Z1821,Z1821⟩,Z2731⟩,⟨⟨(R Z401 u80 80),(R (R Z4959 u42 42) u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1328,(R (R Z5748 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u103 Z2006 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u60 Z3068 60)⟩,⟨⟨Z565,(R (R Z5123 u56 56) u120 120),Z565,Z565⟩,⟨Z1425,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1425,Z1425⟩,⟨Z2260,(R (R Z7551 u64 64) u108 108),Z2260,Z2260⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z988 u81 81),Z5363,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1593 93),Z6800,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z7841 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,(R (R Z4819 u42 42) u106 106),Z293,Z293⟩,⟨Z1161,Z5588,Z1161,Z1161⟩,⟨Z1837,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1837,Z1837⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z485 u42 42),Z4991,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1353,(R (R Z5858 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u103 Z2029 103),(R (R Z7436 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3208⟩,⟨⟨Z605,(R (R Z5172 u42 42) u106 106),Z605,Z605⟩,⟨Z1453,Z6440,Z1453,Z1453⟩,⟨(R u109 Z2321 109),(R Z7698 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z5220,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1492 93),Z6584,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z7735,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z183,Z3883,Z183,Z183⟩,⟨(R u88 Z1020 88),(R (R Z5439 u56 56) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6855 u64 64),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u103 Z336 103),Z4874,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1232 88),Z5653,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u109 Z1906 109),(R (R Z7196 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2979⟩,⟨⟨Z525,(R (R Z5052 u56 56) u120 120),Z525,Z525⟩,⟨Z1391,Z6092,Z1391,Z1391⟩,⟨(R u109 Z2122 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z900,Z5266,Z900,Z900⟩,⟨(R u29 Z1509 29),(R Z6672 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7768 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4753,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1039,Z5479,Z1039,Z1039⟩,⟨(R u103 Z1796 103),(R (R Z6936 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2670⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4919,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1965,(R (R Z7296 u16 16) u80 80),Z1965,Z1965⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z548,(R (R Z5095 u42 42) u106 106),Z548,Z548⟩,⟨Z1412,(R (R Z6312 u16 16) u80 80),Z1412,Z1412⟩,⟨(R Z2236 u108 108),(R (R Z7484 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z957 u17 17),Z5327,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6783 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),(R (R Z7802 u64 64) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,(R (R Z4795 u56 56) u120 120),Z281,Z281⟩,⟨(R u88 Z1122 88),(R (R Z5538 u56 56) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1825,Z7003,Z1825,Z1825⟩,(R Z2757 u56 56)⟩,⟨⟨(R u65 Z440 65),Z4967,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R (R (R (R Z5770 u42 42) u56 56) u106 106) u120 120),Z1336,Z1336⟩,⟨(R u103 Z2010 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z573,(R (R Z5131 u42 42) u106 106),Z573,Z573⟩,⟨(R u60 Z1429 60),Z6364,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2297 45),Z7582,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3456⟩⟩,⟨⟨⟨Z147,Z3830,Z147,Z147⟩,⟨Z993,Z5373,Z993,Z993⟩,⟨(R (R Z1628 u24 24) u64 64),Z6807,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2552 113)⟩,⟨⟨Z297,Z4829,Z297,Z297⟩,⟨(R Z1169 u24 24),Z5598,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1848,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1848,Z1848⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z496,Z5003,Z496,Z496⟩,⟨Z1357,(R (R Z5972 u16 16) u80 80),Z1357,Z1357⟩,⟨Z2045,(R (R Z7441 u16 16) u80 80),Z2045,Z2045⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z615 u108 108),Z5181,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1463 u124 124),Z6504,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2325 109),Z7709,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,Z5236,Z724,Z724⟩,⟨(R u93 Z1496 93),(R Z6604 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R Z7741 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z188,Z4733,Z188,Z188⟩,⟨Z1024,(R (R Z5447 u42 42) u106 106),Z1024,Z1024⟩,⟨Z1757,(R Z6863 u108 108),Z1757,Z1757⟩,(R u113 Z2605 113)⟩,⟨⟨Z343,(R (R Z4887 u42 42) u106 106),Z343,Z343⟩,⟨(R u88 Z1239 88),(R (R Z5659 u56 56) u120 120),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1936,Z7248,Z1936,Z1936⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨Z534,Z5064,Z534,Z534⟩,⟨Z1396,Z6160,Z1396,Z1396⟩,⟨Z2197,(R (R Z7466 u16 16) u80 80),Z2197,Z2197⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z907 u17 17),(R (R Z5281 u56 56) u120 120),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1529 93),Z6696,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u108 108),(R Z7775 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z256,(R (R Z4761 u42 42) u106 106),Z256,Z256⟩,⟨(R u93 Z1077 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,(R (R Z6941 u16 16) u80 80),Z1800,Z1800⟩,(R Z2678 u124 124)⟩,⟨⟨(R u88 Z382 88),Z4931,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1293 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1969,Z1969⟩,(R u60 Z3054 60)⟩,⟨⟨Z555,Z5104,Z555,Z555⟩,⟨Z1416,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1416,Z1416⟩,⟨(R Z2240 u108 108),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z967,Z5338,Z967,Z967⟩,⟨(R u29 Z1567 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),(R Z7820 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z285,Z4802,Z285,Z285⟩,⟨(R u88 Z1132 88),(R (R Z5555 u56 56) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1829,(R (R Z7053 u16 16) u80 80),Z1829,Z1829⟩,Z2777⟩,⟨⟨Z455,(R (R Z4975 u56 56) u120 120),Z455,Z455⟩,⟨Z1343,(R (R Z5800 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u103 Z2019 103),(R (R Z7414 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z580,(R (R Z5144 u56 56) u120 120),Z580,Z580⟩,⟨(R u60 Z1433 60),Z6392,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2313 109),(R (R Z7617 u64 64) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3464⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,⟨Z1003,(R (R Z5386 u56 56) u120 120),Z1003,Z1003⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6834,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2556 113)⟩,⟨⟨Z314,Z4838,Z314,Z314⟩,⟨(R u88 Z1178 88),Z5606,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1856,(R Z7152 u108 108),Z1856,Z1856⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z507 u106 106),Z5010,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1362,Z5996,Z1362,Z1362⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z7445 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5197,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z6528,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z7715 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5209,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z6548,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R Z7722 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z167,Z3876,Z167,Z167⟩,⟨(R Z1011 u24 24),Z5420,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u88 Z1647 88),Z6842,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2576 49)⟩,⟨⟨Z329,Z4850,Z329,Z329⟩,⟨(R u88 Z1184 88),(R (R Z5621 u56 56) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1866 u108 108),(R (R Z7188 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,(R (R Z5025 u56 56) u120 120),Z512,Z512⟩,⟨Z1376,Z6052,Z1376,Z1376⟩,⟨(R u103 Z2063 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),Z5249,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),(R Z6640 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7749 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z193,Z4741,Z193,Z193⟩,⟨Z1029,(R (R Z5457 u42 42) u106 106),Z1029,Z1029⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z6880 u64 64),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u113 Z2616 113)⟩,⟨⟨Z353,Z4908,Z353,Z353⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R Z5673 u42 42) u106 106),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z1954,Z7262,Z1954,Z1954⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z541,Z5074,Z541,Z541⟩,⟨Z1404,Z6212,Z1404,Z1404⟩,⟨Z2212,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2212,Z2212⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z930 u81 81),(R (R Z5296 u42 42) u106 106),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1534 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7784,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z265,Z4775,Z265,Z265⟩,⟨Z1102,Z5521,Z1102,Z1102⟩,⟨Z1818,Z6963,Z1818,Z1818⟩,(R u113 Z2708 113)⟩,⟨⟨Z392,Z4942,Z392,Z392⟩,⟨Z1322,(R (R (R (R Z5734 u42 42) u56 56) u106 106) u120 120),Z1322,Z1322⟩,⟨Z1975,(R Z7381 u108 108),Z1975,Z1975⟩,(R u60 Z3062 60)⟩,⟨⟨Z560,Z5118,Z560,Z560⟩,⟨(R u60 Z1422 60),(R (R Z6341 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2250 60),Z7517,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z984 u81 81),Z5350,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1582 93),Z6793,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),(R (R Z7831 u64 64) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z4815,Z290,Z290⟩,⟨Z1140,(R (R Z5573 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1834,(R (R Z7072 u16 16) u80 80),Z1834,Z1834⟩,(R Z2782 u120 120)⟩,⟨⟨Z480,Z4985,Z480,Z480⟩,⟨Z1348,(R (R Z5841 u42 42) u106 106),Z1348,Z1348⟩,⟨(R u103 Z2026 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3205⟩,⟨⟨Z593,(R (R Z5158 u42 42) u106 106),Z593,Z593⟩,⟨Z1447,Z6416,Z1447,Z1447⟩,⟨(R u109 Z2318 109),Z7691,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z695 u16 16),(R (R Z5215 u42 42) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z6572,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z7732 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z178,Z3880,Z178,Z178⟩,⟨Z1017,Z5432,Z1017,Z1017⟩,⟨(R (R Z1733 u33 33) u42 42),(R Z6849 u108 108),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u103 Z333 103),(R (R Z4864 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1228 88),(R (R Z5639 u56 56) u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1870 u108 108),(R (R Z7193 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2946⟩,⟨⟨Z519,(R (R (R (R Z5038 u42 42) u56 56) u106 106) u120 120),Z519,Z519⟩,⟨Z1388,(R Z6076 u108 108),Z1388,Z1388⟩,⟨Z2074,(R (R Z7455 u16 16) u80 80),Z2074,Z2074⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,Z5259,Z776,Z776⟩,⟨(R u29 Z1506 29),Z6656,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u64 64),(R Z7758 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4747 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1033 88),(R (R Z5469 u56 56) u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6927,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2644⟩,⟨⟨Z366,(R (R Z4914 u42 42) u106 106),Z366,Z366⟩,⟨Z1254,(R (R (R (R Z5689 u42 42) u56 56) u106 106) u120 120),Z1254,Z1254⟩,⟨Z1962,Z7280,Z1962,Z1962⟩,Z3041⟩,⟨⟨Z545,Z5090,Z545,Z545⟩,⟨Z1409,(R (R Z6306 u16 16) u80 80),Z1409,Z1409⟩,⟨Z2232,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2232,Z2232⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z934 u81 81),(R (R Z5320 u42 42) u106 106),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1554 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R Z7797 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z275,Z4786,Z275,Z275⟩,⟨(R Z1116 u24 24),Z5532,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1822,(R Z6994 u108 108),Z1822,Z1822⟩,Z2734⟩,⟨⟨(R u1 Z408 1),Z4960,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R (R Z5754 u42 42) u106 106),Z1330,Z1330⟩,⟨(R u103 Z2007 103),(R (R Z7401 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u60 Z3072 60)⟩,⟨⟨Z567,Z5125,Z567,Z567⟩,⟨(R u60 Z1426 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2261 60),Z7552,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3436⟩⟩,⟨⟨⟨Z139,Z3818,Z139,Z139⟩,⟨Z989,Z5364,Z989,Z989⟩,⟨(R Z1604 u127 127),Z6801,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2549 113),(R Z7842 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z294,(R (R Z4822 u56 56) u120 120),Z294,Z294⟩,⟨Z1164,(R (R Z5591 u42 42) u106 106),Z1164,Z1164⟩,⟨Z1838,(R (R Z7076 u16 16) u80 80),Z1838,Z1838⟩,Z2787⟩,⟨⟨Z486,Z4996,Z486,Z486⟩,⟨Z1354,Z5956,Z1354,Z1354⟩,⟨Z2030,(R (R (R Z7437 u16 16) u80 80) u108 108),Z2030,Z2030⟩,Z3209⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z5174 u42 42) u56 56) u106 106) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1456,Z6444,Z1456,Z1456⟩,⟨(R u109 Z2322 109),Z7699,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3613,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z720 u80 80),(R (R Z5228 u42 42) u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),Z6588,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7736,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z184,Z3884,Z184,Z184⟩,⟨(R u88 Z1021 88),Z5441,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1737 u33 33) u42 42),(R Z6856 u108 108),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u113 Z2602 113)⟩,⟨⟨Z340,(R (R Z4883 u42 42) u106 106),Z340,Z340⟩,⟨(R u88 Z1233 88),Z5654,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2990⟩,⟨⟨Z530,Z5058,Z530,Z530⟩,⟨Z1393,Z6120,Z1393,Z1393⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,(R (R Z5270 u42 42) u106 106),Z901,Z901⟩,⟨(R u29 Z1510 29),Z6676,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7769 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z4755,Z244,Z244⟩,⟨(R u29 Z1044 29),(R (R Z5488 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1797 103),(R (R Z6938 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4923,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,(R (R Z7297 u16 16) u80 80),Z1966,Z1966⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z550,(R (R Z5098 u56 56) u120 120),Z550,Z550⟩,⟨Z1413,(R (R Z6316 u16 16) u80 80),Z1413,Z1413⟩,⟨(R Z2237 u108 108),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z959 u17 17),Z5330,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1564 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z7805,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z4799,Z282,Z282⟩,⟨(R u88 Z1124 88),Z5540,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1826,(R Z7016 u108 108),Z1826,Z1826⟩,Z2768⟩,⟨⟨(R u65 Z441 65),Z4970,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R (R Z5772 u42 42) u106 106),Z1337,Z1337⟩,⟨(R u103 Z2013 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z574,Z5132,Z574,Z574⟩,⟨Z1430,Z6366,Z1430,Z1430⟩,⟨(R u45 Z2298 45),(R Z7587 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3460⟩⟩,⟨⟨⟨Z148,Z3854,Z148,Z148⟩,⟨Z997,(R (R Z5375 u42 42) u106 106),Z997,Z997⟩,⟨(R (R Z1629 u16 16) u64 64),Z6812,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2553 113)⟩,⟨⟨Z299,(R (R Z4831 u42 42) u106 106),Z299,Z299⟩,⟨(R Z1172 u24 24),Z5599,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1850,(R Z7121 u108 108),Z1850,Z1850⟩,(R u103 Z2829 103)⟩,⟨⟨Z497,(R (R Z5005 u42 42) u106 106),Z497,Z497⟩,⟨Z1358,Z5980,Z1358,Z1358⟩,⟨Z2048,(R (R Z7442 u16 16) u80 80),Z2048,Z2048⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5188 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1464 u124 124),(R Z6508 u108 108),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2326 109),Z7710,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),(R (R Z5240 u42 42) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1497 93),Z6608,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7742,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z189,Z4736,Z189,Z189⟩,⟨Z1025,Z5448,Z1025,Z1025⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z6864 u108 108),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u103 Z344 103),(R (R Z4899 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1241 88),Z5661,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1937,(R Z7250 u108 108),Z1937,Z1937⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z535,(R (R Z5066 u42 42) u106 106),Z535,Z535⟩,⟨Z1400,(R (R Z6174 u16 16) u80 80),Z1400,Z1400⟩,⟨Z2198,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2198,Z2198⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z908 u17 17),Z5283,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1530 93),Z6704,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7776 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z261,(R (R Z4764 u56 56) u120 120),Z261,Z261⟩,⟨(R u93 Z1082 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),(R (R Z6944 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z383,(R (R Z4933 u56 56) u120 120),Z383,Z383⟩,⟨(R Z1304 u81 81),(R (R Z5718 u42 42) u106 106),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1971,(R (R Z7301 u16 16) u80 80),Z1971,Z1971⟩,(R u60 Z3055 60)⟩,⟨⟨Z556,Z5106,Z556,Z556⟩,⟨(R u60 Z1417 60),(R (R Z6326 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2241,Z7490,Z2241,Z2241⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,Z5341,Z970,Z970⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6788 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2525 49),(R Z7821 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z286,Z4803,Z286,Z286⟩,⟨(R u88 Z1133 88),(R (R Z5566 u42 42) u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1830,(R Z7067 u64 64),Z1830,Z1830⟩,Z2778⟩,⟨⟨Z459,Z4979,Z459,Z459⟩,⟨Z1344,(R (R Z5803 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u103 Z2021 103),(R (R Z7415 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z581,Z5146,Z581,Z581⟩,⟨Z1440,Z6396,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R Z7622 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3465⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,⟨Z1004,Z5388,Z1004,Z1004⟩,⟨(R u88 Z1637 88),(R Z6838 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u113 Z2557 113)⟩,⟨⟨Z317,(R (R Z4842 u42 42) u106 106),Z317,Z317⟩,⟨(R u88 Z1179 88),Z5608,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1857,(R Z7156 u108 108),Z1857,Z1857⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z508 u106 106),(R (R Z5014 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1365,(R Z6004 u108 108),Z1365,Z1365⟩,⟨(R u103 Z2057 103),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5198,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1474 29),(R Z6532 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R Z7716 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3575,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z671,Z5210,Z671,Z671⟩,⟨(R u93 Z1486 93),Z6556,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z7724,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z172,Z3877,Z172,Z172⟩,⟨(R Z1014 u24 24),(R (R Z5424 u42 42) u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u88 Z1650 88),Z6843,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u103 Z330 103),(R (R Z4852 u42 42) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1186,Z5623,Z1186,Z1186⟩,⟨Z1867,(R (R Z7189 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2933 113)⟩,⟨⟨Z513,Z5027,Z513,Z513⟩,⟨Z1380,Z6064,Z1380,Z1380⟩,⟨(R u103 Z2065 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),(R (R Z5251 u42 42) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),(R Z6644 u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R Z7751 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z4742,Z194,Z194⟩,⟨Z1030,Z5458,Z1030,Z1030⟩,⟨Z1765,(R Z6882 u64 64),Z1765,Z1765⟩,(R u113 Z2617 113)⟩,⟨⟨Z354,Z4909,Z354,Z354⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R Z5676 u56 56) u120 120),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1956,(R Z7272 u108 108),Z1956,Z1956⟩,(R u60 Z3009 60)⟩,⟨⟨Z542,(R (R Z5081 u42 42) u106 106),Z542,Z542⟩,⟨Z1406,Z6220,Z1406,Z1406⟩,⟨Z2229,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z2229,Z2229⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z931 u81 81),(R (R Z5299 u56 56) u120 120),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1535 93),(R Z6747 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z7786 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,(R (R Z4777 u42 42) u106 106),Z267,Z267⟩,⟨Z1105,(R (R Z5525 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1819,(R Z6964 u108 108),Z1819,Z1819⟩,(R u113 Z2714 113)⟩,⟨⟨(R u88 Z395 88),(R (R Z4948 u56 56) u120 120),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1323,(R (R Z5736 u42 42) u106 106),Z1323,Z1323⟩,⟨Z1976,(R (R Z7382 u64 64) u108 108),Z1976,Z1976⟩,(R u60 Z3066 60)⟩,⟨⟨Z562,(R (R Z5120 u42 42) u106 106),Z562,Z562⟩,⟨(R u60 Z1423 60),(R (R Z6342 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2251,(R Z7521 u64 64),Z2251,Z2251⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z985 u81 81),(R (R Z5359 u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1590 93),Z6795,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R Z7832 u64 64) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z4816,Z291,Z291⟩,⟨Z1146,(R (R Z5582 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1835,(R (R Z7073 u16 16) u80 80),Z1835,Z1835⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z482 u42 42),(R (R Z4987 u56 56) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1349,(R (R (R (R Z5843 u42 42) u56 56) u106 106) u120 120),Z1349,Z1349⟩,⟨(R u103 Z2027 103),(R (R Z7434 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3206⟩,⟨⟨Z594,(R (R Z5161 u56 56) u120 120),Z594,Z594⟩,⟨Z1450,(R Z6424 u108 108),Z1450,Z1450⟩,⟨(R u109 Z2319 109),Z7695,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z714,Z5216,Z714,Z714⟩,⟨(R u93 Z1490 93),(R Z6576 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z7733,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z181,Z3881,Z181,Z181⟩,⟨Z1018,Z5434,Z1018,Z1018⟩,⟨(R (R Z1734 u33 33) u42 42),Z6850,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R u49 Z2589 49)⟩,⟨⟨Z334,(R (R Z4869 u42 42) u106 106),Z334,Z334⟩,⟨(R u88 Z1229 88),Z5641,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7194 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u60 Z2947 60)⟩,⟨⟨Z522,(R (R Z5040 u42 42) u106 106),Z522,Z522⟩,⟨Z1389,Z6080,Z1389,Z1389⟩,⟨(R Z2082 u120 120),(R (R Z7458 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,(R (R Z5261 u42 42) u106 106),Z894,Z894⟩,⟨(R u29 Z1507 29),Z6664,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7765 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4749,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1034 88),Z5471,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1789 u33 33),(R (R Z6932 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u60 Z2648 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4915,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R (R Z5691 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,(R Z7282 u64 64),Z1963,Z1963⟩,Z3045⟩,⟨⟨Z546,Z5091,Z546,Z546⟩,⟨Z1410,(R (R Z6308 u16 16) u80 80),Z1410,Z1410⟩,⟨Z2233,(R (R Z7481 u16 16) u80 80),Z2233,Z2233⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,(R (R Z5323 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1555 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R Z7800 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z4789,Z276,Z276⟩,⟨(R Z1117 u24 24),Z5533,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1823,Z6995,Z1823,Z1823⟩,Z2754⟩,⟨⟨Z429,(R (R Z4962 u56 56) u120 120),Z429,Z429⟩,⟨Z1332,(R (R Z5757 u56 56) u120 120),Z1332,Z1332⟩,⟨(R u103 Z2008 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z568,Z5127,Z568,Z568⟩,⟨Z1427,Z6352,Z1427,Z1427⟩,⟨(R u60 Z2262 60),(R Z7556 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨Z991,(R (R Z5366 u42 42) u106 106),Z991,Z991⟩,⟨Z1606,Z6803,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R Z7847 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z295,Z4824,Z295,Z295⟩,⟨Z1166,(R (R Z5594 u56 56) u120 120),Z1166,Z1166⟩,⟨Z1845,(R (R Z7077 u16 16) u80 80),Z1845,Z1845⟩,(R u63 Z2802 63)⟩,⟨⟨Z488,(R (R Z4998 u56 56) u120 120),Z488,Z488⟩,⟨Z1355,Z5964,Z1355,Z1355⟩,⟨Z2041,(R (R Z7438 u16 16) u80 80),Z2041,Z2041⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5176 u42 42) u106 106),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1461 u124 124),Z6496,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2323 109),(R Z7705 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R Z721 u80 80),(R (R Z5231 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),Z6592,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z7738,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z185,Z3885,Z185,Z185⟩,⟨(R u88 Z1022 88),Z5443,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1750,Z6857,Z1750,Z1750⟩,(R u113 Z2603 113)⟩,⟨⟨(R u103 Z341 103),(R (R Z4884 u42 42) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1235 88),(R (R Z5656 u42 42) u106 106),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z531,Z5061,Z531,Z531⟩,⟨Z1394,Z6132,Z1394,Z1394⟩,⟨Z2189,(R (R Z7462 u16 16) u80 80),Z2189,Z2189⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z904 u17 17),(R (R Z5273 u56 56) u120 120),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1527 93),Z6680,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2469,Z7770,Z2469,Z2469⟩⟩,⟨⟨Z247,Z4757,Z247,Z247⟩,⟨(R u93 Z1070 93),(R (R (R (R Z5490 u42 42) u56 56) u106 106) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1798 103),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4928,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z5708,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,(R (R Z7298 u16 16) u80 80),Z1967,Z1967⟩,(R Z3049 u124 124)⟩,⟨⟨Z551,Z5100,Z551,Z551⟩,⟨Z1414,(R (R Z6320 u16 16) u80 80),Z1414,Z1414⟩,⟨(R Z2238 u108 108),(R (R Z7486 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z960 u17 17),Z5331,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1565 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7806,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z283,Z4800,Z283,Z283⟩,⟨(R u88 Z1125 88),(R (R Z5547 u56 56) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1827,(R Z7017 u108 108),Z1827,Z1827⟩,Z2769⟩,⟨⟨(R u65 Z446 65),(R (R Z4972 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5784 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u103 Z2015 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z575,Z5139,Z575,Z575⟩,⟨(R u60 Z1431 60),Z6368,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2303 45),(R Z7596 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3462⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,⟨Z998,(R (R Z5378 u56 56) u120 120),Z998,Z998⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6817 u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2554 113)⟩,⟨⟨Z300,(R (R Z4834 u56 56) u120 120),Z300,Z300⟩,⟨(R u88 Z1175 88),(R (R Z5601 u42 42) u106 106),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1851,Z7122,Z1851,Z1851⟩,(R u103 Z2832 103)⟩,⟨⟨Z499,Z5006,Z499,Z499⟩,⟨Z1359,Z5988,Z1359,Z1359⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,Z3306⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5195,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1465 u124 124),Z6512,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2328 109),(R Z7712 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z747 u16 16),Z5241,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),Z6620,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z7745,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z190,Z4737,Z190,Z190⟩,⟨(R u88 Z1026 88),(R (R Z5450 u56 56) u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z6868 u64 64) u108 108),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u103 Z345 103),Z4904,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1244 88),(R (R Z5665 u42 42) u106 106),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1940,Z7251,Z1940,Z1940⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z536,(R (R Z5069 u56 56) u120 120),Z536,Z536⟩,⟨Z1401,Z6184,Z1401,Z1401⟩,⟨Z2199,(R (R (R Z7468 u16 16) u80 80) u108 108),Z2199,Z2199⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z921,(R (R Z5292 u42 42) u106 106),Z921,Z921⟩,⟨(R u93 Z1531 93),(R Z6708 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7777 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z262,Z4769,Z262,Z262⟩,⟨(R u93 Z1083 93),Z5510,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u88 Z385 88),Z4939,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1307,(R (R Z5721 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1972,(R (R Z7305 u16 16) u80 80),Z1972,Z1972⟩,(R u60 Z3056 60)⟩,⟨⟨Z557,(R (R Z5108 u42 42) u106 106),Z557,Z557⟩,⟨Z1418,(R (R Z6328 u16 16) u80 80),Z1418,Z1418⟩,⟨Z2247,Z7495,Z2247,Z2247⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,Z5343,Z979,Z979⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6790 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2526 49),(R (R Z7822 u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z287,(R (R Z4806 u42 42) u106 106),Z287,Z287⟩,⟨(R u88 Z1134 88),(R (R Z5567 u42 42) u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1831,(R (R Z7068 u16 16) u80 80),Z1831,Z1831⟩,Z2779⟩,⟨⟨Z465,Z4980,Z465,Z465⟩,⟨Z1345,(R (R Z5812 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u103 Z2022 103),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z585,(R (R Z5150 u42 42) u106 106),Z585,Z585⟩,⟨Z1441,(R Z6400 u64 64),Z1441,Z1441⟩,⟨(R u109 Z2315 109),Z7688,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3467⟩⟩,⟨⟨⟨Z164,Z3873,Z164,Z164⟩,⟨Z1005,(R (R (R (R Z5399 u42 42) u56 56) u106 106) u120 120),Z1005,Z1005⟩,⟨Z1639,Z6839,Z1639,Z1639⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z322 u39 39),(R (R Z4845 u56 56) u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1180 88),(R (R Z5610 u42 42) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1860,(R (R Z7157 u64 64) u108 108),Z1860,Z1860⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z509 u106 106),(R (R Z5017 u56 56) u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1368,Z6008,Z1368,Z1368⟩,⟨(R u103 Z2058 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5201 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z6536,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z7718,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29915 ok29915)
