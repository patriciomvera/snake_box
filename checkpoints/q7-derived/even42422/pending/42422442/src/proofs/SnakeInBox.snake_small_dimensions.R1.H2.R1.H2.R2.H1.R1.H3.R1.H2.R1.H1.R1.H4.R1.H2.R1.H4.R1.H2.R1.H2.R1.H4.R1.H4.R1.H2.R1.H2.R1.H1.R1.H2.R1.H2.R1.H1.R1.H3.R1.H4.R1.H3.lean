import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s34957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 9076861042636729712710) (lf 57349)) (node (lf 999903581552459918) (lf 1135001675037114412) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015777091735) (lf 100067101294636) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672278) (lf 5534689829625983565832) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 1135030262339436640) (lf 31338833174565) (lf 31338833174565)) (node (lf 8389107741) (lf 123157516910646) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 1153003977374351372) (lf 6376054863) (lf 6376054863))) (node (node (lf 43432789794823) (lf 3408249) (lf 43432789794823) (lf 43432789794823)) (node (lf 90673421238057828838834188) (lf 7822338300747308433424) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7822338331541218279556) (lf 698139315498287116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 1153029266679037972) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670533) (lf 954870333855924252) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318524526737) (lf 94568603549726) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832738501) (lf 1044926383417786406) (lf 14832738501) (lf 14832738501)) (node (lf 8389566517) (lf 1153018272770555942) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597579) (lf 3244301) (lf 1153056760912593012) (lf 1597579)) (node (lf 6509797393) (lf 12080144436) (lf 6509797393) (lf 6509797393)) (node (lf 3825655861) (lf 123156845821996) (lf 3825655861) (lf 3825655861)) (node (lf 15101255881) (lf 6789140484234552836104) (lf 15101255881) (lf 15101255881))) (node (node (lf 900812294115631238) (lf 3457353) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 57728186064937) (lf 85771570872336) (lf 57728186064937) (lf 57728186064937)) (node (lf 4228243487) (lf 112163608428616) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 9002902897670079692812) (lf 843877) (lf 843877))) (node (node (lf 783713206245908618) (lf 734172510832263184) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8707709976289488437388) (lf 6346436651858344083484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 738675560569667598) (lf 1646665) (lf 1646665)) (node (lf 128108541542568) (lf 1153018271696814102) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 100615985488019) (lf 864780749256523806) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 9298023791147809767454) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644899552838074382) (lf 140749300785200) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880279) (lf 1153052357631524902) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 13087801408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288719529) (lf 109962840309806) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827019) (lf 8560081958509419560968) (lf 1827019) (lf 1827019))) (node (node (lf 42333143965709) (lf 3473751) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168319113) (lf 6641602564839673528336) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744817) (lf 9298167936022699835476) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990851) (lf 7305739393590442262542) (lf 1990851) (lf 1990851))) (node (node (lf 9731956877) (lf 900827137522073616) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510351) (lf 7822230220953321111580) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 1062934734143586324) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 1153056754604359702) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 188425) (lf 774711505823563816) (lf 188425) (lf 188425)) (node (lf 101716973740181) (lf 7527046293573482151976) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 1062958374113345606) (lf 16309215443) (lf 16309215443)) (node (lf 1007723) (lf 1153051258790969392) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 2617368583) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 1135019264605519939) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564851) (lf 9298059832039456702516) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 9003056017858387312648) (lf 8389369885) (lf 8389369885))) (node (node (lf 112711552868493) (lf 3211625) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234443) (lf 7822230214356251344912) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 698136016694919176) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 6789140490831622602772) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 878294296783290396) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 10469621788) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053954476615417994) (lf 140747555692566) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1648378493627121710) (lf 1153029267752779812) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1946329101) (lf 878297596391964716) (lf 1946329101) (lf 1946329101)) (node (lf 9002857885867424645268) (lf 112161460944936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916693) (lf 1099009161364930670) (lf 14295916693) (lf 14295916693)) (node (lf 17248936127) (lf 1153051259327840312) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 1153056757825585222) (lf 77978150488493595035746308)) (node (lf 4362330141) (lf 107214061289518) (lf 4362330141) (lf 4362330141)) (node (lf 135802102669463) (lf 105564659515436) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650899) (lf 6789068426640514777096) (lf 16577650899) (lf 16577650899))) (node (node (lf 4899282953) (lf 3547567) (lf 4899282953) (lf 4899282953)) (node (lf 26940786663433) (lf 16913031292) (lf 26940786663433) (lf 26940786663433)) (node (lf 16980123837) (lf 7896125303430559924288) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 9002749775282748817420) (lf 1843423) (lf 1843423))) (node (node (lf 81605370723237347941498886) (lf 3506553) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511141) (lf 116557896908816) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 792718755963994124) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 9003056024455457079316) (lf 15638257831) (lf 15638257831))) (node (node (lf 954848892909928580) (lf 10940022812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751766697) (lf 7084360459103108497438) (lf 106114751766697) (lf 106114751766697)) (node (lf 121509793800333) (lf 1107976778201088038) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664461493) (lf 1153022670817132582) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 794689) (lf 1008906383028650038) (lf 794689) (lf 794689)) (node (lf 3825655849) (lf 7527082325669036064814) (lf 3825655849) (lf 3825655849)) (node (lf 15034138824) (lf 8707601867903835865096) (lf 15034138824) (lf 15034138824))) (node (node (lf 9597722763) (lf 3490125) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335525) (lf 6420178585559972954128) (lf 101716168335525) (lf 101716168335525)) (node (lf 1581247) (lf 117661166649416) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 9076861010750892507148) (lf 1892581) (lf 1892581))) (node (node (lf 9346855575561) (lf 878288798419763216) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060943) (lf 7895963154052764991516) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259970569) (lf 882790748645785614) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108407095464) (lf 1153022669743390742) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 118208171532423) (lf 918841536971112478) (lf 118208171532423) (lf 118208171532423)) (node (lf 16308953267) (lf 9298077834343338311710) (lf 16308953267) (lf 16308953267)) (node (lf 15101141137) (lf 1062950677531951160) (lf 15101141137) (lf 15101141137)) (node (lf 16577650871) (lf 9002839867066505691184) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 918844288233209928) (lf 95119098552453) (lf 95119098552453)) (node (lf 105565532897448) (lf 963865983540903982) (lf 105565532897448) (lf 105565532897448)) (node (lf 1663131) (lf 7305739390291907379208) (lf 1663131) (lf 1663131))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128105521225897) (lf 7527046280379342618640) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197695665) (lf 138553498501216) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315726437) (lf 8707754993589701623822) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316510998665) (lf 954842291477438480) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403519221927) (lf 100066027552796) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012101) (lf 747682760361295894) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 8707610890496253411364) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 466965) (lf 819747494782369827) (lf 466965) (lf 466965)) (node (lf 103916265447589) (lf 7084333443002902364200) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158341) (lf 140750777180230) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020088513050675216444) (lf 8560172056890246201400) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4765048839) (lf 3506485) (lf 4765048839) (lf 4765048839)) (node (lf 96218610196615) (lf 138546787237955) (lf 96218610196615) (lf 96218610196615)) (node (lf 1466523) (lf 116560312827956) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 9076861008551869251592) (lf 15101304989) (lf 15101304989))) (node (node (lf 6346382602072256233604) (lf 3178861) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 7527091316375616405520) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 747682759421771784) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1153011674492731412) (lf 16443547845) (lf 16443547845))) (node (node (lf 1946329107) (lf 878297595318222876) (lf 1946329107) (lf 1946329107)) (node (lf 35737416622097) (lf 9298122869240100470812) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 882795697320525860) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 8707908128071660404772) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 990878240020267148) (lf 864785697394393132) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 65424767508519) (lf 123156577386536) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416773) (lf 140753864188020) (lf 16443416773) (lf 16443416773)) (node (lf 140753998954686) (lf 9002902928456405270596) (lf 140753998954686) (lf 140753998954686))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1153055660595642472) (lf 1335429)) (node (lf 794655) (lf 13087653934) (lf 794655) (lf 794655)) (node (lf 9076653869361651925158) (lf 7896125292435443646508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650887) (lf 8781316786604770230280) (lf 16577650887) (lf 16577650887))) (node (node (lf 92918464454789) (lf 3293509) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 6420169578360718196752) (lf 57727112241161) (lf 57727112241161)) (node (lf 12684992669) (lf 12885540928) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 6789194529629104635916) (lf 1826975) (lf 1826975))) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915460010125) (lf 138548129792016) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217785703672605851654) (lf 1044920335097200652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1153051256911921172) (lf 16577781959) (lf 16577781959))) (node (node (lf 1237015) (lf 1134992876326379548) (lf 1237015) (lf 1237015)) (node (lf 864788446912544936) (lf 98966650126366) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 43435743043599) (lf 828759096714264624) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041812513849524) (lf 8707755006783841157158) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 918839882200670272) (lf 1351843) (lf 1351843)) (node (lf 4362543157) (lf 7527091332868290822190) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 6494001586253917896712) (lf 761931) (lf 761931))) (node (node (lf 13624270987) (lf 3457359) (lf 13624270987) (lf 13624270987)) (node (lf 97318121824393) (lf 8264852992934283558928) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819226783) (lf 116561923440716) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 8781325797102559870990) (lf 1876131) (lf 1876131))) (node (node (lf 26939175854089) (lf 878296495001272336) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049777679) (lf 7379472334386467536924) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512069) (lf 1071941932995690510) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 1153030366324899862) (lf 16040960235) (lf 16040960235))) (node (node (lf 963857191810515078) (lf 954870333990141982) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339638464533) (lf 9298113863140357341214) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034024080) (lf 891820488761327684) (lf 15034024080) (lf 15034024080)) (node (lf 7986815033) (lf 1153029268558086192) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 1135017065582231619) (lf 125906229502117) (lf 125906229502117)) (node (lf 516147) (lf 138550143057966) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1153022668803866632) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787531) (lf 3375457) (lf 112709673787531) (lf 112709673787531)) (node (lf 8560118009301034123428) (lf 6715398548333900709904) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231151792) (lf 90170356359204) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 9076861011850404134926) (lf 7315693637) (lf 7315693637))) (node (node (lf 792713258540826760) (lf 10939924496) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7010555477762724118670) (lf 7822284264148849655836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1646729) (lf 891797948437413910) (lf 1646729) (lf 1646729)) (node (lf 1135037413930598604) (lf 8560081973902582349860) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269787) (lf 954855485616750627) (lf 1269787) (lf 1269787)) (node (lf 134702591025301) (lf 7822230227550390878248) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1108013062084804712) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719069) (lf 8560181064089500958776) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 1135023662652096579) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575925) (lf 138550545711156) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 1153055654153191432) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046286980775231620) (lf 3342701) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 864770298527350800) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 891797947497889800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 7305703368091958116372) (lf 7449944167) (lf 7449944167))) (node (node (lf 1946329093) (lf 878307490923020316) (lf 1946329093) (lf 1946329093)) (node (lf 35737416572945) (lf 6420223629252828135454) (lf 35737416572945) (lf 35737416572945)) (node (lf 12249124504285601153036) (lf 1071946881670430756) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662547) (lf 9076861023945032040484) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 918841537910636588) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855654) (lf 7527055302971760164908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 8559919828922833928200) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249050817) (lf 9076861041537218084932) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 1153052362329145452) (lf 1335431)) (node (lf 237585) (lf 954862087988478004) (lf 237585) (lf 237585)) (node (lf 9076653868811560468630) (lf 11543363628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 8707538817509052563464) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 756683911430455428) (lf 3227975) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31338833158153) (lf 7379400270195359711248) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592311) (lf 117660629778496) (lf 4362592311) (lf 4362592311)) (node (lf 17248821471) (lf 8707691942095406694412) (lf 17248821471) (lf 17248821471))) (node (node (lf 96217938911367) (lf 3473789) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709976289488486564) (lf 7526983236581629083676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 963880284776317062) (lf 1107970729880502284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047028777) (lf 1153011674626949142) (lf 7047028777) (lf 7047028777))) (node (node (lf 5838921751) (lf 774708756708950046) (lf 5838921751) (lf 5838921751)) (node (lf 864788446778294416) (lf 7527136360068471586846) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12322920488879339946054) (lf 1062946279485440048) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986896951) (lf 1153049059096592422) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 1008911880586788928) (lf 1351717) (lf 1351717)) (node (lf 532537) (lf 7527136368864564609070) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 9002758780282980319240) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 15944059559947) (lf 3473749) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104447402121) (lf 7084306408210998558736) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362543153) (lf 14227767374) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 8781388847497343172622) (lf 1892515) (lf 1892515))) (node (node (lf 3288473613) (lf 864780748316999696) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 8264916049926136627228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012103) (lf 792718756500865044) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 9076861016248450646038) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551422750854) (lf 10603749406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93091568025198314593337380) (lf 6420241649148895789096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 1098986071620747332) (lf 5704933395) (lf 5704933395)) (node (lf 206716105719864) (lf 8707908134668730171440) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 1543577607) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 1008918479804039244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564861) (lf 105565196386356) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 8707754990291166740488) (lf 8389369941) (lf 8389369941))) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (node (lf 8560118009301034107016) (lf 95667175669776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 581699) (lf 129752774959212) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 8707538824106122330132) (lf 6778560549) (lf 6778560549))) (node (node (lf 5570207763) (lf 1134986279256612880) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715618958) (lf 109961632350236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302231115) (lf 1098963531296833558) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 8560118002699601379364) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302683) (lf 1135014319756378152) (lf 1302683) (lf 1302683)) (node (lf 9002857885867424759972) (lf 100066832859176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 1108015258624950299) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153060608667254972) (lf 8707908139066776682552) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 15033172003) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4094074909) (lf 112162400469046) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 8707529812508821061644) (lf 1826911) (lf 1826911))) (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403915789) (lf 9298023783451228373008) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713432342661) (lf 1098963530357309448) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 8707691946493453205524) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 85767142006812) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681310224) (lf 6420241643651337650206) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15906480331) (lf 792724804284579878) (lf 15906480331) (lf 15906480331)) (node (lf 2007157) (lf 6789194543922755797030) (lf 2007157) (lf 2007157))) (node (node (lf 122606218043535) (lf 1008913530458210348) (lf 122606218043535) (lf 122606218043535)) (node (lf 101717107957927) (lf 7822230229749414133804) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 6124958618387998687240) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 1153056757691367492) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 1153051260267364422) (lf 90117)) (node (lf 8191210140077751713934) (lf 900827139535339566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 135802505339063) (lf 7527136367765052981292) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419007622332438) (lf 6051198663690790535176) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 40133315338245) (lf 3375425) (lf 40133315338245) (lf 40133315338245)) (node (lf 22542605918217) (lf 1135030264486920288) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559221) (lf 138550679928886) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 6789140486433576091660) (lf 6376054815) (lf 6376054815))) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390292645) (lf 112159850332176) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 698140415009931276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 8707754996888236507156) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136348821) (lf 963856087936163868) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 6715398556030482104350) (lf 106114751783081) (lf 106114751783081)) (node (lf 15906480325) (lf 1062940781927301158) (lf 15906480325) (lf 15906480325)) (node (lf 7852433461) (lf 8560118003799113007142) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 6510092317) (lf 1135006073083625524) (lf 6510092317) (lf 6510092317)) (node (lf 3825655861) (lf 9298167914032467279916) (lf 3825655861) (lf 3825655861)) (node (lf 15101239497) (lf 7231862342004387381256) (lf 15101239497) (lf 15101239497))) (node (node (lf 900812294115631236) (lf 3391821) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 57727649128457) (lf 9297861653864642740240) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575607) (lf 13422411848) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1153030365653811212) (lf 876647) (lf 876647))) (node (node (lf 783713206245908614) (lf 878287698908119056) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1433647) (lf 6420223628153316507676) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 747682759824424974) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 8707691947592964833302) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118208171532435) (lf 864777994370547742) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 109961766567966) (lf 12148170899) (lf 12148170899)) (node (lf 15101173961) (lf 882806692436803640) (lf 15101173961) (lf 15101173961)) (node (lf 16577880247) (lf 7305739412282139934768) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 1135012670153392192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288703145) (lf 9298059828740921819182) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 9002803816279254106120) (lf 1826971) (lf 1826971))) (node (node (lf 42334217707533) (lf 3490135) (lf 42334217707533) (lf 42334217707533)) (node (lf 128105521160357) (lf 6715389541134645952528) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557171377) (lf 138552693194836) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 1153022669206519822) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015049) (lf 918813493921603600) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221931) (lf 8264952078723155656732) (lf 131403519221931) (lf 131403519221931)) (node (lf 1646789) (lf 1071941933398343700) (lf 1646789) (lf 1646789)) (node (lf 68726792233005) (lf 6494001601647080685604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 466967) (lf 878296496611885096) (lf 466967) (lf 466967)) (node (lf 134702591025331) (lf 7822194198753371848744) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 1071965573368102982) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 1153052358302613552) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 4764852231) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 1135019269370642508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564843) (lf 112162266251316) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1153049057083326472) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293049477) (lf 3309929) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772000427) (lf 98965710602256) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 698139315229851656) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 8560027921910960783380) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365777) (lf 116558702215196) (lf 26941189365777) (lf 26941189365777)) (node (lf 1679437) (lf 747687708499165220) (lf 1679437) (lf 1679437)) (node (lf 1648378493358686254) (lf 8707755005684329529380) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 85837127663780156267462668) (lf 810742501865848876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1499191) (lf 11274928168) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1108016360619688046) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577847519) (lf 1153055657374416952) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 9003074085033454960744) (lf 1106053)) (node (lf 6509813789) (lf 954870335063883822) (lf 6509813789) (lf 6509813789)) (node (lf 135801968418967) (lf 7527172396562072010796) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134423) (lf 7305577260705321746440) (lf 14430134423) (lf 14430134423))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 5829873768000938803216) (lf 57727649128487) (lf 57727649128487)) (node (lf 12685058221) (lf 112163071557696) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1153011673955860492) (lf 15101321375) (lf 15101321375))) (node (node (lf 81605370723245044590043142) (lf 3539321) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318390243469) (lf 9298113855443775946768) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834058006599) (lf 828747552983023628) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 1153049057888632852) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087519248530) (lf 10469531676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97318390276241) (lf 7527082316872943042590) (lf 97318390276241) (lf 97318390276241)) (node (lf 130305886822541) (lf 140748629696550) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664330421) (lf 8707745999584586399782) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 872488965) (lf 3490073) (lf 872488965) (lf 872488965)) (node (lf 6510092305) (lf 12215148598) (lf 6510092305) (lf 6510092305)) (node (lf 3825655849) (lf 7822230230848925761582) (lf 3825655849) (lf 3825655849)) (node (lf 15034122440) (lf 8781388844198808289288) (lf 15034122440) (lf 15034122440))) (node (node (lf 11476770955) (lf 3359055) (lf 11476770955) (lf 11476770955)) (node (lf 92919941079177) (lf 7084261372214724771856) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292335) (lf 123158724870216) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1153051256375050252) (lf 1925349) (lf 1925349))) (node (node (lf 1140973581) (lf 756694357259911184) (lf 1140973581) (lf 1140973581)) (node (lf 25841409253391) (lf 92369446043676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1477220814650114056) (lf 891797947900542990) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1925227) (lf 8707745990788493377558) (lf 1925227) (lf 1925227))) (node (node (lf 118209782210711) (lf 86866653634590) (lf 118209782210711) (lf 118209782210711)) (node (lf 8929043885775664726162) (lf 963857187447881758) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034056904) (lf 1071957876786708536) (lf 15034056904) (lf 15034056904)) (node (lf 1112522164304265398) (lf 1153022671488221232) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 109956397858883) (lf 125905692598437) (lf 125905692598437)) (node (lf 105565532881064) (lf 116559910174766) (lf 105565532881064) (lf 105565532881064)) (node (lf 999920077649821850) (lf 8560117987306438590472) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104984289417) (lf 7822194185559232315408) (lf 128104984289417) (lf 128104984289417)) (node (lf 869299194305118384) (lf 85221278965768) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 9002902898769591320590) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940489) (lf 963849490866397200) (lf 9731940489) (lf 9731940489)) (node (lf 131403519221903) (lf 7379562406379015110684) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490495625) (lf 792718756635082774) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 9002758795676143108132) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825377289) (lf 900812295390167080) (lf 3825377289) (lf 3825377289)) (node (lf 103916265447573) (lf 7379481348182792060968) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 1062977065811017832) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050138345532) (lf 8707746009480191049784) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 963886874261880899) (lf 100616656707719) (lf 100616656707719)) (node (lf 1400987) (lf 117659824472116) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1153051256106614792) (lf 14832804045) (lf 14832804045))) (node (node (lf 7526974222789667537028) (lf 3195245) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 100065222246416) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336097181701) (lf 792718755695558664) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 6494001592850987663380) (lf 16443547813) (lf 16443547813))) (node (node (lf 3556941843) (lf 810737553593761820) (lf 3556941843) (lf 3556941843)) (node (lf 35737416605737) (lf 123155772080156) (lf 35737416605737) (lf 35737416605737)) (node (lf 12249124504285601153092) (lf 891802896575283236) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1990771) (lf 9003056033251550101540) (lf 1990771) (lf 1990771))) (node (node (lf 990895282651873428) (lf 900827139401121836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 65424633258023) (lf 138549740404776) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295802005) (lf 140753998405750) (lf 14295802005) (lf 14295802005)) (node (lf 140753462083774) (lf 1153030369411907652) (lf 140753462083774) (lf 140753462083774))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1153056760107286632) (lf 1597573)) (node (lf 4362330129) (lf 864790095440904244) (lf 4362330129) (lf 4362330129)) (node (lf 9076653869361651925142) (lf 8265060173910305767468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430036119) (lf 9002677715489687502856) (lf 14430036119) (lf 14430036119))) (node (node (lf 110510650499205) (lf 3342661) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339370061861) (lf 6641530507245635469328) (lf 31339370061861) (lf 31339370061861)) (node (lf 16980091053) (lf 1135012667535769664) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 7305703363693911605260) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387271) (lf 3391869) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739076749) (lf 6198817663272125448220) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 1062934733606715404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 9076897043945958047764) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080563219) (lf 1135014318951071772) (lf 2080563219) (lf 2080563219)) (node (lf 797232803100295312) (lf 9297969747952281223198) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 61029271330887) (lf 882802294390292528) (lf 61029271330887) (lf 61029271330887)) (node (lf 1103514964915290292) (lf 1153030367398641702) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 954868685058244672) (lf 1368227) (lf 1368227)) (node (lf 3825639465) (lf 819750794927980590) (lf 3825639465) (lf 3825639465)) (node (lf 778323) (lf 6789149491433807593480) (lf 778323) (lf 778323))) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 128104984289447) (lf 86871082516496) (lf 128104984289447) (lf 128104984289447)) (node (lf 1564847) (lf 117661435084876) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 1153003977508569102) (lf 1925351) (lf 1925351))) (node (node (lf 3288473615) (lf 783715955024183312) (lf 3288473615) (lf 3288473615)) (node (lf 91276186993368266130636814) (lf 7527046286976412385308) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 698140415546802196) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 8707908120375079010326) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870386419851410) (lf 1008895937332641822) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 123158994157712) (lf 1044942876092203076) (lf 123158994157712) (lf 123158994157712)) (node (lf 7852597305) (lf 8707755012281399296048) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 7231862348606289805445) (lf 3359023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6641602578041397330052) (lf 954875276826345539) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516139) (lf 7084369478396991160372) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 8560172030501967134728) (lf 8389402717) (lf 8389402717))) (node (node (lf 95118293049483) (lf 3408225) (lf 95118293049483) (lf 95118293049483)) (node (lf 8560081976655523119240) (lf 7084333429808762830864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231119024) (lf 91269867986982) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 9076870019049658892302) (lf 7315693605) (lf 7315693605))) (node (node (lf 1204243) (lf 9664225296) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 8265006121918684200988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15638012041) (lf 1044920335768289302) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413930598572) (lf 8707655926492527198244) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 237595) (lf 1008898686447255592) (lf 237595) (lf 237595)) (node (lf 103915996881045) (lf 98967321215016) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 140753058881640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153060609204256988) (lf 8707755016679445807160) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 1135023667417153620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362575917) (lf 7527136373262611120182) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1153056753664835592) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980976582788) (lf 3162479) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 59926672416805) (lf 7822284257551779889168) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 1044920334828765192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 8707655917696434176020) (lf 7047274567) (lf 7047274567))) (node (node (lf 3557007381) (lf 900805692213452828) (lf 3557007381) (lf 3557007381)) (node (lf 91880723694654925561987088) (lf 6715371534432717832222) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827939107644646129676) (lf 1098968479434702884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880275) (lf 1153051257985663012) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080563215) (lf 94568939372588) (lf 2080563215) (lf 2080563215)) (node (lf 93696104730989123407855638) (lf 783720898397323308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 8707493781512778776584) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248821441) (lf 1153051260133146692) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 9076897092324469669996) (lf 1597575)) (node (lf 532509) (lf 954862082686738484) (lf 532509) (lf 532509)) (node (lf 1515577) (lf 116559775957036) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1153003977105915912) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 900799099506311300) (lf 3293511) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999397) (lf 7526974222785304559632) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592303) (lf 9298122889031309770816) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 9002839847275296391180) (lf 1843421) (lf 1843421))) (node (node (lf 6420178585566483398790) (lf 3506557) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 711654508266242076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035937878814244998) (lf 140747891376140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 8707610882799672016918) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830836371475) (lf 878296495940796446) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466419) (lf 864777995108745246) (lf 1466419) (lf 1466419)) (node (lf 12322848423038629232654) (lf 1071953478740197424) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986798647) (lf 9003074048749571244070) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 1008913531800387648) (lf 29140078370853) (lf 29140078370853)) (node (lf 466985) (lf 864786791201767470) (lf 466985) (lf 466985)) (node (lf 1827037) (lf 1153012773199069192) (lf 1827037) (lf 1827037))) (node (node (lf 42333143932939) (lf 3359063) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716705222821) (lf 7379454313390888255504) (lf 101716705222821) (lf 101716705222821)) (node (lf 11806208975238779568176) (lf 15033172046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 1153011674090078222) (lf 1990891) (lf 1990891))) (node (node (lf 3288473609) (lf 864770297789153296) (lf 3288473609) (lf 3288473609)) (node (lf 91277957943850287122137102) (lf 94568469331996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512009) (lf 882790749048438804) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 1153051257046138902) (lf 15772246187) (lf 15772246187))) (node (node (lf 188437) (lf 13087522846) (lf 188437) (lf 188437)) (node (lf 93091568025198314593337364) (lf 6641602578033813061672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1107993270875504708) (lf 14430150867) (lf 14430150867)) (node (lf 206715971502136) (lf 1153049059767681072) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 13691543628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548467) (lf 9298023803242437673012) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 9002902895471056437256) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787525) (lf 3162467) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 7084360451406527102992) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 130852286586990) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1153003977911222292) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 734173611149213724) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 112160655638556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302214667) (lf 1107970730551590934) (lf 5302214667) (lf 5302214667)) (node (lf 1135037413527748780) (lf 8707691955289546227748) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269907) (lf 783720896249823267) (lf 1269907) (lf 1269907)) (node (lf 9002857885867424759956) (lf 7896071247040891846696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 1108015261108060268) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1139544861982818492) (lf 1153049060304551992) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 15033720928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8389107765) (lf 12214452278) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 9002677717688710758412) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603750411) (lf 3277175) (lf 25840603750411) (lf 25840603750411)) (node (lf 90671650296583557193433100) (lf 900799095546380304) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125908377247941) (lf 1107970729612066824) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 1153022669609173012) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626131) (lf 107212853329948) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215908654132547092496) (lf 7084324430306089467934) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 13758980237) (lf 828753601303609382) (lf 13758980237) (lf 13758980237)) (node (lf 68727329415253) (lf 8560081975002093977638) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 855771350710796430) (lf 11544059948) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107957911) (lf 98967589650476) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 6789041405042750504968) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 8707908146763358076998) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 1153052359779008582) (lf 90119)) (node (lf 253981) (lf 918841538044854318) (lf 253981) (lf 253981)) (node (lf 101717107859607) (lf 864785691690139692) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 6124985639985762959368) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 2751602697) (lf 3408193) (lf 2751602697) (lf 2751602697)) (node (lf 57727112241189) (lf 16912769148) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559213) (lf 109964048269376) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 7231862344203410636812) (lf 6375989279) (lf 6375989279))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577771) (lf 9298077826646756917264) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670170696942895236) (lf 738675560435449868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1153030366190682132) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283269) (lf 1008895937198424092) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524493969) (lf 783713201815928862) (lf 97318524493969) (lf 97318524493969)) (node (lf 13758931085) (lf 1071947981182058534) (lf 13758931085) (lf 13758931085)) (node (lf 68727329169461) (lf 8707691956389057855526) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 532497) (lf 864791194952532022) (lf 532497) (lf 532497)) (node (lf 4362543159) (lf 138550008840236) (lf 4362543159) (lf 4362543159)) (node (lf 15034138836) (lf 7305649318299359805448) (lf 15034138836) (lf 15034138836))) (node (node (lf 1138699) (lf 3440973) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 6198817656675055681552) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575599) (lf 116561655005256) (lf 12953575599) (lf 12953575599)) (node (lf 942115) (lf 8707908114877520871436) (lf 942115) (lf 942115))) (node (node (lf 783713206178758790) (lf 734173610343907344) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189316623) (lf 7084306414808068325404) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 792718756098211854) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 9002839852772854530070) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782145171) (lf 878307491057238046) (lf 118209782145171) (lf 118209782145171)) (node (lf 16308936883) (lf 7822338308443889827870) (lf 16308936883) (lf 16308936883)) (node (lf 13758963857) (lf 891813891691561016) (lf 13758963857) (lf 13758963857)) (node (lf 16577781975) (lf 8560118009296671146032) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 1135012667535679552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105565532897460) (lf 112161863598126) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 1153018270757289992) (lf 1728715) (lf 1728715))) (node (node (lf 42334217805837) (lf 3539287) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447385737) (lf 7084324422609508073488) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197728441) (lf 123159664394326) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 8707745986390446866446) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956873) (lf 918841536031588368) (lf 9731956873) (lf 9731956873)) (node (lf 105015240155303) (lf 98966515908636) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012101) (lf 140747891441684) (lf 15638012101) (lf 15638012101)) (node (lf 13429720636300764741676) (lf 6789149506826970382372) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3825393673) (lf 878297596123529256) (lf 3825393673) (lf 3825393673)) (node (lf 99517816152213) (lf 94569274638376) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 1098987171132375110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020088513050675347548) (lf 1153055656837546032) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 117653516173379) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564827) (lf 12080234548) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 8781713103371979554824) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479093893) (lf 3342697) (lf 112710479093893) (lf 112710479093893)) (node (lf 15772016811) (lf 9297969740255699828752) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 698140414741495816) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 8707601874500905631764) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 9298113862040845713436) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928551710789) (lf 792723704772952100) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 9002902910864219226148) (lf 16040943791) (lf 16040943791))) (node (node (lf 103914386137229) (lf 810742495423397932) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638441930791) (lf 116559507521576) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443482325) (lf 140753461534830) (lf 16443482325) (lf 16443482325)) (node (lf 140753999085790) (lf 1153056756886061112) (lf 140753999085790) (lf 140753999085790))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 9076861061328427384936) (lf 1138821)) (node (lf 253969) (lf 1008913530592428078) (lf 253969) (lf 253969)) (node (lf 135801968320663) (lf 109962706092076) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038151) (lf 8559955857719852957704) (lf 14967038151) (lf 14967038151))) (node (node (lf 92918464454791) (lf 3195205) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174537) (lf 6198808649475800924176) (lf 31338833174537) (lf 31338833174537)) (node (lf 12685058205) (lf 9298077853035035983936) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 9002758782482003574796) (lf 1827031) (lf 1827031))) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577765) (lf 117657408552976) (lf 130304007577765) (lf 130304007577765)) (node (lf 56630151028807) (lf 882790748511567884) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 9003074038853966594068) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087049461892) (lf 13087506460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106114751766673) (lf 7822230222052832739358) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854107422429315212) (lf 828759092217905179) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135041812513980628) (lf 1153029267886997542) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 466999) (lf 98967723868206) (lf 466999) (lf 466999)) (node (lf 778333) (lf 9002749773083725561864) (lf 778333) (lf 778333))) (node (node (lf 13624254603) (lf 3408207) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402149) (lf 7526983229984559317008) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819292319) (lf 138551887888456) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 6124994650483552600078) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854093) (lf 774708755769425936) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026049810471) (lf 6420241642551826022428) (lf 61026049810471) (lf 61026049810471)) (node (lf 1477237857281687560) (lf 1044920335231418382) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449976939) (lf 1153029266813255702) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782145159) (lf 107212987547678) (lf 118209782145159) (lf 118209782145159)) (node (lf 1482805) (lf 10603839518) (lf 1482805) (lf 1482805)) (node (lf 13691846800) (lf 1107986673805738040) (lf 13691846800) (lf 13691846800)) (node (lf 7986913385) (lf 8707746005082144538672) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 954873077803057219) (lf 99517145063557) (lf 99517145063557)) (node (lf 499763) (lf 117659421818926) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 8707691939896383438856) (lf 1810525) (lf 1810525))) (node (node (lf 86321394720907) (lf 3473755) (lf 86321394720907) (lf 86321394720907)) (node (lf 128105521160329) (lf 94567664025616) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933595545776) (lf 85221547401228) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258181) (lf 8707908115977032499214) (lf 7047258181) (lf 7047258181))) (node (node (lf 11879456909) (lf 1008895936393117712) (lf 11879456909) (lf 11879456909)) (node (lf 131403384971407) (lf 7527136358968959959068) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 828747553654112278) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 1153012775078117412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 466953) (lf 918826693899681832) (lf 466953) (lf 466953)) (node (lf 101716973625493) (lf 95668786282536) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327672045637) (lf 1071984265065775208) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852565098911132447113276) (lf 9002893914660080746552) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 14227767363) (lf 127005875314855) (lf 127005875314855)) (node (lf 855787295240175770) (lf 123157382692916) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353237) (lf 9003083039456151584776) (lf 16980353237) (lf 16980353237))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 7379562399781945344016) (lf 24741897609229) (lf 24741897609229)) (node (lf 55531042086981) (lf 828747552714588168) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 9002758786880050085908) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004465171) (lf 864780749122306076) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941055115281) (lf 138548935098396) (lf 26941055115281) (lf 26941055115281)) (node (lf 12249052438445024641036) (lf 1044925283906158628) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913395) (lf 1153049058962374692) (lf 7986913395) (lf 7986913395))) (node (node (lf 990895282651873420) (lf 918828887084204067) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 65424633159703) (lf 6641611587432091074604) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416725) (lf 6124949611188743929864) (lf 16443416725) (lf 16443416725)) (node (lf 135255903944894) (lf 8707908145663846449220) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 9003083094431732973676) (lf 1138823)) (node (lf 6509813777) (lf 864790088998453300) (lf 6509813777) (lf 6509813777)) (node (lf 9076626847213796245654) (lf 112161729380396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650839) (lf 1153002877594271752) (lf 16577650839) (lf 16577650839))) (node (node (lf 110512261111941) (lf 3162439) (lf 110512261111941) (lf 110512261111941)) (node (lf 26940786647049) (lf 6715317483540607893520) (lf 26940786647049) (lf 26940786647049)) (node (lf 16980091037) (lf 116561118134336) (lf 16980091037) (lf 16980091037)) (node (lf 193520556818524) (lf 9002803818478277361676) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812884109) (lf 6346391615862070296604) (lf 130304812884109) (lf 130304812884109)) (node (lf 98531217821735768159698950) (lf 1071941932861472780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1153055654958497812) (lf 15503777959) (lf 15503777959))) (node (node (lf 3691241495) (lf 756694358199435294) (lf 3691241495) (lf 3691241495)) (node (lf 864788446912544912) (lf 7527091324072197799966) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232104501263) (lf 891809493645049904) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135041811574325428) (lf 8707908129171172032550) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 954868679756505152) (lf 1400995) (lf 1400995)) (node (lf 3825639465) (lf 7896026214343152943150) (lf 3825639465) (lf 3825639465)) (node (lf 680011) (lf 8560036922513145774088) (lf 680011) (lf 680011))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 6346436645261274316816) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564831) (lf 123158993305676) (lf 1564831) (lf 1564831)) (node (lf 1990887) (lf 7231862345302922264590) (lf 1990887) (lf 1990887))) (node (node (lf 1140957193) (lf 878297594512916496) (lf 1140957193) (lf 1140957193)) (node (lf 91277957943850287122169894) (lf 774704903049543708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 110514274869385) (lf 738675560972320788) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 1153049058022850582) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870385950048390) (lf 1008913529518686238) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 64325255864341) (lf 123155906297886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 1062957274601717828) (lf 1728595) (lf 1728595)) (node (lf 206716105818168) (lf 9002902917461288992816) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 1105927) (lf 3440943) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855906) (lf 963882476215304259) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 417835) (lf 100067638165556) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 8707745983091911983112) (lf 6510321693) (lf 6510321693))) (node (node (lf 112710479093899) (lf 3440993) (lf 112710479093899) (lf 112710479093899)) (node (lf 8560118005452542083208) (lf 7379481334988652527632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620096901296) (lf 96767426125872) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564549) (lf 1153052356020912142) (lf 7852564549) (lf 7852564549))) (node (node (lf 1543675923) (lf 13087408144) (lf 1543675923) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 105563585773596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638012041) (lf 1062934734277804054) (lf 15638012041) (lf 15638012041)) (node (lf 1067481769849749676) (lf 9002803831672416895012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 253979) (lf 11275624488) (lf 253979) (lf 253979)) (node (lf 134702322458773) (lf 9297969753449839362088) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 1071986464089030764) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153060609204256956) (lf 9002902921859335503928) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 14362001475) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389140541) (lf 105565330604086) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 9002650696090946486284) (lf 16980353181) (lf 16980353181))) (node (node (lf 1171471) (lf 3244399) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 8265006115321614434320) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 1062934733338279944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 9002803822876323872788) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704491029) (lf 918820090991370268) (lf 5704491029) (lf 5704491029)) (node (lf 11215841098488869093392) (lf 7084306415907579953182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12249124504285601103884) (lf 1107975678689460260) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880243) (lf 1153052357497307172) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 107213927071788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 93696104703966975552176150) (lf 95669054717996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 1152998479547695112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224555201) (lf 1153052359644790852) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 1153055660864077932) (lf 1204363)) (node (lf 794653) (lf 1008905283517022260) (lf 794653) (lf 794653)) (node (lf 35737953558581) (lf 9298113870836938735660) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101255893) (lf 6125057697579801018376) (lf 15101255893) (lf 15101255893))) (node (node (lf 7379454313395251101828) (lf 3342663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 702640711941718032) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228309039) (lf 123158187999296) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 8707745985290935238668) (lf 17248821469) (lf 17248821469))) (node (node (lf 711647915559436422) (lf 3539325) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709976289488486540) (lf 8264852999531353325596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486466154191170060422) (lf 698139315632504846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 9002758787979561713686) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47832446984211) (lf 878297595452440606) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 12322920480632667160590) (lf 1098975076504469552) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986667575) (lf 9076861025044543668262) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 12886237248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288719541) (lf 105564793733166) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 6789194527430081380360) (lf 1810635) (lf 1810635))) (node (node (lf 42334217674763) (lf 3408215) (lf 42334217674763) (lf 42334217674763)) (node (lf 97318121808009) (lf 92368640737296) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691389105) (lf 16912449614) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 1153012773601722382) (lf 1925315) (lf 1925315))) (node (node (lf 79724190736521) (lf 878307490117713936) (lf 79724190736521) (lf 79724190736521)) (node (lf 91277957943849737030778894) (lf 783712102304301084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638012103) (lf 891797948303196180) (lf 15638012103) (lf 15638012103)) (node (lf 1071986469458493610) (lf 1153052356557783062) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675913) (lf 1134993975838007326) (lf 1543675913) (lf 1543675913)) (node (lf 93091568025198314593222676) (lf 7084324435803647606824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 140750642962500) (lf 16309199059) (lf 16309199059)) (node (lf 1024123) (lf 9003074054247129382960) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 13690830915) (lf 1368103) (lf 1368103)) (node (lf 1548459) (lf 7822320306140008218676) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1153030365385375752) (lf 8389369933) (lf 8389369933))) (node (node (lf 95118293082253) (lf 3309923) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154485291) (lf 7379508356586416799760) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 135250333098102) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 6125057704176870785044) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 878288799225069596) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 9298077833243826683932) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 140747554906134) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1153022670682914852) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 783720904101576748) (lf 1269899) (lf 1269899)) (node (lf 9002839869819446395028) (lf 105564391079976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 1108015258960576620) (lf 14295916741) (lf 14295916741)) (node (lf 17249001711) (lf 9003074058645175894072) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 15033172035) (lf 1384489) (lf 1384489)) (node (lf 4094009373) (lf 116560447045686) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 1153002877862707212) (lf 6510338127) (lf 6510338127))) (node (node (lf 43432789794827) (lf 3309943) (lf 43432789794827) (lf 43432789794827)) (node (lf 90673421238059478307651620) (lf 109960827043856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111747289221) (lf 140747891343368) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798663) (lf 8707745989688981749780) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670547) (lf 954852741669879836) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 7527046288075924013086) (lf 97318524526761) (lf 97318524526761)) (node (lf 112713566560397) (lf 882796796832153638) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566565) (lf 8707655927592038826022) (lf 8389566565) (lf 8389566565))) (node (node (lf 999886538786652302) (lf 11543273516) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 135802102669491) (lf 9297969755648862617644) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248672326) (lf 8707502788712033533960) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 1153049061244076102) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 1153055658313941062) (lf 548871)) (node (lf 2080612369) (lf 95668451000366) (lf 2080612369) (lf 2080612369)) (node (lf 135802102669479) (lf 7896071249239915102252) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 6493920521460625080328) (lf 14430134471) (lf 14430134471))) (node (node (lf 4899086345) (lf 3522881) (lf 4899086345) (lf 4899086345)) (node (lf 31339370061863) (lf 16912449603) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953559197) (lf 7822338327135587500096) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 8707601870102859120652) (lf 15101321431) (lf 15101321431))) (node (node (lf 81605370651179753903570950) (lf 3473785) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130303739125901) (lf 9664315408) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172895966150788) (lf 747682759690207244) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8707908119275567382548) (lf 15638257863) (lf 15638257863))) (node (node (lf 810733704834072708) (lf 1008913529384468508) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751783057) (lf 95668115193886) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906480269) (lf 1098969578946330662) (lf 15906480269) (lf 15906480269)) (node (lf 139104664576181) (lf 9002839861568947552294) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 794641) (lf 954863182198366262) (lf 794641) (lf 794641)) (node (lf 4362543159) (lf 7379508373079091216430) (lf 4362543159) (lf 4362543159)) (node (lf 14363033800) (lf 8560027915313891016712) (lf 14363033800) (lf 14363033800))) (node (node (lf 1006739467) (lf 3457357) (lf 1006739467) (lf 1006739467)) (node (lf 97318121824421) (lf 6346391609265000529936) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575583) (lf 9298113886230101524552) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 9003074034455920082956) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1187857) (lf 711647910458277904) (lf 1187857) (lf 1187857)) (node (lf 61026184060967) (lf 7822176177757792567324) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259986953) (lf 828747553117241358) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541313192) (lf 9076626829067826954262) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 100615985488007) (lf 918821190502998046) (lf 100615985488007) (lf 100615985488007)) (node (lf 12282388627) (lf 112160789856286) (lf 12282388627) (lf 12282388627)) (node (lf 15101173905) (lf 1044936279022436408) (lf 15101173905) (lf 15101173905)) (node (lf 16577781943) (lf 8707691961886615994416) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 918844280247222339) (lf 99517413531813) (lf 99517413531813)) (node (lf 101717040857256) (lf 954858784151945262) (lf 101717040857256) (lf 101717040857256)) (node (lf 1728667) (lf 7231952413996934955016) (lf 1728667) (lf 1728667))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716705222793) (lf 7379472327789397770256) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728433) (lf 138552827412566) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 9002893891570336563214) (lf 1876069) (lf 1876069))) (node (node (lf 11879456911) (lf 79170072240144) (lf 11879456911) (lf 11879456911)) (node (lf 97318524477583) (lf 9297969746852769595420) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490495625) (lf 738675561106538518) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639757) (lf 8560036937906308562980) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 172041) (lf 810740302842593320) (lf 172041) (lf 172041)) (node (lf 134702322573477) (lf 6715398561528040243240) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 1107994370387132486) (lf 1744981) (lf 1744981)) (node (lf 14020088513050675347516) (lf 7305793459875714990136) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 4764917767) (lf 4764917767)) (node (lf 100617059377319) (lf 639043) (lf 100617059377319) (lf 100617059377319)) (node (lf 1466539) (lf 8265096207105371308084) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 9003074032256896827400) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552966797) (lf 3457387) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 7084369458605781860368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 738675560167014408) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 9002749779680795328532) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 783715955829489692) (lf 1220629) (lf 1220629)) (node (lf 26941189333009) (lf 117658213859356) (lf 26941189333009) (lf 26941189333009)) (node (lf 42336231399437) (lf 828752501791981604) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1153030367264423972) (lf 16040911023) (lf 16040911023))) (node (node (lf 846763051944411276) (lf 819749701120606252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 31339772698647) (lf 9298113868637915480104) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803989) (lf 1108019659154571380) (lf 14832803989) (lf 14832803989)) (node (lf 140753999085758) (lf 8707755023276515573828) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1153051262549065832) (lf 1204357)) (node (lf 532511) (lf 11678277678) (lf 532511) (lf 532511)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038103) (lf 8707529810309797806088) (lf 14967038103) (lf 14967038103))) (node (node (lf 110510650499207) (lf 3227973) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999399) (lf 6346382602065745772560) (lf 57728185999399) (lf 57728185999399)) (node (lf 16980091061) (lf 963875879145553984) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 1153012773467504652) (lf 14967038111) (lf 14967038111))) (node (node (lf 96216999387275) (lf 3219847) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304007577741) (lf 123154966773776) (lf 130304007577741) (lf 130304007577741)) (node (lf 43435608825863) (lf 891797947766325260) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040911015) (lf 9076861015148939018260) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087519248516) (lf 1134996726765027356) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106114751733905) (lf 8264952079822667284510) (lf 106114751733905) (lf 106114751733905)) (node (lf 61028197556295) (lf 828759098861748272) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135041812513980596) (lf 8560181054193896308774) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 918839888039215168) (lf 319523) (lf 319523)) (node (lf 4362543157) (lf 7379517380278345973806) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 1153011673687425032) (lf 761939) (lf 761939))) (node (node (lf 11476787339) (lf 3440975) (lf 11476787339) (lf 11476787339)) (node (lf 101716705222823) (lf 711647911196475408) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564855) (lf 13690847308) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 8707538820807587446798) (lf 1876163) (lf 1876163))) (node (node (lf 1140973577) (lf 774698305241579536) (lf 1140973577) (lf 1140973577)) (node (lf 34637770711055) (lf 6641602571436743295004) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512069) (lf 1062934733740933134) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261412394) (lf 8707754997987748134934) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 819742003734659206) (lf 954849988058832926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339638579237) (lf 116558836432926) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034056848) (lf 140749837656120) (lf 15034056848) (lf 15034056848)) (node (lf 7986913337) (lf 9002893910262034235440) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (node (lf 499739) (lf 123156980039726) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 9002839845076273135624) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743115) (lf 3318163) (lf 95117487743115) (lf 95117487743115)) (node (lf 6789194545579406164104) (lf 9297933711458680799248) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231151800) (lf 85221681618958) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1153049057485979662) (lf 7047258149) (lf 7047258149))) (node (node (lf 11879456905) (lf 1008913528579162128) (lf 11879456905) (lf 11879456905)) (node (lf 131403384938639) (lf 864776895597117468) (lf 131403384938639) (lf 131403384938639)) (node (lf 1908937) (lf 882790749182656534) (lf 1908937) (lf 1908937)) (node (lf 139104127393965) (lf 6789194542823244169252) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1261038683465875464) (lf 918841537642201128) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 134702591025317) (lf 7084360464600666636328) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 1099005862830047336) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224719085) (lf 1153029269094957112) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 127004935774343) (lf 1135023665269669972) (lf 127004935774343) (lf 127004935774343)) (node (lf 1548349) (lf 9298167918430513791028) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1153052355618258952) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980976582794) (lf 3309933) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926403964941) (lf 7527136352371890192400) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734412128261) (lf 882790748243132424) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 6789194534027151147028) (lf 1892455) (lf 1892455))) (node (node (lf 46732801122323) (lf 864776894858919964) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605713) (lf 6346436652957855711262) (lf 35737416605713) (lf 35737416605713)) (node (lf 12249124496039062568972) (lf 1062939682415673380) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577896691) (lf 9003074047650059616292) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414155484147122316) (lf 918828892922937388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 93694038668630720082395158) (lf 7084333445201925619756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 6789032397843495747592) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249050849) (lf 1153049061109858372) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 9076870070726705397868) (lf 1204359)) (node (lf 6510092319) (lf 918833290969448500) (lf 6510092319) (lf 6510092319)) (node (lf 9076653869361651826838) (lf 9298077842039919706156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 6789077433839769534472) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 110512261177481) (lf 3211591) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128485) (lf 7084252365015470014480) (lf 57727649128485) (lf 57727649128485)) (node (lf 9298023808193998979228) (lf 9298113881832055013440) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843423) (lf 1153018271025725452) (lf 1843423) (lf 1843423))) (node (node (lf 96217938911371) (lf 3441021) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 7084261378811794538524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575462789314) (lf 1098963530625744908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 8707601875600417259542) (lf 1908841) (lf 1908841))) (node (node (lf 5838725143) (lf 878294296917508126) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912512144) (lf 100066161770526) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 61028197523471) (lf 1044931880975925296) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023543) (lf 9003056034351061729318) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 963875879145463872) (lf 1466531) (lf 1466531)) (node (lf 466997) (lf 100067235512366) (lf 466997) (lf 466997)) (node (lf 679963) (lf 8707610875103090622472) (lf 679963) (lf 679963))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 128105521160359) (lf 6420223621556246741008) (lf 128105521160359) (lf 128105521160359)) (node (lf 1581121) (lf 138552156323916) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 7305649321597894688782) (lf 1892547) (lf 1892547))) (node (node (lf 26939175837705) (lf 810737552788455440) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957880799342247591950) (lf 7895981168451274506268) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1646791) (lf 747682760227078164) (lf 1646791) (lf 1646791)) (node (lf 16040943819) (lf 9003074039953478221846) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870386419851398) (lf 10940039198) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1071964473856475204) (lf 5839167571) (lf 5839167571)) (node (lf 1693418338862825528) (lf 1153030368069730352) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 1008918477656555596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 94905178124558540946620442) (lf 7822284277342989189172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 1153029265873731592) (lf 6241820749) (lf 6241820749))) (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (node (lf 8560118009301034123400) (lf 7822203192758487072784) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 565315) (lf 107762542403652) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 6789077440436839301140) (lf 7852564517) (lf 7852564517))) (node (node (lf 3422724115) (lf 1134996725959720976) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651726) (lf 9298023790048298139676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 1071941933532561430) (lf 1663051) (lf 1663051)) (node (lf 1135037413930401964) (lf 1153018272636338212) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1286299) (lf 1134999476013858856) (lf 1286299) (lf 1286299)) (node (lf 6936804533563976614036) (lf 7084369471799921393704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 1099008061853302892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153060609204125884) (lf 1153030368606601272) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 1135024762163740739) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094074925) (lf 109963377180726) (lf 4094074925) (lf 4094074925)) (node (lf 9298167940976408625308) (lf 1152999579327774732) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 25840603766799) (lf 3482023) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538124849165) (lf 105562780467216) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111747322053) (lf 1071941932593037320) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986864231) (lf 1153018271562596372) (lf 7986864231) (lf 7986864231))) (node (node (lf 5704687637) (lf 918841536836894748) (lf 5704687637) (lf 5704687637)) (node (lf 11215908654132681342992) (lf 92369580261406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13758980293) (lf 140748495478820) (lf 13758980293) (lf 13758980293)) (node (lf 1108019665060905138) (lf 1153055656032239652) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 105014031999119) (lf 1008900885470511148) (lf 105014031999119) (lf 105014031999119)) (node (lf 93696104730989123407757334) (lf 7527082324569524437036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 6051171642093026263048) (lf 1761367) (lf 1761367)) (node (lf 141304157438144) (lf 1153055658179723332) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1335435) (lf 3195149) (lf 1153056760375722092) (lf 1335435)) (node (lf 4362313745) (lf 12080930868) (lf 4362313745) (lf 4362313745)) (node (lf 31339772813353) (lf 117659287601196) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430150857) (lf 6493992579054663139336) (lf 14430150857) (lf 14430150857))) (node (node (lf 900812293645844612) (lf 3408201) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339370061833) (lf 8264843985735028801552) (lf 31339370061833) (lf 31339370061833)) (node (lf 4228309023) (lf 138551351017536) (lf 4228309023) (lf 4228309023)) (node (lf 2105569) (lf 8707754992490189996044) (lf 2105569) (lf 2105569))) (node (node (lf 783705509597364358) (lf 3383707) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8707709974640019669132) (lf 86871887822876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575395639430) (lf 698140415144149006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542600) (lf 1153012774138593302) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 47832447049751) (lf 47832447049751)) (node (lf 7717969971) (lf 105563719991326) (lf 7717969971) (lf 7717969971)) (node (lf 12322920488879339945998) (lf 1107982275759226928) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13798700558169410289718) (lf 1153051258119880742) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 12885450816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 101717107974313) (lf 7822320302841473335342) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 7231916385199915925512) (lf 1810587) (lf 1810587))) (node (node (lf 24740957921293) (lf 3424599) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104984289445) (lf 6420241635954756255760) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197744825) (lf 123159530176596) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 1153018271159943182) (lf 1925283) (lf 1925283))) (node (node (lf 97316511015053) (lf 900809545336029200) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524510375) (lf 95667980976156) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490512009) (lf 1044920335634071572) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 1153055655092715542) (lf 1941613) (lf 1941613))) (node (node (lf 3825393685) (lf 1135014319085289502) (lf 3825393685) (lf 3825393685)) (node (lf 101716973740197) (lf 7379472340983537303592) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 1044943975603830854) (lf 14295916691) (lf 14295916691)) (node (lf 1007731) (lf 9076861030542101807152) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 1543626759) (lf 1543626759)) (node (lf 30239724216359) (lf 13691805772) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548443) (lf 109963242962996) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 8707908112678497615880) (lf 6241755165) (lf 6241755165))) (node (node (lf 112710479126669) (lf 3178857) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745468587) (lf 7527082309176361648144) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 698134917183275016) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 6493992585651732906004) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 756694358065217564) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 963856087936253980) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758980235) (lf 140747891458070) (lf 13758980235) (lf 13758980235)) (node (lf 13503516619794991923246) (lf 8707745998485074772004) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1286173) (lf 783720897659125804) (lf 1286173) (lf 1286173)) (node (lf 9002857884217955877012) (lf 109962437656616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416787) (lf 140753327317100) (lf 16443416787) (lf 16443416787)) (node (lf 17248936159) (lf 9076861034940148318264) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 15033983072) (lf 26940786663461) (lf 26940786663461)) (node (lf 8389107757) (lf 117659958689846) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 8707538819708075819020) (lf 6510338079) (lf 6510338079))) (node (node (lf 43433863536651) (lf 3375481) (lf 43433863536651) (lf 43433863536651)) (node (lf 90673421238059478307651596) (lf 9298059812248247402512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 698136016963354636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 9002893894868871446548) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626117) (lf 954848888547205148) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783085) (lf 8264916051025648255006) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871693) (lf 891803996086911014) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566549) (lf 9002803832771928522790) (lf 8389566549) (lf 8389566549))) (node (node (lf 999903581552459926) (lf 13087637548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015777091751) (lf 7527091331768779194412) (lf 105015777091751) (lf 105015777091751)) (node (lf 12617996332616565440534) (lf 1152999579059339272) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3219847) (lf 9003074066341757288518) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p34957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116c1ee400780fa001a8c8c6110a2d463e2a286df0e3d06de25787e8836706dc00b81b2a31b08c402482528f2b056c0c347918f2a1ab43c8475b803a035481b47578eb61aac3ab518b88b21fbc3f551899232214647b8850992f1e043c18c96a30f0b7419c51858dda096a8c1c5e30c95100e3b7878e8403117c22c868b04010ff620183fd08d909ee25684b104f546061068225134145fe1068225173d45f6255840ea2f71b0c013517982b606c28bbc88111c90906116803505f209020ffc1d9094e40a40ff917582b606328b9c0a901d945c63b78792a08f0764823864aa2df05f48ae516d841a089c5da516b8e2609ea8b4c11f05c202a418f5167890a459625484d0a11342240ff515f844e457a8b1c45d08c60e24268487f88ae222443f516189be1ba4283866f0be607aa8afc20d04322c728aec66f03d5456e1068227044a2e728acc219044a2d520f6c1d703d9437611390dca2af02a4075515583ba075c0755153815204728a8c23505c2009a8a7c7dd0eed44c602e9130a29b40a40c343e987d209928a5c4a5099545261918768a28f1c3c3b4514589b214428a1c05b00d2396a8a0c3a108d944fe22f846b062d3e3e119870f0d8923ee02d805d1f1d200e40188fb0f3d44f60918812a277058c30585c496170ad4387806f04ed2b965858ae50efe2b82585c7810f062c2a89cc08b107720ec89bc90f1029217e47c885ea26b177432551338e36098c09188de90b7243442d513189b214440458895121a204a897ca8d04162a92896c2df06a144ae2e99129922e22de48288b6a24f137c2a580450a09449688390df8432437a890d1212247089c550820b156544865b58b0f040e2ed288fc7030e4144760278188a23708b48378244a233126c25d4903922e1ed4404c8091205445e32987c4a22b135c2785113921a2252888cc85041e2e8a887c22d0481443658f820f16a91ffe44687ff2217238438d510984322db2883caf704362a8276bc06d0135385e0e381c1039a3b5a704ce1703763822882c1f31549440e1a887688f8b1ef43e25101a1fa339487fc1bb19c543f60e381c11a651f1e3de847b0f8d43ee381871ea1f306ec6a550f7878611b287ac821107943ce3b8864aa1e30ec43678039048543be3c587d6a1db056c0c450eb896a438a079c691096a1faa077c0ef001a03ca874c68d0f521fa2873c47f0e861f2a871c1d903fd18c625486890fe61fa438584890cce1f64398818e8aeb1a24871456f8ade18c42ba50e58c9e1a52871c7f321c312a43f550df841a2c7a86ec219044a2d4a26ac6710fb1063e3eb87d90ede1b8c362418b8316003c0c744d38462010c37583cf05820962051c4d508b2134a050c0a30016028286dc04f0a011ff600487ff0ff9436639b8560a1af185c325451f80f6147a86ac37f20b520a648288288a3f138430c87110a3d434e25987eca1a31b7c27f50cf8dc20ab439150cd8466101415b8278a1971b3c12050a589c24292864c7152175431e2f68624a18b184428e50c384661c24159827687530ea423650c18742104285fc04f031942f60ad81b48a33138428c50bb8a6e427a85cc4df0462014401350b78b76192a85ac2df062d23ce48688f2a16734c432550b1a15a2382857c6ed00a2140a448c8cf112142b6487883aa1571dbc3d545198c2614dc28c50a98a72429e383909ea14b184c29b851c908305742364807809a0f540c64345900e210205ac1dd01690cfe1a2833f08d9428e058811ca143138428c509f89c2146a84ec70d21371c541a9509389c2424a84cc249004d425e13d870f212b1c4c3f650938e2a146a848c71304f1423e119827aa11b056c0d748338cd220ca845c18102fa009a844c16108d9421e270851ea10b138438a851ea0eb075c83a5083890e1342840c88f104323e4410507f996a1fcc645507383ae41ca83eccb50fde32da455c91f115523b647c88ec96bb199c3348b5c9177243c44640078e2a09e2000c00700021b443a284f111da23e444748b1923e22ea405c80b116141ee48988d2918723644615079901222fa83bc8c311b221ca437c86f120a22ba834c1d720d141d63399073890e07b2838c383099941be44888cf107d41b62429054a04b19cc812482f90ce241441750698cea41a2835c1d903ba0472834c49503d9419e3c0847b0f9141963988752a0c7219c4828916a0c3202443783f2a0bf0b7c1a947298e0a1c7a393c7270d521ca282ec80d1235416e24284caa09f11e4827505981ca07b282bc235046e11b282ac2df0639414e57e836f18194146249874f0fb540ce3de90329023204443583f2a09f1ef433087810f9140d624c9034a09b40e425d504b848e122c18b504982320802823c16303fd219648a8864a08b138c272864a927f250449f8026a08716dc2eb50418b6e180281fc3a1207b0b7c245846ca0771ef4218878109761f1c81cc91311092d2e10c8b4a9533086c1128a98a06f07b40f4848d031940d61ce83f2a06719843e450318e0640be36e871e91b71ba428248879072048e48688428243048400a8122901f203c44347fb8ff6236c353485791ee215a429c91f10a540b60ad8026a05707641004913922a244a41ac91f106920de46c8836a053110c813c483099540960eb80e7106712440f6480d901a20ca0f5c1d703d5408e39e846b0c95) (ReplayFast.packedGroup 6 0x15c91d490580b6472a47bc6db23a5239e26f91a88c1f01a430748dd89b2469246cc0692425235e11690ca919f1ef487346318c6215d2466c67320b11f363de87cc847f08b411f4245845a091211ec22d0479090e116824283c7074c0f144f589ae13d2465c41d206907d60ea81f484c308bc130451389b2144a131c22f04c52326258904891131ef483347c98f7a1f2228ac4d90a291f2e3de87ca90eb222443a48a991b2235a440c8d9115120ae46c882a90c32204430481b9102206a402c8cf1009226e467889a9047233c411472f91ee1cba453c8f7114d228647b88a090cf2414433487b922a21ea400c9151001228e48a88a290fb247c43e486b923e21aa40fc90f103d1fe648687f88e5f239c39746a791ba1a9a31cc8cb0c71231e466863890fb231c31c487b919218e222bc87b08ad21e643e8456900321e422b4009900200223fcc7f9001120164028008a35f1f3c37191aea40f075c90352638e1a145a90bc063242d474603491d0882f138420b43e189c20f8213dc23304f546161189184961708cc58542418da6090289dc4e52275462e344918aa1b3138c86c50f1853643c286dc4df21b5435625290d48a3301ec28c50d189be4342930c07b2149433e38490ce9067075c4194b5d8cca2d720b2c1db02c90b9e11a82e684ef08cc13b4275846609d22b0c4e30ac1079e0eb81e683d3075c0f441ef83ae07ba12dc23104b50966118825884ab08c412a42578462095a139c23304e5140626f85008a0f137c283451d89c214721d5c2370755171627285c484a708c412941fd83b207f2101c1d9040507ee0ec81faa0671204819450389be140a27fc4df09fd424603c90908c331c4430c50cd80f24332182c235060947d603a91f4a1d312bc87450af89be42ba828c67120a1497e2c28502a4bb119c2318410a4b7111c2418448a4b3009c35b8276a4af043401343218cde063218dc31b08ba0c82882c1332209152e145854aa4ab14fc03892538e1a427a8fec53f00e2424a8f7c7310ea144ce37291eea07f0e5c81e8398917f12ac81f4895875a0632446c06f056a4762426c8811099173e14791fc8b970fe423644f1806e030c278454b845e0c9c8994511808a152c8d144f38076136447088df121e2434446889509e213cc28985110b9e172c34085590c7222fc3005251801a047a848c233081a4242927c23304f607ea926c233080e1c4c13a4279846609e413b83f9067d1d6e339875aa3b308cc8ec51918e22464245ac9151169421603d9084a49743cc32581630b89460e0af864a8bdf17bc8c15249845e0cc4131524789ae13ca132c22f04c947f611786f523f94916366871a860b1cd418251c7845e485c19891c6a4871c2c8d852418252022a8b5c079046610348b551378dc644da91fc04f004d001e1198006a36708bc8d9523d8c7222fe45f89051195001e2028006a4771bd48e55239815a192a91bc6cd246b1bc438d51e38ede1ba48f151d98e264762919c13b011548c6398922f8f9e1d428bbd177103548b6383922b8a42427a8cdc07b233548a62f0864a8c33138403d86190a39489e383851b89c201c428d48f989c201f428d48eb921e23aa412c90d104923d647c88f4a44b0bd4368856923ed488e421837490b708bc42d52218082027a8e6c6df2399487e290871ea43b0ae439351cd8bd6473290dc7090e3d21de48f887708ad0d0e1a1846ca39708bc14491caa3bf1c148ef52198b2e482490bc6f90b2e451290ac6bb0ed1484e1f391d0a423010404d520f8466001a906c6dd223d141626f8504a4174514904c109104e2262903c66f03d1481639092038d561da2900c5550e4d477e8ef87aa90b7098c1bc884390b6210a8ffc45d06a147f61f38264a3df137c02591eea3f70f442f68792a3f30f2c1e0846c87d308bc1f451f78e5a1d128cdc70709c214f48cd51f5868e430a8f9c6b70d72009a8f8c323023d183e26c83ed234a4744307889aa3df162c28145898b1215f432551ed8c2a06d2862c4e10e0a14f4862430586820c1405782e6a3d71c2439048fd8e0e1c823cfc6fd09b246942fd889b0f3e233c47e51e984fa1c828f3c7050e4147961198278a3c717cc1e88792a3c302a409f811ea3bf1ab439043e98dfe0fa28eec7310ea9476e259846ca3b3101c13c51d789ae00c427951b18e621da2825d1b10f9e0b7c8258790a39b137c8e651ada35a1d4289bc76f0f9e1e323e8d137111917c62f887d10f19475611786ff07da09928e6c04f2399474e1598720a3a308bc3808264a19b1c2486651cf896a1a443f451cd8a9214128e5c32504c547261918124a38f226c3078262a38b011c87651c3858e02828e0c4b5237f1a4487151bd8016006c37485e90a0946ee2f5818891cb206c44088e50e3546e60058017236f17b41e8818ca36b1eac38585748c1f233c425460b8c1e182c32551b3864e098a8d8c7cf235f1d4c8d6c6bb0f1946ae03e9092a3531dbc37486c4a24f1ba42f4912691b7137c46d51a787da46528d2c6fd0bf6144a40cc8cf1031468e036809e882f1c44038851c882b10542308416a3431b7439250f1845a43c28cac22f2329467e117832504c604148cec847104f23e4413519b8c2614728ccc00f001606ba8cbc00b0361465637a806504c9145e2708516a3270b342aa80a087c301dc28d43dd87c2)) (q (ReplayFast.packedGroup 6 0x25413e80a50296028204ac0a5007e025480080710a7e144204ac0a5007e223c7ef80950de61c048068f9d0aaa0b348d1c06f013d0256052888f1fbe0254806814b23250256052803f111e3f7c04a8fbf23460054037806b1f3a3b449328845215a15440a580a105823dc48f885231fe2161428080ed0bd60ba4787803911ad47c604a8fbf234601bc7ce806b1da249942a8884b1136015428985f7255e18a28d1c0a5007e1544288c14b013502964478fdf012a3efc75485111e72468c13e82c1059a0ad47b8900d1f3a0bc401a86f500ca235c41c812325023b4403591f10a4214fc04b80a5200147c68d1827d111e3f7c15a8f9d012a3efc2888f3900ca0b3480686f505823dc4754803505e2235c41c812325023b44035826306460514928809aa347144479c8ea9012a3efc2a880a1024e051476880a703e6468c038806f20023e74380903705164aea8d1c5510a223ce491081bb1e1d14462a88ea923e214447f8803700da02547df92210142468c787812700863dc496a82f10db24b8c41e8821028a3b4405381e1018d47c64478fdf012a3efc13e82c1059a0ad47b8900d1f3a1b3c37a92e31072048c9328ed10aa205148f891fd8a324002447d21d202e4abc04a8fbf23fa3e74143888f0aaa489c39385b1024e052c0a2808d1d523b4485480a700c24004969c5972339487695780951f7e47f47ce8287111e155491387030e4e16c438f82c5029605143638f711d523b449718061110e4a028fec88f0aaa4872447d00d0f66406c8938ff123fa4004291888ea3fb4b4c8fe488fa03e1a7c447814525cd223e76892d31f3a01bc806901f0d3e15443d9901b224e3fc497080951f7e0a84973812702963aa401b80a70b56158c88a888f112620841a280c925c607847b88f0f055648823ffc7ff22294b4e80692e9012a3efc1508127028a3b4425c92d2a5d3407c34f92e78aa216c2972c4b906f5489e913900d0de21bcc80b92552001489e2aa9227243a3e72913c5550e02489a971c03505e2443a8f8c06900da02547df809b001a00a4021803f1ee23aa4178910f23e220e2970c6cd0d963fc4893901aa5bf1a7c2d852dd916e18e296dc6eb04b14b663708256a5af224c1a28242a5ab0a5c13f8293201a3e748668fdea5a7018419286f510b54b461888252a59f3fc436f890e909b213428952cd80860c6a965c6d9221e41bc92352c98b9e235a963c7090dc24b168f2827704b222fc12b52c3890a132c231831c8563053c0504095812a3e7415892c1829e4ada95fc6ed04ad47f68fe8f9ca57b01b404c52b98992407a04ac55101294ac61218f70812b053c04a42bd8086094a04ac0a123863f7c04a92b91e1e09f416582bd201a3dc437a90f1255b1b3c2e7d0ad2215025604a8ed100c24ae47878521029e470c7ef92ad1fe200ec9588f710db20a041d882431072048c05082cb201a1bd42e7852304c63ce4800833124c21c3480b52b1a5723c3c290814f23863f7c02182bd23464ac2956c521029e470c7ef92ad201a0b2c0505227a44e400295dc72720194aae30992aaa573053c2a89211238601b4959cfdf2557070c79c4095828601ac95c82cb058e40347ef92bb1fe202549558523200248447878519256306fc79c52ab812a4aec7f892b9057a3dc4165900d25563aa401a86cf058e3f7c0a192b300824ac204ad2bb1fe24ae4290809525654aee95c82c71fbe0b2c956900ca573050c95bc55101414ad6022854d01394ace0a1806b01320b2c806814325563aa416382bd1ee200d47ef806b0aa21b3c90892b19e1e43c441f8891222a158c2d992af8d3e407a956d1270f66406a955c14300d600fc2a8809aa5530d2c08f51e18696478244ac03d248e090c2e38894a54f1bd41488262a54b21b41f952878fee12fc3f652578246495c8e8801d250d02963808069045e1364091911324ae474428980a5033a1fe292bc70100d247c609191f104c548a61a7870f211d432e0ad925722f1179e1a790ca860f179c91440ab860e1cd4055520980c6485c1949208a5470e841eb52a18e2609da5d5c1f30bf62eaa94fc6b30ea14a7639c80ab81560b9a085c05f02154a6e25384d0a1031b44053803705ea032c8409114a5331b6c88f410b83e6042a94bc6930c494a56363911ea52712bc23652918cce1f4a947c45d03d90fee1fd81b4a51b1c34843528b896a4a26348902a91cf1cc4473528787c606d2942c6d5248d4a0e366854aa5030c94131527f8dbe140a8cec325233949f624381eaa4f7129c0fd4c4987460592619cc49033e30ca8cfd19f1eb23d141458f4ea4f319cc0f452778d42445293ac69103f949ce34581fc91b717cc46d527180e24282937cd6b0c9549b6402884aa4d71b6c3915269815a15f486c5267a48a1b3401d88e11176491a932c061064a1bd4131525f8e1a1472927c6db0e3d492e3728502a4771c243915213819a009a8e9c4ad23971a2c81551c78fe6028a8d4c669091a07b28d2c66903d14676084919d04c5213644e884d04c5467e8cf8f51050e3d1a8cfc28f05423d0a873c34921971c3c13b509787c606ca833c7150a39412e371904aa0b34114925504980d6427a13cc2af04f140de030919ea06b075c81b454b8dea152a278c4d709e1247e0ec924e8f3f1be48e3406780ce1e7a48ac233212d243e26f925e921b) (q (ReplayFast.packedGroup 6 0x4c7c842c05b00ba3e7484290008a63184c2989066a63f47c404a8e6909e63aa40158085263b04d4045531b85764c661e78258a62f47c480b810b201a1bc4042871b248a1b1c3658ff12036150c2f480510a0947f6472808a8fff158c3ff51f1a3e2042c80680951cd2149c8fe52f38c1a181c32544f38216403404a8e6909e61484293852920023fc40258585113a140435485eb24c24bca988c563222942163099084a61f04ec7df44f389e6400404a8e6903824c2e28c8f38a55f04bc045489d8a5e243a279c0951cd2017480b810b201a1bc40428dd91bba227402580471fe23c3c366871b037a13ca44ec0951cd2405c085900d0de2021444e8ed10b2e4c3c0979130913b0254734930b012a39a497890170216403437880951cd2017444e85130bee4c442f692af0c494c5636692e0a623405c04a8e6900ba042c80686f1113a45142c9858f0a26042c806901b0d9602dc6ec8ddd2622238445d92e11fe216142a193138bd6436a988c10b201a406c36590170de2021438d489d81520254734805d010a227440d930f011604ec0e681c1038e08941138fbf1fbe3ce4787807302b6407c34f84c9147228ec013530f812a39a4985c02f00623dc47f886ed0a86243a97ac2bb25e9042e04a8e6925f23efc09d810a8d471b7c2a2890e8217025473486a32002042c2928ff1239a4b1e78792bb812a071c734410ba02e1a8c80086f9012a39a402e92f91f7e02149638ff10dbe042c7ce832704c6212c2a28819121e022c0158ea882174b1c7f886a320020254734805d02164be40428ddb00ea4c2c02892baa6171b7c2a2890f1d523efc04a8e691ee200bc0458815215a0c6c17892e3047a2efc36b82b720363f7c1d88f0f260b013c46d490f8096243a963d0170d46400437c80951cd2017497c8fbf010a37646ee80312262022c2c78593102a204c45d90ad0246444c8d985131f3a4b1c7b886d925c64b8692391150cae16dc2b888a7118d4b1e38482ad26054aee15692c6a3671bec8d946a3a5da042e97c8fbf202e02547348ed1065204c43518fdf2576048c41287631f3a433479c810b0b2e400403e90a8a5771a8c7ef9305012a39a497c8fbf0262015c04290171026207404592bb1d52029c9708f0f25d606f48008f390df2165c866919d1f394b8695d8ea90a42025473492e11fe214942889000a5c34c1436f804f25f6140c7b8856305e2032a95dd2bb25c14c1604a8e69005200bc0168f711e1e4bee16186e125ef0f3412c46a3812a39a435188f3806200b497b46a3a5f63aa404a8e6925f23efc098901700ae02149878813222623cc351900091e74aec90b47638df624123b0c3b326091a8e04280951cd2015c97c8fbf02624c3c409901706524c2c47987610d461d8a985c53926154bee04a8e6925f23efc09890170652015c042802b014e4c3c40988250212165c97d930aa61f0254734808b038a072c79c8f0f2336473480085251fe14c2e04a8e692616405a986c1c51e714c2e2cb81c520023ce4984c07b214d4c1e36c9114a5db1c1c97644018df600ac0948400a60b1b5c12153038dc21c82980c5450e451cf62ae873ca5ff0e8420952fd828e0e4a97cd2f925dd4bee29c9000a577025473492bb0a4a012c7f852f985924bd297bcff1239a3c3a97acfdf25cf02540e68e68a1871b7c7f8440186620cfe045913d04c5021680b80951cd20214200900d25ce430c7548049067d430e200900d012a39a48618fbf05120a7c14a8f9d1fbe3dc4866804d25e73ce40de8f0ea1871004806800b012a39a48618f9d05063dc402692f1838e3c3a977c54f0e4d4bb629c83e0a5d7025473481bd25d3466c79c50c3812a39a48fa90c31da20c8c02b80a702524864970d001012a39a4288d19b244d1006005827d012a39a414882a505460a747ce8fdf1f7e3dc4028804d00923fc47878ea90a521004800805d0a223ce4202827306460d1c76880a702524862288c095037a39a2200c0951cd20a947ef82911f3a09f400381bd1e71021613e9017012a39a46ed85111d5202142008f7125ce403414882a50546149c7ce8fdf1f7e4b8480052e784fa49462908726880302547348521053a0a0c8068f9d0e120f24800807d214d0f2604a8e6904f314948c78ff0810b02547348085201a09e419fcf7105060a647ce92511fbd09e613e80951cd2376c370825904ae122c13c8f3907923e7414682891fbe3efc181833e879301e4963433f84f23ce46ed83bf08da12f4200844884f3025473481c5037a3f7c1e68f0e810b02547348085005609f46ed8291054a0a8c14e8f9d1fbe3efc7b88279002e01f403c807520023ce476881bd014e485c7878897079a207c129818705d2077c0634279879209e4354825904ae0efc181833f08da0ffc13952e180fa1c5413c83c986120f2412948fd8dc223f296ac71504ed4b4612c825707924b3e181846ca577025473485210a4a4b3a288c0951cd214447b882831f3a0a748068299243b48747ef5251a19a489e0e08f38a43b43348f8cf39111f02540e08e688a2309f404a8e6923e23f7c2888f9d05220a2444751f184fa0254734829f054a223e7df900d06164b62288c27d012a39a46ed80a51f7e0a8c80686e123d50296052830b04ae463435486ab077e09e419f801504ea0b9c1ff846c814b0f2496840958aa2) (ReplayFast.packedGroup 6 0xbdc7ce82af1fbe1d841d8901b1e1e0294042807724520d2c38685f085ef403404a8e69005e032446b82ed05ee1b3c1218085014a03d43ae8dd91bba016c3f0884b10324c723f0c6f500b64a9c132839d093a0ce619c885710f1042e04280a502160f4e29b85e68217400444780c907a6237c3f08085014a03fc7ce87010216153c38d900c87a722540939001111e1f8404280a501fe3e74380810b012a39a41e98f71005e016c064812304c60c8c090854f0a8640347f884b50d221fa434f87ff0b5d225680087e1010a029407f8f9d012a39a41e98f7100b6032480b854f2019223e1e98f710d9e403494a8084909f1a243f447e1821603245ef410b814a021404a8e690a42179c8008527021640322f3c07724a5042e04287030215156e2e8928487a7025473483d30a2307347ef43d3812a39a41e983cd25e10f4e4478f39258e0cbc11880a5009a056c1e9825904a61abc013915101520c7495c844a865f025473480a500e6489a184c8bb00b608bc01886cd0ffa491c88a855b0cae167c0acc80b118d03260528085012a39a413e80ff1f3a0a0c0648f7081ff01d42f340c984fa021404a8e6905224c8c80640a5812a39a40528f9d01fe032414188db009a3dc2064c511065e02547348ed100ae03247f8803102b2022c4098123014a3e74184928104ca3efc1f187e1201a1b3442792b90889213e288832f012a39a4768805701923fc401881590116205485680ff075a0f3495847e1814a3e7404a8e691da2015c19780c91fe200c40ac808b1026048c184826507c64a047df8511102a42b407f921d05923dc422386d9075a090a184c511065e02547348ed100ae03247f8803102b2022c40a90ad117603fc0528f9d0d421c0437a9001201a48747b88243075a0c2422382c91f7e4b8c7548047112a005c8544309812a39a40648ff100620cbc768805702b2022c28880a51f3a1bd480686ef1026048c1f1826106460c947df82c906121c82288c32f012a39a4768805701923fc401881590116204c09180a51f3a14441f1841504ca474497445118fc24acc288902b0d2214423f0c0850fc2407a288c0ff02b60cbc04a8e691da2015c0648ff1006205640458813222602947ce81af036601ec2fb90010e02144a197c0c91fe202547348525200214a4288900c819303fc0528f9d012a39a476880571bb2377402780c91d52236c8e685eb201a45247b8802f06564b9c04585210b0a436a195c6cf005e1bd402b8815102642b409188d7048624349538265073a11dc195832f10ee213c17f514981fe17ac0648ea90b0a430a46dc0ff014a3e7404a8e6905060a341488f711fbe4bec80640c9a616403407f804f0a86236c80d86cb014a3e7437a80951cd20a447688129014e015c04285eb0a0a140435486ab0dda158c7b880c9108a452413140c9812a39a4015881f215a032412181df26530eb40c553178d6a4852985d1cd01ff02547348f0f01fe4c5a975c54f0e3d4ba637a90012336403211ec3b1047909e6974900081ff03fc7874159a5ce3b4207fc0951cd23b4409780951cd206f47688279201a0254734802d00ae02947ce829125d6022c4098123254e08bc20d86f504ca0cbc07f930b2001055e15d825681ff00b402b808b1026444c40a84d92262144c2ca80ff0ffa05540ac815707e641dc30052eb812a39a404281bd0a4e3ce4800870d24c109e604a8e69005a02947ce8ed100ae021438193291ee20a0c97590010e024cac7df81312502212c40c827901154cae16492eea653021437082c3223d4b9e04a812f1cd1487602692fa814b029480692e724394c9e7f888958db22252992c68f20554c8e370911ea6431a7c2d7531783963f7a986c079080a47921e9c04d07a6094c2488794a5a3013437583d504b10296042870f014a400403e90baa55f012c28040a5a55e3fc404a80a50a86407c34f85ab0b6216140a852af8de602547348527014a3efc1518ed10262015c6ec8ddd00621b340459131102a204c2c885951176444c88a85130ac64c5405b901f246b1a7c0a885aea3e31b3c97150c38dda0144283508590be0dd280bc6f30a4e00bc1fcc6cf23f902961fc80a491f31ce417343f9810a0d243879203010a0d24387827d04ee002c13a80951cd2376c47c900d054a0a747ef8f7107fe0fe496848f984fa447c04240a5810a0d2438780a5201a0acc88f8309a4060212085c0951cd2148429290c30e450296042870f1da20254734810b014a148429388f92001029604a8e6900ae490475480a51ee200bc95740a5810a0d2438780951cd2376c153804904ee029403c930d1fbd042e04283490e1e376c0858f71054e09dc13a800b0ed212bc355873904ae09641849140821702141a480951cd21c3c367802f102a42b412183ad02163f7c3b0901b21e2405c78745f1810a421c3b486bb0d561cdc8748ddb0be24bca80bc0850ed217b4279c6bb0d561e4a085c815215a0254734802f11ae0ba404283490e1e376c157827507fe0fe43b483910e72130c2364085a02e0214085900d23e24c5c7b884f30d9e48d2279c88f1e7202547349085012a39a404284f31d5247c447188192641173e36786f10b9e4b8a990c02b26394bf61a392fca48300ac02b9240a63f056c1e6818ca62f4c7c40c88e3262d001e1548006a63f223c79c80951cd2)))) (q (q (ReplayFast.packedGroup 6 0x198421187bd0f0220b44348867101a245c3e6817303c60bbc22b849f093a2e9c6228831822a472a416c47d02e60eea3dbc59d075e042c2ac882d08ee1edc6418b490cba1d0c3c080c50ae222043e6482d8ab22d14638865f1bb91ede2ac859d0aea1d741d785a70eae042c2d48477083e32b45b6865f018a05cc0f1882d106222ac453856d09d2330c30e8cc70a161a042cc459d8fe612a4334848703da0534268441f8e86197423b839d09521a243f987e90aea1c2c21187810f9a245c48c8867114e0eec1dc85710ad6059c178823b016e03148d28b59165613a41c78b631f7a187485543af8216169c2d48c151802303460c8c2517f615641ce847b075e0e3c2ba84a90d121fcc3f4875d014613443cb841b090e2cec3c081730776218c4348865115620ac48087b7040a2e048e590e301ea06442ce8527039d0f2608a8356875f042c60087f317f62f1420f839d0aea12a434487e90eba1e5c1d7844701450ebe2d38c15183215640858c01028e0e1c8e58bf51702128412f8685075e0fc4437859e83f3202448b410b8b4e16a4251810b079207e48e5869f09a2028c2428487091211047064ecf914e20c2754cb770e322e8a734c043013d38363ab8ea91c1a39a45ad8205174d39a6734900e9d532cec1028b809cd31d0c5db820516d92206440891a9ca7245c40487ba9c1b383438c8b2b040a2dda706cb59040a2e8a6f8c5610c9537763a188cf018a376648c88a70ae1201e06e81ec83f3042c1e485a70b5205040a288070fe607e25f2c31717c70b8c3a848f3994a1c645f248db809e492a463c6e30f1e225635d8750905f128c21e902683f30cbc25184d1014611bc24184850912106c220875703f22d645958b3b16da022438c87431cbd07e632f81f917be317c6068cad0f0205cc11d80c503c620bc1de41f983f202245e98bc517d61e040b980c50e863a9c73c85ed0f2107e644a81f9018a37cc3a1871917d522566f88e5f040a0f9406281e10ad2044434590e3021a27ec4ff8e0d1ca6068491f480782820cbc0a283c90216128c2d385a919422d6c3f984d10146120c242844118c630545f08279047605cc0448e271c1a17ce02682528793042c2d483c9238d0f965c080c5163d0f4e133835087931104393410b8946169c2d48147029e0e340a6838f2396042c5d18b770e4e2e041978b1f174e031438c80891be1042e3f9810a84f3328438c8be083f32f1438c8c0c821705341c3838f071a051c2d385a907920cbc1e981f9021609e21e9cecf040a2d6438c8b2a87930e3c2d48726875f2fd40818c1886731b8412a432f8cd241ca176cc19195e03145b0427984f2039c1768103040a2d82176c205167d09e624384890eae0bb40818c4517ea2cfc13c8c5085db1d5c60c8caf16c232f413cc0c50e863a920fccbe302062f32085c10b02061c64651410b8e323102073c66903d9032603d90a0814b1b64971409585264b8a042c085014a042c07383d30bce400404a87011f3a0acc15b8fbf03f24aca04ac0951cd2489c463832f112a021405283d30bce400413c80e70216032407a875d1bb2377403988db102a204c8568123221e090c0fc84771f7e47d416491e11f3a3f7c75491d104c60ebc17683e5067107e604280a507a6179c80088db1026048c2f98815215a22ec95d8f0f02b601cc46383c9065e225413c80e7019202547348ddb0a223aa40548047024a07e499380470dbe49a440348db879223cc46d8fbe91e74be407348db912a09e40648095246639a2463c3d3010a039c38186c70e3d0f2604280a507a6179c80080e70e060f22197c32f1ee12256073809511e639a2447c0732059201e2f785048be709e406480a5010a0c8c1a78f9d0be31c041314511a5c604dc89c43d38a9e039a197c0951cd2039c08582c30a2109e607380951cd2016402e827881cf021404a8e6901ce015402c805b00ba3ce47ce90010e1e4292073c0a501ce40041e9808485ef05741d540e7812a39a41978029006200b40158ff11e1e3aa417b8f710dda17c42f583cd01cd17c617b8f710dda40347ef87b320360f542f980e7a186096c073818a865f0254734900d0a4e1bcc17b8f71065e204c09191130be2144a3f0c5ed100d17c62fb82f71ee2042c04a8e690be21f8479c888f05521442447c0c91f3a47441f190bd258d1f8608580c9012a39a40e281991fbe47441548f9c8be30324052807500e63e7479c819923a10cbe06480951cd2022c98792f502150bde19780951cd240342f890010a4e1bcc02e802f019202943f08ea910f2223c7ce82f7107220fc091911310324744289808b0bee066409392571e71223e04a8e690192017429388791f7e042c157851090f300bc09b913923e11f8604a8e690be2400402e8239201a042c06480a5010a02a48f082d3069e047c09390168be308e408580a5010a02543868077210e17c475480a923c20b641699229069e1f841ff81250fff1a3c87147e1a4520d3c0d581248be34034042870d014a01dc91580951cd200bc11c810b019217c41ae813723e20b64169883f24522064202808b00b23ce22f8c0850e1a029403b922b012a39a4017810b01923efc2f8883f10321f847ef82af1f3a016c98e47e1814a01dc042870d2556421a2f8c085014a3efc806870d00ee48ac36780951cd200bc08580c90486) (ReplayFast.packedGroup 6 0xc746ed8d831a261d740ee81d909be13846da8dc1006e1c0403489e11ade0bc436c827f221e4dc441c49e19b0613846e080690e02137c6da80370d5e07740ec825704b609f44f08dcb058a33d409b85250116204c9b8c1232502472613191c91a5d278613e8d8309c23704034870109be36d401b8cd908d607440eb84650a461b349b893791122226c9239115228a144c32b85670b6e1a0443d88ad0b3e03d4192835112d203144f0537980d21c040ee81d9109649941318d2f06464dde0a2811aa6e3137c6da84e11b82148c38b827d1b0601a401b8cf505ae04dc1e683cf011635046eb88151176156a6edc64903b618fc0ee8233004e137c357858d26e2344c9bb8d6f04ae0aa41568da91b961ec46ef87dd1bb54dde26f8db5006e1abc38781d705e227c44b280c11262372c9b9827d052a1c8c2a98cf4a6e7137c6da86d905e200dc2708dc113860ae467a852526e524c649884e11b82137c6da8523052e235c4f589c3107e025c40c8cf526eb01740455371a6e24dba9b9c05d0a214dc617989fea6df1abc27084df26de0bd44ff536f83b6075c6868d0f1a0a1b4412b827d05520aac1568d0b19be344401885290de61c6c47088bb248e171c0e581891a014db60ed81dd13c22774013536b85e634129b4c23303b607749b4827d0546337c02180270d5e095a9b4c1dd03b642e468686f104664d9401384e10d5e343c12b8523242e0aac38d8cff19be238c018805d1032022c9b3c12720d54d960ee81db21723434021804d19be340429492670ba2345c37581cb1a160aa49b150ef8cda123c8775363879e09529b0c7370c954d7e33780b10c954d76834804726854d6e0d181a9004d09b613682d286b30f541ac53598ca215c23c3c7870f121b129abc4ad0d1e06ac87153558d6a1aa43c953538b364d4640588c0a69f12b40d381faa69b1ba4982850501ca07ba9a5d34b152e082c555534b8442085458b534992da088449c53318cb21e1499887cca68f1ccc2b052b3892a1f5a888c6090c95376632e8dd925652bf657e9110a56319d495853438cea4d0a734ce291ed20a447a443598dd6096a1aac35908c60d52467c6511cd2233a92ec26724ba0d4a9a2c0df20d14d0e24a81eaa6831254834858709a94cfe06f81e8994f1e043c18ca6a5f7199c97d533d90a60cca13ac71304e94cee3298888a673122425487f109a14cde24487d8a66b01d413953339e6607cc76653318b6e489e9138916a65f12a43f884cea65b1a34870532788ee08ec21a83bca61f12941c384caa6171b9c12b52fb8fea1f6297cc15f0ee61712846c40500f24232978c77505ed40ce24184ce9747240c8194afd97464bc4106810b15f94bd63ae8574a5e3084465552e9816e0c02791cf231f0a01e41395063a0c60ee282ed2b320ba078a8aec48722b94b9e1338352a58f117422c845b04ce0d4c3ee8410a57720340f152b981be41d2959c7430cba1f32958c4950fb14aae32e88ce85d7115417583b8a52b12ec22883ba8ae315642b852858efe1ed2934c6e30f261aec3aa524b8dc6477291fc23905a5489e45b85d6a42b1e0483951f58882132a8f0c0d9019e009a8e3c6e50a0946263ce88caa2a341343e45149873a1e147f841f98cb21ed40fc87c8a18715642b550a58fde1f5a839c39d1fe311ec7f8502d8e1e09d2813c66903d5406e03a83568b7f124480d41658b7e059280fc2831ef5406e3348806a01b1a1408181f4a0031b9c12c4ff18776219c48b87c89fbf12a424287f109a23efe8348675061e1f627cec24707b111f6242837f08f93dc606e906887e3097c1f84f398ab2167a44ac6ad11293c3e09d8dfe98bb1dfc3c08c5c9da312144374ecf90ae21c2734c91b11521a52706c2c11cd13776070831c995f196444442fda3120bf2651c4890f6d20c6258883099431c4428b410b821612141c6886e988b1acc38f4be1a0c60eea479c913111121be25488698fe61342085c7f302150bb632c877f0f9109e63bf903282170bb4241810b0f6e09e42ba861d09521a243f48863a36a1c2c90a4183830607aa13cc69b04f116763a18b6c84f316a431385a90b4e042c17684830f6e218c13c859d0d0e120c6568c8318a2330c274857509521fa43d284cf0c121da422186ab0e6e2fac13a84ff0c96097c6be459d85da16a42d3848310c609e43ab886918361d0c254859d099e13445b18443029a031439388f31d4921a617685a90b4e120c3db88630d0e09e43bf857509521fa42ce87a510d213443d086150ed213a40a3814d21d61aac6518c0d18822d645d1878d018a040c73a48698d0e15d425487e90f4a1e8430487690d561cdc3c684ff1b72192a13cc68709061edc2d385a9194232dc658857509521fa43d2877f099e13443d087690886053c355872717c209e43c680891cc1218e24187d70fb21e2443142ed8b4e0bb433387f509121f5c3ec86e310c71d5435e86bf0c6120b645b85d28f6f0e1c23ec4a509a1115e2528356883f177c32543f38a1618121d7c66924f90bbe0cc83f285db0ebc2d38757021616a425486890fe61fa42ce82ef194631ec6578b6105da319465e874308ae32e4331861d083e1e048da85570ede16f46eb864a88af13a422b8ecf0add115e23b8657018a05e40f142ef8b3a12a41d7810b0b4e1edc63c8b5b18c632dc1ce81d308fa)) (q (ReplayFast.packedGroup 6 0x148429383e124dd4d9637787150e1235ac6b6805d0d92149c8fe4bf183ba07645dc8329024a3482596cce704fa4dec15182770e1235b2524c74502f2292413e937b052a0a5c13b870919e5292637b874508be11ac18e810302f203ec4f881dd03b2090441e885f13ea29240928ce094931bdc22f846b063a040c0bc80fb13e2090441e88ed10be27d4912874503ba076452481251a51292609b89f10206013c0ee81d9024a117c235831d03ae34740a881e1151d1d7e4f081508def1d1422f846b063a040c0bc80fb13e218fc32186490c8e408c0148d0519be1b4c14a910f1072048c3af86f71a0e279602d91b28def1cb468286d300520a5488790ad11c220e411680110026117c2348a491a221c2415b908f1a16279468684d70dee1fec3b586c50dba345c1ec83b317f51bde37b86f91a32431468749e59a16341411680110026117c234804f0dbe34041eb86c507621dac4f287fb0dee1e8c68c4a498de21c6c29485271a1a343c02785311a0206f4681475f88be11ac18e81dd03b229245dc474588be11ac18e810302f203ec4f887451a0a2cb413e829704fe34443af8d06965b1b4c01481d703b2443c41e885f126233fc1948b2d16f2081c1ba493183ba07649bb47458c7e192408180450b1a117c235831d02f203ec4f881dd03b21d144988241107a23b442f922513ea4ddc69449f5865204b41ba4931808a07740ec8d690ad22fc45e083290122046c6904745808a09f43a28d690ad22fc419389f51ac51d1613e8045052e09fc3a285691b661d7c6be474584fe1b4c13e80410e5a00a40eb8b330e8a23c41a289f5048a05cc69b40fb93e2192431f8d151ae203ec9b28cf7008a16346db856917820a5c13f8930a6cb03ec68a864903ae18fc14a8b2126ca350c027858d1b6e15a45e0536583c2345207dc6d31a2a09f4120883d107e208444880fb008a013c67b9103838e350a84ac125216503ee68a80290c92075c31f81d90b1a36dc2b48bf116662df488a84f501f633dc02081751a8503ee32486430c7e191c09b85250a52032c6e18dcd01f64bb485941798206117c235831d0c92076c0eb863f03ba42e4026858d02f236dc68a8d430ad20bd4502c1e1166524c66c28dcd0ebf1c2413b41798c7e19240ee81db21721634081804d0086117c235831d0e5a05e44988cdf1a021d7c68382770dde1c2468882a326c91d7e144875e926307740ec82f5126215a45f889f5024a27ba4fac64308ca425413b493185ea33bc47a8d7d04ee1c246d982a3178923d61938289177105e6026804303ba076c85c802904fa093447a82f502f233bc69d8137126235f44f9c3270df6016c4a2c3751086098a498c1dd03b642e415481cb1b4505e617a81d70ad21b449128bf116662fdc47783271122445427a81791a6e338c15685291a7d23d613e872d009a010c66f8d010ebe341c1568d110de24d923afc1dd03b20c9c37d805b04c6211c47a875f024a33fc2cb8d0f037a1464681410388be11ac18e81db08ca07740818931046208e485c8ddb128a009c9bf89f305ea4dbc68a8d0706a60c9c50849f389c218fc324858d08d6075c2328d131baa36d46e089f306a6360c1938a05018a25a24f9c6f9006e09f415582ad19ea372c09b852500ba26660459177248924c6081845f08d60c740ed846503ba26644f989f112620d4c1199380926327c40ed81dd03b24db488189f51baa35bc1938329006a360c69782330236009c09386b7126209dc6e5827d26e527d69b681dd03b204940ed81dd13de08cc01384df13e9440e9b681dd03b23454524c329024a33fa4f8c9f126d6344a4f9c9990206117c235831d0c92076c232863f03ba163426f802704660d4c4f089ef26da27c48818d1293e30bc417a8d6e93df27bc19483251b0927be32486430c7e191c6918327216527860ee81d902492666081845f08d60c7432481db08ca18fc0ee81d91b3234246cd8d6513de0be42c684df004e08cc1a98d7926da0cc4299c1251a49040e22f846b063a19240ed863f03ba07644f08d991a1225146b282f913de163426f802704661ae44cc8d7913e209f429982411b2a20e438080690246098c191812513e6040c69249f1846635e435c86b113820a149808d9693df359417c81db03ba27bc2b48d9309be009c11986b11af2140c2a3854519d60b4c14189c0928b34246cc845f08d60c7432481db03ae18fc0ee82312172376c013858d1b2609f427085690da200dc6ca89f112ee02fc4a293831492445404b889319d6206c9ba53838a4614946cb82c519d5440e6838cff1a0a0c94179936c9bb7076c0ee938293c3278422f846b063a376c0ed81dd26fe0bcc17a8d050462009c357825704fa0bd42708d0f03ba076c1798d05217234346839103270b01a4380937119be00c4292833ea2071af435b846b08ca440a19fc1dd03b204948358323024e0cfa9c1c25704621abc013537f88be11ac18e937ea70327fc01349ef83b607744f789f1004d4dfe0ed81d703ba07649bed37d004e266c1028964a6fb075c0ec8999040a258a4fac1d913ea27c44cd81031a5215a467f537ba6f609fc14a8ce8a6f7358c1448ce6a6f34de414b828b1ac54de66b6827f1b014dc60a2906a93c3076c0ee8d1313c2009c1188d6f05e2117c235831d13f514ce84f85350a660b4a4f0c45f08d6) (q (ReplayFast.packedGroup 6 0x14948c78d0c91e300a409889ed1a2201740458815102622ec856812311e227cc1568d070e024a02478cd050da623c24f9c02903b6077485c804d1a1a34042ad89f31a2d2816688827d052a4c0c68248f193e2443c68248ef93c20d3c6838289270a343402781c71a01001600081030052117c235831d026e0014477805d11e227b469689e106460d3c6c082890e02098c19f88450a4a42b46d9824100a235b24f6c05d0d920a8c29386f323f923c602e84d9026e0bd401480a711e227b46d98051009e35b469f822d052a090441c883d0ff220840b480c693db04dc292837691e31b2415185270de62396472924091df00a43e8813705ea36fc15188ef108a21741ba832311e2013c69e89e11a5649946bf81bd03961c3c8478d5111fb10146d248f18c9218fc2c687451b6123be364864903b6190c31f864703ba22ec856824124de42e46d885690a5244523e8c70d21751d162b48c148863016c37a833e800b10c414a86d325c620fc40c8001020600a40ee81d921520014288924100ba016c69587451afd001600287030a421f44292863f0e0619248c7858d1b7a23a634f85aa8fa318fc22f87db052a1b4c971883f11220bd4014846b063a3714324863f231e16346d8856909ea1cb63bf8c16800b0a5436992e3107a208409b82f500521cb406580050a221484818472d80521cb42a285630bd24342396c5690dba1b4c381871f052a148429c851100ba36c2218c0010e06040c218872d0fa21b84975486183ae05cc59947d185ea00a422f846b063a18fc6b1805b0fa21f6c6b988610e060204324863f11d2463c2c648e9982e463c3c0877f00a62fdc0c28c0e8fa309f409b86dd10c21c0c8c7871f1ad2148436891150fa2022a430c7030ad2463c6b4472d88620bd4040845f08d60c74396937b17891cb699180008def174460744318002040c22f846b063a1bdc39693230e0609dc191829f083604dc17a845f08d24dcc40b920d10be0f641b9843117751cb600082ad0e5a1dae0ee81d90e8b0d3c092472d8dee04dc17a8103005234840538745102a207c06585691ad21514396474580ae0a7c014936f01151cb6040856302a216b237bd2ef055a0adc6b343778ad2420207dc4690c8e4764972400182060044009845f08d60c74324864308ca18fc2348647204603ec1a9800104fa1d1414a82a3053e1cb41bb8d711b9a1bdc6d5472d88d2191c6828d111a161bde370870923b24d921bbc63f0c92040c3218647204611ac23280fb06a6000413e8745052a0a8c14f86f70b1a0d5c01480110026117c18e82f5026e1cb43b583770ad24bb46d8437785ea2b241bb8d6911fa36c21bbc2f503b22df40eb8b33244a23c443083768ed7075c6b68db3009a15a45028d3e8e5b1cb46d986d1244a15a429288ef11224452396c6f909b20bd439687091aea359c6d186e10da248942b486c511d227b43b587fa9aeb1c242348647219a47646ba86e126cb1b14972d3630eed35d632185090c8e186c6b48d471aea15a42fd8c108def014437b4745800209f4235846501f60d4c31f86430c92191c81181030022004c23492e50e8a139c5248297052633cc67687090dbe476436287770a9246823a2d2e519be0bd422f846b063a040c23280fb06ae1d1432481d70c7e07740ec858d19de48942b488f116662df4430811d06ef0c8c093820906ed4b96235846501f60d5c0a281dd03b211ac23280fb023a0d5a475c5d1076e2fe23a2c64903ae18fc68a8cf705ea0114020858d1b6e350c2b48a04800311ac23280fb06ae0c8c081845f063a07740ec8001084600a43a288eb19be01140218d0d13e234143688375221e2cb6856885c91d70bd41ba885d11d642b4912824114932924028804519cd292667780431ad11d16324863f1a2a33dc17a80450b1a36dc2b48bc101222b22000c46b08ca03ec1a98323020600a400089f10e8a1b4c887883d10be0dd4235846526ce0d5a000c46b08ca03ec1a983570206117c18e864903b618fc0ee81d9217216340008423824e0472000c04d03ba076c85c832300520764000842314922cb417a837510ba23ac9128d3b037a072c5ffcd4f1b462fc62029198965b34342928b2c949307740ed90b90116205440988171176444c42f837505ea343468086d10ab6345c9b48d11055a1c244f9c54f2341108e68a8db705ea15a45e0824d04ce0aa45fb8bff084636aa000c1dd03b642e44f9805900ba07740ed90b903b2292400081b1035e2fc42028d3d039636925f8c0590c2600063968d031a9e0bd42b480009493016402e8d431b86355c0e580071b5527ce02e8521165a29244f98dc2965b14844f98d0e94930bd41ba885d11d648946d889f38e2a0f823a2c9f11a0a35c409b837510ba23ac9128d690def013c69a817983b607640e581bd1ace351c20281ae81f7040c22f846b063a05e44f880fb0e8a1bdc5248ce7026e2cb45f889f31ac52fc60bc874514922cb437b8ce7026e117c235831d020603ec4f8802917e24d94847936b056e359c9b9881710be4b929b9c13700521924321863f0c8e4dbc045805d00b249bc8cd8d46a6df072c0e28d351a8e013c8cd8d690a4a35aa9b5c02919ce04dc9b282d91ada10146a3805926d6022c29481bd1ad2013c69a536b8de21b2432486430c7e191c40b881910be238c4fa871b1a42) (ReplayFast.packedGroup 6 0x1b9437386e31b260c5c6b28d9d08461cb467580530a5213c42e392471126206c1a287611b1e04d4045805b00b214ca278cd9719d614a46b281d7111a13c441f89cba652090a278c1d71032224488a84f10116017402c8d9524c2352a278c4f101822c82446cceb03b20b64169908d0382352a396cd9d1aca364c22f81d70c7e11a432380411a7217d41ef85d1076e2f445a08bf9012202fc57044239aca367414d829d050a363c6758d79111a1cb2084c1db03ba042401386af03ba076c084802709c2365405c8d97000223c46c98523159233ac02e86cd1a1200dc31f86471396171c92388931036108c13e82a5053a27b46c78d65263217d2211c1dd03b2490404584231a4927b613e82a5053a363c97b8d64939702e46cb800111e2364c0ee81db0212009c2708d950a462b2467589e51a1227b46ce89cb04fa0a941488d8f1af2476439649cb89c236542918ac919d6017401b81db03ae04d404588151176156c0c48d38821300044788d930dee02e46cb8d0908d6117c1188233062e35946bc8285139614842918d9524c21f441f08d4b1b36349409580650211272e6cb82311aca08cc6bc828503ae2b2416989cb1382257c05f80c5125616944e64ac983b227ce2a88afc93db1e343e78da093cb076c0ee86c122f523c6372854310c3160c281481d8bd617a469c83b71b391cb63d68d9e817302e421886f783b607748f940b98172152613e92ee8a67352c8468d78817302e46c98d0908d6119421887030e121c1c6cd8d7906a636542998ceb008234e40eb854f1262349439381e102560cc40488a908a6701a40ee81d90a4a10042994431800209b636d92ea82d7155438f40b980021b6c0288045009e359467580b90a9205ac38f41098df6029c1988263108e209c0848597213e36520b5cd3919d611ac23281dd03b21bbc38187090e0e366c6bc83531b2a016c0de8d4b020617dc8cc83e323a2212c44d85150b2e14ca081c1db03b206c205cc27d050609b46bc4001820600040b58d9300a201146b28ceb017209f414e82831b2e35e436f826d8a9248ea05cc45f08d60c7408180011b3234240b58d9300a2013c69c8045005210c46cb8d65048220fc40c82f9045a33ac0eb854304da15046ca84d900ba149c0458b3102d202e44024541a4c20912136cd9719d6190c232826d0a4e36543e8853d8e221fb2136cd6505f233ac0ed81d9177e06f413681af1a9510c60288d651b32342412088390246013c69c804519d60764218918f1b2a1c246bc91d1037a0f8c8cc8d4a8863466c122c1bd1a9505ae0008d091b32040c0b582f91aca013469c8043038e33aa0b5c63f0c92139c2c680011a1236642b4810308be11ac18e816b008601346758d39048a072c6c74245848a34e41e7886117ed091669c84e70c7e191c6ce85f50ded05ae31f864909ce16340008d091b3215a4081802908be11ac18e8d6502d633ac0298431048a06141e88c0f0fb61cb46ce443199d635942b486d11b1e0a641208bc1107e0b6444891150a4214948538d94848b15a40ec8b7d0da2075c0c585c709ea224c1a2824101120a0c6058d79211a352c0cb861f182105ae0eb8b330082078469c40018206000468987451b6a10c467a804313e214f42a08dc1008635bc36c822d0082350426b8029014e04b403181e1018e207441187f9107e05ac12248eb83b22bf229ec001086233d429e853b24a514f60008103086233d40218d6f13e21d146da8d131baa14f4052883d10be27d42a0d3711a5d14f6235846504fa09fc14b8d831b961c2413b854120920d5a218c00102061d146da8d13005204dc4758d6f009a14f46e582a30a5223c44f68dc10862375491b89f311be1c5409189e51b0510c64f0834f0862360a4f9c53707c127b629482a303ba076402e86f301162064092833f11c6360c91b834f1ba923c600081030e8a18fc324858d010248d46ef453d9b6a23ac6b788f10a7a148429290a71b8123c6370827d051247ac6c1453d9b6a23ac6b786e11a8223c4409812313da14f46e089f31b06281615691ea93e707740ec8701120a472229ec6e10e0e14f48628725010a0ab41618d8307d236a24f6c05d00b237048cd8d5491e304dc0de808b1aaa01748cd8dc091d704dc14a80a5107e20644788dcb11d6370402e8525011523c614a80a5107e206409b85292482022c2e78d2f00b637544f0834f1b0523ae14a80a5107e2064916924125da34ba3a2c045009e33d4287c1c71a810016053812d01950006002845f08d60c74081800111d60bd4324863f0a1e139c2b4858d03b22df40eb8b3308be11941058209182621a4601450f88be11ac18e8103000200143a288eb05ea075c5248cef009e150c671813903c2143c54748ef84fa0a5c9778cf28a1f494c678823905ea075c0ec8afd03c205444f08b3506460d3c287850d19d24dec131888704811d1647582f503ae01140208745149234ec09c81e1151e0244590827f05260a5c0dd8d7d1b4636cc8668d4e8e8b18fc32480450b1a0bd43a248eb8052337c0228043008234344f88d0511de344447587030aa640ba475cd011a0a343422f863f08d2191c68b83df0bea23aa477c6d1052e235c85688e10aa2494c68785230de61c6a002c001000a23bc3e88d0e91df00140008103005223bc67f813113da34443818a0511e2))))) (q (q (q (ReplayFast.packedGroup 6 0x207c8568ae11a42029c02b8329018e276c4ef8bed02da1ff2298c13710ba06f44fa83751a3e14c44f74817826e0a8c32486430c7e191c9378db11b860bc48f886e511e2160c02784ff107a34f42f4885f1b8a0dd40de87ad06460c9c6a88dc722d635fa27cc45f08d60f9418b81590a42001c000846919be33dc67382f1052e47c441e885f13ea33842e78cf10a4633bc37288f10b06013c27f8ce30bd233e41ef83b717f50f960ac8521000e11ac0ed846503ba42e427c8cf719de148c67885cf19c20d5c19483e504fa0a2c96a8ce887cb07740ed823109c2009c0268ce303ae0f9227cc1dd03b642e41188521000e0a8c29485271b62138401384f90b9f11ac23281dd03b2049484d83e089f3013469d8db708d6075c23283571a520ca41f2cbcd167e09340b98c2c82b3001c0ed81dd09f20a8c2e790b9133200ac09b81591576206c02e808b102a204c40b88191176444c42f88e307ca2f7c0a88ad497bf48dc90b8d2895ab36dc36691150ac64c846f243e583ba0764835812506462bf42d285a903ae07641ba837917f20ba406283e5042e2daa55dc15909f2001c151846b08ca07740ec85371576427c38a8353024a054247ec05700b2498468f481b826e00ac0ee81db21720a8c0ec8dc31b6248dc36688e111c622ec40c92470116171c02d8059103635fc6a88d3d035e072c47e415983ba076c2e790b902b2159c27c8007133204dc01580010dce0a8c56a87d117be1bbc3878d7f00b60cfc0458d2b1026048c4864bdf8d9a1cc401587690fba371c5ef8815117644542b187ad0ea21f3c6e24bdf805649040458d2b00b60d3c6bf4ad58fa237222b3c7d11b61056627c80070b9e266409b802b03ba076c85c82a30de601740458813222622342fb815903b607646de87dd1b7623740d88d4e82b313e400385cf133204dc151802b0de644c402e808b1026444c4468681102e217c4128123102a207c45d80010e621d7437386cd248e445432b85b70ac6159c3aa875105d22b540ac80a7121a031c5ef870f0ed20c8c1b9820902092f7e6c587dd0f9e36243d68d8682b307442cf8ccf02b12b563ae81d103ba076407a8125067e167c1a788ad19a621ea4ccc007182e26624e5c6e51395173e00384f905461c5c0008ad5005604dc6b985cf0a6e2f7c6cfd09305a535ce379805d158e022c40c88e30e36491436386cb1ad235cc6bac5430b06302e2f484fe95ab001c1518d050d9e00bc6058ad5182f049c8358b309817001c15187d11a2a2aec37881270e3645dc6054c139a7606f42068d4e8b9f0a8c38b86490c8618fc323926f10f2173c02d805700b2370c6bf8d2b1aa203fc914840505b130466d88ac71ad1302e045805918152666151899909c2076c0ee8231004e0134607cd01037a302e2068d029333076c0ee8d0f15aa1bcc02e90b91a1a00c44cc4ad59a0a343c563c05d202d2aee8358537000e11ac22f846508d20d5c5988abb15aa27bc38a908f20ce498430884130552110418b8aed06c22b1a598c131026e33fa27cc4f903b214dc57e44f999fa001c27c8cef0d9a2cc467b8cf1178233a4119800719be2eec67081d703b241ac34f8afd0b4a2fe46058b1f04222daa605ccdf08d6076c22f81dd018a0784671821d184229fc18b804d004d2fe60eb81d916b62e9c1058cb4978301a42a54bbf8f5a33e25ddc0a7025a2cd62cb92089663000467e84f919de337c003873103ba07643e88cf10de61f7467d8b3117760494670806316692eee59a806900c633a41a78ce0966b076c0ec88dd0a263394599c5f703612cc601b86cd112e22ec856911515c21eb42b18ce719f21b9c9174ae1852e47c227cccdf000e000423581db08be077485c831719ce0bc414b85cf19ee1cc437284df03b607743aa8c0d13f613e40134ac999fa1f3c3a949cb8b064772389c7130e1e1c2c6c447139bc61c4c6c2488d80ba144a40ec7dd1b5d206e0ed81d7009a06222a0c7dd19f913c62788de11bce1f746f444f18dc613c46f192311bd513c6371876f226e37946c582458e623e3a0dcc2851ac904266c980b98dca2182003c0b91b2e04240dc80071b2a091467580450847364c2918ac8848b0a7415282911aca363c6bc804d1a7207645f88244800f06e408480b91b2e108c675829d000e35940268d38884706e408480b91b2e010c29f8d65050a424c6bc4007853a0a941488d651b1e35e40038244837302e46cb810908460004235845f037213c467585290a4e364c6ca8051009e160c18b8d390a821cb6359875489e301140208d931a72148c6ca90f9081b076c0ec8613036106e656480b91b2e04242998423005234240008ceb03724c7420684f11b1d14ce36686cf1b2601446b244f1902a42b445d802909e2367c299872d1b26206c0268d390ab636743b783cf0f25206e01481d71aca272c029472d805201440278d651a72090c1d683b722e23672299d0ad117600a42e392471b2601446b2881d048513c640a88bb00521eb46ce8da109e2171c2f492471b2513c63e7846b08be46bc3c8824f062d103640a90ad117600a42068d930d9a491c2e384f10f62367a278c7b31b3a44dc6d0440d80a2013c6b290f11a7106e60ed81d900ba016c02c8d951af2352c30981b9081a10146cf87b11b1d108e08480290172365c684800108d6117c0ec86c70d52) (ReplayFast.packedGroup 6 0x2afa1dac007018e025467980bb08d6019c23285370b9e0d5c1da8d111a5a373469f8db313c2424c6c049e189ae029c02b802b045e46cc42287fd0a3205546a9493582a22ada1dac27d05124b546c040bb818e025467980071a22019c000846b03b6117c23281dd1b7e0ed41a98233017636fc679805d026e00ac6d98525126a022c40a90ad01f635b44f081cd1b4d278632184650552276e8ec87ec926b0a5414f8d6d1b4e23d40e38d3e91eb076c0eb804d079a061a46dc29f1b4d1c8e5f88d52876b031c04a8cf300ce37346888007076a08cc3918db30a4a2eec4f08d2c8e47001c688800108d6076c22f81dd0177137c37290b90b06009c18b804f017605a62a18c0a817734fc6b682f1052a08b402e84d90056117c0eb84691b9e0f7c36b83b725c62fdc5978169107202ec3fc43b580ce031c04a8dcd0df233cc02e80071a2204dc015846b03b6117c0ee8d8105120c9c131884b1032022c2928db321720c5c6b682d305e223d204ac067000e0004235845f08ca1b6c04a8317076a337c67b872313b633c439082ad06a6487c5dd89e119c11c8e37b824925dd0ed622f846b012a0c5c00086db00ce001c23283b506ae24d42a788db219e1c8c4f7870717960a244ef4a058e0a1fb24efcd071b0a35fc5dd8d2293b708c40ed81dd09c214e401382490e4524d6290872711b7117c2358095062e019c00383b5219e27bc598846506ae08c40ed81dd0492009c0a889348ebf0d4c4f046a5805600c468643b588be11ac04a831700021b6c03381dd08d611940ec8125140a0d4a04ac001000e04b404a813b00ce00040968095076a1a9436d846b08ca1d7c90d83528ebf019c000812d012a0ed435288db0ebe117c23288690b6123ee16192ee91b72784003815110b91a96003846b08ca16943bd835716621a9442ecad915ee1cae1b08acc8d4b001c598846b08ca0d5c22f8ad913de1c2413b82b709950ed62a780010db631143aa412d8db6160c3aa86b3231d02560338cf719be000436d800708d6076c23281dd0d4a1d4c3ab872b0d7a1afc3598027076a025467483530df6278467080a7025a018442e919d04fa0a1c9bd936319d921762cb90a919e10256003806700021b6c66f86a50eae1d4c39586b303ba076c35f86bd004e0ed4677846b08ca02541ab877b0e4607740ed80010db61d4c35f86bd004e1aec156805319fa412c0c2878e812b158c01b827713c20ab415b8ce119ce33b4053812d05e21b6404a86fda1ea032a1daccef19ee11ac23283b50dfa33841ab832910b91bf62b192ed19e21be437e82b70e461dee2d2906a8dfb1dec15686fc8ef733b467c86d5006e135c22f846919ce0f6411682f1076602545fe8839107e1fec448877b09e9217667c845f08d209dc15682b719ce33b41ec82f107662fb21daccef19f21b5467b846b08be119431f84690c8e33a41a9832713c23384096806111b6013442e8ce30bea0f6c1da8cec91b733a4673937b25c6221c8d9485d99f233bc31f8647009a0b0c67185f50e4617442d28ad68d4b33bc67b86db08d6119431f86470d4a28146748353064e21741619363243a33e467185f50ba2312a42ec6db140a33a41938cfd0f9e33b41188cef0c7e191c67c86fd10ba01341268ce30bea0ed62e883b5185521760ed81dd1422009a37ec45f08d20ce46ed804d07b51a9667b826d19ce1bbc384870719d24dec678832700d20294218c88704c5019e218806682b300bc0158d0482071b6c87d40fb852a0292033c00100ce272c06380071a2233cc6d9802b026e03ec0818d6d014a1b6441f881902b21444920805b1a5a1dac6c041598a4214949298dbe820733cc07d86e702b2040c377870d0e1e23ec6c0808b10260cfc0c941038e621b9c3a991dd02061a9437e80570ed634b237ec6e723ba158c398875301f6272c6d9864308ca022c40a88131176444c88a86a10daa373c3e787d11b7e22342fb87690fd2099c8554359809a0d62352c1d911b62bf20c9c123120a34b2081c23108be18fc23486471bb6095400987870d8a453c3eb40fb8e6209f41448295053e36046b68da704661c3c3738ddb01f6004c36240678002031c003846b08be0c5c373815910ba10c46888137005607740ed90b91b661f446df805d00ce1bbc37b870f009a360469f8289037a022c6a988130206444c2fb888c80cf1f446df805d09ae04dc01589991ba21bf413e8289053e36046d380ff04ee47949868d2d06460f8c6a980a711ba225c44c8827020a064c03386a50ff91bf637e805d03b607640458813222623744468b331aa526663ee8dd288631c0c21848db88d611940ee81d90b4a1da408e835090bb031c000853119e5206e2a08cfa8a631c0c136415983ba076c85c852124a6056487d8cf282b314840ac852521f636fa0acc52121f636ca063c00108d6076c22f81dd02b2031c27c90b9062e272a27cc52124a60f9429485270acd0f96678852319dd031e0ac8521000e0004235845f07ca0c5c27c85290a4e031c6868d0f0b06236c60740c7902e031c6db858311b6440a063c5cf0546031c6b485311a51031e2e782a308be11a437288f10b06013c27f85e907be031c69a8d1d0a630bc48f88b2d13e9031e23584650b9e0d5c151871703ae031c1788d21065205b40628173185105b66cf8b22818f04dc01582a30a62)) (q (ReplayFast.packedGroup 6 0x75c23281d9126209a40a881f3220a2a2c47781e119ce338c47a84cb19da12e4555413785d204da4b0c3e519e524c600382c100f23394411c0f500ce07640a881f315510dde28486f307ca482a160c0f519d611ac2328ce906a20c9403381d703b205444b0413785e24c2c6734093a3620ddc67a4067800e019c6848135025633ac0358d2480cf04ec09c813319be01ac67f400780ce154400080670a8e024c003846b08be075c23281d9026e208c18b824b04921d2c11882ab05821bdc4f286c512d2132c49849698002019c2a3809308be11ac411831704921bdc125823113ca04dc3a586c509c20b14003899d149d208e09b800100ce151c049800703b611940ee882304621b9c02182ab058a096c01384e112d240a44cb899d8272210a4cbca2d06de27aa4b4c6f708d6075c23281d9205224c643481450b4e0d448d889ef141a25a4105899c90d3075c0ec89231252082449e4823826e000403385470126001c22f81d708ca07644988afd0272208c4cb82f113c227d40208d3503c22a2c108820f153e21a454b49f583b22bf400382f100021bdc84f8c0f0a46493c6b649e185e209f40a280911a421bdc84f80a7181e148c0318d6d0572040c6b18d710e024b4a4cbc1db03ae07740ec899701224df24cbc1d703b22a9c1028a8e9047001c09c85630002019c2a380931ad22cbc9b8803504fa11ac2328d29000a208c41f8ae11b660ae41a88d7d064a2fe2498c067000e076457e89e1126233fc4fa8133132d27d603381d915fa27844988cff0002151c049800708be119404886f72362427c68a88431a1e0ca416685971a16132c25c8c3a93c300040338547012611ac23289f506ae0d4c2e789e093eb00040338547012611ac232937124a60d444f0c2b91085265e033800708be11944988cff132e0ca41928d151a0e2c2c4e2c4cb10b9265e0eb81d912c32a441028aa890c34d2c57a48439a1a34442918d0e826f000403381370a8e024c04885ac826f076c0ee8137076b1abc3588026826f00040338547012611ac0ed845f03ba218401386bd026e0b141da413783ba076c43080270d7a00043aa813703ba076c430802709c21bdc00080670a8e024c13e800708d6117c23282e9062e0aac4b088431b6235f44cb83531b6e24c419389c51a512586235846512c213846df8d8108d611941a98dcd12620c9c69689c58b2e2822421c4e108d611944e28353126227bc50185231afe34ac6e19265108627d24e2c6f7132f11ac2328961a6e20d448d8413783ba076c43080270d7a138400080670a8e024c235845f03b234346878755062e0b1409b8d1090c30004235845f04621afc1da45478dca01142a388608127258403380070c9211ac22f81d70c8618fc32381d9132e010c0208317138a282c59789e11a0a34d409c81e116262a340a280931a422bf40f985231a8e103493749e180ce265c22f846b00860c5c4e28a0b0082001c4f082f11a0127864e2845f08d6019c4cb8043062e001c0eb89e11a1a4adc4b0806703b2024c57e85231a1e10340dd8d029417075c0ec8b6f040a2c824f0c2f113c1271603389970082010c4b08ddb000e0a5c6828d35138a019c00381d90272078457e809317e527169bc90c91389265e4cb8066938b0a5c6d785231ad5258603389c5166625824e2cddb1a22001c235845f0462004411983171ada4de41788a1092c3376c6888067000e11ac0ed845f03ae07744e289611416379418b8d6d1bc20bc469f89650082009a6f2c1db03ae0774021898d004d37869bc8d6d0e1e0a4c0dd8da7261a354a5f9c1d71541282e0f08d3f0082265e2a8809e92c3376c688806703b607740ec896103c234fc0208997004d25866ed8d1100ce001c23581db08be075c0ee8961004e010c18b8d6d05e22c824e2cddb1a22019c0038001138a2fcc6ed8dcd000e11ac23283571a5a0ca45054bf3a6e2019a505cddb1b9a3444033800708d6117c49892d504ee34b46df86f70b2e010c18b8d6d05e22fca4e2cdcd1b6611ac0ed84650c7e191c0ee8d8106a60c9c4e29379050e1b9c02182591b4e009c26983cd1b9e17d469f85d1141527160ed81d703ba2c8c4e280270082078469f4ddba402019a622c21b188936be6d982971ad1367e0218dda9ae734441788d6c965f2cbc6864cd38e1249aa622cc2903b22694615c20b147530a60eb81d912ba261c10b8970982f05dc9984bf997f24db2598c1d703b22cc2607c6490c8618fc3238d0f05e249ba605cd2d064a36025fecd63064a34825fccabf01222ee2599c1db03ba137c02280269663257c10289948ebf11ac232875e965f0bc46b44ad7930e08144da47258aaa1c9256ac20512e12aee1188043004d265e10289969423076c0ee89c11386009a4f0c1e116410ed618b8754826f148c57e40fb99fa1f3c67c40c78c9211ac32184650c7e191c0ee81d906a6425205dc1bd1aa50256045913d2365019e063800700ce02546888dcd19e600ac09b80bb076a28446c0828900b646cc422884b215a206404585210b9e34b44f086f7009e01346d980fb1ad9284627081db03ba08cc38a8027009e01346d98d6d052a029441f881913c234b429b85ce93c348ac92043b58176031c04a8cf3000e344409b80671b9a11ac0ed845f08ca077429b85cf06ae34b419483b521720c5c6b682f102a2) (q (ReplayFast.packedGroup 6 0x24ce0008933011a2842499c0f50a1e360c04e8db50002002c235845f08ca07640e08cf50142052c0a78d9906a20c7419292bf03e627c45bc4745824e2ac40958d128a1f23ac04e8db5000201f403780790863370467a8d550a4e28346e541498246098a04ec1d915fa027467a85251b82000403d8a2c813b139c000800b0c9211ac22f863f00d601bc038806d1a5e360c6e08d550e02148c6e5809d058a4b640a4858d063a053c2d64149858a07640a58149232636646d48287220902766aa81f31b0611ac22f81d708ca11a40ee81d91ade0274689814b232603a46d4840f06320a041f382cb16e502766b781f303b6117c0eb8469014e04ac0dd8d410312061c2f683d92656366413f90368003117c0eb84691552372c2188d130002143c04e8db50e8a41ac69788eb0a5233d40208043238635046b78da907ae078409583b115251d16287906b013a36d428784311a262aa46e5846b03b6117c0ee88eb0a4614a46e08cf509c2494c0138a03063e34bc1198d8308d6075c2328dd506b60cc44998967017e277204ec93f19ea10c4000850f0e8a02741638da91552372c89387b31bad24fe287893f154b41ac697493f83ba076c26f8745004e08cc6c1850f0862344c5548dcb08d6119407a8129127e149c6e092531baa0d6c19889328a1f10c40008aa91b9607640a78cf515fa149c2948dc11b6a27d4027850e88632aa46e5846b03b6117c0eb81dd03b210c40a5814d19ea2bf42948db52172012c2c28aa488632aa46e581d9156236d4218803f19ea14a457e44319552372c5858dc124a6375437884e1156236d436681db03ae077437b80e9154e009c1f082e91b0608c46978d6f00c20cc401e828508612c86443910e96172aa46e581d916162bf2558c04b15612c2e293852319ea36d401f8ab18b0a4552554c1d921522aa46e08cf5156242a46e081d916162bf258dc52522892c2e5858aa919e92c2e00085251b6a47349958abb9a82072c6d44ab18d4636d42928afc9553192431f8aa9156200040a792b50b1a16b2558c14b007e0272554c46b08be075c0ee82c50596001c18c814b007e03a2553c1db03ba08cc03e8026954b0c640784a9f8db200f489c910e886310c48874a8d86960482516c1c11aa9052602481d703ba0c2c0a480e89423070467a4a0da39a06f46a04a0b837a3552430c34710c12826141808a9407076c0ee8aba93eb1bdc84f49eb83ae07644f58b4f041e2c6a4f5c21b040a2e6a4f2cd830522372a092c00b024921860ee81d900ea0492160c1d703b20b040eb81d910c1278633084810f9526766cb85271b29265e2a380711a52148c695496992d225b4114898492d3086c4a2c205134123be6228c289037119432187ea8a6334b41458d2285830b045458217153d0b061118209156108f60ed81d7237504de09b8d790546360209bc2890522365a049c0070126338403a8ce900e6339411e88ef05820b0c67683e719be33ac09b8cf505ea117c235831d08d211942078c008583001c0058ceb0126338403a823d08be11ac09b831d0a6201540338cf519be0bd4160807719e233a40398ce519ce090441c812323a20fb440d48ef800e002c675809319c201d411e845f08d604dc18e853100aa33d466f82f500ee33c4674870100e633940ec8b6f25b2339c12088390246444c8e8819f24a2144a298c27d25b24dea160cce919d611ac2328cf706a60c9c160827d104504de11e80070126338403b807519d201cc6728cdf19d6002c232846911de2514178813719ce0b0c676840f07ce14c46748ceb08d6119467b8353064e30da477c6db19d233ac235846504fa4a6467b8353064e479c4774945800e024c670807519d233ac0338055104633dc298c5310479208e1939223236508f6003809319c201d46748ceb00ce337c11e832719ee0c8c679828b00e6339403b800b08d6117c411831d19ea0bd46748ceb19e60a2c0eb8bc516760b4c16b81e111ea338a411ccf112621cc430787690e1633ea11ecce100ea33ac6798823047a0b5a498c8f107c923be6728ce919e2190c23284690c8e33ec20c861b0bf60fb461a423d99c201d4674828b00aa01dc678870104c6211c42f823d19ea21148568ae119ce1b9c0398ce5001623bc174825b079a43fa477cce100ea33a4145805500ee33c43808944904701d4674828b00aa01dc678870104c6211c42f823d19ea002c0eb81d9026e0dcc4118113154a0824546482383ae07645b8820916450dd61f38bc685834b649bd8bb88127001c0498cf100f63394675807d19d20c9423280f508d60d4441142ad8e1a46c211ec2f506e9024e49882c119d623bc1948cf70e1e0c8c28484d919be029c0338007001611ac22f8469047a0aa41568cf301261bb447885430a0a46f418e85eb07b6096a049c50919de0f94049423d8e1e001c03c8ce519be33ac02a800b0c9211ac22f863f08d20c5c67382f1006a08f4671896919da0b648e6854f19de40bc0818cf907b233d42c683b30ad22fda4b4c27d03b6075c15b818919e6171c2f583e5259633ba11ec03505e208b413e81550ff220e4570823d19e60adc676493191de001c160807919ca03d466f8ceb00ce11ac22f81d708ca07640a881f3220a2a2c1af836503c22a9c5558ce3062e23d426548ef800e0b0403c8ce501ea337c675806708be) (ReplayFast.packedGroup 6 0x18fc323926f1a4235c4351c12f0b2e1a8a4f9cda7053a359a0b7c2a502dd26d6097813519fd187e0ed845f08ca11a40ec86e7013a0c3402689b504aa0e641ed84cf235e187c0d890fc93e30ddc298854f04fa279404e89f1001626d24f8c54f13bb07344ee49e593ca36041418d6c93cb0a4414e8d6293bb369c1488d7a936b0c341cc86e704aa027402681db03b210f40d790fc86ef14c42a7808f04fa076c0ec8cf306ee33a4147828519da339c373809d061a23d40058255073210f44b3c1af22010dde298854f011e33cc29b8cf10a8609f40ec83770372339c6768967001601d403c855519c2339466f81f302562aca4b3c54319de00f429b8cf10a42076c0ec80bd21ce47646708cf719f6485c2cb889711764c1c2b185af0c4206c45d58ce486ef023c13e809d061a0124005839325fa337c873832319c2029c0958cf700c6165c1bb493399d20a1467348ef83b2022457e453183b22bf4044853091cb36fc2928db28a63076457e8531011e33b4995871919e514c613e845f08ca106c298830d07324b7c2674531811e09f40dc872702dd06e614d82a519cd05be67982991ad9023e13e92c1011d02f60ee81d9068e046a047c8ef00e201bc0358465011e117c265896713d602f40b781b91266165c6c2828f1b9906e66d388e51b1d02f647780710c8601ac4b3846508d601bc1a8808f08d206e4207827d0c8e07642a9926b0e0a186c2988d4d1a4e35ec6d280bd1b55259e398846503b223bc035846b00de0d443b4870313e623bc2a38071011e14c46d38da50a46368a298c8ef00de06e40e18530927f1b9c189825691df09f4003803f02960262446c88d0412085c4c3488d985625c23bdc1d703b222320dcc465011e117c265827d03b607740368007007e1dec49f81b90466009c03681db03b206c404f862111dd24fe0368007007e0ed437b91e8844726944ae8223136923de38488f68a6309f46a482870502352c2988d46926735fc1438d9491cb0a841458d7a911b22344d2821f12b92236103821312e115562c391548a9b075c0ec894d130a081c4d944d388ca190c3f640bd8662165c6198b84811f09f423584650c7e191c047854d0aaa01ac037807100da0d446a48d4b1a3e3544145827f064a354c6a39299243a134c6ab80bd1a6635642fa85971a9e174462345558a9a023c13e8007007e027c37b877b0aaa09f40dc930d1a8e352c14b8d528ef70c4c6cf47458b2e2e141028b3c8a9b15442a646a383ae076454e8205155d153613e82b08a63010c04e408f811e09f4005803f2582001a287c6db0ea910c60dd8d44876b076c0ee83b48617117c31f87570eaa1b8c3eb41b9a6f2365c0dc8d7882df14c469241298e161da205ec54d0e4d023e13e854702de052c0a78007011e01bc03880bd0dce09641e6830a817b09f439381d926f22bf46cb8d79017a148c094430b82de052c0a7800700de06ec69b8d39051623ec69f416f84fa4ada094cdbf050a35aa05ecd69050a36ca04ec30d261500060008431013a36d40948d6f0db200f411684d70002148466c81d10616370402e850f024e1a8c40a8813117642b48899247222a195c2a78dcb0de60a748988513153e090c34085590b6e1e0c43e92e1116602f42eb816f0ff91a8e28781270616370402e809d1b6a04a46b7803d000214840458299052a0a746d48d992656372a287c30b1b82017404e8db5025235bc01e80010a42075c0ec854f1b960a74287808b22be1a7c6ef450f825235bc000854f1b960a7404e8db50db200f4290845f0c7e205445d90ad248e445412185c70ac60eb43c18dd70b5e1e4434f87d8861714dc00042c3828e41aa094c00106160b0c0218cf5000214842a78dcb0de604a44099113111a17dc161804d1a82010c67a800b03b6076428741298002153c6e581290586010c67a805d009a3504014852103b2022c4f282a5037a36a45f88d548a1f06f40d88d5482530b0c0218cf500160124689812702522a92161c0010586153c6e542c380020b0c218c55119e90b0e00082c3061714dc6e042c3813a36d4018871700021484161827d13ca0a8c1528d991b5223d46a0830b1baa10c46eb855b1116444c90b88611a5d10c6375931a8617439c03c8a0a85871bcc04e8db50d9a000429082c311ca02dc000809d00ba1bcc6da803109ae148466c81d11a5e0c2c0938147011644c400388151026206403980750246444c4718d551b06223491b91950bf21a040ce83088617017404e8db500620004290830b10264c72185c05d03b2048c835812100ea0c8c1318d828587017404e8db50062000429081d703ba076468982c31a5e0504075877b0ac601d488a81211b06222c0a4c32302910b0e689809d1b6a00042908cd903a2075c0ee82c3024e04c4074830b1b310b0e02e8031011644c440a88130b2a164445d911325c2223204ec5430003000404e8db511d60b0c697807700d601cc21842c38a1e360c475809d1b6a0004005846b08be119423480f50e8a3554036807b19ea37042938dcb0d4647348de8d411bae0b0c6b7831f07be2aec1db932b1b320d4419289f117d90b0e8e686df0d4611ac22f846905864afc12c831d26560f6a161c46b08be11a415f82c3063a0f6c8c24745813a36d43a2893303e602746da8ab11a26075c0ec8a8b03c23504000800b0479)))) (q (q (ReplayFast.packedGroup 6 0x1c04307808b1ba2204c0a48128826f34446818d071a32149c30740cb8176056409b8dbf1a5636540478d0f000202f49208813024649946bf8815103e00ac05386e7000e0064005801b00ce11a4323819b0e621c3c7c7876904d2096412b82e90196158c3a882a91b91066e6878d2b0002370c0cd80bd8a4214a405e8db08337000404792411032238c91b88f11b6104de00081590dce02ec00380550016019c047819b0a4e1bcc1388079026e00ac0459131102a204c40c88bb103e444c47184f1048a34c44788bde848b01e468f875d048913c6003807900021b9c00c800b0036019c2348647014e165c1228d570e621c3c7c7876904d2096412b82e90196158c3a88d5f05531e1c8a7424580aa2374122800b000223c46db8dbb0fba36f2122c25d0e260004373800b003611a432386cd222a491c2b185c709e214441548259079e16443bb82451bc5164600c801b08be18fc44c87dd0e62063c3a844f180021ecc27845119b5620746d641378de6149c047800103a2333467f8137102a204c45d9113228a144c2c8859511e21a9498a8d0c84e3001c005800104e223c435242718102001c03f86f30a4e0154033808f03b2022c40981232226144c2fb82710a22348a138c5270de6001c02a8067011e022c40991130a2617dc0918815117611942358351010201fc00581d9242e09c46bc8511a12e4742138c08f0a4e0004321846524ca277c398876902521c4c3f487ad1b0e1f3c47887511afa158c137c6cd2229066e00380550016019c04780011b2e3444696802b126a022c40981230336354c03c8d810e0224120cdc0011b2e34b46888007001624d45dd8dcd00ce0154047802b0116204c88988dd133237420acc0bb000e0154033808f000211ac23281d9227e056440b808b102a204c85691130d461364137832306a209c403c8269104a365c6b68d111a5a354c116851105e2029c3fe86a116de066c289482589b2019c0038055011e05640458813104a444c3798513121a34846828d47014e04140cd819f13921fe2486c067011e2b1a351cdbf1b2a303c46b8d6a84df001c351808105a609bc0338055011e056400080bb102e022c4099113127e2674563890c933b46c4000493f800e0204169826f00f2019c02a808f02b2000405d88170116204c8898815215a00646cb8d6d1a2234b46a980a50a222eec46e8db30dae37346e888e791ce373a40bd13f000e002c4ce89350a4236fc68785291b62272c40b49358a4e14944788db2921b348490b8d7091b726746ca8d251b2e366c378859722611a8e04780670102054455e40bb8102001c03e80bb05a6119403b846b06a20154005808f00020ab429786a31b02358c6bc8d0711b635f2297c52f01711a8e00380550d46366c6e68d711a2a36dc46dc52910f11a8e0ac913f000e015403385491096206404586a306622ee43b18b2f0a5235ca3b1cd970a52364a2a4c6fb2366098c200c3311a4902ee232800700ee11ac03e835100f60154040808f000202ec16b82ad11b615246cd8d931af234946cb8d090a5210022a4c08f0a921d8c6988d2d1a464a0c6944763826e204c40c812311c624cc48687631b9924ce6c08d85246e35f246dc52f017915260008521017a15242948d4f11ea06f469d46a39a5a14a469445499aa623d40de8d3e826f490435140bb826e365c684800700ee349403e8d7900aa023c0008549080202ec6cd45498a4214a405e8d92826f001c232807708d601f41a880670102023c05d89ef126902f62c190ae81771194003807708d601f41a882ad0001023e00080bd04fa1524047893f0dce23bc003800b11b609641e6813700f224cc15180bb1a7d24ce2a4808f026e09f449f88ef000e01e4499493f927e365c14e8d64927f0a8c14a8d6c811f1524047827d012633ac67988ef052e339a499c54904fa352c6cb829d1aca1b9c4778007001627b40de8d3891b7236c15282a31b1d236e46d8d9691df012449f489988d61194926901b23b1187e9bd8d791aca0a0c6754531809a02721bbc051013908f63e78cfc817b02f400041b98256337a0b7c04f0479041e4f2893319e502f6047827d0c86119408383770a62153c05e816f13ca27cc87389da817b02f429885a50a6e153c1bb8107028e09f4235845f0c86119431f86e7061a47743aa87570d6606e49b187d709920e444ed835a837309f422f89dd04ee4c3c0e68da51b5606e4693453191de041a1bbc10704fa002c04e88f10c3e14c499583768a6307644f2807d15fa14c429285271b65187e083827d001602742a789e500f2187a351c1c11a0514c66df829d1ad506e62cb89ea820f02f40a3814d024e023c13e8cdf19c2029c2a48cf30a62148429b85a519e2018c3518ce703720a146768ce9020e01e444c83230692486467b4899811e3394678827d0c86191c0ec924d19f6186c5d5859719ee1c3c8d8410780c6439c67b8597242e486444c8323104e09cc083840503e63392351c063011e09f4373809d061a002c8ee875519ee1acc90c8323066209dc6744531811e152467981d90e322bf21bbccd306ee0a641468d6286ef35ec1418d66817b09f4298854f06ee27c405e800b00f2027430fc61f053a07046a3461f8382354a05ec9f106ee14c429b854f04fa02f4873861f14060a746df8d2d0d463732501c6490c86) (ReplayFast.packedGroup 6 0x10045e541598002161c04781db03ae07742aa802701e2049c11882e9153e359202bc0c713de056402b81790262022a0bcc8131032048c47192a712650566691817900b6152a090c00309c200ac03e8aa7008e0564093819b026204848358d1c8337049c03e906b025e3492090c26909c22a9c024807d0d9a023c098817903361bc44709267215a0482134c07d0fa10566015800309c22a9c024804700fa1b34047815904d248dc3e88d4284d3023c001802b0d9a09a440a88bb215a491c03e84e1154e0124366812084d31384553804700921b340ac871500fa022c02b88fd0ed6066e91b81798c92190c31f8647018e42ca0acc00b11c2238c45d90ad1032491c0458059024210346994121824205e209bc1d91ad234ec3678db70de21c6c47090ad21e206f45ff412182ee090a05ecd691a761b9c477831304b60f3416b4003805600040018731017a04840148031005e00040eb81dd0b0e03c418981588243000409b81210293049c2aa4121826e00040a48587011e01740458815215a22ec00080b703ae077407882e90626235c090815991e235a20a4c08f0002075c0ee85870aaa05040788d2b05d20c4c02b8d6b011620ec46b413780021cc40a48587026d0526024804b001602dc04786490c8618fc32382e901b2052445d90ad11ae49bc6b4813b024105260a48815246505260ee81d900ba016c02b8d7f1a560d3c08d41378092011c02580b7011e075c0ec80ef024e04dc40a808b00ba016c02c8d3d1afe35440e58bf11b4904de0478001215a04dc69d8d690d9e090c3aa83b70dc636e209bc8bb0002048469e855b1b8a1b8c3aa41218d9a135c04781d100ba1bcc04591311026444c28982450f7e1f04668822d0ff502f6047800103ae07746ca805d017a04840458815117642b409b858701e2012c02385331b2634e4923855b0b8e36748d7830a826f023c00082e90626235c6b2412183ae07740a440bd80ba00040eb81dd024e02f4014803101d6162c6c940bd824e00042aa81270de6335405b808f03a2075c02580490a66364c6b280bd01de0ba446b8839107e444c44891450a2644542ac8681262902f62c38000800700ac0008003024e02f46ca8d9b00ba155401486f319aa02dc047800103a2075c02580491b2635942c380ef05d2235c41c883f222622448a285130b26163c98a40bd824e000432486430c7e191c09880bd024242cc2aa800b20d50486379808f0002075c090858722aa03bc014804b00920ba46b486cf25910486379805d016e023c0e881d9006248dc36688e111be22ec8899115228a144c2b185930b1e455498a800b22a6333a05ec08f0002075c6e185870aaa2ac40778029009236c41748d6b246e42c446b40038056023c0ed81d703b202f41198121000605646e186f1026e48dc36688e111c622ec40c92470116171c02a80591aa206bc2028da50396471469e4137811e00040ed81dd1b62137c0258027026e01541fc4159816e023c00081d103ae077402e86f32262022c40a8813103222ec856911311c6144c0ac8cdb04d209146db819b0b16235c17480f0848b1a043668245222909a666d8681016e074402580491b6e35c43669307048b15649704159811e00042cb9237158e05640258049182105662c381d703ba05640a080ea800708cc047800103b6075c0ee8029000600c4017819b026e2cd40ac8075004e137c608819d8626025209bc64903ae190c31f864703ba49bc09b8db08337075c0ee8db7026e35c20acc1d703ba34a409b8d20824302f4015808f0002075c0ee812111b605260148148824301d4063c14120d502f6015808f08d611941a980bd00b6031c6ca8d9b0f3e04846924149806200bc6c98d65026f162c18980f0824307640a081208197016c0058029067d031e05e805b005602dc04781d10196336c09b800b005201240458d710656031a09bc0cb19b6016c05b808f000207440eb81dd0b0e15540788141062634c46b8802f0656022a065c05b011e00040eb81dd2366208c42582e91032022c0148094817b00ac047800103ae07746bf8ac71ac602ee1898049012b161c078402b811e000400380670016015405d80cb00ea052405e80951a0e00ac045881911c623c44994095811e001c06580750292000405d80bd012a01cc0ac86a5005600b46848d0f1a0604dc68a8d01178207143658d0b23c6345a0acc6f5000e01540058067011e000404588131032048c47192a702b20c9c47892451b2505660038055011e1bd4033808b1026048c1329113102a01cc07a800b000207446e18d5719b6136489885130d0217e40ce88f1061236da04ac00700aa019c6cb8d111b0237340158094817b001c00580bc829302ec003800b0002052405ec817126a02f46df414981960004398800700e601d405d805500ce023c0a481591a1e35fc6a8802b0116204c09192a7234e0c8c0948dc682b3023c033800700aa02ec065807500e6000439881490016056409b87dd1a35056637980010e6203d4047864308ca0764015808b226220544098123222605646a58d4910f24a9c6a38323024204a46ad87e90f5a0fa457e8d591a9a16943e783cf118d056637985130d02136400087310eba023c0e888dd0bf2056495391d1064606740948cdd061223c46dd41599b121f746c541499b7e34446c08d530056)) (q (ReplayFast.packedGroup 6 0x339c422803d215a235a063c0030176024c00091330282338467786cd0e2e049c675802d011e11ac0eb8465001600a402380490fa2338c6738cf706ae0ca40b680c702e6090a063c83d10be086c1bc40bb8006024c0008ceb005a023c0eb813719e6161c2aa80ef001600a402482e90fa2173c67388d719ee338441e832902664212033c61119f500b6001800103b2019c065802d012644cc1f28afc805b02f40658067005a023c0008547017605e40038103018e108c6ca40c780da01bc07d8d7f1a1e354437a80c6820701ac0ec899715f903ee036806f0de6076457e8523108635f40638d4e819700b4001808f0002365c6798dbf017a02ec0bc80071a2201bc035806d1b0234b46a98701018f029c0f9903680cf154403340bd801600fc00340b9807a031a033c02d000633c467986f30006024c05b8ccb0a42023c00081d103ae07742a1858719de019c0a08ce100c602e407882e90626339c01e8059107220fc8898891228a091428940b98006024c36680010b0e14840478029008e012406c8ce319ce1d5c07d808d8ab60edc96b40678002161c04781d70aaa03bc014804700920ba46718ce700b24b2c41f85d1112233e43718cfd0f9e015a016c54f0059015e01e86d9260e491c2b185c7235900b600086db2436000436d90fb00021b6c001808f08d611941a98057005a002c02a80b900d627bc065808d017a019c235845f157e2adc1628316811b019c22f846505d21c9c04682cd1389032e000802d0016023c00186db00ae015405d80b8817b023439340bb8296155205cc003011e00040eb81dd012633dc6749133236633bc4228587215a03c4174831319ce016601e86d9221d00b6000802d00021b6c02c405788d611941a98ceb1b2a35e40658057000e00fc02cc6f70e3d015e6ca80691b360764035806d1a4a15246a585970662212c5c2889b032e1452001c0010212000c02b870900b1015e000800302121484081800100ae042405d8121017a056419380b8824335fc29288f11af902e60008057021202ec0ac80bd0006023c0ed81d70172048409885251afe016c8d98845215a071c0e68d3d1b4a46dc0c388fb1b8a0eb46b586d5048505e6093855500cd04c6235846506a605e43af8073026105e66d881d703b21d1469441599b8614944788db6829318443f641378e0e493a098c1c11a9d0486017803103ae077405c86a5033a35a2084c8eb0a9e000a065c6f90e023612063d11520de443a05ec0030a9e000402b80bb1b2a02f447540b98a8a02e205ec5210a4a042205dc00301031c1c136800080b31b6c90f40578002000c016c00b000e1b6c2c3854f04da1acc3aa80d90b0e16b2015c7070db614e438f4003800200ac001852122661d8c01685270a52161c6d880570016011c609405789c2023c00081d703ba2a9c2aa80f11afa050417483130dea34a46b48905005e221c46b402d800600ac000852122661d8c040808f08d6075c23281dd03b236cc2928dbf09c2161c0168aa70aaa03c40a0831306a2302c1698b23040a2dc2016c5251b7e002c0238d3f037a10346a940038056023c0018d97005a36cc01880591b0202ec6df805702761c0402d808b0196064c4094057800601646c0805b005600b46d980310102023c000814900ae022c6b688150dce23bc189825b11760b5c1e683cf1a7e156c6e740bb800601646c0805b0056365c0168db30062023c00081d703ba02ec00580770292015c696808b1ada205440983131176048c07892810ac649da05dc4e1000600ac0ed81dd017635b41188049004d02ee0158059000636046cb808f00b600b46d98031018e022c40a90ad11761b6402b92470486011c0bb8d3e80b3000c0158d9703b202ec2708aa700fa011c69f80c7039602f46d380590e45031e093813120d634b205ec0030056365c0168db30176138455380491ada1b640238d3f0062023c000808b153e205417488bb215a4454923855b0486158c2e38dcf075a49a205dc00103ae07746df80bd017635b205ec05d005a36cc02b80471a7e04ec36c805d0062023c00081d90116072c40a88131b4e22ec8569113248e156c12185c71b9e0eb437187930ede374446e872280af00b46d986d90062023c00081d703ba05240458a9f102a0ba445d931101e100b6047800103b6075c0ee84df0dca012c2c5850701e245541748313024e35b4017802d1b0208cc55380271b7e015403a8079011634b46a98815102642b4889910f242e237436b8dcd1ba21c4c473402d805e049c02d808b102a42b488786d70bd2373a001c02b0102000400184e100ae00a4018802f005a2a9c0cd80bc80af000c015800100ae04840638159024213842848aa70096159a063c02b0006015c270808f018e2a9c0258047009204da063c02b0006015c090808f0002066c6be80c700b6364c694813102f2022a0cdc6e5113905e66c989ef02f104860008587016e023c0e881d703ba002c02a807d00ee03c48aa8313024e14bc6b4808b19ae35f41958d2880af000c015808f000211ac0eb846503ba139c09080570016015403b83510b0e0ab42aa80f1024e0ba4189808b153e35945fe817880af0484001802b0002015c0acc46b08ca0ab4063835080af048436684e7000613840158081011e11ac232835300ae35e46cd805b02b2012416985370b9e) (q (ReplayFast.packedGroup 6 0x75c9af425b88ee0baa122c00d0eb5031e37480c6847b129c05c40338dae00ca116c3690e5507be02e8b1a83bb11ec60b41d189263efa0e5c48b1f3906fe0a392a8837b05841fd41b780c24a020cec7c10e5d066e01e9306832701a42f8418389124cba0bcc491100d05b6337818282d30a2c932415989c246420abc4a72395052623a903a826f075c466413183b22322096c48925f5048633a92b280fb01f4833410983d607b4054908a820709ac03582d281f706040f740ef84ce45f2065c689036d031e27f8673269902f63fb80f28177118c22c838b063102e61c684d0813b12ac1e9409588ce116c1238318812711d4176408d8ce607b2040c74f09a9019e1fb845107e9017e13d90e280af1a042db93530bfd014637191ac80670edc121402980660204679800100a2002c49880290d661aa437780570d9633e40468ac880af00cc0408cf30002014400589310052023c02b86ef221501460198cf100521aa40408cf30002076c22f846903ba1bdc02883e50a4642e4025804f0b06292466f8ce302d2024c67c40518052000c0198cf100a21bbc0478057108a225c8a2851300be0b0c67b859719c1017e387870b19d233ec3ce91d080af00a435986a9010233cc00088bb215a02ec05c875480a301a40318ce910c23382019c0290e1a1194321853c805302043218465018e33dc02b8521006633bc4b084d707c233849308ce50052339c116803d00a2019c02f81490a39017e02f808119e61bc4047800103ae0774005807d237233a4671833102aa098c42290ad0ffa02e4053809519bd019e0148057010200cc4b0926119ca14841f08ce1018e33dc047846b08ca11a4676806700fa33a416a835b081e0cc41ba406799da00cc02b808112c233cc290851d0c221ec467d4051810233cc67c80510f6633b2028ccf9006633bc0148ce7007a015c290808119e625841f08ce124c2339402f86cd018e33dc3788003011e076c0eb8051055e33a41988263108a42b412183ad076e338c0c3800b213d014667c803319de00a4673803d00ae14840408cf312c20f84670926119ca017c36680c719ee1bc404781db03ae014404e80bd00ce061a05ec4e1075a06141218aa7107233a40919248813b076c0eb818900cf002c033405199f2339c677845f0c7e11a43238ce30bea0f7c2e883b717a100a602b8521010233cc019896107c23384677926119ca017c36684d70006023c00081d70c7e191c186805119f202f415d88f5013a23bc67185f50052337c2e88155014e2f0c59389d10ff2031444584f4817b014402b8081006625849308ce50a420f8467080c719ee000c235846508d2076467680cb054e33a41ad840f066202f2065c00100060c34373845f08d214c41ed825480a30004001830d0dce015c040803312c24984672835919c601440df8cec80a30aec9b1403380ae14840408cf303b6077401986cf0d96339c67c91bd217100ce000803319f21b946ba403380ae1484000913319be139c22f84690ef200cc524804f00a2338c049c3df076e075c0f08b4480cf14743d6806680671de402b8521000244cc66f84df010233cc0638cf70de2000c047845f08d224c48e385eb19c600cc049830d06ee461415d83da8127338c5538ce90ef2076c22f846903ba339c1ef83b7143e090c013883900aa01dc091924919c102360408cf30006023c000830d01724ab46734057818e33dc00180010212023418680b919ce20e441f9113112233f40658cf901261f3c35d80570f1a17a467740cb810233cc67e80030f6603ec676408d818e33dc084808119e6000c047800103b2023445d80bb0eae040c67c86cb0f6633b457e854319de032c67380ef02ad040e11e800081df00a402680ee8177160c05d408d912e040c67181c919da33f40408cf30006023c00081d90d3e13243fb87cf15fa33e42a185370d9633bc678803b011a485c6738ce10576051c1cc4103810233cc000810319da1ecc67c85ed235e33f2081c8970206000a084c08119e6000c04780010d8e1b9437386e319de339c67c80cb112e1ecc676810399fa03ee0eb81d909921a7c86f8afd058214dc0a38cf1242e3382065c03d011a338c0eb88bb215a491c12185c72651031e0408cf300021cc42a08cfb018e032c5df80938006023c00086e30f9e1d4c3a882e9061a158c2c18ce7012633ba077c55b19c5032e000808119e61cc42a080cb0a42031c67d8003011e119423482ad24a60d2403d8ce919ca106434f83ed0b620e145ec40cb88d2191c1f2893109be1b9400886c50b0605a43bb40c78a82190c23287e8817733bc2b1858704de00dc66f40b9810233cc001808f00020ba4187830d19be339c01a88d68103000400180cb0176339c381808119e2031c67480690db6023c8d883230be2211485680b905d20df402c930119dd02e60408cf10196000c00087032362023c0638ce900d20c8c2f888450176339c39886db025a33bc90f80b88197134c000870504d9031e00088f7000502f61f381f3170502ee15f9298817300f445d90ad260e01642b182e90a1d024e36c80b8805b1dec4344003800600b4038853f017a27d2015c0e10ea1000e0168537000600040168093005633ca049c0bb0006024c000913319de33ac01684e1011e075c0ee8587028233840638aa701e233a4174831324ca) (ReplayFast.packedGroup 6 0xfc624e83f093e70d7c1b18ab88dd71a4c8ad821104522aaa283c6eb0a0d27b64f68abf06d62ada4f8c36f06d20dc45dc433f802a0cfa4f7c74308fe37624f6c36106ca2ad24f5c36706be2b124f2c47f03f1277e337817889ab12d426a40b98952121405c48c986be23223fec7fd11112776090924b256127461c6908293930c74026900091930b7419a408f8c7e232404749c5840a2dfa434c78110d124ce8c685f303cd2416243916491d712a44cb47758ede1e3c35490aa8e7b1cf44758c6e8e7b1e0449946cb8cde07b20dfc1bf22d9162e220844307550e4e1c9846c8237046c39e41bf837e2714482822519391526124854886b312d40eb849520ae1b2a0dfc12706b227448e780f30e1612d434889c503ae049c2c5849106fa4a2c30790e313ba0e4c23680af037d162e1ac81271391102e20484448727102c3ba4359a39e03cc38584b50d2227140eb8127090e1924945860f119a277c221839306b2162a4efd1cf090e192425a869121c6102494580f303ae1dd4236834d0712111a4eec2470b15276e4c2821f14711dee006877a823b0034005811c813302642b3411b803a005c08d49d1919a0e5a4e5c3ab08d92726466839489ab076426a477582c21dd41d54393919a0e4a4e2c21916d526760b38ff0883b11d420e8caf133340e488c43379d9e0cda4cbc4432065139e34784e6927f0a447c040fb8cde124407180fa926b2fa411d8c2092671dfc633433186623e02498cbe10f9911a63208468921b05dc821490b85ba11dc4004905890e4a6a432c55124211f3623d87cc877721941dd48fd801a00740c648fb8946110426748079992201c61040818926020247cc49308d915762ae812891ef0c5c39886e70ea123d600f8019023523c63ce87b491df007400b811e8afb19ac325857d0be923ae3c18cc091cf0df413384ab20bd14ee29d809a91c7007400780ea91c3007407548df8f0a19640bb8ff091bb128c8fa48db846208cc16848d7807e03aa44ec4d911392336079834b2515232639f933689ab415c26a453d895e14f2463c4a308821332156c2d5055a1112391c4ad0e452276034926d032503be04e846701dd1d1e236834d869a1d1a19dc38301450cde19d8453066d226e370831a913301040c348978d521e3a440c275205a1fb243cc6dd0f1d02660078017013121a63308ff0904b007c00880ea8093012402383d68dd3123c37484ce85871d94161455b904a156c07642ff88e60bfa430c00b03110f6e1ed804d07b1210e2de864a904b005400580ec903f008400980e8902f4a2c258881709a12076335858d0c8a17d240bc34b01e520561388624902714840cd434383b20d0c07948078e8632d23fec62f0c010afe15f83dc8ff31aec35987aa8fa321d448547cf8d1a1fb23e0cfa71e9e0be474847bf87ae1bac12b479f834e068401347878cd642da3bdc00b023d1dde34883748dd31ba40904747815e23e2365c67503ae4ac4365873101e5135633884d50e8e1b2a3b5c30f01350bbe3ce82ee8ec7170c325426f84ba09ba1fac271091a075c3398137048a0fd4135475f8ef2059c82146eb87ae1bac1ed42a787420a9a3add33d12211d1623f82ec87d30fa4236473d80e606ba17dc2dd05f518d6384908e8b3f1a0445588b10b3e18d4300454587421512397c65b02ea176a395c4a720551c8e34781ab04051c6e3ce85b7033e180238ac29b1ef51c4e7198e1d053638d237bc69120891bc63818a048dd30f449a146e585be0df418c46d780824af236ac67526860f443ed46a38d463d4480f8e408d471a8c148829d1e851b2e8e780f30d221c2c29c46a59c8a3e041418f568d47387c1428e308d4305d48214649894e133a14fc29f05460a247c146439c7639141458e62861f01b418746118d22183e8718073205517e6245817f01c6079a2f8c0990b9e01040f345cf807e02622cbd1290f89165603681ae8b2700fc04d45418a8238ea2c8c721223e1c143f343a3874611b22c5d1b122d1159e03681b48abf40b413a87e68ab7003c0da4555871240a22a5c04107b9152607183168a8b06ac20945419c5e0a14731434986921042232c691096a119229fc4750f9114f63d487ec84db122c13683d68a7341140c74533846e0fe2298c2e308d910060ed83a32079046608c84008a5f1fdc8e7451d8c2a18920fcc77f03f10aee95588810575145611c83d68a2740ac05483748a2301e413b450fa05602bc1ba45078f1a0f6a278c17b02fe009a15dc65d0e860aea273d35b21c5134e398831888d3157c1ba4465922a01d494444238d52480a206c46708ba0f62200c117004d0fee871904703690fe61d1802687ef1a3431242c18f4e0b020b6c673091a05b409b81eb026209141fac17b004d0fa62ae855f05cd0f9e0f581ed07cb011c07643d383da07ac0239172877f11b41df8316874b0e9423643798d5a1aa43d542eb89160baa1bbc07912290dd6871902b06b701cc08f435989160efc967433f803a06d2195c88704850c3e0359274861b02bc173430ba39e04a40794309849e0c6a175c319077e11b216ac691096a1fb2162c3cd06350b0e3b386c485831e8c36241098cde042215dc0c30ae10abe171873c855b102487142a981ea40aa153c4ad08d909c6246816c84df1d7419a426d88ce0c7a135c48d03d509a612382d884c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270c4e788cf13b1239635e86b70ed22f7c53f869111ca0e1c49448e58fbe24121c0c8e517be1af435b876909660e040bc90250b5d0e0624881d70d7a1abc33986750b5e1d441c0895c93f304844ddc5ed2685147628e91ce934b1af435b8c3492bb0b7c23686b70d5e009400d80130d820c7418c814106a24b1413382470755255656a89a512b909a61c4826891cb26344728a7f137608844aa49bb91ca29fc4b0c6bd0d6e1da455f8ac491cb263435e86b70ed2258441889bb021623924b0c95512c2255435e86af0cca199c3a88bf292c31bdc52f48e58412290227cd0c70fb5138629086b70d5e138400d84df0ce2411438f84f911ca2582272c4e309be1394183841f13f130ce3ef897b0fed2eee1bf8bba924730cc491821512b930ce1058c3293e3089c4f84c37890e132a426c70100d2213261ac769157f045494549cb84522afa4bbc2e713951936326897703ae4112494c211044e24a2619c2211251298e290862a8def076437b48f38d2a23cc46949ad8ca61944531467f8cfa19fc4d64c2b83ae19cc8224c298cd617d260bc4af0d22438c8e784090145304e21e84ce92ef19543288976981712a42364aaf811a3dc46054a3b94762abc7254c11804a004c2488c108e8f0eac3a34c1181ba277c0c681e683c70bc40f14c0f871e110c0514c0b8eaa4ac2558c76905a92a0e012801b081247b252cc673267d28ee55885270a523f1a4fcc66d0be926c67aa8f4b051238b24c9c47522a1261e23d904d195d25ee0eb86752089025604a81ca92cb0e8421e84a3081d253e35e86af0026008451d8a5912ca07844a780f10eb23aac10e8a830e8627e24b2c9871326089c49189b112ca25ec4674a5994761af43578a59130e264c113892313621d644b287431e2129664a7821d181528ee52c821d12ed26c656b894f1361269656a821b1349253e56b821d0432086c4a7823d1475302e4fc80130042296407880c51cf926c64c3823d045225c24c0d04509be36f42708dc903ae076435b86af15ae26043118afd0a461c7c6e9498189be36f40eb81d9004a004c0c48d450ba226c4102898097ff4c3430d4bfd89c613946f4864a95ab083c56a4b2d8cce138c2728b2c97f3199c2e54bf78b521c7a0dcd06b136a06e46704bdf83ae2f7a5f9c127002600844c680eb043e29045f8c37f20d92cb60ec8b2c94bf26ec103898c93ff297c3a189fe9283168c2d3894086e7129c99240a585e20dcc0524bbb894a44b2369c6d317752fbe1798058977b0bcc5de4b2d8d16192a56bcac515ad0dce5968372910f221c5704bed8d1a192a410c03d1041161e2c3906892f719f44bd4be1896240aa5efc6690b952f661788bbc9797221c3b04bc9870e20ba1c5c38b048e0c6a5e3c69f1fed1a6634e869920891cd624184d08b971a2482243ff87fe172a1abc7310e6a0d5a396c6a90e592f0e0379220911b121c0844223911a088a5e0c6890b612c6e3338b1a9047016c1448822977f16dc96e9042973b013497b4b5380b60a2409d8822913b08bc44e4b1d809a4c7a366c6cd0a52475a505ca0b163a083c1028b52963b2e7410d8b1c8193184c0644bbd8e0209fc0db888700b12c6e2448b1a97770bcc8874bb9965a0dea5d5c69b25e52e6e202805e970b2c443a18b029707121c0f34b7f8e061c3c1694b33a1c62bf2423c68b094e438a410c6d9166500160db80051042211a504c06b01351fee0178a088df31be43fd4b7990621da249ac93518d92dce1c380a296e3121c3654b4f98361d0c65844cd89060f642664b3d967a38a472682811c6d2cf659e8299051a3d2259ecf5b05063e1259ac89109e92cce88d84f4965f053c0514861802e2182593c0e1071a0c6a591c48307b2133a3eac4890fa9139e25384e696371fd43eb4b1789121fd426847c9920614fa2b2c77f0cba1ef42db867b21ca234446988b51226174c3e487c5089e159443e490991862422585c7070a2d1c6e6578785244d0916341871a8073075c1224033807200ca11ec48504792b4e23580030e7e117c18e4ac980e6495a563c07321952b16108821d12b92afe10889a4957711fc3e44ab9803a062255bc015001603c255ac23324b12ac672385231c912abe7e485251fa10f66230845907b12aa60af818894e708c4539493d844e08a449e4aa78906452a552c0af08d927c610e8922854f0764153429f853e27c242dc32710b529ce11a83188c9f194c3278a72953f1cfc0014a93952644ba54bc6dd0dc20f6242dc6fb10b52a4e110821516250a7e14f8a9305160a847194a93853e38d41438e4a945b08c45164a8b81822c5206dc0db004d179635886bf0eb1107e2f2841e94930b5425a861921c528b611982ce94230d943514a0d8f7a21ea505c2110452087458b4a0580820f7a501c0070c9502fe06180bf163127d61d092928e2727d45028a03050a0a743894a0593ea0a941478712940738841488f4493eb27d4501828105321c4a501cf830506392a4facf591e8e0a3471349f38d2608a486e821d152d27c64f88f791ef60a9471849f193e239041478e3c93e30a441468fa493db1ad42e249eb8ca619445d449bf937e27aa1fcd05707f211b24f5c9ed13d627cc5de49ed97de2f241b68ad2937f27c44f640df8d6a1aa43c6408d81be02324d4c48d03ae1aec18683a4933726a44cd92ab137d) (ReplayFast.packedGroup 6 0x4094248875114e52b561b789fa958f087c4ad4825957e1da407940f781ee2542040c011003e03a40408824940f281c10482131241281e4b68207127103e60eb849520ad03de07b80f9140d2b164f1878114012ad64f1817312c52a664e3878113ad2a262f7858c94df288c3c18a6e95071dfc50c4a7f82324a2a531cb85159903ae00a800b01d50c16253868b0c1e211c0ab81d9091204b43fa8b17099e0c1438a4a5f8f7a196443d458793b232042c3822918e9293e25889ba945713a432b85da93b327645758587044a31d24ffc361223127662d386970d3e19a42c38c75041e2e5c25a928b239e03cc875860f021a436430a83fa92c332bc83d90e48b0f161c5cb820d04222bac0858c808cab25843f4458793fe2bac95c8c7918f628ac4e58c8113b231f425384870caa234c4518913149e320c83487f1016e161c9584a4f945632bc9558c55180205e406e85f90c76079c81590e31483043400949ff9456272c1138c809397121c33480e7139607aa4ecc4a7090e28ac34889f08cab129c2438a2b13b231f44f886790caa1a524f8d02b0c1e04224ecd0e50cfa31ea3d0c7a50f421b124e7c567001e3b5a4e5c847131a055a32ac65118f219545a492b9044e2baa4e2c6890fe612a43f449c38d1a1f924ddc68b2396004c87149ad8d12199c3f489610fd50996017828300b62c8413249a5837e25324cdc28923652636054804700252606815897b88b207b24b8c6670d1612540f580e726ba472c87180a90025258638587d90e62063a4aac0772141253e4fa87aa911f1ccc05685608027004c447488d80262232273c01309cd14ce009853287f3004c1fc44f1802613c23cfc0130f3d0b0e00982c287eb004c1fa416d802605b208cc01302310b0600982c08213004c084494180264d6a49ec013211524a600991e09247004c5634631802618c20c7c013031d1b1600986c4804f004c01346f989b21be2482d09f0d661582472ca9916962bb23fdc0450a011ece950841304e51ec602d87fa805b00b44e28b388def1e0c12142b1858e0ac2360c14b0b251af60208ed68d6f329c62e8c608d5f057c823869d88b207aa34cc013063a0c6405490988cff12a43e7464f8902031482e40db88ce11741eb40d18026034406d45cb8026035c90944e19c2e38221e4c43708722f3a12bc00f232d00b6108821d1629006e45b88a480270f2453f8bdf079229fc00d8013005a1a6412b43c98036004c49e42eb89620f2212cc68f044506e634487e48037006c53f801303722cb44aa869712f506e60dc86af003629fc34f86c104b2189c3c686870d361a7212cc01b14fe198c175401b83721abc00986c10d26138453186291396006c347866f04e209644bd878f0d3913860dc8a4e85d713842e541b9802616a453f89cb003606e417542578026095c4aa44e1802607640eb8954870312bc3f542eb81e6096600987f70d2225ea00dc381002706e4009848500360e3425484cb09c21ec456b801300360e3435e86af01ba4ae46088f7117061d441c592c3173a0c6a010c6910049006e17587b114fe24a40099025090a1af4357801b00424a2c7ef811f0ea20dfc12c90d48b0f1cfc9ac44bd887a4302198cebf06623f0a1fbc4a506fe417a1d5c0dd062d0bae3d88940804b1fc48704013802600944c64257837203ca012c7b1043a29fa009c6bd0d5e004c33a894f002619d4491858700270bac3d8801307ee30aa009c0130f6216ba009c3ab0f6229fc17581d70d7a1adc35780250036004c01092b9028e053c1c78387029a095c39082e7156a2e0c0c6862506e619fc4828713097a47e21d5c7b114fe0eac37b92b90cfe0bac327869511a6244c108899a87571bdc95c848703ae06e435e80250d8200842538c37157e1a4416a928b05ce43ac3d9846d08122e0c1e083aa8def06e437b84a7186e138634884e105a91bde3d888e485d7075c337904505d625843d88a7f135a19e434a88d31226084437b899a92c319bc17586bd0d5e253e3aa89238fe24cda40fc54105060a747cc4715837a11b2175c66f25721ec453f86f712510a068cf828105260a5c13f8f8285030bac14087148fcf12a43f347df894a41c23d9c0130042050407647b1837215d238dc6590b6e05dc38d469d93022ff2326c29504fe0a5c71a458b8efe3a9a28ecf451e9e0a2471042eb9ef20a147d24259894e0764357802500261b0416f831908da0bac2c5825889cb3d5c271cf6d05163d32111c11517c106e60dc822309c6272c53f44e397be255226fc4df09c6404c3d78fda89c71eb43d98fe489bf3f8c81087b12021088e37b82230d3612d434890e30dee0764271851d0cde0c1c272866b129d088e0dc87df04461a7453f8c33070308a410e8970844741140eb86f70d3e088a0dcc64d070229fc4b081b8870306e44dd869b0d7a1a244d241b98c9a0e0435e86af09be207c344812d17f21d542d181b8903f19344dd838109be29fc254892303061a448e784e19506438a26fc6bd0d5e1d4c40f84e309be27c453f86890d3641142c684e1000126ee32687f314fe25844a0c9f114fd13864ff8a888373006c009881f013613840dc8940934b1adc822876908be1eda4aec12113761892472c92914fd19365ef8a7f11ca30ac4bd864d0b5e269433f869511a6244c1c089a513362f7c1088a7e920b)) (q (ReplayFast.packedGroup 6 0x8d41188489062e001a4becaed12d70764596494d824e1fbc0404217842e2684492822b1365085e4a68217042a24e24a6ca39042625324b3c92d1479258e54f8a7292af1a2c87149378cb21dfc3e449318d7e1ae44188ab0925b086c4c44097812e1c7a495c2250452253246fc39d11bd19360ec864c924308cc11a84b1125921e63f78120901b1ae4358823300220064118809b0e3e0b4a326c4b520ad187e25a80f8865328f456a895083c7283c4fd8361147905ae3ae833106520c9c75e40078952001a078c64d13f5001e0b580f90022007c00c8235046e1224236800701e218fc001873f0fb62f3c35c81e30b4a40ba0f1c16b046a08dc244846d179e000c39f812d03b203e4119823103c6187c169895f132a082e10589d283c700640a5800682d71ac4361816b03c6120c24384c50f1e21e45c28f15101a287a0f1c1e3046a006411b846d000e052c5e748798022008c0c3416b93f6132c0b58725846208cc351c28104fa162a326ca850e86296a0b5c1e302d6120c24389d50d86236c43c86b90d620044118801f170a1c7c326809701d1193632682f905ea3d52326ce8905e63a520f1c16b03c61a8c24384830c9a1c9435882330d8608c43c785e513823f141798f768e4b08cc1188ac515321a941798e2f05123d32326c6b10022008c3618231229a1e3c3268ac50e4a3ba41798ef68e4b1c9417981c71c5d1c960e38e448c9b08c47e28f770c9a3c52351c1e309a119361798ab483c708d411b81e308da08c4119861f13aa078c26581d703b2004400c8023088245344b341e3898a078c1188233050228b42c5c6b90d621c821d8ca6f0f022a0a0f1c4c5145a27520b5c00320ae11bc241848717be05ac2c584c5145a2f84516864d1382275c35186bf0d621b0c3c783b103c5193635f86b1046608c432646a38d7e1ac41198231138e19363a98b3c8bcb26c45908f7f0506390a0f1c963131e078c4af458b890e120c35f86b10022008c36181870e4a1e3c2c5896b1242263c2d387591e1a071c733458b89061c9401184870022061c051841b08de193422085e50b16279c35f86b10ea605cc35886c30f1e004400f8f0d1de62ce44ab82f117f1162e35886c30f1e008c00886bf0032007c49b8a2313c608144cf88470b4e06d43ac80f1142e1874062858b143117960118011030e1afc3588231003e179449b89e30b4e1d640788a17018a3a1a2f2c6b10d861e3c11881731dce3b9459c89570bc9193624186b101461ae44958721046608c4498864d0d4524ae4e389d713822734495493189061ac4361878f0046121c0088187046224c44e389d702e61e0477349318906008c2438011030e30440b98bfc925b04541a847258146106c243848308de1ac4361878f0e4a1104498892d12fa1afc3588753203924c650e8b4b130a2a0451481730cc20e74498472581461b0c35884830f1e1c92496c21d12d51c96243892d09061c945008bfd12fa078a500c21d12bd078e119823103c525f610e898e8e4b08cc1188a1d1696274c0f1c23b136105ae001905717be121c241846f0d721ac40b581e3059a1c92496cc0112c5078e00190570906121c5ef846f02d613140f1892d17fa25f45004c01843a27da500ca0113821ac4119801100461b0c3c78781030e2ad47768ef505163c224bec0110032008c0c3809f180225f44af89d713a627360b986610f02193c2d389cc92fb08ec608817302ee2614311897c982308cc1188edf1dba0a2c7714c01843a257c11d84e5846608c42724bfd8906121c4b584c524b6081460b899e925b000c82b8483090e2f7c237816b098a078c20d8011004611048a68a1f0d621b0c3c7800320ae11bc35f823113ce24b45fe898f12ae05cc3ac8ee497fb08c47bb49e792c6280455a89e70cc20e743c08930925b1afc3588011003e24b41db8ef705e2263c4ab875917f303c473c4957843a169c5a5492d8d621b0c3c78f15101b05cc4c441e38d62004401186c30462007c0748921126e24b40f1880d229a1e3c59c81731cf63b9c1788ef4901b24dc35882330d8608c4495823b0f1e2ce47ab8f6b05163d2a0f1c9370d621b0c11882cd0f1e24ac11d8b391eed05ae008801f02d603a4490893703c624ac21a8be083c7255c4f0891b101a198449689370d7e1ac4361823111b61d4c43c8bf31672078a5f9cf5b1f4e0bc474c416b8d7e1ac400880230d8608c40b58be111b61d4c43c81871fba3d6c7d38ef9156a0edc178896b1d32081410e813d133e055c50e4be197c21afc358823304621d4c7ad8f8504fe3e9a5f0c6bf0d621b0c4e389d70f1e1e043a98fdc82d71afc3588233046205ac46d828112be275c4e083b193c2246c406875313ae19844e386b10d8608c43c0878f03c73ef47b783b103c505ae35c86b102d5147628e8e3d05063de25efc00320ae120c2438011003e049c07486b10d861e3c5f08bdf02722e147534be18d7e1ac43a94bdf8d621b0c3c78b851f79263e3c0898e979f004400c801f03ae03a40034b9d846a08dc2428a73153e11b25c2ca1f0f022a125a5ca1d0f022a0259cc9570f0224da596c4a70912415a590c29504fe38e225dc4bb045208744b644bb930a086c51c44538392380217fc919123a214440782ff08a612ea58ac49101d92bb6112821912d92b1e0938a07158e268256bc6bf0d62) (q (ReplayFast.packedGroup 6 0x1c34c4231800e172a068c00701a1004e00380128457001c446420b800e139a0f1c00709e106be003879e8337001c161418f800e0fd20b6c00702d9046600381188213001c1604107800e14e207cc007021103de003894081e3001c49e4097800e24a2047c00712450206003863080cb001c0c7402b800e1b12013c007004d004603291d4800f00ac003827d0022112c0408235011e025c0eb89f4812f001c015827d0022112c0408235011e0a9c115408f8056001c13e8011089612344b3408180560044003827d089100ae0838233000e08c435140118022041c25f820a805318ec871401f852a38ea00cc2891c5d0046003827d020e1ae435884e4800f041c11a8231000e0eac008801f042e24840f180188047194c33e88f2803302040038019003e1a4c1d58107046a08c410b86bf0d6200a4011848d011a1d647e084c7103d008e08386b10d861e3c0118fc480531a4c1d587f6804708a40148a42803f00643498007075606ba00cc0190022001c00f83ab020e08d411882171242078a00fc007075600ac1748328803329ec4ea800700220eac083864d2382123400c8097126210244d240198d62020436189d5000e004434581070c9a12343c791c12516075c35c82330032008c118880d0a42188439086230b8a469400f83b10b12158c7d78f551efe066c843888b15923ed2040c0110c3e001a008c007010208dc0838235000e08c407c82170d7e1ae43588011003203dc3a985a90b4e140c078909f1f5a3ecc57e8523011e3ee207bc007075603da11bc9d5000e0eac07b8107046a08c407c8217075608cc0f184b306a2051404782d281f30eac8c08939041e249207bc5410b150206083808101f100a63c08a12800f24b42a68029020e08dc003893901ee12ea2a6c92d0daa15344cf46d58daa08ac2a6c107000e12142a646d5820e1b544968a4312da12044ea8019004612ec4d08a25085a470449881b50f2e18740fc8a32934b041c22280969343041c8e084bb1262102404b499f95da24e20a1c1432515266e734895192a23e541418e5e92a30a741428e368f27123c3c944c78452131a2a0c2290a8226ca40fc9e914861d0c51744c79502131c4fb4541841e162a263c74314ad1306246808c820f254440f838f13aa131c2a08107098115062638951103e0e3c2a089d4898f053c4a844c1903e131c2609056903f207c51e820f136d207e4a88215828e4a2a07bc7ef01ee08541154035814e00d207bc49501ed0c8619081e68e43004401186230319162e4d082111471041e13e82330462162c08345418d7209f4358823104661c842a042fd88fe4aac3a182fc8a83207c2a08f4d05223db24c4c48b13e9007e3348011003e07ac58a91a492a325444c48225147926264a883ab043226224bec4b312f91f6e48b891d10ce203c94a43ab890e075c1d546e584961b92379c6710fb50b4616b804305a107be37981ee932b17dc31241f78592483208dc07303ee046a4c2c69f024e16c20fbc11f03ee2a9229ac0450a6a01c404d47b18f6244f44a2497b815a15ec86c45eda68617b443c49718ca61e04481888892d707f40fd863b12f51416281850512d316042bb913492c70f3c96d495f801e002c0da495b8086468a4a6c1db12522b4a327c65f0c9d1b2636491f6928b016c4cd492b81f225c225ec4a3097923d615a8bc2911f0b2c900474b8b0e2d222bfc57f111d0abe3a582ae87f7183c1fd455b867e156a177c42d05dd0d0e25a834291b71a4452448258d1a1c9624484a90cab1fc432a80248dfb46fc520928a8c7f1fbc4d642c789261d3c6ee402b86ba27ec11b802a835f24ac49c8227147100ae16389fb06ba2b5c31f802b0dfa06bc50746fd8c9a1bf231fc48506ba2b5c4b342c793f608d4118835d0c7e0b1c10b8966846f124c4b18236858f18fc1638a3c8dfb281c49689a0846f08d411b808111f11b56253820a82d70d740b58ed5064a3e8231fc48506ba1536539873f00060eae11a823718150b1e1b48950842f12441d5408f8d721ac45fb402b8d7e1ac411a8231062e00ac5394035806a1bf48874081858e085c22c808f01021afc35884b5095e1fbc4b48f71011a1d542a6809713a9153636a8444858f116407b808f0a9908ae115821b058d153649684b50455085e35c86b104fa085c272c721046613942688f81050a3eea268c27f052e3e6210bc27d08b2023c04086bf0d621c9410b8f71011a1d5436a844a858f083c4ad422b928a25b210bc08f096a1fbc4b4408f8fe2023a04bc6b90d62236c04b8a2c84172e74003408f92d6122404086bf0d6208d411b80f7095211b4268863f011e0e341c793370eaa26544af85a70415085635f86b9104903de04086bf0d622aba040c9510053020407c802901ee049c25a8216810303dc01489db024e08ac9a44029930a25ac24480f7024e00a42529057010215320d7c4a506fe2e72014c0f7024e00a43f889a4805312a43f880288103088410a895a8053122482b863f024e25ac47a8081266e023c26884cf136a1cfc01482c7152503de4a680f90966253424a864d004600644a680f9095e06bc3f7812711ea27644db819501ee3aca4c7c3d10889261625480f892fb1a243f5494d929a1afc35c8235046e1fbc344897d09521224012898508da1da40478383166125f64be8ac6930b) (ReplayFast.packedGroup 6 0x18fe34684b50c1e4a2c26c852b129216ec13180f08a574a2c07a84d90d5e22cc455863f128d13668e081ab0352068c9458231021a0444317865309b22e0c0f3848d0a5608a451a452b8c9a14ac50a44d98f86135c26c8167009e05fc3c887590efe184c7f44759944e286c21b92148dfb089c2cc45738ae647022a2c4b50f52151235fc51320e919b69558361133119062e181a302f6312231fc4d909b619f42cd45738c2a473a2b7c96b02230444086802683f712c408c81fa89bb113c256866f03f640ac0d08641046218fc317444f82224d3a15dc44f10f9006e00d8197057626e200dc5991316084426c84dd0cf617fc83c88d5044e08a42b7801b09f3031c4d1401b80364ae434c8926803719b483480b72686125433a84d909ba19ec2ff88bd114617dc00d84d709b619442b9873f09f115be33d856f148a194c34a456f8cf61a5432886530add1ac634885d48bfb17f4945466d818e269a263c66d098d1a6634884e48c5f03c490345fd82221e7a2eac487094e08da2e9c4a7005249f22ccc01b14f90aee0c891c0843f097c03340c7a38241a49a183f52515006e0638a3f0ba6006c26e84d909b615d404089c50eba1e5c10f81d50baa1a1415d8599130629dc45686611419175610f8081003629a43de8a6512f21984317421f803629d44e287970aea1d7410f82bb89ba136426d86810b324d442fe421f938a1e5c4d5821f09ba136442381910c0623044508a4b0576042c4a345d38036087c31380c18d2e19a493e832f03ae15d44bd830680371d6434c861d003617544d7401b803603042ea86fd137903062e9801b01821ac435f8205124d1afe34c87588d631d642d385d5134e1a66423865f8c2a27122eac2050037197c4c580c10eb2187426b84dd09b619a4197927d016e059c34c89490cae15b400d85d48d33042c3ac465f931629743ac80c12572254a2b7ca6125722562060c7590c3a135c34c86bf0182294c15d889f116a1abc53086b116ba2c6c4ba927d0ef2059c2ec40c18d7e1d6430e84d709b6203415d889f114603044bf832f016e15b42b7865d0e7e04b453840c189ae136c060865f0ad920363ac84d709ba174c32b880d117217540b383af0d621abc4c8480d8d7e228415d46bf8d321d6430e821f09ae136c5238a4d0cae174c52882190d5e25cc45c880d065d174e32b875909ae137426d812d16361cfc3bc85d28d33187453682190d311ac632d84d709ba1afa34cc6990eb2087c4b982bb113e22d435786b113211abe26b84dd0d5d1a6640f87590cca49f40b3823509ae1a642ec8779163608344de46998eb2087c45988b91156228434c87f50576294234cc759046a4d0453489bd0d0a1a6240fc7590cca49f40b3902509ae137432c85d5116e245c3a289fc901b229c05b856c8eb328fc063c759018e29723e7c6f10e3d179e94585e711b51e863f793408eb3169c3ac479f821a03c452c478fa6a21682392c41f0fa517a628b90a10d52002c28143ab892220cc06981eb01c60eaa295c4d709ba32bc3c2912a818f031c39242bb89ae1364043852a818f0aec34480c70ac6087c26b84d9041e10e44dc84b504e2438c30791cb125628843a98a870eae1e044fe865d0f921d0c3cb82d524be3ffc2f48fe68577031c10f8626818f187425b821f09ae0aec39287ef21d210e4333849510f207ac063898f1f9d1d6611289528e4b086c4c545d38ad6006c2e946c58cd2124441980d303d6038c35cc4b5065118e625982c285771c94543421f8c721b1435c85a314ba087c4c58a67096a4a2c8e0892b0ea62a1c15d89fc8ea719a4248883307ea07aa392c64d14d918e631c89b88e434aac3a18919114e15ca37ec66109ae137413c877f22551b5645888b28d97188418246c5947e1fcc26b84d90a8614dc7f546c3892a0b0a317c1d509ba136c341887b117a18ba35cc5a912a51a6626c84db25ea1662326c4d709ba1dfc32c912b012518e626b84dd0c7222d4107864d0d32020435c896f0cb61afe0ba85d48d73020410784d709ba077c43c87790ba6195c1068a3112764d144b746b189ae2c6c3bc85d902ce0ebc4c546998c9a188c10780811469193631086230c7222d434c86830c9a1ac4538865d0b46294a358c1d509ba136c52f86570b462982326c683041e22d40ea84d709ba19343de8a71148a17541028167075e264234cc4d709ba29ac34c8a770d5f1dfc32c85d28d331abc34c46398c46188445e86390c5a18bc53586af8cae196c52a89830d5e4ae4106894a8c73188c31086390d0a1a0c5324639917a07543178a6b0c7229dc04086af841e28da351c4af05851a6626b84dd0baa059c0ba9343130518e626b84dd09b61ef43bf882d0c7118be26e84d9032e17fa2edc483228117662ec862f0bb519c61f682648cab15dc8c190be8c9b136c26e887a8c7f08c494780b48c63011c47081888c3f0df404e45cb8d1606bc871438389560e0c220925c8b17075c357864a89cb12a4244867109c9162616a84af0f9e095a2a6c027030e063406986ca8a8312440f645399ee24d1439692b089e3102422344e7827a173a155c2ab12b5001e003894c89cb001c32a44c7800e1c9225fc007104912ee00386fc87eb001c4c643b1800e1e821d5c007149d0ca600389ba8587001c31f42c1800e29fa11bc00713e108d600389ca8467)))) (q (q (ReplayFast.packedGroup 6 0x32f4638842d0f0603ec23b839d0776234a1e2c64105ee07649ab837301721a34254860f122a438c0d18111019e121c05a823101221754277867d09b2306c4b08bfa81230e34048892c817312a434684890fe24ce40c1802501721fa41c79243069a111c87b87d4819f190417b8693019e08745b68b6109b22cea067c37309521a3487181a302224d5c3078915090a0e348b380cf012224b4127831712560c6c233894f0d521b8c1ef8925030a19da048c09104920f1217bc2f704222e1a17bc641043a084417b84bf0cea2c7a17bc211176e1904108898305ee1e8c254895904ea09c45cb8baf16ee10b43bf825f12621d5c5c0874306be3e147cf84c91ef9232624e88c892632e5c24384a9071a037461b902917060f4413a8b77079a097c15d8f7f1f2e0a5c7a547a38ca21e8a454c66f073a1e044ce927c8f472e5c5c8842d09b60e743c08baf0f463fc217bc7a90a7a0bdc417838f12610bde1088b9105ee1d5c5c082dd0e8622a41ae838f05fa08ec5bb48a997022e44243859916ee24cc11d835f1ea50bde1088b910ca2222448d88a913be0bdc5d749838422087458f456b844e15aa4bfccb70c7e2d6a464c25f11911bf6349916d0df925e610e8227152125d65678ac31582136c565497381220b4a4b8c48701ba085c4e48b8292df10a410f496d8cea12fa4b5c0c31515259e5db92ab17010b165d78b8126761dfc06e8b910f8a2e0c39f82c48c3f187c2b04931895210f449892ff12b71c3c2884959871e40a24a9c21d16c1187e39d846c86c71fc405c422d86c6049c11645db8946176a273c06b09cd11ce16f861e86ff0dfc55343bfa1aa0b7c252837f15a612141df42ff88e60bfa478c42d11e105b60eb816c89df161c65e8c6509b632e2276c211173d0cb61968800875713bc27683aa929f0b84171856087633a6c2b48fcc819f036406783b0929b097c7c2494b82ea315a4a3c0f721c519b623989fe8c8308a44a3456f88ea19b205ac68f0c8202d406b80cd022203dc0fe40b58d1e19040bf856f01ee044405a431d812e0c724a3c693128e1fdc108821d173e25260638b54928f08442b98b9e82ff12340bf81e6928708445cc4363987a0d8c60440b5a056118c05a8980845b08b41b78bf489a7234c48984d29283128c60944d395c62224588433189a61da2144c2a305123e620b5c16b066124f633e8f3889a70b8c269493b890a458c18c49398f062ec2498c7a90979226e36d889a924b46c4492492f8e9e4144968831a8a7b1a3429e492d894e4d5c22384ca924b24943b4492785ae249c16746778d1e07643f882d50cee435a3a8cf811f760a147ab46e78d524a7a1abc4a505be12145f886e706ae1d42420c1db108124ae5f2831a8dcf0c7437383168f9b418c3e64929a33243b2157c7dd055d0da61b4837117990ec607b91c0855f0abc1d849278dc21c7a3b1c1db0ec52496171831c92470b7c8ed46d9892207aa338c6ff0db219c239bc73701621582479c439085a23ca490c1290fd523e607f88da91e710dc62948e1992e316c3bf8c5691bf10b45eb48db8742106246ac3c711f1175e3bf85d68c7b034c07180f6816b18f405a454985be0df42a4488d803a170c6f84549892215223e5c0d3111914ee038853a87e3026c76b806b03f90fbe21583f0863f097c1f74275a05a09d433f4039863e00e437ec211156515ae1088aac863f00e4349916c85ef2eb407dc67d21c900e60ec868f26ae22e42489025007212c416f902b21c6045c37e80f701c617e40f3804d063e11b444a82f6807322e401c80fa878b0b4c15dc31706361b6c5f140398d1e17542538693007103ee11388b90452409424893570d1e07645738aef0ca203ec25a80c72382183c11b8af915e61ef426d8adb0a26046c57881e7078a19f42ac91690d2a1cfc46888d31146244c2b591170f96172415d40fba6ae2b9c347902b03fa03ec2318af311aa03dc9ae85f915f2136c56d48d581a602d431e854089b7108446f40fb81f6136a00fc01f1e9922e611388b5843a2a8244fc01700160632425c7830f752016402884a911b038c013474d8ee6058c2e2402b8e9a1d2401546a788b2144a1d5c8050d4d006e33483aa8013006c00446a780361a9a402c01b100920b64168225161920b64168b0d04322d9a416c79f01823262412d2af21b6469240fc48d0e41206e4af83f886eb1754312403986ea00e42d744f789ee18a2134c44304d1203621b8970874b0e944a7479f8f3e33123d1c16722b91e7e1138b0c8eb31dfc729827884e74cd4139807924f503061d7832f0cd2075c3448575138a25ec06092f90c951c8633480e703d6011c2e5c4ad0b9602a48e546fda6860fd483445998946110461b451f8e22147a00dc01b043a166228fd0870a3e1abe03b92748ca70444815464d895e1e8c3f641078fd6206c22c81070c961ccc3ec452b894e1a3c295837284071a3c07b820289f303540728026897712d425d44db8d1e16ec33781d703fa260491c80f689af41d41fa927c8037166400d898b09ae2a1c26d898b0cea12fc27c463f8d1e0dcc2539069268614ae1fa90e289f308a44c5821109f1136e00d8a7489af135c53a44d98cfa233a26bc5990422166437e89b909b2194c26b84db23824a2c29580b7015203dc07280e312861c84497452b8c7e136429592071291) (ReplayFast.packedGroup 6 0xc768e5820124e6118c0d481a3063914c639b82d48a1f1fac3f493170e1604a428787aa820f1824083450f8c124d82276c68f128d13663f884d88833115419e43578cba485208ec11d14110b16246826b02f608c40f6409d870a027211bc66703ae125434486a30fde21e495886e30eaa1cc439981b90c9618243fc40c1938a1a242ba81d70cd20cbc060897b222103ee01c88f909d9012601c82c50d260094057879f0cf600e402480bd044e161c2b591c104e22ba45828b01032203ea057c039009202f40128229043a02bc5a68419191a32246398271063e1e742168c8713ca300a057c2110072012405e8025095213b41388cb30cf602bc348831f2382088c307833f12be14cc0f18636815f02bc5ca8ba9174a03ee3ce842d2082242494240ab86ae0b9a01cc0bd007202ac114822715dd02ae05580fb0d22143a07dc039017a15aa055c0bd0b0e00e607d8039018e1a4405e8237045208745a6403981f600e405580bd083103ee024802501f613b48e0833f0a6118de25a81d9090e2e0c236859985ce4a7442a4531a5161a4425a8049004a14c4337856587f61cdc42a856081f7012405e8039045208445ca8b8b175227ac5cc842109b622a45d240af8332065c5ca4039817a00e2024c0bd09da03ec11482272516159424683a1054e05fc0578aef0f4610f4024456581f613b4063822704521a4405e80250d2615943cf8adf15de2c1438d85d5160105fe8e0844f25160684118817f022116260eb8923074e19f22b2c0fb09da0594298450f8baa14c2024c04902fd1066114894281f702f407d426f895e1fb4137841889db087405e8b5a89bb0e2446344d989521ba405544d3890e1eda17dc35f05f5131e31b85fe82cb113c26e810d01f218bc078845b01ae08c40d7816487af1094033436b97020dac5bb422d845a217218fc49101ba0c7a05ec22901790dd634884b50a1d08de263853082bb10f495140bd844e08dc10e83d706ea2524012823707ae0dd4269867b251603d432886930d2a234446988ab1226057449e875d0179134e6038c9b09b2323a1bac691004a1a4c1ba84d30cf60094010821d1676233c5b644d3804a0084348821d0d260dd43208b6887af08dc27680250d26260c1eb87f112b90f5e01283d704222e0433d8211119e2eda1ebc21117650efe43e855919210d5e1a68854858b1fc4877853083072d3c66140ab890e12a40eb87f125624d0c8348ca3030614e48d880ab0fce11b41fe92f080431a4425a860f23824a2c0ec84890042060c1a68714846f08441628237066209c41ab8aab15e6031c57c80250aca20b21abc3310bf2122c10880dd03ce12ec5cf4237858a0844012833109220d5c4168adb155612d434880c7046e2be438d8af286af00943af4331843a2d52162c0250d260b141988815066222d424284a9043a19441c689590996106c4c18abf238206445b3867b0d2a23444358b3f0e9616645954331890a12a4108833103ae0d5c37e86912516470430781b502c2248c08d43579fbe19d44ef835686630874550821d0ca20e3499c8b670cf61a5446989130fbe4cec5a242c584220b14417838d116a075c2fc898915660b843d142c584221944012890d1fbe0b14586867b09a61a52162cfdf090a12a4012838d077e03743ea89df17060b148e084bb08122c742c483310d5224aa162c9df0ca22ecc1628917116e2e441eb8bae858b277c3ea838d05d22edc32882c4921b08745508485095208743288025071a132c4c1928b238203d408681af081216243ae8b670cf61a5446888ab127a254a18fd1c12516257c04781e68607127418f40db8606036a47cc0250d26205242ac7f905a91f7e10e8b6c8a63009494b4097848e025a128c11124e9025e24582a705c212bc1d081d90a6209441278109035e0b5447c9274800f025c00383a712451f561c68c368f4706bc8e0475f8d26277c31243d78f062432177c44d10d60bba0e5c3a1087e091c1eb875f039519f62a4811908e519de420818c863f10a418f460183321e743004675894e03740bc8b830c76183c85e90e28c832d7c26c8b368b331e7410f415d99264aac602402582ba089c58180250422057412c8ba68b0f08741138a9a82bb057434985ae82fb1cdc0be856082bb05743478223004913be0b392ba897f110c3ef415d82ba1bf21e2c22715650b965c08743176d0576114821102ba2e7a0bec2e506a5043e0c0817d021e044c01343bb88760f221abc58717222edc26d8bae842f0e1c1dd415d930625b40128983042205745d68b8109b22eda0aecf71090e075c1c382df01ba0244491821712e20d5c5c1815d0492044c2a643bf870e20bc2cc83bb85be25c217bc48716e245bc118409181ba0efa012c0250122089c58140918c82024434682f726ae02d42ea81df004a25fc63c8c6309b632c217bc02501f708445d340cf9ca62222048c025043a2d6a01cc21d04222c62012c641012200944b682271622024401c8227159a1364583402592f21a4c890837301ea12a434690e303224d5c0ec8039043a089c54a8a8f093a10b406784890fe24ce401287e906ba1d741a68797230e11b442a839b20c1033e01c8a8f1546136454e40918c820bdc0ec935706e602e434684a90c1e245487181a30222033c24380b5046202445c181670baa0f142c38c251986)) (q (ReplayFast.packedGroup 6 0x141610e85048a2b252c0b9817716a1144693890a100ef01dc0a84023804a08742888b6d00462d82288c21d01f61a64282c22916a913f61088229174113de9a280fa89cb1dfc5154283805e0a0a1f9c68107e5138e21b884a89bb12442c444d58cb215aa268c6592291125e1c68970842f196c35040918122085a170c48705c110d62c0865483b7076c44643ff88e21f6a1dcc5430a09033e3c080ce87371e0c66143658e86327a198c43507710a06393828083c70cc45c3416d8ade306a05ed3170e8d02be1ff8b3e807302bc01c80fb13e60eb405e86eb0d2205b201cc0fb075a02f40578693157e00e2098cabf004902be1d680bd015e2afc1d680bd015e120c348928b238204c408b88b906ca05b40f1839b03ce20bc2ad40af8dfa125c4c192b9015d130e4818aba897f067c5954497875a12a43f886e9017a328c891432b92ce2e9a05fc96b017e2df2141c05b05060cac1304477805e090a215c7670f4a19fa1f4c199032e2e5a1e3c75109c613443a843c580862812144c643051224fc7dd43c3849a152a1cdc6910962076481581312382045c1a082a710350e4e348872a871f120c25f407b80f6014a05ec025017a087410880fb078a4ae458f40bd8452084434986eb007202f45cc438b890625021bac911123221dc428839b0a2a0c02070c0e106350cc65cf8361170104a63d98964807313045054025804a08a40948c2d0662012401c43318982087459f426d890a1372094c025185a04a4012837512f104a60128229187900e605e8c38804b0094094803884071ad444b4129804a04a413692b904050c2634884b50cd610ac1fd42d797f6318c9558c7085a318d41674129804a2b8c168802502510b4634884b5004a00e435f826d804a08a462c42218efe2d02101c21d168904a61108b4481a30b5c1688ed68157129c61b40538a3e4a3416a4025896a08a41c58053091600940558959071a20bc06884ca81b71a4425a91df071e0b52068d1c1096a1a4430781b502c642f44af81d90d26012494b866b0c9610ac4b18579164d02ae029802509161a4c09487f701f641443c58624804b4a2c0868691096a076401280db09da0e3418480ab0af21e1a055c6930b4a18aa029c4b500a6034424189590156085441740aba516043425a86910c1e47044af80ab097614cc3df40d180a60cc4063928b021a12d4348860f0405014e945810d096a1a4430791c103b200940d184ed01a209b424183930cd61e1c2dd818509fa0fa42fa83c70786014c0a184ca8727009434884e5096a25641c980b5251603d410e8b6d16761d2c5b18b2b05ba11fc24e835f04be1d6c176426d816a0cc206dc693004a036c136442b8c8a11da1d2c79d0856087c3e887b887170e941c544778cd613dc2fa43a586ea22e21c7c6f124090dd62418691096a076494583652382183c1ba88ef0bb606d21c5c691096a07644f9928b2382183c1ba848d031e23bc4fa8025036904a625a81d901e6473c094870b05c60e921b2c02505c319cc93e852b03d90b1e213838e851b125c14642af86ca2caa136c7f70ae5080e0bf81e30d2212d430791c112be14cc945848d04e226a4055850681b74144070874f0716080c3c4848f09aa1a4425a8393055e112406d82d48407038410a892e81b703843a79051091e076413680db049e0b1c49282e10e1a080a1ffc36116750ff61b08c24872712d4391853d0a8a1ea40d588db087e03fa101c20301ee186c2e18110871f1e7449b434d8f2a0bee023804102a102ae0ec81bd015611b2146c1d9096a03cc8e7928b051a4702173c39d093a242c95242a58f021ed447f89011162244c3fe429989424032129c487126509166368245071e0e1c12992b9071a00846108cc9126a313c5f48b6b08ee19843c08889122e24644338851264e078417d4291a3621aa48324245993a31b41228021199109163208abf0c82094c1ae842f048a313c24d89870bfa32fa12ac2551c5a3dac1488f4a851f39340e38ef884a70854129428d869a0e4a12ac255050a0a7471c42559f2e0a0c73042538c820e3c5f4814f0c820e341c7825306720b9c0108757100e0e1c59e87090a220ce401088070eae24d47ad8e29038a3c5a129c2e7004219041c688070eae0e3c1c38be90532095412986a9001609dc328828d051e0a9471b428d9f2a0a3472f429987fa0ffc14c829b1cbd0ffe726829d1fb10ff67ad8f69054a38a2173c0210c820e344038757071e0e1c264893505ce0ce40a784a91c52164435686a90d561da43f3932d0f5610240e08f1685cf0084320838d070e0e3c2648be90986201c3ab814f000212a42af83ff1336095412986a90d5600343b482e707fa1f9a1ffd24d07fe1f9c39c91468abf00042af89511cd2095412986ad0d56003400789768c83190464e46519fb239341488f8485fb0b7417e4125801a0492320c20f1769036e13680db11a913660ad911c86130364184413f827e4a2a0c3c00b030d00860108363193a086c5b58f7100410fbe400886d07dd00863208c9d09b22dac0108205176902e68c682bd02a100860ec8abf00424a2c9ab80b8889b1134408464da62e1932087c10f013919061078bb5018e091610d8b6a833f1e74215819f048a41dc10f46379d9e087a196c32d1ef1175e25790c125fe256c3f645878eae3cea2b5c5b70bad) (q (ReplayFast.packedGroup 6 0x8c4479844503d2059c02780410abe28ec37882150bf10b0633387ef0a1d0a460fc844d11fd0a3e5a78c1c84b3059c268411983b20d041d18118846b1fc40df41ff894e11a42ba830b05221aac3328689095207640ab85130ef60ee42c641a789c2385c22940bd85ca2e9a055cb3b0b3a2d6a014c0ab034e00a4253868f21c6068c2ea860f06e618fc1709357046a121c0eb853f0eae07fc12c80b5022208c4011803903ce01342d580bd0a420ddc2a087911ede3ef480a8e670f623e6a0ffc1a7046a04c2055c1a7046a02ac09841fb9ca61f12055c0ab094e00a49ab80b5088e1f52055c1fb090e129c014868f21c618f40f385d50c7e0b849ab8389015607fc58e854905760ddc16941fb890e129c014868f21c618f40f381a30c1e0dcc01c81110a9a15542f841a7805208d417081270b5d04563bf837c8073010401f8b828053129c08a81a70052470419f87768053069c2538487051e0b7c01480e305da07ec3e5811900710a3e0d384a7090e0a3c014c1ed005218ec307428f8816011c147817b05810a3e147840b834e045493e85d30ce6156a147c0470d6245d48e041a7a382069c945422b851e07340e48e0e834f069c11582350c49100673381cd1fb9045611a811502ca189208ad28b080219d408a80d7019a04442cc82ec8803129c24381e703da18ec39590e3021a257c009402983ce07b485e802885db129c24381d72112129c243863b108249f216bc4390091091601087f6842f15e4305419b891e1f5c3bc819b0102324464a8c8b193216dc34080c3116218043518c748187195c4599043042e030a0d7c835053218e461e419b891e1f5c3bc87d90e7e1884084c5ad0216324464a8c8b190a195c27490c3114a22dc39785d901872d540b3826a804b10040d78b9103b20094638866701863164182884702ae2c6c096861d0c1602c427985790ac1030e0d78b91004a31c4063821b168900960cd8c6b080206bc5c8868b02122d1411a8c5908ea10e40128c690cb20b1c3bf82ed18aa245c2568721116e47043078491208606845fd8167234a08c427c8c6301862b8a012c4010d3e10040d78b9102122d148e0823518b210e40cd8c6b239e1464311840b18ca009462f410983be1f0c200821b18b20424634879103161dfc0ba87f31e29042632181af1722042432084010c861f0c45e88b1122623fc16b86450f7219445e987190489194620083891da1191624281af1722129c20d843b09960e245e9464388021e5c4e246418802169c10c8ae2848b188c62f419b8802066c2e382450f8619045a2818b02ea1e443bf8f148c8306bc5c893570b8e09143e18401046a1e4447984450efe3f8a122c1af172210043f98c5908ea10e41228c6905da2474407821b168a4a2c30d8bfb044a19b457188311859091630e8400835f06bc1028b448047008c12240218046008231ac02312691506011873c8a7f008c4034515804641fa26ec02320f911ce0118a7887e7008c66243a980462e3a1bec02318450c860118b428623008c65d4265804632d2125c023197d09260118caa835f008c636820f018231620cdc61d18d104260118c6d0c3a31ac4238623032231941f98c5e8207002c00b83210a8101e608b81ae800f001c473837d0c821244242847300f20454075d10d043608145cf4079a2b2441a003c0070956124416f81d7075203741be88e708e6066c26e915304961b9436d8102800f11cc0a082e908e6239c003848509160c54188837d04ce03ac16982cf00f2106c38b821b16da2d143c08b5b0cba394c29f407996aa01e48ab8047009603ac22f873704ce08cc1f186890eca066c08482490cc6210a124c51511c21e4431a8eed1e1a384c7738f130da21bfc13242338e3a16b2075c0a9027a235a003c37d11ce11cc13382df01d6044c00340eb815203ac471915711ae08cc12491ef0db60b4a320c2df11ee415231ac18b11c21e4477f42638d16472c13183288c371d4c8e045fd8966213a2fcc9270e4d17ce0118be88b870d745f982f305ea3a0a2a7c54f0b5909ae334826a8b23008c5b5458996c60b1c3a540658046124c01086390926199c3f787d90fae1d249aa8065236206e2109c8e115ca084c2c0c581171a1dfc5c945818f0224e2076c0ad01d915ae2b58be70f022f422b5c77f0f062f522afcc3f184e30bc2688c42837f008c0df44f789ee1d122a5c023184115160118cc881870dbc3a180c305fe4aaa03cc7f700f114160118bb489ef44a426a4401804631b2114d27321c611641e942278cd21a2c8d286a703d5087681285ac8423008c640413180462c3a07dc023189d01e601181bf15e901260118c9c807301e45dd40258a163f5a011c0fb0072087425a8049004a100455f8023251604642fc89f281f7012407d8131045201240118211171103ee11480490046089c56d4049809203ec27b8023018e1baa27ec15f031903ee07d80230d2620343cb852f043b08441148023173d03ee113821d045203ec1d680230d2613f45ab8af9238210dc2fe879111c21fdc8e7840b1fc5135e1078bb680931414011c04901f6008c95c8abf1305012637e8049043a089c550928b0ce6135c8e040238a8a152c02492b90045152e02485452572260a2a2c2270dfa1a4402484a9043a1afc5504533a31a17cc0f4452b894e1ffa28fc7370c95) (ReplayFast.packedGroup 6 0x1a344ac80fd087a1ea45e485d681fb008425489590be610ec346859104e2092c098877f012619743de8473090607540f8874b093e065409084c902f60244215853f0a961d5c3e2847f0986244448c891d0f2e1e6c3cc88350cfe1d7418885590d0a21f40fa85b50b7203d408080fd033a483c5ff419d893e07540f8835105b621fc0ce83eb07563c6c7cd8f8b233245820bdc4a912b217cc010848301f609d412f81af01ba2e0c0bd83d1079a3c7415d859504a906be29f854b0eae0d7c7be41218be612a4010930f0faa03ec13a853f0eae2532061c20d00f2083c1028093018604840cfc59104e22652090c7f30d0607545aa804904e216fc64a8c090b6e195c09087bd25560efc488412180921fbc64f40c3832e083403c820f040a024c0f481e3033e04c40e58c9f16aa12540908779192206bc06141cb826207a40f184830716303c3db874b0182072a0f4c2710b22042c5aa41e3849632540608b62833f024c32e87bd0d06083c10281d5033e2d54024826b02ce32442ac877f177d067e1068079040a120c1c58c0f0f6e1d2c0e580c10be6067c07d41cb897e2cfa0a3c1470d9616b2049c093191609940608b5b0432042c03c416d8daa4102049c093020f089403c40938436049c25b826516b616fc60a809d087232cc310861d1962041c049891d101e19b40f4816c820f09942df86690d1232dc26e89dd0a72041c3f2416d841e2e9a0b2c68908c60b7c1718921109d04f6093809c821f083c066c0cd021e086c58f410f824e086c09f40cd824e077c04ec13f013a02de1078504813b04fc2fb84b700f202743a581b307d210943ce820f163e02dc1388025088a3c9c1bc85ed176e100c3c08f24816f17dc170409d827e01e40b285bf095e1b0c04e808d01ce02dc1078b81176e02f45d3865d2556246445385711759027625786c308721234012816d041e1234012845d08de12bc36185bf096e2e045db8781019a059c52c91a5065602f405b891712320bfc433880910a20d740f1836b04b61eec04e826706021c5c09e923e819b123401284af0d862edc3c0845d0d1216fc33481d7096e043c52c91a50eae0cac05e80cd07fe3c341ae81e306d6107c2ef92e702ff4d842b0410f891a009425786c3176e1e0422e85bf096e169c19583ff03c6043c1b5416d841e2ebc38d8bb682cb083c58f4149804a05dc5b1413f8bee01e40a48217029204fc2fb816d19862db40b281ca82db10e40a48831027e07fc0bf85bf02ca169c625816d196105fe8e08191251603d434581d916c62d840bf86630d02089c32585b50bfe4d4c2ac85a716b5089e5b086812382064494580f50aae4d4c302879705aa169c39b41ff829247040c8928b01ea12d423a84390d1620c409f85f70e961e740e58589167e2d840bf86630d0218141fd88c1118a155c405880f10ea168488c832707ad072e8e0895f09764a2c08684b50d1619a452c856482ff2d845b1850b0c462d620a4c13f0bee12dc2c8824b00420b5c3fb827102ca1514012874b088a1e040a4413f896e04fc01082d70fee15148e78797126d04fe2fb8831027e085c0e5817f004a10bc0ff42178b520b0a0e5cb3f093610e45b686590efe024c38d8993122e009405782af116e122c0e541ff895a255c0d085c70bee1a2c418864d0b8a472c088844f03b219a42df80c702fe08c42d3864b004a1e448d287570e6e1e0c027804105aa102438d84011d363f342b48cb6827f17dc3a582c70d1620c42e381d9096a4a2c8e0860f058204344af8b6d18a20ca433485bf058a0ff48d280250f2204fc0bb87831de904c6010854480f301e458883a3156604c43f78359154207fc2fb8305066d07fe586813100f22c4433383a3156607640ff8af7108e1b2c3fa9337042e16b20ffc3a3156601e4588821b018e2a820a4c79d1fca1dd47f1407983fe2bdc1d18ab32516470403c8aeb02920df4581865d032207fc57b83a31566076409884db11122c24488866310d646244658b0d0f2e16ec2988bec829307fc57b807915d6109c1d18ab3238206440a480250f02089c586879d054a18b43e44227826201e45758149004a136c1b9414987462acc0ff91c1251601cc0c7910680f307fc57b80790f020df203cc3a3156647049ab8b0d03fe2bdc21c81a1251601cc25a81310d1607642238aa10cd2207c3a98025159a1c6c584807915b208b424d856f02922c0c39f84f908d22a24113407987462acc94591c102621d4c566807300f2045c583862f016e0394581855913dd111e0ff833784362bda0ffc1310fe60cdc0128781086e0e8c5598029154205cc33081ff20e62baa0ffc337004a1e041d18ab300522a840b984a70262211c3e189c50812028c26788cd090a2b3432781ff16050cde1d1833715650e8e098820f07462bda205c7f321d10e8e060820515410df61be8024866f04c44e287970d121fcc870875d0906211c0ab8817032221bc1c588eb01ea2b641ae8aeb157a097c19b896e86fb04c410d820f15422acc1bbc48d01ce09ac94583f523810dce30e8b08867f051494542eda3821fbc8e7861505874a2c25a88310d16076433382c30fde462c2d3830b0c4e1cdc398872485cb15d443189c4828f129c0ab8147162d0b862d4862683d307643458831096a4d5c16084652516043427691c10346179c3078669016a))))) (q (q (q (ReplayFast.packedGroup 6 0x16440b98019042210841ce87f110d21512024c023005216440e980190422014421081bf239e01e43cb8131016e2afc3de82e701f5008e01180fb03f201e455f81ae804702d400c82110092014421081f900f2086c01140b58092006410880510a961084336888310a622140248019042201442a58361041e141425a869108e21264210839d075a02d41549186816b0c8c232875d01e611143fb8021072a364408340518032084401281f900f204c40288049084a086c10785910a0a130405a8093157e0c7c07d856f0a95014600c8211004a07e403c80510a0a129c4ac85f3085202dc55f80fb018a08f48e7830b0a9603743fc40c58032084401281f900f2014428284a712b217cc55f80fb04be1274945810d01ea1a4430780c5085204c401485910cc212040e9831103b202dc24187bd08e6132407c811104160fe41f982db03ea1e74340824b043e0fbc5d183a510da21c4439839f0ef21df438c88a31226215c461882b06122784199833d0c0a024c3a082a30df2163c0e7888b03c205c4923856c82230314264802503f201e40288505067e03e400c8211004a07e403c80510a0a129c4ac85f3157e03ec12f84650052164408881c703c238c46f6835f01b2152a088c0190422097c7758e0506be0a542a5824f1db903e600c802503f201e40288505157e119406284a712b217cc2418131079a0f441e084bb078a06142f2877f0495031600c8211004a07e403c80510a0a129c4ac85f3085200a42c881d3090604c4010930f0396132c07d82730286127412f8e33018a02242d2824881bb12a4346932d0fd21d743cb8637119102de00c8211032206540cc85050a560fca011c5910262006410880dd13be12440f382590495006600c81f900f1006600c8021016e128c07c81cb040614140ec80230742120c2ed91c125161a440d0830d02221934355873b07b6107c3c64023840614149ab8019016e008c2c884a30396152c09880250f0205cc32780930b4a18a2101c023040a164207ec0b1060d008e00c80b70946121c61b84cf01fa008a05bc049016e01249ab810f07e507e610c822522da1644014804880a3081402892b90b21067e11a8078820f36341964039886e009200cc41b020e012421e8441004a17cc00c80290b2200e410c8078807300a42c8817308f204c43c0904f2382245c0c8882910ce20240e787bb053a0ef200cc107009211042f9843d004a12bc20d850522da01e400c8131004603ec23d8781094208142c892b92106145432e81f91112125c06e817913be244448b82db08ce2e0c31d824b10a6219c4048167250a1c6c27183bd0f2e0fcc11c8297007209ba083c107016e470401084b7081214ba07ec1df00521304282819f01f907e62f9854b0c6a0d7c17e41f58efe1e74478849d03f20bbc47f41dd85b2486c16741ada13a427a0d2c78316c900b60e08e0e80330e1c07c84a5162e20c40168bc901821fcc3d48ed110de06b4051845d0b4e101c204875706a200645bb8265040a3cec0cb8b2880333b443f981450031044e3c0839a81f30e1c07c80a301f200b423e8387034a2f2420385f300320af490083c681f300b43d48abf026200845e483870fba080c20384c507ee0d540fa81130b224ae407c853f004a0fcc0ee824a84070e1c2528abf186e07d42c841ad88822dca0d2c441070e237496380a2805b2714010802d0a8900e62438021080a06940d6823105ee079c3c8854122ea00e42f2401f8cce008200cc2890672007c352827f003100b655f802d03eb0814282402d938a00b2048c203234100b601687c30882106c5e48591004a024495c82530f0211ec31a854b0a7e1d5c04987c71ede197448c87910f9a21445b8845525d100b61c384ab186e028c01687f30b2100b61c3930f0912028c01687f30a8900b613a8387005a4c3c22e845701ea12ac22d841303220bac23780a321aa0e0c5e487f30a0a1e048278911122e20d443381f508a20a4a0fac1f50cf2434a149c5f30c6a0cc213acbc9004900b61c3802d014508ee2e187c0805b0e1c2558c3717924c3c22d84850822104c133834f01721fcc1a685f3157e00b413a823b08663b840b9859084eb0ea4102832084cb024c5e2874317d5096e12d82651ea60a847b4426585360a4c7dc425b9f4e3f6414b8f5a84ab1bec924422783763bea10bc1c703823b6a0ffce150376386a0a4c02502e605220fbc593259907a611288e083c71a6c305401f803e3e020eace9303c23bc20e5c19d20b503fe84880ff0fd906760ce838d042a06be05b8048833b0e342df821501d5066e21c88de82f717ac26c4121889226242254109822249ca062c481012619743de853f0a96278416e80c5123613bc1ba410196aa04f45b340c38c3a3252028c1f1040a083c106807901860404084859107e60124010813104e2134c1c58c0f049603ec3a585f304be065421481210efe12a4996868d110205ec0ce89d103ee053c02883cf0a7e266a084c101041a01e410782050126042c2d48b5504e219a42df8c951812066c1b28c9f0efe04220cec4a911021fa430a8f1c8243028c1c687570a7e3c8a080c0c3041e0814049810116aa012464c827104d632540b387ef041e083403c8049040a2d542df8c09193e4aac48b88b7009218842728c848203030c1068079040a1fcc07ec3f30952) (ReplayFast.packedGroup 6 0x50c30e8109992a083c5d740bb82121c740a180190ac61a7c21182cd0dbe1b6c38e827300321b6c36e92910dc21a243f587e501760de430e8182829f06e42fe8422829b3d940df8e2c8213006438e8143039e158c16486e10d561aa40a690a90a2e4c2400a861d0ac2053c084869f1aee2eaa0a7c69f1b422eaa084c00b0032005c0848baf04fa006409382f30da6306c41e85bf10be2d8c104837a829b158c36d80010e3a006435586a92152145c00a8561175504f60878e231c7e04f4723409585e6025209ec4b905e60ecc04a802507b22562060c7ef252100e601c80c1027a326201cc0c103ce19a40bc8abf06ee326460f8039198e31342b785a7012504f61078bb2821f043c09e81ff1932083c09e810f042a2eca080c21b020104f600c814d027a46a40fd413d842a07fc0758019027a169c049869f029a053c30e8621033a209483487570f220144102932b1ce22f1c0e99010840b0ec4200413d887604f20fdc21502cb07fc0754147a0d21d5a09ec437004a10e408781ff193210b421c81ff18ea04f425783a1070a10e420d87a90a7a104497f825d028e05920b3c669058905960ff819d1811051e0c8843903fe1d7410a835d173e30f425082dd066a216441b826a827b10e420d810f03fe05940a383bb17b612ac1d087a9069214f2087c10f0bee07fc080820502ce043c10d81ff0bee0402087c01903ce043c09e820f032e00640ff8c9f0e36325431185a703fe327c3c0843704b2024c3e3865d122207ec41a81a717ba0e1461e826b85323242087c10f004904f60ef813d02cf07fc10a8b9e821f00640f38215003209c41428baf04d6059c087821503fe06745bd84f7193d0a16142801904d6059c13881ff041e0a2464f82910efe135432c8596852307fc64a428983ce0062142c019098208540ce828503ce02f2142c0190982083c0f3825884eb498c65087ec834b06945a342739cd6400c0df8ff28047008c325426f8d5613ec2b04263809e12ea12cc1ff033a095612a8c08805b00b40e381bb1c3100b60168ed884ab0d940494253887a120c1d08a970e4e1ca415984bc849f259430c84bc82530574094407b83623eca029c07b0d5e014a125cfb11f6e06fc72242498d3e15ca079c6890cca076425a85a701e6473c385855d0c961dcc30488ef236217142ee85130b19091e16f84ab117e19da11ec5770bdd08e68bf8078805711648ff401b803208dc0158225043208345aa801b173e0dc45bb4235815a08d2015c12706d200aa11bc23706e20db46044237978a0dbc5ee42358af61582118c5a30031088e3108018843f3d5c10bc69f0031022621d8727034e0224725421189060092105c38b0049080e389826483ff042c00c417582ea13520fcc6bb061907d68e080f3239e4a2c0cc851e83cf000c3d0823683c31a2400c402b97ba00ac03c408b8a42022a066c52d0199074e29480cc8107020c06641cf89d603320e5c527019906fe29280cc8363148c06641af8a1a03320d3c719019902d621e80b4833f085c0ff41818302098a081c491020504c622181308337018412a40e1833a03820ccc6170e99061e0ce831c82fb02c40be4185802e061a007c00f113105ce12b879482cb0e440ce8396812b009404a8c08824b1f643c987d28243187c3254087810e0332015c371005503ee0eb81d9224900ae1b38c3c8007008400183630b7e03aa001c33f0005007e036856723a606c2001c121005600842d3801f033a124c34f86970fb21f5c39f874900060194325841f21e644ec2e2815f01f5048601580210b4e16fc00f819d09261a1c34f861d0fb21f5c39f87490006076c03281e301f61f840c480d902420c5c23189568057008400f849300564292090c19d009a049417d402b8042169c00f819d09261a7c34b87d90e7e1d2400180650056192a032c57f0ac202c40a8402b80421a7c0b2801f09261f640ce873f00060d8c2d485df0ee2019401583cf0c4e04843048b7f1385027e20f90f32275003e0078017013d04960ce80d9216a04920b8cb9f032e32620aec50b0199055e17882f51ec5051e21d819a81130224066414389d20332094c6050c66180a066c0cd190a0924085814315fa03144168847032227143cb87f30aea1d740ab80f502522d6410c8afb0b3e244457f904f15ba120c1c5881705c9050e1248afd094e1a3c32f8b32827f169c00c408181020062098c389048e1332096c7f3003104a60668c850233030400c41138c3a0062088c39700360e62066c0cd096e04444168afd11ca077c112813e8223033457e928b003212dc472861b20a60ddc21c80c70bce17dc9ab861d088a1e4435b8fd51f520e541cc8347064609f44268f86819b2bf494580190d16088c10d8b5906ee031c30d8c5f195a31040668c0d26ae18741b08c77083a3292066c1f1019a32a2083c6090c4d03ee27081c3034d03e608c8341054e257a06ec42d0efe0a443da40c583b2211c182812d03c615e40a340b7850a090417c883d11da1b2205ac3a1094604a2059c48302b901ce33491a503d6164c035820080a3044c0124049a38201cc9454023816611b200cc02300321514098819e8033014400c821100921414011842109b6092c0fc820500f2164495c84870cde07ac049816706ad012601180b5037e012403c823d0a9502d602880230052)) (q (ReplayFast.packedGroup 6 0xd44287408d80421c741bc8381084603bc041c2571dad016e01d871d024e16c40a785ad1782056412e80730dba158c01086e10dbe1aa4363827d124e02ec1bc83e30702108c191834b00b6397437086df0e3a1b1c13e8193108a22ec31385c71c5e023472b405b810604bc02d8261108a42b406081bf1d8e1d8475a40c19d6e3b2c1d982828177049c2d885ad1782056412e90e90492185447983d90fd62a3403f818f21bd00ee38e81270b62053c2d686651782056403986db0dba4a4401d80210d5602ec066861d0492182406782cb21be075c812864b072a08d44be834b018237ec0958dee819f049c6c78fa90426437c085864a819b1c7409385b104ba00ec0a78bc10176056401086a906f20e0421180cd111e3eaa066c92706963944060c12f037e3b0205dc0210dbe3f3a046c03d09e901ce01085750676108a01dc25d00420d7401380a30e3a049c2d886db0dba009c94880210dc20d74167803b00d6282408e8865078601560fb8073051900ee945917e8067049c2d892910b5a1994035802f14121b0490883c3103a189c028935711e63f8a017d15321461632013c71d13090086010803b026600ec0108027064a00ba013c0270e3a4c2436d8033056e0b3471b81c11e3500be13e871d0dba1b6c37082cd004e00bc019930902f21b1c02a808d03823cda046c02f04fa1b1c38e86dd0db61b84166802700664c240bc802100760154018808d09ea222c09181b70dfe033a046c71d0db6009c017803316164c24354909f00021aac2e385d1011a3b6444f88610c560f2c5d5823501cd023601785d10b8e09f4363871d0dba1b6c37082cd004e00cc98481790d52427c02a86df018202ec772815903ce227c4308085087e0f2c1f68ad1011a30c2060c8390246004406740bb80621b1c37b40559c523864733803d02b202140088845117642b437b84f48067008401d8133005e009c97682b70e3a09f48cd8055006202ec5f7883f112200cc35481fb03fa070434f819d1e3e03042118f3c81770154013919b004200ec09992ed056e1b8438e827d00321a7c0ce92731e9a03042118f7480ab0b34370814d0e2e009c284871d019a2284483919b004200bc166841b04fa2fbc41c812300321a7c05d8e1b00221ee201dc03b004e4bb436d80552336070475740cf82b2021202ac03b004e4bb415b80552336070475640c180b6033a02ac03b00b61c74060802725da008436f86db0dba1aa413e8b0b213e4c2430681e700aa07f4067c32710b6083c5c34055804e1c7498486a9213e00ec01792ed00421b8436f86db0dba05640f384231d723ac476982f30ce100ee017802725da008415b82cd0dc21b7c36d86dd0e3a1aa413e8df91bee37f45f788390246427c02a91b303ce00ea060c02725da0084166871d024e4b7c787402f842e0b3436f8e57004204ec017802700420adc37086df0db61b7438e8f8d1ec20bcc4118ff52152079c211402f8dbe1b6c7f94027842e009c16686df1cae3fac36d86df004e00bc7f940699072048c104402f804e1b8436f8f610dbe0084013806904fa00bc36988390246064c4a2832308463fd2034c2b7042e3e32013c2b70e3a009c0df806900321a7c7c940698e3a009c0df80210dc2033c03480190d3e3d9c0c1900480d3033c0bc802700621c740df80210dc21b6c36e86c704fa108c1918217018203842fe805b0d521ab40348839024609841f181c10f56185479840e18b6216ac7b3900700d20384179883f022a2cd2067c0190db61c7416686df019d01a67b38bef2005009e16686e1004e3894010827d0db639645f7883f112200f4019869f1cb900ce38e86c70065009e01082b7059a1b8436d871d0d8e09f401380691c3a38dc01e8bef107e224401980bb859a0adc34f8e3a806718ac2e385b1017613d2013c88b107200cc01082cd0dc21b6c38e86ab0d8e09f40bc8215007a2fbc12192e309ea0eb46f985c7113e062c47e8047046a189c3158669004e1a5c3b14215859a053600c869f1c5d01a613e86e1059a00840348123032646cc19184231c5600ee01e8021059a1b6c38e86c704fa108c7328bef107e22440bc84f50b8e18ac34f8e6e8067008415b82cd0dc21b6c36e871d04fa085401d8033029a396c71c8e670da6450c41c8123032646cc19184231cd908567058e051c06383c034803d0da620e4091819323660c8c2118e10806700cc2e88021059a1b8436d871d1c4a39641db82f3042a2082019c5d10076008415b82cd0dc21b1c13e817909ea222c4498123068a00cc70e8069032646cc19184231c5508562b180bb0b5908260c98323084507ee306851680431b7c36d86dd0e3a1aa40fd8b0b213e056430681e70846082434f85b100424a1a104c71d0dba1b6c36f81fb0d52427c0f3842302b2270c58540c1a52203042d841e796161834303815925da0adc164819d005616c42d581e709661fa43fb8443257218ac0c28c2883f70b2416686df0e3a006434f824a83cf008437985b2839f07cc05e419d8d3e05642fe418385e62d4a0bcc0bb0ac608ca085c235235103060608020819f1a7c13940bb8032042c00c841b0db61b7438b80bb087e009406084af02f2060c06784d68307327c067c65d019d05e634486ab0d522de415640bb8d521ab405d81790f56006434f85fc82f302ec55f80190e3a) (q (ReplayFast.packedGroup 6 0x1c34031d09f021e01c403b406184be1064181403f801a002c01f862e80bf386c0e18e50800f409400340058e4e0014394405b9fae07340e481c31cba3c1435e8f3080ab1f3c0028726807b3f6c7e781b11fad00ee7db81b11f6100de03e824e8047008c0904035803200d4339803703d604dc07380d50d7100de01a868b08b2183c87180610d16116487180350b4e49e40ad80370076003402d403b891a00a422580350b4e00a401d801b00f100ee01480350b4e00f422c845d0402123434590e30b46183c08f81ad01fe1c9c02f829f079100d600c8377006900de0148110806b00dc55f8035003219a4299868b00524704063928b096a1d5c225810d01fe00ec06b84e707ea172c07b822b01b6080a01dc4b50d16470494580ff021a00a41dd80c70cd21d5c024810f0a66469431782630976024c3c88041040a16a4140856a806f00d400c86690a661a2c014803d00c6031c94584b507321d5c22583bb07a603fc01b81e5047601544df803a80ab00a4049866925160f4c0f2845b018e1d5c02484b500c61a2c0eb811702fa162c32580f100aa1e440cc8411040a07a44ba40378eae0e6401b822b046e298a031c6690d1608a2030c6690d16039427c857b0b96056c0d1869d07f5017e7d18e3d03963e9202dc0e708b21a2c3348981234a076419480fd2069015685f85e3030100f601e806d0dae173c8d2403d8d1649cc871806b08b217c201dc51d04ca3e9a01bc037039a072470340379c7a071c77740358d8a0062019c703004300cc39340098012154c01087030067001438f4021a4020026007800924aa0514010802f00663b340d88ec88067043c92a8037006601b40a580351c1a00ec7528ffb17b23da201dc1b102d23a7c4438f62806f01ec7dc4035a4aa00cc036814b024e0c9401a8ea51ff63f6401b80a70e020a1c25c81c9206e22740528f0703e2054c7b487e122f2402c30a87af010900d692a81b120061a7c09f85aa80673e540d88f90805f085c7f940218012052c0a2810f024e1c3c155802104b6009c0178fad1d8a3a747af86cf05e200d42b188e91fe500be08782ab0e1e008412d92550296049c0d88fb31d3e3d8c0ab8fd315c212e45dc402780321a7c8074021856a4c32004d25502960514004806f0e1e247c007802700423ccc0dd81c31e0e23d47ec402183620082013cf2b03763bf447a81c31f9500860878ec91e5e07cc74f8fb305560c6c7b18157052e2dbc0e182b51fa500260a581450012003e2d480188013009c0878127005e002400781b11d923ecc74f8f911e5e029c37a8020801f043c0938fb91d4a3b347fd93331f2a029c3809037050e09f413f8fd924423da41e680b90206003a017c02f0362018c766402f9d9201847c84009821e049c013802f1f723a947668f951e663c1c01b80a7064a08bc0aa8009104e4ccc082402f83623b247d98e9f1e063e447978169006e029c11781551009009e08781271f5a3b1474e8fe71e563e2c7f680a70e0200860f9828b206d0016002802700f10016002812d000a1a7c1224005805e051401d86a90e3a146c15c888f00421b8436f8b2f000a0b5c7d58fcf00b63f5a002c02f0042223c0a5889b028a00ec354871d0a360ae401386e10dbe1b6c36e86c704fa169c01e803300aa001410f8e971d7e15a417c8034800b016c02f8f4d1d163aec380856905ea00dc002405f87660bcc11f8093183220e42b481af02463a3c0db8e7680b73e247ae8bbd1d85015604985691d4500ce2d3929102963ec47f5803305e60bd474240339832057460f861d00660a3a01ec0931fee15a47468e751d423a545de8e8880771b6c36e801900761a7c80e403b8db6008400c803b0d3e3f8201dc6db005e223c15c80190d3e00ec7cf8fc106460c9c211901880771c7436d86df0dc200bc15c86a90a3609f47cf8ff320063dcc02a8192805f006434f802f0e3a1b6c8d586df04e6009c03c869f005e0acc01080a30e3a1b7436d91ab0dc21b7c1258069007a00ec7288e2f09720ecc04a403d8d3e016c09e40338efe3092017c0210e3a1aa4493810f0b621a7c35480210e3a249c08785b10b5a199437086df0db61b7413e802f07c20234034805f1cae39747288e2f1c7600f43b08839024623640c980a91c3500be010871d0dc21b7c36e827d005e00cc034c0731ce100ce019805f8076016e0e68fce807706fc0e68fd68067395c72e8e511c5e37fc71d803d0ec201a402d402f8d52008438e8927021e16c40ac814e804f1b7c38e803b005e009c019805f056646ac12581331e1d017e71d812f1d7900ce013802f0076223c15c8f8102663af2017c71d024e16c434f871d00421b7c36d86dd005e223c0518032805f1c7405886a907c200ec0178f93037e38ea017c71d024e16c436d86df0b5a199404686a907c21aac159807520d600bc08f868b04f6099c125805f027204ec6fa823503c60fea058c6a90e3a0f8401d86df004e3e3415c82b3049604ec72b403b8e3a049c2d8869f007502a6191835a811b02c4054858c80e73fdc0df900680b739447378e711cae38bc0cd8055807a2f2a01dc71d024e16c436d86dd04ba16b433280210dc21b7c5e080730076016c447808d0b6216b4332929100d600bc432876b07ba0152046c14f024e01cc01086e10dba4a2c04690e911e6437c20683d903ae) (ReplayFast.packedGroup 6 0x39aa013c04f02be40d4554400f801e035c10b8e6b03a6009a016c0030b59003e017802d0bd20004007402d8002184c00793130059003e03381e10aee003c32586072142145c00b89ec801300247f68e5503963f9a004c00903a606c472c405780ae085c78840578376085c79d40538af2241200fcff9201206fc739401d842e09ca007c07d03c244d2004cffb037e397a001c00300ae04fc007807b00120cfc0b24009827e003c001801d00ae043c0a887370012108c07384fe8013015c09f800f00064c4c0468062800700740078217003e018419f801d00a6003c09f8217003e018400481ff01fa03ac00189dc80c300cc0704053803a04fc03091b100a61d5c10b89dd00c72afc0b24053827e007403091b1157e07fc04f401f80ae003c035401d827e003c00f90af003a01fc0ff810f00c6023c55f805304360cfc036803504ee2cac5088b3e811f04fc00781ff00ae03ac03dd313011901b603d82d305b22e6c8474063801e04fc0058501002a140c13780e6803f01fc00e801f042e07fc02b813f001e018c075808f01ba41a406d900f200606c47f94063801e01fc00e801f042e03840a281e100ce07fc02b810f157e014c93a8981043601b459f80e502d5007e02b800f00c500760ff813f00ae003c08786b300ce078400e801f0a32144430381db015a40d412880ea803f019c354813f00c2007410b86b5024a043c007805703c2036403f80e1028a085c0f0806703fe04fc0498057001e043c00f8627157e014c0638981043602bc59d859d1f81007e0ff813f0126003c08480fd02863fca00ec10f001e04fc02b806703c2036410b80610d6601fc08980ef028a039c2b0801d003e49d402b81ff027e049c07581df011e41a401c80db013a05c479d40e78226078403381ff00ae03cc2f0808d01ce03aa077c057021e003c0898511042e0382056c1e100ce02b206cc6b30d5213fc28185dd015b00340058561140501fe06c8705042e030a02bc1e100ce052c09f800f021e01fc11a80ad00ae1aec35586b3042e03bc28c8159120a145c00b800b022604943c68021028249d40a5813f033e062404780f103823d0479f87ad1e6903c67358dff039e386a077c07f042e08d4359814b01e2003c06c80e181c23ff47f581d31cb9039613d928880ff085c03f80f30c8e03c40a5800f01ca02a430580ef04e5039610b807f01e6050407b80f50fa607fc072928b01fb04fc04f80da81eb191c07a40e58296085c03f80f101ca003c13940f7842e01fc079814b001e03bc01685e10c4d03be0a09275027e07fc075808f2562036a072c21701e6191c0a5800f0a32145c85086b5002e1714183819e81c303bc0d881cb1cad01fe07081ff00fd038609f806101b3003c010407f801e04fc10b80f30c8e03c40a0807f00060c5418980d9112a03dc0fe928901c2039489d8461083e0c1c1ef8013888a004a07bc07f013f023c075407f827e085c07981410eae01fc14480ea80ff191c03f81fd013e1f5a07ac5df20b103c609f800f021e243c95790af009644cc355807d046a07842ee864b03ae117c23580f1076903ce0ff864b03b2075c07540f186322ada077ce63037e3fba073c10100a5039625681a10ca5038e09c807881c301841f08517213e06a493a40dd811e051a06dc0bd041e095206bc707004103560f082748033053c00c40d3a522006201cc0390031033e0798018803f007c00c40c5818a0062066c40b0031032e1728018818f061c00c40c383720062060c5ed003102ee4e2801881730ebc00c40b1908e0062055cb1b003102a65d58018814f032c00c40a581ce006204ac32f0031023e2df8018811b469400c4085a36a006203fc201003101f6331801880f71a2c00c40678d360062032c6690031018639680030dcd015e399806480a700642d4801900a647040d58c9919221a040338c9f0f7a4a2c07a819102ba169c04985590cba015c2cd8c95115e198c83c84c70032057434080f5096a1a2c0ec80930ab2166c45688af10f641e42da81290c961e5c39b87ec80a7006463a8abf187a12748e0819100ce327c029806105aa1e5c06e80c280cf00642d482ec80a700646488c990d02014c945810d01ea47040c88049096a2afc63a8c3d093a1a2c0ec810f00fa0b543cb87f912be023c0da80dd085a058c64a82a50cc6188c03d8025208e057409481670ac223145aa88751746019c3bc83270afa075203ec0190eba4a2c086804923821a2c0ec895f011e06d403e816316aa19a452c817f0b15018600c8abf096a119434581d918ea1d7403f8c9f0c3a0064216928b021a470407b80f50322012455f8c3d093a043c64a84db004a059c5aa82790eb2244438b885310d601845ee824d12e501fe160801880fb47040248c75193206d46488681251603d48e08191096a1e7403d8c9502da05d203dc0190d021a2c3318623208e057409485570f1d01de055821914c501d6325830709f901ce8138018802723cc01e40078032124433481eb000e006400980e31065004e812801280df188c00c4013803216fc08c844b002601bc8ba80190c4616b2037c019023216fc22581d70956124420a840f074e091c2a6806f256e006403f862302b101be00c834b0d3e25f400c40138032124433481ed01a6075c16f84ab06a60d440098737082a091c3f1830680d7)))) (q (q (ReplayFast.packedGroup 6 0x1924002800d015604c40378861000645e4118801d8072006402280bd0eae39fc6f981c51d31003631385eb008600cc0048483003a110c32486270b8e009c01b800c800b00e400484830032088c00283d100d6192400f80311625007e00283d104464c141ea81130032007c3c481dd0012120c00283d10c92088c98281130032002c494861304a6038200fc01901be008407080c90015001611181130012120c0148649003e00140108709097a24a4005401f803e137a014c0090446013400c84430e4e398c00dc1a700622caa00cc009023200ec00480b1018a00a409680bb0c2a006c0098019041600fa00cc0190049006e037802a801300d401e801b096a01bc004804f0bce009a015c4b5009e00ac187802724be105c16a4035807a006c01a8065042e012a01ac231006a189a017c031163d006e017803116a9001e02780d5000d004e009801a8007000c023402b800600aa000c0030001012e0f0804a809f078402a402383c2008a026c087003501260f08968808b02fc00d4043800620b2020c0030c6100fe0018098807b45fc00d403ba1be006a01cc20d003500c610c801a805f089400d40278226001a00ac1e101761e9c066812d094608c400e851700aa23ec003845f0029007e30a800a802317dc0084019825a23aa00bc4b101f1004e884821916c61e140bb83ad0f22062c0968f1480230124018400d83660034005806f032e2eba005c03300060044005800d00260ac400b801900e21b040dd8ef701c639f200cc1bb00f23c1200bc0a10082484429d8017000e044c0c684430075004e01980030022002c0068013008214ec0e1803c802700340e182268023000c0058547008a003489381e1014214d401380d3005e0044027927f215e20b40098057032e02f41c4893a8023002c0228027001a004421880158aee019c0f08969020e192a008c1e1004e10c400c83b8801700e400586a90d6a1bbc006819f002a00fc06b80050e4e1c2400f827d0382017c72e8e3b23f617ec1f6801100d221243b68802802b067c00586a90d6a003438b81c101c2017c38891fb002a39ca005c06700060034010803901c2067c0e08cfd0b5a145c84f81130152005c00588610af640d201fc1c11cc500e6013819e802b1eb4738400d801a3cd401882310065003601882310006357c0f0800d1e6206c40e58f2d1c36449c0228583002a0ee44b4802f00da3cfc06991250dda01842218b22801b00c411885630006357c01f925500e246ac29d92711e7a1b0478f800d008602a47408f1900a602dc79d4031805a357c03781e100ce154470d819f039a3ca40188f19079a013447e80750ac24d1c27980d300a23cfa018c073005a15440cf8e1b0a863cb4037805b1e6a000c14e806311fa00c402c82e907ca3a0483482410b0d00c60168551033e01bc03188fd1c36016c79a829d044601cc01c81c70a6e3cc402e85431e5a00c40018d611aba20e441f9113103222440f7808b0d9a204c2ac8681027604d411281190cae2efc7908e8111c207441f24063805a154470d805b1e6a0a74111807300720734794819f0a6e3cc42a18f2d1ac235741d683d100c63cfc41c883f0f5a444c44881ef0d9a204c2ac86810b9241042e6923c80e700b42a88e1b039a3ca429b8f3100ba150c7968031033e01bc02d8f350006062c31883ad079a3a0478c8135053a018c41d808a80b7000c2a74047808e2ae4074403f9c36067c29b802703a63cb201dc003000e08e401ac2170ae500ae022876a802b075c2c280a5011a123411e84348027189c0038003224a00260f080030bd617740eb89690011001e001803506ba0074313806703c2085c01d801300b601dc133912503ae09c44fc800701c200fc04d8a09002a00ac03983e680ef00d401d8003045a016c10e912480b7004c00e8035095a016c9448217000601da02dc1e1095a438c10b835d0006099c0688409014d004e01d8003002644948e082170006016a009c03b042e189c13880128077078431380030076075c05c8095060e15ec2d6405b939e038201dc01d042e00d41ae80a3088611040338627000602ec042803b00b617d40c2921101c100ee3b78084806b00d401d40799e0206c47854073814a01cc2bd8306806b085c00180e1238601e4041803480f3085c001928b119a01de06785ac8077085c7dd8217007501b60018231014101ae13e808880c71b3c23b4033800a00cc061406195ca0184103858080c306943c08220807300e4416405b8b8216f4313404f82261fea025c1d903e9009e0b7802680930fa463f8195176500d601e805b03863cb40d88f34805f01141f8401d8c4e003e007801b800601e2007c06f000602840898087041a0894007801b006a03041388b751742112c1dd8b89034e1e0472580911c9d006e07d82250432021c8928b25003612d402491c1034e028439380891c82112c0de903e801f000c037812d001e0e4c2d6801d019e2334051401d89520e4c0f0860f21c6076405d812d0006044c2788409037a120c39a83430235003e393820d010e02847548e62801301f40eb92070db2192c02580ec8003133c242875700ee003c017801d00020022013c06703c2009a000c06703c200040e3804f004f4c4c2f585850aee009c325404f9e0e072c781401d801e00748e68217005e071c788402f842e) (ReplayFast.packedGroup 3 0x7640018483087a02cc1d0882f0bb6005c04b81f90a0d001601c8009000602e40174003801204b40048003000a062c00580b1094e01bc089817b000d002e0018005031601bc0018005001a05cc005400d80060014089818a800b0464004400380120464002800d00de00140018043001210f40068861217a02c411880108007001400682310012120c3248005001a000c037886122f200741bf80b501950076002800d00de010400484830c9221848bc801c80070014006806f003e0f5400484830c92001443091790052000c015801d81020072015c00504620032014c009071e0064134826d07120b4200fc0090906)) (q (ReplayFast.packedGroup 2 0x85c70a40078012001408984a7000602e40a4800b000e006c10b89968017002400284a7018a000c3938021088640a406f82be800f013400c82171cc50006003800900de003c22082170012128c2678489000602e400c80150001001e00380050012000c06280b900260092003c009000a4d5c0588393018a) (q (ReplayFast.packedGroup 1 0x1bc06281d9000602e40338231002608440114007801200141c980070c4e2554005802703b20124016400b80120014253804e800f01340018019000e) (ReplayFast.packedGroup 0 0x48005016200042538611000e088c0da816102c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34957 : (runProg 6 (evenMask 217) (s34957,get4 s34957 0) p34957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h56 h60 h64 h76 h80 h103 h104 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s34957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,Z7789,(R u1 Z3 1)⟩,⟨(R Z774 u80 80),Z4362,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1392,(R (R Z5450 u56 56) u120 120),Z1392,Z1392⟩,⟨(R Z2212 u44 44),Z6748,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z991,Z4702,Z991,Z991⟩,⟨(R u29 Z1510 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2393 45),(R Z6931 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z318,Z3859,Z318,Z318⟩,⟨Z1120,Z4869,Z1120,Z1120⟩,⟨Z1760,Z6034,Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R Z7256 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z503,Z4164,Z503,Z503⟩,⟨Z1230,(R (R Z5218 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u104 Z1961 104),Z6426,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u60 Z2959 60),(R Z7577 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R Z7852 u64 64),(R u65 Z30 65)⟩,⟨(R u16 Z792 16),(R (R Z4455 u56 56) u120 120),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u12 Z1416 12),(R (R Z5499 u56 56) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2273 108),Z6795,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R Z192 u76 76),Z3656,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1007,(R (R Z4764 u56 56) u120 120),Z1007,Z1007⟩,⟨(R u29 Z1567 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z7006,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3978,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1147,Z5073,Z1147,Z1147⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7342 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z550,Z4210,Z550,Z550⟩,⟨(R u93 Z1281 93),Z5266,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2003,(R Z6490 u64 64),Z2003,Z2003⟩,⟨(R u127 Z3037 127),(R Z7629 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,(R (R Z4540 u56 56) u120 120),Z906,Z906⟩,⟨Z1444,(R (R Z5547 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u109 Z2319 109),Z6823,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z262,Z3721,Z262,Z262⟩,⟨Z1029,Z4800,Z1029,Z1029⟩,⟨Z1641,Z5845,Z1641,Z1641⟩,⟨(R u113 Z2518 113),Z7119,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4012,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1177,Z5120,Z1177,Z1177⟩,⟨Z1854,Z6214,Z1854,Z1854⟩,⟨Z2742,(R Z7397 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4254,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1336,Z5318,Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z6582,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7681 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z957,Z4615,Z957,Z957⟩,⟨(R u93 Z1489 93),Z5615,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6871,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z289,Z3794,Z289,Z289⟩,⟨(R u93 Z1076 93),Z4831,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5958,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z7204,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1203,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1203,Z1203⟩,⟨(R Z1920 u103 103),(R Z6291 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7530 u64 64),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R u16 Z682 16),Z4316,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1359,(R (R Z5386 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u108 Z2166 108),Z6690,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3246 127),(R Z7726 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R Z7796 u64 64),(R u1 Z18 1)⟩,⟨(R u16 Z780 16),(R Z4392 u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1396,(R (R Z5460 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u108 Z2218 108),Z6753,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨(R u12 Z161 12),Z3620,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z995,(R (R Z4716 u56 56) u120 120),Z995,Z995⟩,⟨(R u93 Z1530 93),Z5719,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6956,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z323,Z3863,Z323,Z323⟩,⟨Z1132,(R (R Z4885 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7280,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4174 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1238,Z5236,Z1238,Z1238⟩,⟨Z1968,Z6442,Z1968,Z1968⟩,⟨Z2990,(R Z7587 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨(R u16 (R u12 Z796 12) 16),Z4494,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u12 Z1421 12),Z5512,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6801,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1017,Z4770,Z1017,Z1017⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5775 u56 56) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2506 113),Z7029,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z354,Z3984,Z354,Z354⟩,⟨Z1158,Z5082,Z1158,Z1158⟩,⟨Z1834,Z6130,Z1834,Z1834⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7352 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z556,Z4220,Z556,Z556⟩,⟨(R u93 Z1293 93),Z5283,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2074 104),Z6514,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3044 127),Z7640,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,Z4556,Z921,Z921⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5560 u103 103),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2326 109),Z6830,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z269,Z3735,Z269,Z269⟩,⟨Z1033,Z4804,Z1033,Z1033⟩,⟨Z1650,(R (R Z5864 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u49 Z2523 49),Z7140,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z391,Z4023,Z391,Z391⟩,⟨Z1181,(R (R Z5134 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u108 Z1858 108),Z6242,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2769,Z7496,Z2769,Z2769⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4265,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1344,Z5329,Z1344,Z1344⟩,⟨Z2144,(R Z6598 u64 64),Z2144,Z2144⟩,⟨(R Z3181 u64 64),Z7691,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3569,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z968,(R Z4643 u103 103),Z968,Z968⟩,⟨(R u93 Z1494 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6876,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z294,Z3810,Z294,Z294⟩,⟨Z1095,Z4840,Z1095,Z1095⟩,⟨Z1723,Z5978,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z7214 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4136,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1209,Z5181,Z1209,Z1209⟩,⟨Z1943,Z6362,Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),Z7552,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4326,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1369,(R (R Z5408 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u108 Z2176 108),(R Z6706 u64 64),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7738,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R Z7841 u64 64),(R u65 Z22 65)⟩,⟨(R u16 (R u12 Z784 12) 16),(R (R Z4408 u56 56) u120 120),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1408,Z5475,Z1408,Z1408⟩,⟨(R u108 Z2223 108),Z6760,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z179,Z3639,Z179,Z179⟩,⟨Z999,Z4754,Z999,Z999⟩,⟨(R u93 Z1534 93),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6971,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨Z1138,(R (R Z4899 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨(R u113 Z2615 113),(R Z7286 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z512,Z4183,Z512,Z512⟩,⟨(R Z1249 u120 120),(R (R Z5243 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1990,Z6451,Z1990,Z1990⟩,⟨(R Z2995 u124 124),Z7600,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4519,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1426 60),Z5523,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z6806,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1021,Z4779,Z1021,Z1021⟩,⟨(R u93 Z1593 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z7064,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z359,Z3992,Z359,Z359⟩,⟨Z1167,Z5092,Z1167,Z1167⟩,⟨(R u108 Z1846 108),Z6154,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2708 113),(R Z7369 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4228,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1321,Z5296,Z1321,Z1321⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),Z6534,(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨(R u60 Z3061 60),(R Z7651 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z4583,Z927,Z927⟩,⟨(R u29 Z1473 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z6838 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z277,Z3758,Z277,Z277⟩,⟨Z1037,Z4814,Z1037,Z1037⟩,⟨(R Z1656 u80 80),Z5899,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2528 49),Z7165,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4034 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1195,Z5141,Z1195,Z1195⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6258,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2781 u120 120),Z7506,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z618,Z4285,Z618,Z618⟩,⟨Z1349,Z5345,Z1349,Z1349⟩,⟨Z2156,Z6666,Z2156,Z2156⟩,⟨Z3196,Z7699,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,Z4667,Z979,Z979⟩,⟨(R u29 Z1501 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R Z6882 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z298,Z3817,Z298,Z298⟩,⟨Z1107,(R Z4851 u103 103),Z1107,Z1107⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z7229,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z470 12),Z4148,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1218,Z5194,Z1218,Z1218⟩,⟨(R Z1948 u40 40),Z6386,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2927 113),Z7559,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z4336,Z724,Z724⟩,⟨Z1382,Z5422,Z1382,Z1382⟩,⟨Z2181,Z6725,Z2181,Z2181⟩,⟨(R u127 Z3294 127),Z7761,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R Z7845 u64 64),(R u65 Z26 65)⟩,⟨(R u16 (R u12 Z788 12) 16),Z4442,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨Z1412,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1412,Z1412⟩,⟨Z2235,Z6774,Z2235,Z2235⟩⟩,⟨⟨(R Z188 u76 76),Z3645,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1003,Z4758,Z1003,Z1003⟩,⟨(R u29 Z1554 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2467 108),Z6987,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z343,Z3877,Z343,Z343⟩,⟨Z1143,Z5064,Z1143,Z1143⟩,⟨(R Z1813 u103 103),Z6094,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 Z2648 60),(R Z7319 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4194,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1253 u120 120),Z5259,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z1998 u40 40),Z6474,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z3003 60),(R Z7622 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4534,Z883,Z883⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5533,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2312 45),Z6815,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z249,Z3712,Z249,Z249⟩,⟨Z1025,Z4788,Z1025,Z1025⟩,⟨(R u16 Z1623 16),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2514 113),Z7091,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4006,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1172,Z5097,Z1172,Z1172⟩,⟨(R u104 Z1850 104),Z6186,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2720 113),Z7390,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z564,(R (R Z4239 u56 56) u120 120),Z564,Z564⟩,⟨Z1329,Z5313,Z1329,Z1329⟩,⟨(R u45 Z2090 45),Z6558,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7673,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z933,Z4604,Z933,Z933⟩,⟨(R u93 Z1484 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6851,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,⟨Z1041,(R (R Z4822 u56 56) u120 120),Z1041,Z1041⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5935,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z7183,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4043,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1199,(R (R Z5153 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u45 Z1873 45),Z6282,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2785,Z7516,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4308,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1355,(R (R Z5359 u56 56) u120 120),Z1355,Z1355⟩,⟨(R Z2160 u44 44),Z6681,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3208 u125 125),Z7718,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,(R (R Z4693 u56 56) u120 120),Z986,Z986⟩,⟨(R u29 Z1506 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6912,Z2382,Z2382⟩⟩,⟨⟨Z309,Z3854,Z309,Z309⟩,⟨Z1114,Z4857,Z1114,Z1114⟩,⟨Z1751,Z6018,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z7243,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z478,(R Z4159 u103 103),Z478,Z478⟩,⟨(R Z1226 u56 56),Z5208,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u104 Z1953 104),Z6402,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2946,Z7567,Z2946,Z2946⟩⟩,⟨⟨Z768,Z4352,Z768,Z768⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨Z2204,Z6735,Z2204,Z2204⟩,⟨Z3317,(R Z7768 u64 64),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R Z7790 u64 64),(R u1 Z4 1)⟩,⟨Z776,Z4384,Z776,Z776⟩,⟨Z1393,Z5455,Z1393,Z1393⟩,⟨(R Z2213 u44 44),Z6750,(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨Z154,Z3614,Z154,Z154⟩,⟨Z992,Z4704,Z992,Z992⟩,⟨(R u93 Z1527 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6948,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,⟨Z1122,(R (R Z4872 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1761,Z6038,Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z7260,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z504,Z4167,Z504,Z504⟩,⟨Z1232,Z5223,Z1232,Z1232⟩,⟨(R u104 Z1962 104),Z6430,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u60 Z2962 60),Z7582,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u16 Z793 16),Z4462,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u60 Z1417 60),Z5501,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2279 108),Z6796,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨(R Z193 u76 76),Z3672,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1008,Z4766,Z1008,Z1008⟩,⟨(R u93 Z1580 93),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),(R Z7008 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3980,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1148,Z5074,Z1148,Z1148⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨(R Z2677 u120 120),Z7348,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z551,Z4211,Z551,Z551⟩,⟨(R u93 Z1286 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2067 104),Z6494,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3038 127),Z7634,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z4546,Z907,Z907⟩,⟨Z1450,Z5549,Z1450,Z1450⟩,⟨(R u109 Z2321 109),Z6826,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z263,Z3722,Z263,Z263⟩,⟨Z1030,Z4801,Z1030,Z1030⟩,⟨Z1643,(R (R Z5848 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u113 Z2519 113),(R Z7127 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z385,Z4015,Z385,Z385⟩,⟨Z1178,Z5122,Z1178,Z1178⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6218,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2754,Z7489,Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4256,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1337,Z5320,Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z6586,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3158,(R Z7684 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z959,Z4616,Z959,Z959⟩,⟨(R u93 Z1490 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z6873 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z290,Z3799,Z290,Z290⟩,⟨(R u93 Z1077 93),(R (R Z4834 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5962,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z7209,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1204,(R (R Z5174 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R (R Z2812 u56 56) u63 63),Z7534,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z696,Z4318,Z696,Z696⟩,⟨Z1360,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1360,Z1360⟩,⟨Z2171,Z6694,Z2171,Z2171⟩,⟨(R u127 Z3254 127),(R Z7731 u64 64),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,Z7834,(R u65 Z19 65)⟩,⟨(R u16 Z781 16),Z4396,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1402,Z5464,Z1402,Z1402⟩,⟨(R u108 Z2219 108),Z6755,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z164,Z3632,Z164,Z164⟩,⟨Z996,Z4751,Z996,Z996⟩,⟨(R u93 Z1531 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z6958 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z325,Z3864,Z325,Z325⟩,⟨Z1133,Z4887,Z1133,Z1133⟩,⟨Z1770,Z6058,Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R Z7282 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4175 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1239,Z5238,Z1239,Z1239⟩,⟨Z1969,(R Z6446 u64 64),Z1969,Z1969⟩,⟨Z2991,Z7592,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u16 Z797 16),(R (R Z4498 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u60 Z1422 60),Z5514,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6802,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1018,Z4773,Z1018,Z1018⟩,⟨(R u93 Z1590 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z7030 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3986,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1160,(R (R Z5084 u56 56) u120 120),Z1160,Z1160⟩,⟨(R (R Z1840 u40 40) u44 44),Z6134,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2681,Z7357,Z2681,Z2681⟩⟩,⟨⟨Z557,(R Z4223 u103 103),Z557,Z557⟩,⟨Z1304,(R Z5286 u103 103),Z1304,Z1304⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),Z6518,(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R Z3049 u124 124),(R Z7642 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,(R Z4559 u103 103),Z922,Z922⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5568 u56 56) u120 120),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6833,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z270,Z3737,Z270,Z270⟩,⟨Z1034,Z4806,Z1034,Z1034⟩,⟨(R Z1653 u80 80),Z5875,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2524 49),Z7142,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4027,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1184,Z5138,Z1184,Z1184⟩,⟨(R u108 Z1859 108),Z6246,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2770,Z7498,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z579 12),Z4274,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1345,Z5330,Z1345,Z1345⟩,⟨Z2145,Z6654,Z2145,Z2145⟩,⟨(R Z3182 u64 64),Z7692,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,Z4651,Z970,Z970⟩,⟨(R u93 Z1496 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R Z6877 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z295,Z3811,Z295,Z295⟩,⟨Z1096,(R (R Z4845 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1725,Z5982,Z1725,Z1725⟩,⟨(R u113 Z2557 113),Z7215,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z462 12),Z4138,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1212,(R (R Z5183 u56 56) u120 120),Z1212,Z1212⟩,⟨(R Z1945 u40 40),Z6366,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2893,Z7554,Z2893,Z2893⟩⟩,⟨⟨(R Z720 u80 80),Z4332,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1375,(R (R Z5413 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u108 Z2177 108),(R Z6710 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7740 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R Z7842 u64 64),(R u65 Z23 65)⟩,⟨(R u16 Z785 16),Z4426,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1409,Z5476,Z1409,Z1409⟩,⟨(R u108 Z2224 108),Z6761,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z180,Z3641,Z180,Z180⟩,⟨Z1000,Z4755,Z1000,Z1000⟩,⟨(R u93 Z1535 93),(R Z5730 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z6973,Z2435,Z2435⟩⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,⟨Z1140,Z5057,Z1140,Z1140⟩,⟨Z1789,Z6082,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z7290,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4184,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1250 u120 120),Z5245,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1994,Z6454,Z1994,Z1994⟩,⟨(R Z2996 u124 124),(R Z7604 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4526,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u12 Z1427 12),(R Z5524 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2302 45),Z6807,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1022,(R (R Z4780 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5803 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2511 113),(R Z7067 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3994,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1169,Z5093,Z1169,Z1169⟩,⟨Z1847,Z6170,Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z7383,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4234,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1322,(R (R Z5299 u56 56) u120 120),Z1322,Z1322⟩,⟨(R (R u104 Z2082 104) u120 120),Z6546,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u60 Z3067 60),Z7655,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z87,Z3536,Z87,Z87⟩,⟨Z930,Z4595,Z930,Z930⟩,⟨(R u29 Z1474 29),Z5587,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z6842,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z281,Z3759,Z281,Z281⟩,⟨Z1038,Z4815,Z1038,Z1038⟩,⟨(R Z1657 u80 80),Z5903,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2529 49),Z7168,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z406,(R (R Z4035 u56 56) u120 120),Z406,Z406⟩,⟨Z1196,Z5143,Z1196,Z1196⟩,⟨(R u104 Z1863 104),Z6270,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2782 u120 120),Z7507,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4294,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1350,(R (R Z5348 u56 56) u120 120),Z1350,Z1350⟩,⟨(R Z2157 u44 44),(R Z6670 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3205 u125 125),Z7700,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z983,Z4668,Z983,Z983⟩,⟨(R u29 Z1502 29),Z5654,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R Z6883 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z299,Z3818,Z299,Z299⟩,⟨Z1108,Z4852,Z1108,Z1108⟩,⟨Z1736,Z6006,Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z7233,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z471 12),Z4151,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1222,Z5196,Z1222,Z1222⟩,⟨Z1949,Z6390,Z1949,Z1949⟩,⟨(R u113 Z2933 113),(R Z7560 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4338 u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1383,(R Z5423 u103 103),Z1383,Z1383⟩,⟨Z2182,Z6726,Z2182,Z2182⟩,⟨(R u127 Z3300 127),(R Z7762 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,Z7846,(R u65 Z27 65)⟩,⟨(R u16 (R u12 Z789 12) 16),Z4443,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1413,(R (R Z5490 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2241,(R Z6778 u64 64),Z2241,Z2241⟩⟩,⟨⟨(R Z189 u76 76),Z3649,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1004,Z4759,Z1004,Z1004⟩,⟨(R u29 Z1555 29),Z5741,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6989,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩⟩,⟨⟨Z347,Z3878,Z347,Z347⟩,⟨Z1144,(R Z5065 u103 103),Z1144,Z1144⟩,⟨(R Z1814 u103 103),(R Z6098 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2651 u56 56),Z7327,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z525,Z4196,Z525,Z525⟩,⟨Z1254,(R Z5260 u103 103),Z1254,Z1254⟩,⟨(R Z1999 u40 40),Z6478,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 Z3008 60),Z7624,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,Z4536,Z894,Z894⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5534 u103 103),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2313 109),(R Z6817 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z256,Z3716,Z256,Z256⟩,⟨Z1026,Z4789,Z1026,Z1026⟩,⟨(R Z1628 u64 64),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2515 113),(R Z7094 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z370 16),Z4007,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1173,(R (R Z5098 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u104 Z1851 104),Z6194,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2726 113),(R Z7391 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4240 u56 56) u120 120),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1330,Z5314,Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6562,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7677 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,(R (R Z4606 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1485 93),Z5606,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6853,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z286,Z3765,Z286,Z286⟩,⟨Z1042,Z4827,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5939,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7187 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,(R (R Z5161 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u45 Z1886 45),Z6286,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2786 u120 120),Z7517,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4313,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1356,Z5367,Z1356,Z1356⟩,⟨(R Z2162 u44 44),Z6682,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3209 u125 125),(R Z7722 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z988,(R (R Z4694 u56 56) u120 120),Z988,Z988⟩,⟨(R u29 Z1507 29),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6914,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z314,Z3855,Z314,Z314⟩,⟨Z1116,(R Z4860 u103 103),Z1116,Z1116⟩,⟨Z1755,Z6022,Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R Z7247 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z491,(R Z4160 u103 103),Z491,Z491⟩,⟨(R Z1227 u56 56),Z5211,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u104 Z1954 104),Z6406,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2952,Z7572,Z2952,Z2952⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4354 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1389,(R (R Z5439 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2209,Z6737,Z2209,Z2209⟩,⟨Z3318,Z7782,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R Z7793 u64 64),(R u1 Z8 1)⟩,⟨(R u16 (R u12 Z778 12) 16),Z4388,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1394,(R Z5456 u103 103),Z1394,Z1394⟩,⟨(R Z2214 u44 44),Z6751,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R u12 Z158 12),Z3615,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z993,(R (R Z4714 u56 56) u120 120),Z993,Z993⟩,⟨(R u93 Z1528 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),Z6949,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z321,Z3861,Z321,Z321⟩,⟨Z1125,Z4874,Z1125,Z1125⟩,⟨Z1762,Z6046,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R Z7264 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z505,Z4170,Z505,Z505⟩,⟨Z1233,(R Z5227 u103 103),Z1233,Z1233⟩,⟨(R u104 Z1963 104),Z6434,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2965,Z7583,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 (R u12 Z794 12) 16),Z4470,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u12 Z1419 12),(R (R Z5504 u56 56) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6797,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩⟩,⟨⟨Z194,Z3674,Z194,Z194⟩,⟨Z1009,Z4768,Z1009,Z1009⟩,⟨(R u93 Z1581 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2503 49),Z7022,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3982,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1154,Z5077,Z1154,Z1154⟩,⟨Z1822,Z6122,Z1822,Z1822⟩,⟨(R Z2678 u124 124),Z7350,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z554,Z4212,Z554,Z554⟩,⟨(R u93 Z1287 93),Z5278,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2069 104),Z6498,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z3042 127),Z7637,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z4547,Z908,Z908⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5555 u56 56) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6828 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z267,Z3724,Z267,Z267⟩,⟨Z1031,Z4802,Z1031,Z1031⟩,⟨Z1645,(R (R Z5853 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2521 113),Z7132,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4016,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1179,(R (R Z5123 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u104 Z1856 104),(R Z6230 u64 64),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2757 u56 56),Z7490,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u12 Z573 12),Z4260,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1341,(R (R Z5323 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2133,Z6590,Z2133,Z2133⟩,⟨(R Z3179 u64 64),(R Z7686 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z960,(R Z4627 u103 103),Z960,Z960⟩,⟨(R u93 Z1491 93),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6874,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z291,Z3800,Z291,Z291⟩,⟨(R u93 Z1083 93),Z4836,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5966,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z7210,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,⟨Z1206,Z5176,Z1206,Z1206⟩,⟨Z1930,Z6354,Z1930,Z1930⟩,⟨(R u127 Z2828 127),Z7536,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z714,Z4319,Z714,Z714⟩,⟨Z1365,(R (R Z5399 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u108 Z2174 108),(R Z6698 u64 64),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7732 u64 64),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z7835,(R u65 Z20 65)⟩,⟨(R u16 (R u12 Z782 12) 16),Z4404,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1406,(R (R Z5469 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u108 Z2220 108),Z6758,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z173,Z3633,Z173,Z173⟩,⟨Z997,Z4752,Z997,Z997⟩,⟨(R u93 Z1532 93),Z5723,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6968,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z328,Z3866,Z328,Z328⟩,⟨Z1134,(R (R Z4890 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1771,Z6062,Z1771,Z1771⟩,⟨(R u113 Z2613 113),Z7284,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4176 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1241,Z5240,Z1241,Z1241⟩,⟨Z1975,Z6449,Z1975,Z1975⟩,⟨(R Z2993 u124 124),(R Z7596 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4516,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5517 u56 56) u120 120),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2297 45),Z6803,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1019,Z4775,Z1019,Z1019⟩,⟨(R u93 Z1591 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z7055,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z356,Z3990,Z356,Z356⟩,⟨Z1161,Z5088,Z1161,Z1161⟩,⟨(R (R Z1843 u40 40) u44 44),Z6146,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2682 49),(R Z7361 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z558,(R Z4224 u103 103),Z558,Z558⟩,⟨Z1307,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1307,Z1307⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),Z6526,(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨(R u60 Z3054 60),Z7647,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,Z4563,Z923,Z923⟩,⟨(R u29 Z1469 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z6834,Z2329,Z2329⟩⟩,⟨⟨Z275,Z3738,Z275,Z275⟩,⟨Z1035,(R (R Z4809 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1654,Z5879,Z1654,Z1654⟩,⟨(R u49 Z2525 49),Z7158,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u104 Z395 104),Z4030,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1190,Z5139,Z1190,Z1190⟩,⟨Z1860,Z6250,Z1860,Z1860⟩,⟨Z2778,(R Z7500 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4278,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1347,(R (R Z5336 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2153,Z6658,Z2153,Z2153⟩,⟨Z3183,Z7694,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z971,(R (R Z4659 u56 56) u120 120),Z971,Z971⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5643 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2361 109),Z6878,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z296,Z3813,Z296,Z296⟩,⟨Z1101,Z4849,Z1101,Z1101⟩,⟨Z1729,Z5986,Z1729,Z1729⟩,⟨(R u113 Z2558 113),Z7224,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z465,Z4146,Z465,Z465⟩,⟨Z1213,(R (R Z5188 u56 56) u120 120),Z1213,Z1213⟩,⟨(R Z1946 u40 40),Z6378,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2895 49),(R Z7556 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z721 u80 80),Z4333,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1380,Z5418,Z1380,Z1380⟩,⟨(R u108 Z2178 108),Z6718,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7754,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z7843,(R u65 Z24 65)⟩,⟨(R u16 Z786 16),Z4427,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1410,(R (R Z5477 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u108 Z2225 108),(R Z6763 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z183,Z3642,Z183,Z183⟩,⟨Z1001,Z4756,Z1001,Z1001⟩,⟨(R u93 Z1536 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6979,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1141,Z5058,Z1141,Z1141⟩,⟨Z1791,Z6086,Z1791,Z1791⟩,⟨(R u113 Z2617 113),(R Z7291 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4190,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1251 u120 120),Z5249,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1995,Z6458,Z1995,Z1995⟩,⟨(R Z2998 u124 124),Z7618,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4527,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u60 Z1428 60),Z5526,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2306 45),Z6812,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨Z1023,Z4784,Z1023,Z1023⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5807 u56 56) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2512 113),Z7085,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3996,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1170,(R Z5094 u103 103),Z1170,Z1170⟩,⟨Z1848,Z6178,Z1848,Z1848⟩,⟨(R u113 Z2714 113),(R Z7387 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4236,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1323,(R (R Z5303 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2083,Z6550,Z2083,Z2083⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7657,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3539,Z88,Z88⟩,⟨Z931,Z4599,Z931,Z931⟩,⟨(R u29 Z1477 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6843,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z282,Z3760,Z282,Z282⟩,⟨Z1039,Z4816,Z1039,Z1039⟩,⟨(R Z1658 u80 80),Z5907,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2530 49),(R Z7169 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4036 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1197,(R (R Z5144 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u108 Z1864 108),Z6274,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2783 u120 120),Z7509,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4298 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1353,Z5350,Z1353,Z1353⟩,⟨(R Z2158 u44 44),Z6674,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3206 u125 125),Z7702,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R (R Z4679 u56 56) u120 120),Z984,Z984⟩,⟨(R u29 Z1504 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z6898,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z300,Z3821,Z300,Z300⟩,⟨Z1111,Z4854,Z1111,Z1111⟩,⟨Z1737,Z6010,Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z7235,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z472 12),Z4155,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1224 u56 56),Z5197,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z1950 u40 40),Z6394,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2934 113),(R Z7563 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,(R Z4340 u103 103),Z750,Z750⟩,⟨Z1384,(R (R Z5427 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2187,(R Z6730 u64 64),Z2187,Z2187⟩,⟨Z3306,(R Z7765 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,(R Z7847 u64 64),(R u65 Z28 65)⟩,⟨(R u16 (R u12 Z790 12) 16),Z4450,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1414,Z5492,Z1414,Z1414⟩,⟨(R u108 Z2269 108),Z6793,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z190,Z3651,Z190,Z190⟩,⟨Z1005,(R Z4760 u103 103),Z1005,Z1005⟩,⟨(R u29 Z1564 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2473 108),Z6996,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z348 u103 103),Z3879,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1145,Z5068,Z1145,Z1145⟩,⟨Z1815,Z6102,Z1815,Z1815⟩,⟨Z2670,Z7329,Z2670,Z2670⟩⟩,⟨⟨Z528,Z4200,Z528,Z528⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2000 u40 40),Z6482,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u60 Z3009 60),Z7625,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,(R (R Z4538 u56 56) u120 120),Z904,Z904⟩,⟨Z1440,(R (R Z5538 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6818,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z257,Z3718,Z257,Z257⟩,⟨Z1027,(R (R Z4795 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1637,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1637,Z1637⟩,⟨(R u113 Z2516 113),(R Z7106 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z380,Z4008,Z380,Z380⟩,⟨Z1174,(R Z5107 u103 103),Z1174,Z1174⟩,⟨(R u108 Z1852 108),Z6198,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2731 u125 125),(R Z7394 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u12 Z567 12),Z4247,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1333,Z5316,Z1333,Z1333⟩,⟨(R u109 Z2115 109),(R Z6566 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7679,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,(R (R Z4607 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1486 93),Z5610,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z6855 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z287,Z3773,Z287,Z287⟩,⟨(R u29 Z1044 29),Z4828,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5947,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z7202,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1201,Z5163,Z1201,Z1201⟩,⟨(R u109 Z1905 109),(R Z6289 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z7521 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4314,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1357,(R (R Z5369 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u108 Z2164 108),Z6683,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3242 127),Z7724,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,(R (R Z4695 u56 56) u120 120),Z989,Z989⟩,⟨(R u29 Z1508 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),(R Z6916 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z315,Z3856,Z315,Z315⟩,⟨Z1117,(R (R Z4864 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1756,(R Z6026 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2589 49),Z7252,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z492,Z4162,Z492,Z492⟩,⟨Z1228,Z5213,Z1228,Z1228⟩,⟨Z1957,Z6410,Z1957,Z1957⟩,⟨(R u60 Z2957 60),Z7573,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4355 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1390,Z5441,Z1390,Z1390⟩,⟨(R Z2210 u44 44),Z6743,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,(R Z7786 u64 64),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3328,(R Z7795 u64 64),(R u1 Z11 1)⟩,⟨(R u16 Z779 16),(R Z4390 u103 103),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1395,Z5458,Z1395,Z1395⟩,⟨(R u108 Z2217 108),Z6752,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨(R u12 Z159 12),Z3619,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z994,(R (R Z4715 u56 56) u120 120),Z994,Z994⟩,⟨(R u93 Z1529 93),Z5718,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6954,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z322,Z3862,Z322,Z322⟩,⟨Z1131,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1131,Z1131⟩,⟨Z1763,Z6050,Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z7278,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4172,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1235,(R (R Z5231 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u104 Z1966 104),Z6438,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2979,Z7585,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u16 (R u12 Z795 12) 16),Z4487,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u60 Z1420 60),Z5511,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6800,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1016,Z4769,Z1016,Z1016⟩,⟨(R u93 Z1582 93),Z5772,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z7028,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,⟨Z1155,Z5081,Z1155,Z1155⟩,⟨Z1828,Z6126,Z1828,Z1828⟩,⟨(R (R Z2679 u120 120) u124 124),Z7351,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z555,Z4219,Z555,Z555⟩,⟨(R u93 Z1292 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2071 104),Z6510,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z3043 127),Z7638,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,Z4555,Z920,Z920⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5559 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2324 109),Z6829,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z268,Z3733,Z268,Z268⟩,⟨Z1032,Z4803,Z1032,Z1032⟩,⟨Z1647,(R (R Z5858 u56 56) u120 120),Z1647,Z1647⟩,⟨Z2522,Z7134,Z2522,Z2522⟩⟩,⟨⟨(R u104 Z389 104),(R Z4019 u103 103),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1180,Z5125,Z1180,Z1180⟩,⟨(R u104 Z1857 104),Z6238,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2768,Z7495,Z2768,Z2768⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4262,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1342,Z5328,Z1342,Z1342⟩,⟨Z2136,Z6594,Z2136,Z2136⟩,⟨(R Z3180 u64 64),Z7688,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z967,(R (R (R Z4635 u56 56) u103 103) u120 120),Z967,Z967⟩,⟨(R u93 Z1493 93),Z5633,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6875,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z293,Z3806,Z293,Z293⟩,⟨Z1091,Z4838,Z1091,Z1091⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z7212,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,⟨Z1207,(R (R Z5179 u56 56) u120 120),Z1207,Z1207⟩,⟨Z1931,Z6358,Z1931,Z1931⟩,⟨(R u127 Z2831 127),(R Z7538 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4322,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1368,Z5401,Z1368,Z1368⟩,⟨(R u108 Z2175 108),Z6702,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7736,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R Z7836 u64 64),(R u65 Z21 65)⟩,⟨(R u16 (R u12 Z783 12) 16),(R (R Z4406 u56 56) u120 120),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1407,Z5474,Z1407,Z1407⟩,⟨(R u108 Z2222 108),Z6759,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z174,Z3635,Z174,Z174⟩,⟨Z998,Z4753,Z998,Z998⟩,⟨(R u93 Z1533 93),(R Z5726 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R Z6970 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z329,Z3868,Z329,Z329⟩,⟨Z1137,(R (R Z4894 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1772,Z6066,Z1772,Z1772⟩,⟨(R u113 Z2614 113),Z7285,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4182,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1244,Z5242,Z1244,Z1244⟩,⟨Z1989,Z6450,Z1989,Z1989⟩,⟨(R Z2994 u124 124),Z7599,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4518,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u12 Z1425 12),Z5522,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2298 45),(R Z6805 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1020,(R Z4776 u103 103),Z1020,Z1020⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2509 113),Z7063,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3991,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1165,Z5089,Z1165,Z1165⟩,⟨(R u104 Z1845 104),Z6150,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2705,Z7365,Z2705,Z2705⟩⟩,⟨⟨(R Z559 u76 76),Z4227,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1309,(R (R Z5294 u56 56) u120 120),Z1309,Z1309⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z6530 u64 64),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u60 Z3056 60),Z7649,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R (R Z4576 u56 56) u120 120),Z926,Z926⟩,⟨(R u29 Z1471 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z6836,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z276,Z3756,Z276,Z276⟩,⟨Z1036,Z4811,Z1036,Z1036⟩,⟨(R Z1655 u80 80),Z5883,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7162 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u104 Z398 104),Z4032,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1193,(R Z5140 u103 103),Z1193,Z1193⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6254,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2780,Z7501,Z2780,Z2780⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z4280,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1348,Z5341,Z1348,Z1348⟩,⟨Z2154,Z6662,Z2154,Z2154⟩,⟨Z3195,(R Z7696 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z972,Z4666,Z972,Z972⟩,⟨Z1500,Z5645,Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R Z6880 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z297,Z3816,Z297,Z297⟩,⟨Z1105,Z4850,Z1105,Z1105⟩,⟨Z1730,Z5990,Z1730,Z1730⟩,⟨Z2575,Z7227,Z2575,Z2575⟩⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,⟨Z1215,Z5193,Z1215,Z1215⟩,⟨(R Z1947 u40 40),Z6382,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2921 113),Z7558,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z722,Z4334,Z722,Z722⟩,⟨Z1381,Z5420,Z1381,Z1381⟩,⟨Z2180,Z6720,Z2180,Z2180⟩,⟨(R u127 Z3293 127),(R Z7758 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,Z7844,(R u65 Z25 65)⟩,⟨(R u16 Z787 16),Z4434,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1411,Z5479,Z1411,Z1411⟩,⟨Z2231,Z6768,Z2231,Z2231⟩⟩,⟨⟨Z186,Z3644,Z186,Z186⟩,⟨Z1002,Z4757,Z1002,Z1002⟩,⟨Z1552,Z5736,Z1552,Z1552⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z6981 u64 64),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩⟩,⟨⟨Z340,Z3876,Z340,Z340⟩,⟨Z1142,Z5062,Z1142,Z1142⟩,⟨(R Z1812 u103 103),Z6090,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z7315,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z519 12),Z4192,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1252 u120 120),(R (R Z5254 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1996,Z6470,Z1996,Z1996⟩,⟨Z2999,Z7620,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4531,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5528 u56 56) u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2308 45),Z6813,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1024,Z4785,Z1024,Z1024⟩,⟨Z1606,(R (R Z5812 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z7086,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z365,Z3998,Z365,Z365⟩,⟨Z1171,Z5096,Z1171,Z1171⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6182,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2719 113),Z7389,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4238 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1327,(R (R Z5308 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6554,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z7659 u64 64),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z932,Z4602,Z932,Z932⟩,⟨(R u29 Z1483 29),Z5601,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),(R Z6847 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z284,Z3762,Z284,Z284⟩,⟨Z1040,Z4819,Z1040,Z1040⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5915,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z7177,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4042,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1198,Z5146,Z1198,Z1198⟩,⟨Z1871,Z6278,Z1871,Z1871⟩,⟨(R Z2784 u120 120),(R Z7511 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4306,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1354,Z5352,Z1354,Z1354⟩,⟨(R Z2159 u44 44),Z6678,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3207 u125 125),(R Z7704 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,Z4687,Z985,Z985⟩,⟨(R u29 Z1505 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2381,(R Z6900 u64 64),Z2381,Z2381⟩⟩,⟨⟨Z308,Z3830,Z308,Z308⟩,⟨Z1112,(R (R Z4855 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1749,Z6014,Z1749,Z1749⟩,⟨(R u49 Z2586 49),(R Z7237 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z475 12),Z4156,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1225 u56 56),(R (R Z5204 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u104 Z1951 104),(R Z6398 u64 64),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2942 u125 125),(R Z7565 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z767,Z4350,Z767,Z767⟩,⟨Z1385,Z5434,Z1385,Z1385⟩,⟨Z2189,Z6734,Z2189,Z2189⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7767 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3373,(R Z7848 u64 64),(R u65 Z29 65)⟩,⟨(R u16 Z791 16),(R (R Z4454 u56 56) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1415,(R (R Z5495 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u108 Z2270 108),Z6794,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R Z191 u76 76),Z3653,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1006,Z4763,Z1006,Z1006⟩,⟨(R u29 Z1565 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z7004,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩⟩,⟨⟨(R Z349 u103 103),Z3881,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1146,(R (R Z5069 u56 56) u120 120),Z1146,Z1146⟩,⟨(R Z1817 u103 103),Z6106,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7331 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z531,Z4202,Z531,Z531⟩,⟨(R u29 Z1267 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2001 u40 40),Z6486,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3025 u63 63),(R Z7626 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,(R (R Z4539 u56 56) u120 120),Z905,Z905⟩,⟨Z1441,Z5544,Z1441,Z1441⟩,⟨(R u109 Z2317 109),Z6819,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z261,Z3719,Z261,Z261⟩,⟨Z1028,Z4799,Z1028,Z1028⟩,⟨Z1639,(R (R Z5843 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u113 Z2517 113),(R Z7117 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z382,Z4010,Z382,Z382⟩,⟨Z1175,(R (R Z5111 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u108 Z1853 108),Z6210,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2734,(R Z7396 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z568 12),Z4248,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1335,Z5317,Z1335,Z1335⟩,⟨(R u109 Z2116 109),Z6578,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7680,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z941,(R (R Z4608 u56 56) u120 120),Z941,Z941⟩,⟨(R u93 Z1487 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6869,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z288,Z3793,Z288,Z288⟩,⟨(R u93 Z1070 93),Z4829,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z7203,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1202,(R Z5166 u103 103),Z1202,Z1202⟩,⟨(R u109 Z1906 109),(R Z6290 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2810 u56 56),Z7526,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z671,Z4315,Z671,Z671⟩,⟨Z1358,(R (R Z5378 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u108 Z2165 108),(R Z6686 u64 64),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3245 127),Z7725,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨Z139,Z3596,Z139,Z139⟩,⟨Z990,(R (R Z4696 u56 56) u120 120),Z990,Z990⟩,⟨(R u29 Z1509 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6927,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z316,Z3858,Z316,Z316⟩,⟨Z1119,Z4866,Z1119,Z1119⟩,⟨Z1759,Z6030,Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z7254,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z502,Z4163,Z502,Z502⟩,⟨Z1229,Z5217,Z1229,Z1229⟩,⟨Z1960,Z6414,Z1960,Z1960⟩,⟨(R u60 Z2958 60),Z7575,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4356 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1391,Z5445,Z1391,Z1391⟩,⟨(R Z2211 u44 44),(R Z6747 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3320,Z7788,Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34957 ok34957)
