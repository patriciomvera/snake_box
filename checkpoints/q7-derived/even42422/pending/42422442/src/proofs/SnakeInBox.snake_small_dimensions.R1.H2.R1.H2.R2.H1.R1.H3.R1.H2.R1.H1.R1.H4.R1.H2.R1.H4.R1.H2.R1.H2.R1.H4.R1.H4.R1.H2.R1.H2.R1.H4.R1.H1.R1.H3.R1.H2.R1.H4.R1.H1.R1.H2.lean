import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s34359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 108860778528776) (lf 57349)) (node (lf 59926403915789) (lf 1008906383028650038) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 1080981565829988392) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 1130484879860072462) (lf 7047274567) (lf 7047274567))) (node (node (lf 9195012228) (lf 3309935) (lf 6789077440436839301140) (lf 9195012228)) (node (lf 93091568025198314593337364) (lf 1144031961552699459) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065127054) (lf 7379517380278345973806) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057627309) (lf 1130537656955863062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 98966046916740) (lf 94562496643102) (lf 8560118002699601379364) (lf 98966046916740)) (node (lf 1548467) (lf 8265042150715703230492) (lf 1548467) (lf 1548467)) (node (lf 1777753) (lf 8265042165009354391606) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 1130534361507938372) (lf 8389566565) (lf 8389566565))) (node (node (lf 1368227) (lf 900814494413422636) (lf 129756331606096) (lf 1368227)) (node (lf 1614019) (lf 1144024264971190302) (lf 1614019) (lf 1614019)) (node (lf 17114603743) (lf 2056219) (lf 17114603743) (lf 17114603743)) (node (lf 1139548160517701820) (lf 5239505895649074839560) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3457357) (lf 135249057988616) (lf 1597587)) (node (lf 7449468967) (lf 963875879145463872) (lf 7449468967) (lf 7449468967)) (node (lf 12175328511995280900106) (lf 9297942734051098345516) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781927) (lf 1130534357884059662) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3506557) (lf 7305793440084505690132) (lf 95118293049483)) (node (lf 1499191) (lf 1144052852273938499) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 9298059828740921819182) (lf 15101206729) (lf 15101206729)) (node (lf 110621361578709332567834670) (lf 11007123492) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1543675913) (lf 112155286855710) (lf 8560226090190170095654) (lf 1543675913)) (node (lf 4362575925) (lf 117653515862046) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 9372080996614564446262) (lf 761939) (lf 761939)) (node (lf 13798700558169410289718) (lf 1130533262130511942) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1368103) (lf 810743593928343587) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 783720896249823272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272273) (lf 882790748243132424) (lf 15101272273) (lf 15101272273)) (node (lf 3416479) (lf 78074452492296) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 90169349013516) (lf 10000375941)) (node (lf 7583686701) (lf 963880284506996808) (lf 7583686701) (lf 7583686701)) (node (lf 100344827939107644646129676) (lf 7379562415175108132908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241481) (lf 1130517865612050452) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745222795) (lf 878296495806578716) (lf 130851816718356) (lf 11745222795)) (node (lf 135801968320663) (lf 1080949679992406044) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852466197) (lf 8264961099116549947444) (lf 7852466197) (lf 7852466197)) (node (lf 17114718383) (lf 1130534359494672422) (lf 17114718383) (lf 17114718383))) (node (node (lf 237595) (lf 139651063988254) (lf 130854232637496) (lf 237595)) (node (lf 16980091061) (lf 819750793317302302) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 9372026958916594040896) (lf 1728715) (lf 1728715)) (node (lf 16577896681) (lf 13959299099) (lf 16577896681) (lf 16577896681))) (node (node (lf 31338833174565) (lf 1080959575597277230) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 1144009971319816232) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 1098963530357309448) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 7969669054559328321544) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 82472901722126) (lf 4765048839)) (node (lf 11216124835161132335144) (lf 1080976068271767587) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16040730827) (lf 8855401020266358947884) (lf 16040730827) (lf 16040730827)) (node (lf 68727060930605) (lf 828747553654112278) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 918820090991370268) (lf 108861718052886) (lf 12013707411)) (node (lf 3825639465) (lf 8264925057125391384604) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 9298077846437966217268) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587536) (lf 1130538758749208632) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551816850382935736334) (lf 123156241842216) (lf 130855037943876) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 1144013269854748702) (lf 12953575599) (lf 12953575599)) (node (lf 8389369885) (lf 8855401037858544992332) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 1130534363923857512) (lf 2056315) (lf 2056315))) (node (node (lf 7046897705) (lf 1008913530995081268) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852041) (lf 918839882200645672) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 1130512367516958732) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 7305739390291907379208) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 8781587002582412951560) (lf 1138821)) (node (lf 130304812884133) (lf 1080963977066709046) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 1135030259721961512) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1130494775464869902) (lf 7449927719) (lf 7449927719))) (node (node (lf 13422895238) (lf 3228023) (lf 9002686729286012026900) (lf 13422895238)) (node (lf 134702322573461) (lf 1135030262339436640) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 8855256906177794457646) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 747687708499165220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080563219) (lf 107214061027358) (lf 107763145932836) (lf 2080563219)) (node (lf 1564851) (lf 7896125283639350624284) (lf 1564851) (lf 1564851)) (node (lf 6510288983) (lf 7896125297933001785398) (lf 6510288983) (lf 6510288983)) (node (lf 16443662517) (lf 1130538759554515012) (lf 16443662517) (lf 16443662517))) (node (node (lf 29140078370853) (lf 918841537910636588) (lf 129756868477016) (lf 29140078370853)) (node (lf 1613893) (lf 1135019264605519902) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1130481580922486792) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 7231754255613330292744) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 5534689831825006821388) (lf 1409359877)) (node (lf 96218744414351) (lf 1080969474624847936) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 7527082324569524437036) (lf 1925323) (lf 1925323)) (node (lf 62129454227497) (lf 698140415546802196) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112711552835717) (lf 3408255) (lf 107762072190996) (lf 112711552835717)) (node (lf 65424767508503) (lf 900805692213149724) (lf 65424767508503) (lf 65424767508503)) (node (lf 132505178579145) (lf 9371864819434403758126) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 882796796832153638) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5972877321) (lf 117660831105054) (lf 129753513033766) (lf 5972877321)) (node (lf 4094074925) (lf 139646432772126) (lf 4094074925) (lf 4094074925)) (node (lf 1007711) (lf 8855337980866691924032) (lf 1007711) (lf 1007711)) (node (lf 17114783975) (lf 13288562758) (lf 17114783975) (lf 17114783975))) (node (node (lf 88859811084653856798556166) (lf 878301994572759086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504451858498) (lf 963864884028997672) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 876611) (lf 1130512367248523272) (lf 876611) (lf 876611)) (node (lf 3383707) (lf 7231790284410349322248) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 7969876222341210996748) (lf 13221666949)) (node (lf 7583834159) (lf 1080973872671359048) (lf 7583834159) (lf 7583834159)) (node (lf 130305886871693) (lf 9371810775139363586092) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960523) (lf 1130531059751780372) (lf 7449960523) (lf 7449960523))) (node (node (lf 122893) (lf 810737553593761820) (lf 6789149499130388987926) (lf 122893)) (node (lf 9076626847213796245654) (lf 7084324429206577840156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262711205908) (lf 7527136372163099492404) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 62129856946257) (lf 882806692436803640) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269899) (lf 107214061027368) (lf 8560181070686570725444) (lf 1269899)) (node (lf 1564735) (lf 1008901980485435422) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 8855355999663247949896) (lf 1663131) (lf 1663131)) (node (lf 16577798329) (lf 1130531064315183192) (lf 16577798329) (lf 16577798329))) (node (node (lf 2751782921) (lf 1135014320159031342) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874311) (lf 963869282075574312) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 10402988040) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 6789140484234552836104) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 7674674275065304383502) (lf 13355786375)) (node (lf 16308936883) (lf 1135019267223158860) (lf 16308936883) (lf 16308936883)) (node (lf 16040845521) (lf 9371954890327439704108) (lf 16040845521) (lf 16040845521)) (node (lf 110016382146554406048989228) (lf 1130511268676403222) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 114359276273686) (lf 14161436819)) (node (lf 12953526455) (lf 7084360458003596869660) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415303) (lf 9298122882434240004148) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124957392) (lf 891820488761327684) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 86441664369572064459407374) (lf 131954482479144) (lf 8707800060372300988486) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 1008906378532012062) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 9371954907919625748556) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 16846225512) (lf 2089211) (lf 2089211))) (node (node (lf 3154485291) (lf 1135006070465912884) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485861384) (lf 918844280247222312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 1130522263121756172) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 101164197019656) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 8560262102494514708488) (lf 1138823)) (node (lf 1062944631225090188) (lf 1135007169977540662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 1144052852273938472) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 936833944174329870) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3449251) (lf 6789149498030877360148) (lf 11476770955)) (node (lf 103915996881045) (lf 1144037459110920259) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192777) (lf 7896071250339426730030) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 891802896575283236) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838921751) (lf 100060054863902) (lf 118758262374436) (lf 5838921751)) (node (lf 1466539) (lf 9298122869240100470812) (lf 1466539) (lf 1466539)) (node (lf 729161) (lf 9371864823832450269238) (lf 729161) (lf 729161)) (node (lf 16443547829) (lf 16845930564) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274414894044026257412) (lf 1008913530458210348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6778593349) (lf 1135024762163740702) (lf 6778593349) (lf 6778593349)) (node (lf 1585320401457348688) (lf 1130485978969063432) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443547838) (lf 5460875831733246869512) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 7305577262904345001996) (lf 4630618117)) (node (lf 1071961176664260774) (lf 1135012667535679552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 42336231399437) (lf 9371756731943835041836) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 1130494775867523092) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828891447050372) (lf 112163272884259) (lf 7969930269934786052116) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 1134992876326076444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 9371909855430677545006) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 1130517866820010022) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5973155861) (lf 131948911812638) (lf 8560172056890246201400) (lf 5973155861)) (node (lf 8389107757) (lf 900814488306286622) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 8855355995265201438784) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 1044949473161969744) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005875364007) (lf 900827139535339566) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 810743593928343592) (lf 14430052551) (lf 14430052551)) (node (lf 1925349) (lf 972862740790706184) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 8559955857719852957704) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 114358605185036) (lf 1006706695)) (node (lf 7583670313) (lf 1135017070347386952) (lf 7583670313) (lf 7583670313)) (node (lf 130306960629957) (lf 9298059827641410191404) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1098963531162615828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 663567) (lf 819740898585133084) (lf 7305739397988488773654) (lf 663567)) (node (lf 35737953558581) (lf 8264916049926136627228) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 9371810779537410097204) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 1130522266074546232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10478164998020038606868) (lf 107214597963816) (lf 8707800059272789360708) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 819754091852234782) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 9298122893429356281928) (lf 6510321741) (lf 6510321741)) (node (lf 16443449529) (lf 1130537661385048152) (lf 16443449529) (lf 16443449529))) (node (node (lf 57727112241161) (lf 878307492533633076) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 900819985864507432) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 1130484879725854732) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 90169080578056) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 108861181181966) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 1144026463994478659) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 6715425586424339398702) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639757) (lf 972862741730230294) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 237589) (lf 1134996726765027356) (lf 130851950936086) (lf 237589)) (node (lf 499763) (lf 8855247889082935050268) (lf 499763) (lf 499763)) (node (lf 135804653068439) (lf 9298239976024551850036) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896691) (lf 972885277557686299) (lf 16577896691) (lf 16577896691))) (node (node (lf 15033958556) (lf 139651063988264) (lf 127556637229126) (lf 15033958556)) (node (lf 12953575609) (lf 900825483422728222) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 9298167937122211463254) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675347548) (lf 1130537662727225452) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15772016811) (lf 1144021519816441908) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1135017065582231592) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1130533258238197772) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 8560172030501967134728) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 127552476479496) (lf 1204363)) (node (lf 1433647) (lf 900825483422752832) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 7527055302971760164908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 1130531059349127182) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020136461) (lf 3391869) (lf 9002758786880050085908) (lf 3020136461)) (node (lf 9002857885867424759956) (lf 1135039060579942512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 7527172397661583638574) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574827) (lf 1130531060825522212) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117657878806662) (lf 107215269134366) (lf 8560118003799113007142) (lf 117657878806662)) (node (lf 2056363) (lf 98959536488478) (lf 2056363) (lf 2056363)) (node (lf 14564384969) (lf 9371909859828724056118) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260759) (lf 972886381565771846) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1026919682631049378) (lf 1135001672419401772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 1144037459110920222) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321425) (lf 1130494775062216712) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 7231763262812585050120) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 81373255860236) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 918844280247222339) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 7896026213243641315372) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 882790749048438804) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 107212852936732) (lf 9002983966861419020308) (lf 1171471)) (node (lf 135802102669479) (lf 810733698323644444) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309182611) (lf 9372026949020989390894) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 1130531060959739942) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261056277933637652) (lf 138546787147806) (lf 8560226100085774745656) (lf 1261056277933637652)) (node (lf 12953559197) (lf 1080958476085461022) (lf 12953559197) (lf 12953559197)) (node (lf 1827027) (lf 9298122889031309770816) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 1071971070926241872) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1035923583015338118) (lf 963877534318641198) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036103) (lf 963865983540641832) (lf 14430036103) (lf 14430036103)) (node (lf 1925351) (lf 1062934733338279944) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 6789077433839769534472) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 7969660050658608447502) (lf 2617368583)) (node (lf 532521) (lf 963882483530252364) (lf 532521) (lf 532521)) (node (lf 8707800064226900869260) (lf 8855355984270085161004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 16845537300) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 663561) (lf 878307490923020316) (lf 8560172038198548529174) (lf 663561)) (node (lf 4362543159) (lf 6641611578635998052380) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 9298059832039456702516) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1130533261190987832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832345229) (lf 109964249595944) (lf 118760409858116) (lf 14832345229)) (node (lf 4228243487) (lf 963869282075574302) (lf 4228243487) (lf 4228243487)) (node (lf 1024093) (lf 9371954905720602493000) (lf 1024093) (lf 1024093)) (node (lf 135256306548920) (lf 16846094424) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 31338833158153) (lf 918841538447507508) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 1080963973643681832) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 828747552983023628) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 8560036922513145774088) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335881) (lf 3162479) (lf 127552879132686) (lf 335881)) (node (lf 64325255864341) (lf 1080981565829988419) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065159878) (lf 8264952088618760306734) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057823949) (lf 1130531059885998102) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339626117) (lf 1144000075715338268) (lf 9002758795676143108132) (lf 99516339626117)) (node (lf 516123) (lf 8855256896282189807644) (lf 516123) (lf 516123)) (node (lf 9076798002144061571222) (lf 7527136373262611120182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 1130531062973005892) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 810742501865848876) (lf 118761215164496) (lf 319523)) (node (lf 565315) (lf 963880277192015902) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 9372081014206750490710) (lf 6376054815) (lf 6376054815)) (node (lf 114852565098911132447113276) (lf 16846274670) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7315234859) (lf 900827140072210486) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906183) (lf 1080976068271767592) (lf 128107668906183) (lf 128107668906183)) (node (lf 9003074085041038983332) (lf 1130537656284774412) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 7674737322161552801800) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286727) (lf 3195205) (lf 7969930263337716285448) (lf 286727)) (node (lf 95119232770189) (lf 1008906378532118582) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1135024762163740712) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 698140415144149006) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3342703) (lf 7231799298206673846292) (lf 109960357789828)) (node (lf 101716973740197) (lf 1144031966183538774) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978770662473870) (lf 7527091332868290822190) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127590605) (lf 10066550806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810733704834072708) (lf 107213926793246) (lf 9002839860469435924516) (lf 810733704834072708)) (node (lf 1548459) (lf 8855337961075482624028) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 8855337975369133785142) (lf 6510288983) (lf 6510288983)) (node (lf 8389566517) (lf 1098986071620747332) (lf 8389566517) (lf 8389566517))) (node (node (lf 1400995) (lf 900827139401121836) (lf 134154378182736) (lf 1400995)) (node (lf 1630403) (lf 963882476215304222) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 698134917183275016) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 5460866824533992112136) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7674485122781442850828) (lf 7158066364012550996100)) (node (lf 7449468943) (lf 963877535526600768) (lf 7449468943) (lf 7449468943)) (node (lf 1679563) (lf 9371729710346070769708) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 1130537656418992142) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 3539325) (lf 7674728321559367811092) (lf 112710479093899)) (node (lf 65424767508531) (lf 1144052856904466556) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948553) (lf 9371846805035894243374) (lf 16174948553) (lf 16174948553)) (node (lf 13503521126143666995246) (lf 16845668388) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3825393685) (lf 112163272884254) (lf 114360350015526) (lf 3825393685)) (node (lf 4362575917) (lf 123151745089566) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 7527172407557188288576) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 1071965573368102982) (lf 17114783987) (lf 17114783987))) (node (node (lf 30239724216359) (lf 810743601377476654) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 864785690750451752) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714764496) (lf 1130511267736879112) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3449251) (lf 6051198663690790535176) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 91268860657676) (lf 11074117765)) (node (lf 385065) (lf 1008916274136809539) (lf 385065) (lf 385065)) (node (lf 114912724082885) (lf 7896071249239915102252) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145161) (lf 972862741596012564) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 9076897043945958047764) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 6420241642551826022428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852302357) (lf 8855256909476329340980) (lf 7852302357) (lf 7852302357)) (node (lf 9372026984762366017710) (lf 1130537658029604902) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 253979) (lf 94568939094056) (lf 134152767569976) (lf 253979)) (node (lf 12684992669) (lf 900815587817930782) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 9372081002112122585152) (lf 2056403) (lf 2056403)) (node (lf 16577896665) (lf 13959913552) (lf 16577896665) (lf 16577896665))) (node (node (lf 22542605918217) (lf 1080971124630487086) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 819754091852234792) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 1130537656016338952) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 8559964864919107715080) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 90169483231246) (lf 9597689991)) (node (lf 3691421747) (lf 1080976068271767619) (lf 3691421747) (lf 3691421747)) (node (lf 14027415695) (lf 9298122878036193493036) (lf 14027415695) (lf 14027415695)) (node (lf 62129722466349) (lf 1130504671606538262) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 918841536836894748) (lf 7969930271034297679894) (lf 14161191059)) (node (lf 4362543145) (lf 8855220867485170778140) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748119) (lf 9371864822732938641460) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 12349300792) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960965571011592206) (lf 123151745310760) (lf 134153572876356) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 900819985864507422) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 9298122895628379537484) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 1130537662458789992) (lf 1024123) (lf 1024123))) (node (node (lf 7046766601) (lf 1080962877555081268) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874249) (lf 963875879145439272) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678076773038304034852) (lf 936833944040112140) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424565) (lf 7674674271766769500168) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 9002947931467330224136) (lf 1204357)) (node (lf 130303739076749) (lf 1080963973643788342) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 1144037459110920232) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 882790748645785614) (lf 7986798663) (lf 7986798663))) (node (node (lf 13422895236) (lf 3252619) (lf 82473304375316) (lf 13422895236)) (node (lf 101716973625493) (lf 1135030259721961539) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 9297978763947629002798) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 828752501791981604) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080563207) (lf 98966985670686) (lf 9002902910864219226148) (lf 2080563207)) (node (lf 1564843) (lf 8855355975473992138780) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 8265060179407863906358) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 13153894427) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 55528894275589) (lf 963864884029186092) (lf 134154915053656) (lf 55528894275589)) (node (lf 5167980613) (lf 1144026463994478622) (lf 5167980613) (lf 5167980613)) (node (lf 12986944728738600517712) (lf 698139315229851656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 7674476113383164837896) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 6051198665889813790732) (lf 2483101701)) (node (lf 131403384938639) (lf 1080969471201927232) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 8264952087519248678956) (lf 1663115) (lf 1663115)) (node (lf 62129453998121) (lf 1130485979774369812) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552966797) (lf 3441023) (lf 7674737328758622568468) (lf 112711552966797)) (node (lf 65424633159703) (lf 918820090991067164) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353741) (lf 8265105211006091182126) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 1130511269750145062) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155863) (lf 123156241842206) (lf 134151559610406) (lf 5973155863)) (node (lf 4094074909) (lf 783720896249823262) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 9298059838636526469184) (lf 680011) (lf 680011)) (node (lf 17114783959) (lf 16845946950) (lf 17114783959) (lf 17114783959))) (node (node (lf 88859811120682653817520134) (lf 864786796906020910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 1008900880973791272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 942147) (lf 936833943771676680) (lf 942147) (lf 942147)) (node (lf 3457297) (lf 7305577260705321746440) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 107761535320076) (lf 13221798021)) (node (lf 925743) (lf 1080973869248479299) (lf 925743) (lf 925743)) (node (lf 130306155323589) (lf 7527172396562072010796) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1062934734143586324) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435940877) (lf 810733699330375708) (lf 7674593214670058078230) (lf 5435940877)) (node (lf 9076653869361651826838) (lf 7379472334386467536924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308436063285182484) (lf 7896071253637961613364) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7584211053) (lf 1130511270958104632) (lf 7584211053) (lf 7584211053))) (node (node (lf 1286173) (lf 98966985670696) (lf 108864805060676) (lf 1286173)) (node (lf 4362592311) (lf 1080959575597105182) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 9298077857433082495048) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577667257) (lf 1062968269717995608) (lf 16577667257) (lf 16577667257))) (node (node (lf 7046766631) (lf 1144021519413788718) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453641) (lf 1008905279020367912) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 16845438984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 7969732104954111623176) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 7969822180245194080270) (lf 10134610055)) (node (lf 12282388627) (lf 1135019264605519939) (lf 12282388627) (lf 12282388627)) (node (lf 14966988943) (lf 9298239971626505338924) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091627) (lf 1130512368188047382) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 118757322850326) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 7379508363183486566428) (lf 12953526453) (lf 12953526453)) (node (lf 119311441649815) (lf 8855446060660679245876) (lf 119311441649815) (lf 119311441649815)) (node (lf 132506990739664) (lf 1130512371275055172) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 15101075613) (lf 138549404860456) (lf 114362497499206) (lf 15101075613)) (node (lf 1581121) (lf 1080963973643681822) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 9298239989218691383372) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 1071986464089030764) (lf 2056435) (lf 2056435))) (node (node (lf 11745468587) (lf 1135014320561684532) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 963880277192015912) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1044920335097200652) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 7305793433487435923464) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 118756383326216) (lf 1204359)) (node (lf 1062952877763674252) (lf 1144014371850010678) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769540) (lf 6641611587432091074604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 972862741193359374) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3187075) (lf 7231871355800711905300) (lf 11476787339)) (node (lf 134702322458773) (lf 1144037463741677664) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 8265006131814288850990) (lf 6510223433) (lf 6510223433)) (node (lf 9298226494919463764140) (lf 1130512369127571492) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447049751) (lf 107214597963806) (lf 127554355527716) (lf 47832447049751)) (node (lf 1466523) (lf 9371909845535072895004) (lf 1466523) (lf 1466523)) (node (lf 6510288969) (lf 8265105215404137693238) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 936857584546742342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413499013) (lf 1080958479508570156) (lf 99517413499013) (lf 99517413499013)) (node (lf 6778626117) (lf 1144031961552699422) (lf 6778626117) (lf 6778626117)) (node (lf 1585320401457315920) (lf 738675560167014408) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1148555359906676926) (lf 5534662808028219293704) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 7674512144379207122956) (lf 2483200005)) (node (lf 1071952929991475342) (lf 1135014321366990912) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162629) (lf 7084369473998944649260) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 828747553519894548) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918828892453707914) (lf 131954482479139) (lf 8560226080294565445652) (lf 918828892453707914)) (node (lf 101717107957927) (lf 1144000075715035164) (lf 101717107957927) (lf 101717107957927)) (node (lf 712787) (lf 8855446057362144362542) (lf 712787) (lf 712787)) (node (lf 16175194287) (lf 972868789379727398) (lf 16175194287) (lf 16175194287))) (node (node (lf 5973155849) (lf 131948912074782) (lf 9002893914660080746552) (lf 5973155849)) (node (lf 8389107741) (lf 918828887084204062) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 9298077853035035983936) (lf 1810635) (lf 1810635)) (node (lf 16577650871) (lf 1130531063778312272) (lf 16577650871) (lf 16577650871))) (node (node (lf 127005875298439) (lf 918829992434565166) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512007) (lf 819750793317302312) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 1130522262853320712) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 9002677715489687502856) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 118756651761676) (lf 2617319431)) (node (lf 532525) (lf 1144024264971190339) (lf 532525) (lf 532525)) (node (lf 130305886822541) (lf 9371846803936382615596) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1107970730417373204) (lf 1941613) (lf 1941613))) (node (node (lf 106505) (lf 878301993364799516) (lf 7674674279463350894614) (lf 106505)) (node (lf 31339772813353) (lf 8855211860285916020764) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254343) (lf 7527172400960118521908) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194665) (lf 1044936279022436408) (lf 7584194665) (lf 7584194665))) (node (node (lf 10478164998020038606860) (lf 105564055535656) (lf 9076734940747651481668) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 864790088797028382) (lf 4228309039) (lf 4228309039)) (node (lf 8389402717) (lf 9371909869724328706120) (lf 8389402717) (lf 8389402717)) (node (lf 15638143161) (lf 1130538760896692312) (lf 15638143161) (lf 15638143161))) (node (node (lf 3825541157) (lf 900818892459933748) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852101) (lf 918834384642424872) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 698140415009931276) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 6789149491433807593480) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 7969930266636251168782) (lf 13355901063)) (node (lf 1482805) (lf 1144026468625399884) (lf 1482805) (lf 1482805)) (node (lf 14966907023) (lf 7084360467899201519662) (lf 14966907023) (lf 14966907023)) (node (lf 139104127639725) (lf 972859991139221526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 434197) (lf 1134992876326379548) (lf 6789149506826970382372) (lf 434197)) (node (lf 499739) (lf 7379517370382741323804) (lf 499739) (lf 499739)) (node (lf 135804116066455) (lf 9372026952319524274228) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 972885282054144068) (lf 16443662547) (lf 16443662547))) (node (node (lf 1835200) (lf 783720896249823267) (lf 129755660517446) (lf 1835200)) (node (lf 12953559225) (lf 918839882200645662) (lf 12953559225) (lf 12953559225)) (node (lf 8523620447) (lf 9371954913417183887446) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347516) (lf 16846258284) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8633859947400709554314) (lf 864791194952532022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013063) (lf 1144024264971190312) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547845) (lf 1071941932861472780) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 9002893888271801679880) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3293515) (lf 129751499767816) (lf 1335435)) (node (lf 3154468903) (lf 900827140743299136) (lf 3154468903) (lf 3154468903)) (node (lf 8560262142083443769480) (lf 7895990184446622285868) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1062934733740933134) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167620109) (lf 3416479) (lf 7674674278363839266836) (lf 5167620109)) (node (lf 9002839869819446395028) (lf 1144046255204073539) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 7896107279136445759534) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574823) (lf 1062939682415673380) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117659959222418) (lf 109955995164702) (lf 101166210285606) (lf 117659959222418)) (node (lf 2056347) (lf 100059182333982) (lf 2056347) (lf 2056347)) (node (lf 15101272265) (lf 8855446061760190873654) (lf 15101272265) (lf 15101272265)) (node (lf 69826975260727) (lf 1044943975603830854) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1026915284114751620) (lf 1135014320024813612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 1135039055815114782) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961617) (lf 828747552714588168) (lf 123709890961617) (lf 123709890961617)) (node (lf 3219847) (lf 7674485120582419595272) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 82472767504396) (lf 10000343173)) (node (lf 3154485289) (lf 918844288233209928) (lf 3154485289) (lf 3154485289)) (node (lf 100344827939109294114947140) (lf 8264961094718503436332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 1130511268542185492) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080497675) (lf 89620666974236) (lf 118757188632596) (lf 2080497675)) (node (lf 100617327796375) (lf 900805692213231644) (lf 100617327796375) (lf 100617327796375)) (node (lf 1089988771729391762) (lf 9372080992216517935150) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114718439) (lf 1062940781927301158) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832359645192) (lf 138551552344094) (lf 114361557975096) (lf 10330573028832359645192)) (node (lf 16980123837) (lf 1135001672419213342) (lf 16980123837) (lf 16980123837)) (node (lf 1827019) (lf 9371909865326282195008) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 1130534362313244752) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1035927981061849222) (lf 1008901984982138926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 1008901980485435432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 7231799291609604079624) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 6124994650483552600078) (lf 4764852231)) (node (lf 7583834153) (lf 1008918477656555596) (lf 7583834153) (lf 7583834153)) (node (lf 8707854109071898132620) (lf 9298077842039919706156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930661) (lf 738675561106538518) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1225023080049508360) (lf 900809546141335580) (lf 107762206408726) (lf 1225023080049508360)) (node (lf 3825655849) (lf 6715398554930970476572) (lf 3825655849) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 9371846808334429126708) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107217) (lf 1071957876786708536) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14832607389) (lf 112155286634531) (lf 9076843027138708570180) (lf 14832607389)) (node (lf 8523341871) (lf 1008905279020367902) (lf 8523341871) (lf 8523341871)) (node (lf 761885) (lf 9298239987019668127816) (lf 761885) (lf 761885)) (node (lf 1108019664322756792) (lf 1062977065811017832) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 57728185999397) (lf 963869287243235380) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 1135007169977434152) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 882790748511567884) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 9002758780282980319240) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598025) (lf 3211631) (lf 129751902421006) (lf 598025)) (node (lf 33538661720085) (lf 1080981571400237142) (lf 33538661720085) (lf 33538661720085)) (node (lf 999913480043151502) (lf 8855247898978539700270) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057823917) (lf 1062934734277804054) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 810733704834072708) (lf 1144021518205829148) (lf 91270471270436) (lf 810733704834072708)) (node (lf 1007679) (lf 7379562406379015110684) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 8855301946572114755638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 1062957274601717828) (lf 16309182643) (lf 16309182643))) (node (node (lf 352291) (lf 864785697394393132) (lf 8707908152260916215888) (lf 352291)) (node (lf 581699) (lf 1008916274136809502) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 9372026976508780085344) (lf 8523603999) (lf 8523603999)) (node (lf 1139548161054703836) (lf 16375832692) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3020201997) (lf 918834390481076278) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125705) (lf 1135019264605519912) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 10403020812) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 7969885227341442498568) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 8560226073697495678984) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 1008913531129298998) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 1144031961552699432) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 738675560569667598) (lf 7986864231) (lf 7986864231))) (node (node (lf 109960357789828) (lf 3482023) (lf 7674521155976508391444) (lf 109960357789828)) (node (lf 134702591025331) (lf 1080987066810892384) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 7896026214343152943150) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 10403102742) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 98966516703364) (lf 95668450738206) (lf 101166076067876) (lf 98966516703364)) (node (lf 1548443) (lf 9298059818845317169180) (lf 1548443) (lf 1548443)) (node (lf 5973401673) (lf 9298059833138968330294) (lf 5973401673) (lf 5973401673)) (node (lf 7852564533) (lf 1130537660042870852) (lf 7852564533) (lf 7852564533))) (node (node (lf 1466531) (lf 918828887084204067) (lf 135253889826896) (lf 1466531)) (node (lf 1663171) (lf 1008918473160097822) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 1130480481410842632) (lf 17114587351) (lf 17114587351)) (node (lf 69826975227999) (lf 5534653800828964536328) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1089541) (lf 3539277) (lf 7969633027961332547596) (lf 1089541)) (node (lf 25841409253391) (lf 1008911876090257472) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 7084360466799689891884) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 10403037198) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 3359103) (lf 7969876226739257507860) (lf 95118293049477)) (node (lf 31339772698647) (lf 774704900767727644) (lf 31339772698647) (lf 31339772698647)) (node (lf 16175079633) (lf 7896125293534955274286) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735787) (lf 828753601303609382) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5972877333) (lf 117658683621406) (lf 8560262118987189125158) (lf 5972877333)) (node (lf 4362575901) (lf 131948911853598) (lf 4362575901) (lf 4362575901)) (node (lf 778323) (lf 7896107289032050409536) (lf 778323) (lf 778323)) (node (lf 16577880279) (lf 1130534361642156102) (lf 16577880279) (lf 16577880279))) (node (node (lf 88858040197222780681601030) (lf 878300895061114926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 900814488306286632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843877) (lf 891787497707888648) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 6124985639985762959368) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 7674674273965792755724) (lf 13221601413)) (node (lf 7583686697) (lf 1008916280780783688) (lf 7583686697) (lf 7583686697)) (node (lf 130306155323595) (lf 8265006130714777223212) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992019110461640) (lf 1130522263658627092) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95667109314694) (lf 783712101566103580) (lf 134150351650836) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 6641602571436743295004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262711205956) (lf 9371765743541136310324) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1974385) (lf 1130538757541249062) (lf 1974385) (lf 1974385))) (node (node (lf 1286299) (lf 107213926793256) (lf 7674737355146901635140) (lf 1286299)) (node (lf 16980091053) (lf 918829986595848222) (lf 16980091053) (lf 16980091053)) (node (lf 1728667) (lf 7896125307828606435400) (lf 1728667) (lf 1728667)) (node (lf 16577896633) (lf 16846028880) (lf 16577896633) (lf 16577896633))) (node (node (lf 57727112241189) (lf 1135002774548742190) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 900818886352863272) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1107970729612066824) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 82472499068936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 8560036925811680657422) (lf 10134560903)) (node (lf 12282405043) (lf 1080976073842098252) (lf 12282405043) (lf 12282405043)) (node (lf 16040730823) (lf 9371909854331165917228) (lf 16040730823) (lf 16040730823)) (node (lf 68726792429645) (lf 882787994900324374) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013723795) (lf 963856087936163868) (lf 8560226081394077073430) (lf 12013723795)) (node (lf 106115288719541) (lf 9297942725255005323292) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 8265105214304626065460) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587536) (lf 16845832248) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777399830) (lf 123158389325864) (lf 7969930297422576746566) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 918834384642424862) (lf 12819292335) (lf 12819292335)) (node (lf 16980386013) (lf 9371909871923351961676) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 1130538761970434152) (lf 1040507) (lf 1040507))) (node (node (lf 57728185999369) (lf 1080971125033140276) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 1008911876090232872) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 1130517865075179532) (lf 15906709733) (lf 15906709733)) (node (lf 3506485) (lf 7969822176946659196936) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 9076734907762302648328) (lf 1335429)) (node (lf 846771849111306380) (lf 1080971125167358006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311039013001) (lf 1135039055815114792) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 1130511268139532302) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 3277175) (lf 6789140490831622602772) (lf 1006739467)) (node (lf 134702591025317) (lf 1135030264486920288) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 9371765740242601426990) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167084) (lf 882795697320525860) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3691241495) (lf 98960543219742) (lf 114360215797796) (lf 3691241495)) (node (lf 1564827) (lf 9371864809538799108124) (lf 1564827) (lf 1564827)) (node (lf 6510288969) (lf 8855355989767643299894) (lf 6510288969) (lf 6510288969)) (node (lf 16980549861) (lf 13154607172) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274378863047984037892) (lf 1008900885470511148) (lf 129757942218856) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 1008923970718318622) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 1130484879457419272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 7969624018563054534664) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 6789068428839538032652) (lf 4630585349)) (node (lf 131404458745999) (lf 1080971125838446656) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 8855247897879028072492) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 1130493676355878932) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 774704907278172292) (lf 3506559) (lf 8560181044298291658772) (lf 774704907278172292)) (node (lf 93694038668630720082395158) (lf 963856087935860764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353737) (lf 8855401021365870575662) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058031) (lf 891803996086911014) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825377289) (lf 123151745310750) (lf 7674728341350577111096) (lf 3825377289)) (node (lf 8389107765) (lf 810742494416699422) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 9371846814931498893376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783927) (lf 972891879123910736) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811120685952352403462) (lf 864786790463569966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 1080958476085461032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 1130517864806744072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 7674512142180183867400) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7969930265536739541004) (lf 7231862348606289805445)) (node (lf 4362444841) (lf 1080973874818842696) (lf 4362444841) (lf 4362444841)) (node (lf 114912724033677) (lf 8265042159511796252716) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1130533258775068692) (lf 15906726091) (lf 15906726091))) (node (node (lf 122889) (lf 878300893853155356) (lf 8560036930209727168534) (lf 122889)) (node (lf 9076653868811560468630) (lf 7527046286976412385308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262308438036) (lf 8855301945472603127860) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 62129856913489) (lf 1130517868027969592) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478020865789331144716) (lf 107214463729704) (lf 7969930296323065118788) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 1135002771930857502) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 9371864833728054919240) (lf 1810525) (lf 1810525)) (node (lf 16443580633) (lf 1130533263338471512) (lf 16443580633) (lf 16443580633))) (node (node (lf 31338833174537) (lf 819754099167117364) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 1080962874132037672) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 8560027915313891016712) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 101164599672846) (lf 11208351879)) (node (lf 16308953267) (lf 1135019269370642508) (lf 16308953267) (lf 16308953267)) (node (lf 16040730767) (lf 9372026947921477763116) (lf 16040730767) (lf 16040730767)) (node (lf 132507057873101) (lf 936833944711200790) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 1080949679992627228) (lf 127553416003606) (lf 1220629)) (node (lf 105565532897460) (lf 7527082315773431414812) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415255) (lf 9298167918430513791028) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913395) (lf 936856485035114564) (lf 7986913395) (lf 7986913395))) (node (node (lf 1573020) (lf 138551552344104) (lf 8560262136579375169606) (lf 1573020)) (node (lf 4362575929) (lf 1135007169977434142) (lf 4362575929) (lf 4362575929)) (node (lf 16980353181) (lf 9372026965513663807564) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 1130534364192292972) (lf 2056427) (lf 2056427))) (node (node (lf 11611234443) (lf 1144013272338382900) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 1008916274136809512) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 1130531059214909452) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 7674728314962298044424) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 9003056017858387312648) (lf 1335431)) (node (lf 8707709974640019669132) (lf 1144014369366499382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7969930299079227113608) (lf 6715398563727063498796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 1130522263255973902) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7969741118750436147220) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 1135039058432458864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965257) (lf 8855301942174068244526) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 972867689868099620) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145159) (lf 105564055535646) (lf 129753378816036) (lf 118209782145159)) (node (lf 2056371) (lf 94560953106462) (lf 2056371) (lf 2056371)) (node (lf 123709622509769) (lf 8855401025763917086774) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 1130517868967493702) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 125906229502117) (lf 1080971124496269356) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167947781) (lf 1080987063388209182) (lf 5167947781) (lf 5167947781)) (node (lf 1585320401323098192) (lf 1130493675550572552) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9408965512754617893054) (lf 6124958618387998687240) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 7969660049559096819724) (lf 4630683653)) (node (lf 1071961176664260750) (lf 1144019866924638272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 7379517379178834346028) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960348811304) (lf 1130504671472320532) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7527046286980775231620) (lf 89620666892316) (lf 114359142055956) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 774704900767809564) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 9371954891426951331886) (lf 16309215443) (lf 16309215443)) (node (lf 17114718443) (lf 1130522264866586662) (lf 17114718443) (lf 17114718443))) (node (node (lf 1261038683465875464) (lf 131954482479134) (lf 107764488110136) (lf 1261038683465875464)) (node (lf 12953559221) (lf 963864884028997662) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 9371864829330008408128) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 1062963871671484496) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819750800901554310) (lf 918841538044854318) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 864786790262095912) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 1044920334828765192) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 81372987424776) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 129751768203276) (lf 4764803079)) (node (lf 7583834157) (lf 1144024269602144328) (lf 7583834157) (lf 7583834157)) (node (lf 8707854109071898132676) (lf 7896125292435443646508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930667) (lf 1130538756333289492) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5435924489) (lf 864780749122306076) (lf 101165136543766) (lf 5435924489)) (node (lf 3825655861) (lf 9297933718055750565916) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 8265042163909842763828) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194641) (lf 1130531062167699512) (lf 7584194641) (lf 7584194641))) (node (node (lf 85837127663780156267462668) (lf 107215269134376) (lf 114362363281476) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 900818886352863262) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 8855446071655795523656) (lf 6510321693) (lf 6510321693)) (node (lf 135256306680024) (lf 14496784472) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 2751766537) (lf 900827139937992756) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 963870381587218472) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 738675560435449868) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 7674593206973476683784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 114358739402766) (lf 13356032135)) (node (lf 31339638464533) (lf 1008923970718318659) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040648847) (lf 7379508373079091216430) (lf 16040648847) (lf 16040648847)) (node (lf 130307900154029) (lf 1130522263792844822) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3557007381) (lf 1135014318951071772) (lf 7969741127546529169444) (lf 3557007381)) (node (lf 1007677) (lf 7527091322972686172188) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571270) (lf 9372080995515052818484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 1130522266879852612) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033958556) (lf 783720904101576748) (lf 134153707094086) (lf 15033958556)) (node (lf 106115624304824) (lf 963875879145439262) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338079) (lf 9298239994716249522262) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675216444) (lf 1130537662861443182) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1417261) (lf 878307492667850806) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 963882476215304232) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1130534357749841932) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 9076680864566774104072) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3375437) (lf 130851011411976) (lf 1597579)) (node (lf 3154468879) (lf 918839882200670272) (lf 3154468879) (lf 3154468879)) (node (lf 8560262142083443753096) (lf 8264925065921484406828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1130533258372415502) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167751181) (lf 3441021) (lf 9002839851673342902292) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 1144046259834699888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 8265042160611307880494) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574767) (lf 1130533259848810532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870385950048390) (lf 109964249595934) (lf 107763280150566) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 109955994943518) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123159866687688) (lf 9298167919530025418806) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162455) (lf 1130531063107223622) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1026919682161262724) (lf 1144008871808360492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878649893058) (lf 1144046255204073502) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101305049) (lf 1130504670667014152) (lf 15101305049) (lf 15101305049)) (node (lf 3293443) (lf 7969633025762309292040) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 6789140486433576091660) (lf 11074084997)) (node (lf 4362461229) (lf 963880282359513160) (lf 4362461229) (lf 4362461229)) (node (lf 100344237589254090412032012) (lf 8855256905078282829868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 891797948303196180) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080497671) (lf 107212853018652) (lf 127553281785876) (lf 2080497671)) (node (lf 135801968418967) (lf 918820090991149084) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852466245) (lf 7379517383576880857140) (lf 7852466245) (lf 7852466245)) (node (lf 140203773452463) (lf 1130533259983028262) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261056277933637640) (lf 139648916504606) (lf 118759604551736) (lf 1261056277933637640)) (node (lf 12685058221) (lf 1144008871808172062) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 8855446067257749012544) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 1130537660848177232) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8486322024707295297670) (lf 1008901980485607470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1080959575597105192) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 1071941932593037320) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 7305586267904576503816) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 7674521152677973508110) (lf 2617434119)) (node (lf 925737) (lf 1008918473160097859) (lf 925737) (lf 925737)) (node (lf 8707854107422429315212) (lf 9371864818334892130348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662989) (lf 747682760361295894) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1204243) (lf 900805692213452828) (lf 7674737329858134196246) (lf 1204243)) (node (lf 35737953542185) (lf 7379481341585722294300) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151126) (lf 7896125296833490157620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 1130534360702631992) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 103914386137229) (lf 112163272884264) (lf 127556503011396) (lf 103914386137229)) (node (lf 8523341855) (lf 1080962874132037662) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 9372026963314640552008) (lf 8389369933) (lf 8389369933)) (node (lf 135255501242552) (lf 1130533264412213352) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 57727112224777) (lf 963869282075697204) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1144014369366392872) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1130511268005314572) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 91268592222216) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4899282953) (lf 3244399) (lf 134149948997646) (lf 4899282953)) (node (lf 64324987297813) (lf 1135024762163740739) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071971074081079438) (lf 9297969756748374245422) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104396091597) (lf 1130533258909286422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 85771907383428) (lf 10939072542) (lf 7231952429390097743908) (lf 85771907383428)) (node (lf 94905178124558540946620442) (lf 7527172387765978988572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061472918) (lf 7527172402059630149686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 1130533261996294212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 864785690951942188) (lf 9076843033735778336848) (lf 417827)) (node (lf 614467) (lf 1080973869248479262) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 9372081019704308629600) (lf 15101321431) (lf 15101321431)) (node (lf 1139548161054703804) (lf 16846323828) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7315234853) (lf 963870386754863158) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 1144026463994478632) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 16845471756) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 8560181037701221892104) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 8707800026287440527368) (lf 1106053)) (node (lf 130303739125901) (lf 1080963973643681827) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 1080987063388209192) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 747682759824424974) (lf 7449927751) (lf 7449927751))) (node (node (lf 109960357789828) (lf 3211639) (lf 7969669061156398088212) (lf 109960357789828)) (node (lf 99517816152213) (lf 1080987068958376032) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 8264961095818015064110) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 16845553686) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 95662008287262) (lf 7969876235535350530084) (lf 1237015)) (node (lf 2056381) (lf 9371846795140289593372) (lf 2056381) (lf 2056381)) (node (lf 729175) (lf 9371846809433940754486) (lf 729175) (lf 729175)) (node (lf 16980549875) (lf 1107993270875504708) (lf 16980549875) (lf 16980549875))) (node (node (lf 1351717) (lf 918828892922937388) (lf 127557845188696) (lf 1351717)) (node (lf 1728707) (lf 1080976068271767582) (lf 1728707) (lf 1728707)) (node (lf 2089183) (lf 698136016694919176) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 6789032397843495747592) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3178833) (lf 78074720927756) (lf 872488965)) (node (lf 61026049777679) (lf 1008913531800387648) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 7379508371979579588652) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 16845488142) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 3383707) (lf 8560172037099036901396) (lf 112710479093893)) (node (lf 65424767508519) (lf 783712100156686364) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 8855355985369596788782) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 1130504672680280102) (lf 16175194347) (lf 16175194347))) (node (node (lf 3825393673) (lf 117653516083230) (lf 118758396592166) (lf 3825393673)) (node (lf 8389140541) (lf 138546786926622) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 8265042170506912530496) (lf 778315) (lf 778315)) (node (lf 16577880247) (lf 13288824902) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952419553314) (lf 819750800632234030) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 918828887084204072) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 891797947497889800) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 6789068426640514777096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 101164465455116) (lf 11074183301)) (node (lf 532527) (lf 1080973869248479267) (lf 532527) (lf 532527)) (node (lf 130305886871749) (lf 8855301941074556616748) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1044920335634071572) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739465) (lf 878297595318222876) (lf 6789140491931134230550) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 6715389547731715719196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544200349672228290580) (lf 7379562419573154644020) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 62129856946281) (lf 16845684774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 95668450738216) (lf 7969885260326791331908) (lf 1269907)) (node (lf 16980091037) (lf 963865983540641822) (lf 16980091037) (lf 16980091037)) (node (lf 2056395) (lf 8265060189303468556360) (lf 2056395) (lf 2056395)) (node (lf 16577798361) (lf 1044953871208480856) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825541159) (lf 1135002771931029550) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852103) (lf 918833285130780712) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 6125057697579801018376) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3506533) (lf 91268994875406) (lf 11208302727)) (node (lf 12148170899) (lf 1135019264605519907) (lf 12148170899) (lf 12148170899)) (node (lf 14027382927) (lf 8855446056262632734764) (lf 14027382927) (lf 14027382927)) (node (lf 68726792233005) (lf 882790749182656534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 1008892084880957468) (lf 8781587010278994346006) (lf 14161207443)) (node (lf 12416639157) (lf 9371729701549977747484) (lf 12416639157) (lf 12416639157)) (node (lf 122610110881943) (lf 8855401024664405458996) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507124990160) (lf 891820483057057819) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10551960982613777399822) (lf 131948911853603) (lf 8560226107782356140102) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 963870381587218462) (lf 17114325175) (lf 17114325175)) (node (lf 15101304989) (lf 8855446073854818779212) (lf 15101304989) (lf 15101304989)) (node (lf 2072827) (lf 15570526312) (lf 2072827) (lf 2072827))) (node (node (lf 1400875) (lf 1135006073083625524) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 1080969471201902632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 972862741059141644) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 8560117987306438590472) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 114358336749576) (lf 1597573)) (node (lf 1062952877763674276) (lf 1135007172595253302) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 1144046255204073512) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 891797947900542990) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3342711) (lf 8707601874500905631764) (lf 9597722763)) (node (lf 134702591025301) (lf 1144037461594194016) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965261) (lf 7379562416274619760686) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 1130511269615927332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838725143) (lf 100066497314846) (lf 8560262117887677497380) (lf 5838725143)) (node (lf 2056383) (lf 8855401011470265925660) (lf 2056383) (lf 2056383)) (node (lf 794713) (lf 9298077847537477845046) (lf 794713) (lf 794713)) (node (lf 16980549813) (lf 13154345028) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274414891845003001860) (lf 1008900880973979692) (lf 134156257230956) (lf 88255274414891845003001860)) (node (lf 42336097181701) (lf 1080981565829988382) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457348696) (lf 698140414741495816) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555360443678910) (lf 76974940848136) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 7231790286609372577804) (lf 2483134469)) (node (lf 855780147877691534) (lf 1135012670153392192) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710789) (lf 9297969755648862617644) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040680) (lf 747682760227078164) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 918820095354028164) (lf 3539327) (lf 108861583835156) (lf 918820095354028164)) (node (lf 93696104730989123407855654) (lf 1080949679992324124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 9298122879135705120814) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114734831) (lf 936839992360697894) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972860937) (lf 123158389325854) (lf 7969876246530466807864) (lf 5972860937)) (node (lf 4094009373) (lf 819749693805658142) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 7896125303430559924288) (lf 1827037) (lf 1827037)) (node (lf 16577781975) (lf 1130522267685158992) (lf 16577781975) (lf 16577781975))) (node (node (lf 100617059360903) (lf 878307492130979886) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 1144008871808172072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892581) (lf 972852292208517128) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 7969660047360073564168) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3408225) (lf 8707800028486463782924) (lf 1105927)) (node (lf 368681) (lf 1135017065582231619) (lf 368681) (lf 368681)) (node (lf 130306155323533) (lf 8855337969871575646252) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 1071941933398343700) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435940873) (lf 819744752848519196) (lf 91269531746326) (lf 5435940873)) (node (lf 1515577) (lf 7895981168451274506268) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711091220) (lf 9298023803242437673012) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 7584211049) (lf 972878684984377400) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164980977407000588) (lf 100066497314856) (lf 8560226106682844512324) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 1144009971319816222) (lf 4362592287) (lf 4362592287)) (node (lf 794717) (lf 8855401035659521736776) (lf 794717) (lf 794717)) (node (lf 16443580601) (lf 1071975468972752984) (lf 16443580601) (lf 16443580601))) (node (node (lf 57728185999399) (lf 864790095440904244) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 1144013269854748712) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 698139315498287116) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 9002749773083725561864) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 107761669537806) (lf 13355835527)) (node (lf 16308920467) (lf 1144026466477916236) (lf 16308920467) (lf 16308920467)) (node (lf 16040681671) (lf 9372080991117006307372) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873069) (lf 1130517865746268182) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3557007381) (lf 1080971123422527516) (lf 129752439291926) (lf 3557007381)) (node (lf 516157) (lf 7896017197248293535772) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 9371954894725486215220) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896979) (lf 1130517868833275972) (lf 7986896979) (lf 7986896979))) (node (node (lf 1835164) (lf 139648916504616) (lf 118760544075846) (lf 1835164)) (node (lf 1441187619047702584) (lf 1144014369366392862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 9372081008709192351820) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 1099008061853302892) (lf 2072701) (lf 2072701))) (node (node (lf 15772000427) (lf 1144013269854871604) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1080973869248479272) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 1062934733606715404) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 7969876220142187741192) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 9076842994153359736840) (lf 1597575)) (node (lf 1062952877763625100) (lf 1144021519950659638) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560226109437932765320) (lf 7084333445201925619756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 1044920335231418382) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3375485) (lf 8560036929110215540756) (lf 1155085)) (node (lf 9002857885867424759972) (lf 1135039055815114819) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7584096337) (lf 9298023799943902789678) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 1044925283906158628) (lf 1957999) (lf 1957999))) (node (node (lf 100065692762246) (lf 105557613084702) (lf 134151425392676) (lf 100065692762246)) (node (lf 1400987) (lf 95660598951966) (lf 1400987) (lf 1400987)) (node (lf 15101272279) (lf 9298122883533751631926) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 972886377069330459) (lf 2023543) (lf 2023543))) (node (node (lf 810742502000967812) (lf 1135001675037114412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 1135030259721961502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321433) (lf 747682759421771784) (lf 15101321433) (lf 15101321433)) (node (lf 3187075) (lf 6789041405042750504968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 8559955859918876213260) (lf 4630814725)) (node (lf 1071961176664227982) (lf 1144021520621748288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162573) (lf 7527091331768779194412) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960214593576) (lf 882786895388696596) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 918828892453707908) (lf 85766403506204) (lf 8560262109091584475156) (lf 918828892453707908)) (node (lf 101717107859607) (lf 783712100156768284) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 9298239972726016966702) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 1044926383417786406) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261056275651919880) (lf 138549404860446) (lf 108863999754296) (lf 1261056275651919880)) (node (lf 12953559213) (lf 1008900880973791262) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 8855401031261475225664) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 1130533262801600592) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1035927981531652258) (lf 963865983540813870) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503909063) (lf 900815587817930792) (lf 15503909063) (lf 15503909063)) (node (lf 1876131) (lf 1130531058946473992) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 6051207670890045292552) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 7674512145478718750734) (lf 1543626759)) (node (lf 925741) (lf 963882476215304259) (lf 925741) (lf 925741)) (node (lf 8117504253868195217548) (lf 8265060173910305767468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 10403086356) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 663565) (lf 864776894858919964) (lf 7674728322658879438870) (lf 663565)) (node (lf 35737953558569) (lf 9371720694350722990108) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426915254295) (lf 8855337974269622157364) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161873) (lf 1062950677531951160) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537312397) (lf 109962102112296) (lf 8560262135479863541828) (lf 10537312397)) (node (lf 8523341879) (lf 918833285130780702) (lf 8523341879) (lf 8523341879)) (node (lf 761933) (lf 9298167929425630068808) (lf 761933) (lf 761933)) (node (lf 135256306679992) (lf 14496522328) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7046766629) (lf 918833290969448500) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 1008906378532012072) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 747682759690207244) (lf 7852630117) (lf 7852630117)) (node (lf 3260711) (lf 7969741112153366380552) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3342701) (lf 118756785979406) (lf 1122313)) (node (lf 64325255864357) (lf 1008923977362178134) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040845455) (lf 7896017207143898185774) (lf 16040845455) (lf 16040845455)) (node (lf 139104396091621) (lf 1044920335768289302) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516339626131) (lf 1144003926019784732) (lf 8560036937906308562980) (lf 99516339626131)) (node (lf 516147) (lf 8264961085922410414108) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 7379562420672666271798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 1044942876092203076) (lf 16577880275) (lf 16577880275))) (node (node (lf 303139) (lf 878297596391964716) (lf 8560262142076933308496) (lf 303139)) (node (lf 1597507) (lf 918844280247222302) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 9372026971011221946454) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050138345532) (lf 1130538762373087342) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3020251173) (lf 900819991971561526) (lf 3020251173) (lf 3020251173)) (node (lf 114912455614601) (lf 1008918473160097832) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 1098963530625744908) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 107761266884616) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335443) (lf 3391821) (lf 134149546344456) (lf 1335443)) (node (lf 3154436111) (lf 918841539252813888) (lf 3154436111) (lf 3154436111)) (node (lf 1663051) (lf 8855220876281263800364) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1071941932995690510) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3473789) (lf 101165002326036) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 1144052854756982908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948557) (lf 8855337970971087274030) (lf 16174948557) (lf 16174948557)) (node (lf 69826438324271) (lf 1071946881670430756) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117659959222406) (lf 112161125400606) (lf 9002902911963730853926) (lf 117659959222406)) (node (lf 1548349) (lf 112155286634526) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 9372026953419035902006) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 1062958374113345606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 1144021519279570988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 1144052852273938462) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305041) (lf 882780298318929928) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 8559928836122088685576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 8707601870102859120652) (lf 13221568645)) (node (lf 385069) (lf 963880277192015939) (lf 385069) (lf 385069)) (node (lf 100344827939109294114947084) (lf 9371765739143089799212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145189) (lf 936833944576983060) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154370575) (lf 774708756574732316) (lf 129752305074196) (lf 3154370575)) (node (lf 105015642742935) (lf 963856087935942684) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973254165) (lf 7527091336166825705524) (lf 5973254165) (lf 5973254165)) (node (lf 16040911023) (lf 1071947981182058534) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261056277933621256) (lf 139646432993310) (lf 129754720993336) (lf 1261056277933621256)) (node (lf 12685058205) (lf 810743593928343582) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 9298239982621621616704) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 1130538760359821392) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2751782949) (lf 1008913530592428078) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453701) (lf 1135002771930857512) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 7674521149379438624776) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 7969669057857863204878) (lf 4764917767)) (node (lf 925761) (lf 1008918479804039244) (lf 925761) (lf 925761)) (node (lf 8707854109071898083468) (lf 8265105209906579554348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 1130494776001740822) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 900827138327379996) (lf 8560181045397803286550) (lf 10134659219)) (node (lf 4362543157) (lf 7895990175650529263644) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 8855355988668131672116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856721) (lf 1130537659237564472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8117414155484147122316) (lf 117660831105064) (lf 129755526299716) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 1135006070465789982) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 9372081006510169096264) (lf 6241755165) (lf 6241755165)) (node (lf 134155989614776) (lf 1071984265065775208) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3825541129) (lf 1008905279020490804) (lf 3825541129) (lf 3825541129)) (node (lf 57730333810761) (lf 900825483422728232) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 891797947766325260) (lf 7852564517) (lf 7852564517)) (node (lf 3375413) (lf 7231952413996934955016) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4899282953) (lf 3285391) (lf 6124994653782087483412) (lf 4899282953)) (node (lf 93089501971846011145191444) (lf 1135024766928781398) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978771065159822) (lf 9371756733043346669614) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104396091565) (lf 1071941933532561430) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 98966516703378) (lf 13086556190) (lf 7969822192339821985828) (lf 98966516703378)) (node (lf 1564861) (lf 7896107269240841109532) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 7896107283534492270646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 1071964473856475204) (lf 2007157) (lf 2007157))) (node (node (lf 1351843) (lf 900814488306286627) (lf 127557308317776) (lf 1351843)) (node (lf 680003) (lf 1135017065582231582) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 9372081028500401651824) (lf 1843423) (lf 1843423)) (node (lf 1139548161054572732) (lf 16846340214) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7315234829) (lf 963870381587324982) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013061) (lf 1008923970718318632) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986815079) (lf 698139315632504846) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 9002902895471056437256) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48a62b9922889030dac0b6447d88fa14ec240487d911621f2974c1ff0bb210e497453058d46220e3ed87f311054c0e01f80828fdb229c3f682fca60315fc2d152ff8bca192c36c868ea5fb0a9496452fb8302475a97cc03b0105223e390888f0fb54bde39982c8a57f018495f52f58e6613ea1d1c38107454bce01d8080a5af150429d84f49007200c44a806125ad4bc601c8080a5df00e404152ed854a06aa972c381008a4b9295fd2bf09ce49ca975c42308fd49ce0bc9272a5d3191c33452e7851e03fa94fc61507060fe494f44e789ce203a972c45307414b8e30386a2a5c3181c1d552df82ae010405752dd8e46172a96dc6f50639223e3f9888ea5b3225442e85ac837706040dd52d7901a49ba961c5e925854b5600c80b4a5a705e402992738c1a49ca968c2b903754b0e1c092c2a59f1ed43e052cd82ba040a965c1790c1a0aac0d552c380924b0a964c1790c1e06aa963c61724394b1644d884f0b194b0e20283a2a583055c02080b6a57f0dec30584d3075921be43787da90b7001c00b885aa57b001c95dc01301f94ace00380132565139e42587d889c7139c271854aa57318cc95bc3ab256b494443452b382ae03f2958c221035113f61c183f124ad13ee27d853909f94abe37885f30b954ab62f99258a5570e0442d52a98082055c93c529985564a62437c7f310de18ba953c60b09b20eb2165c61f00d20eea164c2c906120b2a922c17724894a660bc9298a54b00f4951c069010d4a862e385bb253f13ac1dd529d8016001c08b529b800e046294cc60300ba06aa94bc41101110a7e395872d02350a6e14f830105354a562c183b109e9475e03a91d6a527161c357878ca3c30da48f0411f8072020400880b08237047c009811aa42f1cb490b529182fe010c0cb4695884611ea348c0df01f516c634a85b10d214a3e3008632a51b023c056528b813a413a944c0df02314a1e2d785b10d85224e2f791c49017224c40583aa831b05dc017820103194a1606f8100a507023c0625281811e02c20dec1810c4206f293fc36123c949f61c08563074922ae15888ab0fd722443f5527b870217dc1d25279811e02ba93bc149028a02ba93ac18303da008a939c2a7035549c600a85caa4df183c1d5c37b075549b61bd8061075949ae0c0861d0b95039e07384e3097549a62bf847a8fbb222c3ee52678c6249960d492638fa621a2413d251104d49860f5822ea4bf131492ec89d10632244418525b8d82031423d52598702101c92bc03f074549562e5876b0dee152a44cc17723a206423d0c8990f42213c2c752538aa61dc21cbc379072d0ea61bd83a8a4a3224c405524f854e2f42926c17703191dce3b18772a497019404147718ec61dc2923c76b248d49261bc85d307aa0e5a923c6f30a95491613a85d50066063a921c5d307b218ca049c1eb0126031205bc0df01f902ce0598009016d49063b485850e7a1e4291fc14306aa04340b2523d8662199c3bb47fb90aa215c3fd47818ed20d8c2c087910c320cec2b287810c96041291dc58124731da41b18792a46f15e40a1810f02c648d626e92338f461f0a918c5690f0148be214876d0b0e1ad43c9830b0ca104163b3877f0f021bc42f685ca81ff03fc0058104811705fc01e85f5051a0672044c08b000e0222916c06501111e6e024839e8f3300143cd8798a4571da439187910a721bf2914c5910f12489e452884ca44b04fc911c8510f5f22443d7479586d21e52910c5e90739487e2f58644a43b060415b81baa4371b3c2fe8634a43317540c651fb870647ea90bc3670f1d485619c816ea42705cc2b3816ca42309b418e520f84ca0b12906c0490201482e06f811c8f2b1da43ca52078702481a904c38102fe012c0115207874a126c1d152058bde11441ce4879912621e2901ce211c3e152a900c7cb10d547fe2fb804b0741201e4258806a3fb045c00c80c48f9722543e551fb89d60fcc1dd51f981c20c723e8c047052604023cfc79f0fa102560a48094a3ef026c04e8ad2a3eb186c3118230a3e3158c211849d08ad479e23391f08f7f479c3df51f38d2e08d23d4c7bf0f5221342c851f188ca08d28f7c621037547b60c081bca3d7039408b51e981be045a8f3c8a7109947960f58234a3c720f42c851e18ed2161c3608792a3bf060431181bca3bb0cdc1ba4873911621ca8edc7670f01476644a8802a3af188c0dd51d590e6222c4024837914e20da8e9c7b5109d20f68ce884e9077215c41e47a38f4620ea8e8c80710961f3a8e7c56908b9473619b91b6a3971f8c44887b68f1f1da43c751c99006225443551c786a20d6c64751c58c961a328e1c7e3112222728e0c1eb046146fe3d288a0a37b025c32991b6a3530cbc8d451bb859a0c4411c51b98306061418e51b783d6084a8dac767068a1a243c1519f8ec6467a8d9c7f70f6b226c3da51b1867a08323f0c89b0fc146be1c283870a9546b61318280a35712cc26e51a98ac219843bb51a784ca46960f5833d0639468e0a0856102a14686258854aa33f15843ba485b8be60e8a3fec7c90fa7224c3e947a78f4e1ff23cbc79710b616b28cec89b1131466e3fa9199914e1efa8cbc8ad0f8b215c3e248a5914e22928cac33d041d1e963d287ba8b2b05042aa832502a1164e0a18575069e059228fc5950a3e164a8c9c651062e152a8c8c42908f1) (ReplayFast.packedGroup 6 0x4f6e145819ca7af09dc9eb53d98bc20e5a9ebc5df031d4f561e283aaa7a7185432253d184ca0b1a9d9c07127654f3e31181b8a79b121421a8459174d4f2e1cb91c90c6100be01781fb24994c5e02e82a5262d4f261e1805f25714f1e4188840a78b17d40ce53c3806e0f0c0c79201251d4f061328365058d4efe29784f8a77b00f404353bb8bd6066a9dcc7cb10d618c29dbc0610c1e4ac29b3d3670c614ed601e9376a767185c2f581bb037206748d3819aa76317dc0ce53af8616084a9d6c40d01114eae2fb819aa7530ff404453a7807a065a9d2c58309e94e8e01e8080a7430b3c16482a517a94cce01b9333031d4da6301936888bf180c0e881a888b31164299845ea73f183c030822124c94e7634086e4a613174c9849326a73708ac30e91eca47b08ac91e534da69a4c9a9ccc73f09721be4075531180be4c42327c7070b950246103864f01214e5e1af8374a72b163c3f8884ea727114c1d2539184ca0a520f8c1f10b954e3e29c854108fd4e361b58172a71703ac011538984461a8a95cc6010ba64ae29c3c5b90d15024604881f2a70b47243165383838e215a9c0c58902e54dfe0348080a6fb10cc924537b884611529bcc58902dd4dde0328080a6eb15943bd53738bde1a2a9b8d19326014dbe3da8594a6db17bc1d2536b829605d2976c05d25d9418e88680d120c54da62e986d70c6221a43e99348a64b0eac3669324a6cf21a4928926ea6cb1bdc25d53638ba606aa9b0c5d10c654c9e0189326a6bf4d745bc810d19fd4d76088810f16c54d6e10f81a8a6b300fc2f483a0a54700fc951482b80ce0212402c42308ad18de41588048c6b21a42d2c6370b4a18d29abc8690c594d562f7932ea6a701a48d453519d223a4c2a551bb86ca46ea9a7c5e50db219129a6d1c9268d4d2e8cc8164a693016410f860303514d1e2e98630a68b186c1dd533ba4de139c9645327886a492297ec75f0de21d7293dc05b24f54996932926ea5d3174431b52af8bde0e82953c5390a8211ea94fc5e9074549ee937860f043e4992933d19d0ffd499640892578fb606a291ec61d0371464e2979192a43315fc34a51fd8c460eea8d4c6150775464e299847a914f010499d489b8c06499a448c5cf253d223630192649117180c9934405880a4c0a442c04b24f521fe03591fc90cf1db48c948658702495a431c6cb25d121861c092ae90bf0dec953485780c24bf20bbc177243121563b1923c8f031e0491d4151828205420b0c14302c1059e0a181668ef31d8c3bc419182ee06420c7c177031d054e0a0815282ab05040aa414d828205320a7c141029d05a60a1816882cb050c0b241638286058a0d6c179035906960bc81a4875b0dec1d641a982f206a20d3c179034d1e2e3b2878a8f0f1d943c347ff8ec646a23bac7630ee90ebe1bd83ae8eef1d8c3bb47898eca1e223e3c7ff0f8d1ef63ff87bc8f631ffc3d8484b90ae2152411c85710451fbe42587ee800b212c002480f9096203a410c8851041205e44288168f5722143d547e391221f8a3f8c89b0fe11e7644d879c903f226c40f4819914e20623f3c8a70fcd212643f888c8843222c210482b911620aa2f1c8670bc516b643285ac908f218c2d6484590c216b2421c85f0b5914b6424852c90832114296481b908e14b240cc8410a591fc6421852c8843206421047ef9036108217ec7f105f91e763f782fc800b1e7400253438b821a32970c05b25c14a8603992a0a683019497852c980c24b22165c383059506362ed818c81cf0e1c07352938ed24a4a937c06124dd48c63b39230a48b076c922479b87021e6a902c381240948861c09220a3f701cc8fd53078c2e487a075c14701d51bf63b586fc83e7060c0f9478d8ed21e323c8c7690f211e4e3b48792837306040dc41b7830206da0afc14502bd067e0bf819e833b05fc0ce419982fe06620cdc17f033506d60c081b4873f0e041cf43a587020e92328c76d0ca11dfe3b3877e8efb1d9c3be477b8ece1dea1ddc383077509c60c2827089770e1c25d419782fe065a3c1c7670f05467e199919e87430e041d0439d87020e728f7c07123dd4b1e2c3930690f7187c43d526380e24b1a920c3672481477e03a91dea3ff0e048ff51b58ad246d292bc44d07410c0e188830b0589085e1c092568357180c0bc9263035508461088303042d4cfe363862ca67b1acc374533b82ae03ec99cc0190159499e0e59266a66f0fec1c184e905954cd6325868aa5cb17bc97251a786ca469a3ddc7bb05fa215c3f8533384e604023f9c06725a11f6e3f987daa53f078494f52ed839e4bb208ec4d102394cc6159831ca4cb072c0bc921b04424992997c42308b54cb60318082a4cf05e411086cf24cd4cae01f840724954ca632591908f2b16143ca5327839e49cc931d2630c6547be0c082c123dd4c9695a8630a647150427f532183020ae431081b6a63f108c23c52d183024b4298ec84f105f226c417531186f64c4298dc0e30a954c660bc822703514c5e0bc81aaa5db05e430192eca62b18041d551d78302475a989c0c100454c4626a83aca56305e495851d7856e475a987c5d30bfa1b3c31852c5a58a20ba986c601256d4b4631092d0a617081c18e5309a3924a3a983c6c10f294a7e3698630912b01cc94f447388e6152a43dc38300e613cc1dd485d8d4616b443d889510b9)) (q (ReplayFast.packedGroup 6 0x117477f8439174e075c0df8ebea9ab034c6f954d181e2393a75fcebf1ebe533630b81b8a99314dc2a48149028e482422e880b007a0c1418b8213299207fca6684391832090c5d354cd81a63682982d3050351202e1828317042653a44058305062e084c0a3830d029253b4a6594e5299a08c40c080231bf60514a6854cda9965334a678549028e14fc0a494d50302008c1c18482a9bf088c0628dcca997537ca658deea9db202c1828317042615240a3830d0a6e052422e83810046060411894cf29aa5334a6f94ed1bdd537e0fd81ff1d355356a6a8223043e3afaa6ac5490a7e14dc2a28e070442480aa67c1490189202e1828317042653a41868305062e084ca67880b045e53542a481470a6e0524a7681ff29be5334011838108ba539421c8ea9043e382aa76cdd71b9a375410f81fd2999537ea6a81ff060a0c5c10994d510160c34a67822f1286533c2a481470a6e0524a7781ff299a0914a7494df29e2008c4c986dd08b653b2a78c5490a7e0e0c4ca86dd08f553a60a3814929d1202ea6a8305062e084ca6785490a6e11b422d880b29da53be6eb81bf039637549dd8deaa9db051c0a481ff29ca538c21b92091d5e06fc886480b88ea11b40a3814929da07fca7294e3086e0e049048eaf1e26008c886860f00c216dc0c683a10f920ef440554ed88da051c0a48de30daa53b46ea81fd29ca538c1c0802329d6264aa76c46d028e05240bf92090046538c53294eb8d660312a74c19b02fe16d401154e7869e0dbaa72c1470292261c4c48022a9c7538c21b84331bb5538e6f184391dd95386a7081bf03aa365aa70ce890392364aa6fd4df03ae072c74454df9d2e06fc75b54d5860a0c5c1098147029253540118def02fe3a6c0fd8145117e537c04d8986a9bf37bc2a4853708b611b4a6ec0c91c35535618283170426533c75d8def0a9214dc1c0838308ba3bec78f80310c1e0184a6a8e9b03f617840df8989249a10d43e48f350fa64d6c2368e1aa9ab16d40cd54cf8a92051c29b81490302008c1c085b508ba533c6f794d503363a6aa6dc0d31b7153560a294d383f6534aa67c5370a920e0422e94d5299d53669dc8176a9ab14dc2a4838108ba07f44c494d51bf5535e0998de6a9ab0e0421c8f0ca99f16d40a294cf03fe534e4c494d181362302a67c19b1ba953360a3814912ee25d401154cb83fa3752a64c149028e48246ed803d008e360c6e784c31bee17d409681991bb1531e2338dde83330a340cc54c5813e054a336c66d0cf2172a335c3470ada52648ed87070cd5530e2aa9426a9270a4ca49471387020e1422a466b8cee19ac2e5470b8e161c4c2e554c18cfa1172a5fc555295152f62aa94a923a6163aa5dc5552952474c2c854b98f7e147a31dc63b076a104aa5bc5f327c60e8ca5ac0a702bd52ce2a0853b09f152c60b394af8f7e163aa56c8a523320d74a3a81670d2e02e424153238b064c8c24154ab893e4baaa54c32f0132054aa53c42308b952968a79005078a459aa51c3d707aa4062a50d1551fee0f8c8ae549f877211f2a4ec5590e061de492e9496a937138423d5499868e1dfaa4bc4b30a0e1322a33c56d28cd52562e08714a92717d40cf54918b060ee424142378e5616143c84233846e0c2c119548f8e564a4aa46c72b258d21562a8942d10a9522e33e8454a9131ac4a4154878aae4f82a42c58129070da43c954818aca476aa3fc621036d51f619d91daa8f701b40da5479a5f611f2a3bc87b23fa0b12a2ed45d113951d61ae857b0f1110ae2158094a86703b4a19541b865e506c38187bd114651a2a39c55d0eed501e37c9406a3e702e48f954718b0e48e2a37c5f1033151b63968790a8d71d943b18d5e8fd31e743f482aca8d3199c2ae8778a8cf0d1c8ed54658aba2152a31c703288d5186387877ea8bf1494264545d90621322a2dc717059151660028846a8af19ec33785caa8ab0d443c35453865a1c0c3ba483b90761372a21c3452885514634e8788a89f099414c544d8bde0e8aa25c717020e0b22a24c3450aca1dfa411c8230875511e19691c30ee951163f587c2a8871594a1754418c3a06daa1fc8a50f1150f63de8834a8770834a1cc5f1033950de3298776a86b0edc2e554338dfe0a62157c1a3055d50c60368022a85f19fc8ed542d9142212c2c5542b86ba1e1ca14d19702cd509e0778150a387470c14054258622083aa11c697191202e493f54218616083aa0fc71f0f0d507613187eca82f505c21e541b8652155c04f80f502a9506630b81b6a82f20843dc483b907622b2411c823114150562fa8198a827227c410843ea8230124957540f808e065aa06c1070e2e0b1aa05c5eb033100be2f0802ea6a70ff49a954098c1e06a2a03c0e104e14e6e036939aa7fb123c9fe54058dba1912a01c5f707fe219291ec06d24795006139818ea7ff010c0cd53fd90060e5a9eec04727b94cce2f09332a7f71bd413852cd80824b329fcc1b9234e06ea90ec07124394fde02385f5052606729fac045073d4fce1f683a2a7e317cc1d253ef8baa00ba9f6c5d50bfa1b3c9dc802ea7d7037c145810089cb17dc02583a289c31394270854a87d70fac43253258bfa4c929f4c5a10a394f9e40587c8a7cb17a42008864a7c701249554865808a21929f0c43f1042206a239c47108e54ac630492b0a7bf055c94653dd8bd6) (q (ReplayFast.packedGroup 6 0x48246c981d70baa169494793b88d231a440698dda9b831194774469183c6051c0a281492412034c6ea85d50056370443587cb031e09cc094812f1ba6373c02486909b8305240a392091baa17542d2921b251e1b5c6f98ddf08ca378a6cdc05507590ae615c93cd097e12f46cd80d31bb1366e06981451b9e4b9c6fb4c5b828e051402380fc85734f346c18d9b0572075c6c984bf097a362c9fb8dc08573531c2fe85ff0c0636f46e28d9705724e6c62d54c78ba6051c0a28633097e21ac6c587cb097a00bc6e08d93051e011c08153cd8ba6051c0a281e1279a18cc25f886b0f9604cc6c18d8b005e12f46c98dc1008e0a4c08153cd83c217f430094c710d64f3409985a52773369c36b93b8a98f180c30081e1028e05243e584bf0266360c6d38d971b1600bc0c08d93008e0e0c01153cd826636f29dcc4651b554b8e325926a9e9f0e041c184189e5b17bc71e4f078bfe18ca781c44b07393b6e0a384eb02313b260a3814501f93a2e2f783ff1c7b112c1d04c198e9a1dfa44cc4090745219e250816e90171f6440783ae8bb722641cb419190160c1418b82130a9214dc0c88def0bb6117477d88671b7200f401d94cb1c96306471e80d71e6a103425f8f4a9c7b3c7c0a28e3d1ca32b2c04d8c4a9c7b0f041e18f4b252e3d6a617ce4f1e9530660c8880b10ce36e401e8e9b060a0c5c10985db1df637bc60c94cb279a3cd423394dc9833075c9d48f5a90e3393c79a48678322034c6f745db9bde00fca6d4261825e3d2a0c8c80b060a0c5c10985490a6e06444338dfb04c2394401f845d10e230647458ef3185e103c1fb8ef70bb63ba260cc1ff08722e9c121825d18321acc62c48718a6e00fc01d854908ba37ec0ff8edb0872312c4388e431d920f4c71e84651c7d3b6e01f81ff1de63b6ca71851118953b6e2368e7f8192382a2edc5db0da6075c30083cd1cfd3b262a4853707120f0422e8c4a9cff4ee40c64e518322219c6fd8e511d7d098618283170426202c0c888671bf6098473f8ebf81ae36aa73fc305062e084c405819110ce0984729cdfb1ca311b462dc0c91b0d09866fd826118b6393e0a2887698b700fc617c0d71dd9098629b8549007e117401d803d03fe10e4438826101ae38fa130c4390a6e152422e8305062610342328c4b1c7a0f0c723874d053a1d4c13048778b4205ba438c14501e22b32433c0d30322219c0668dcc90cf03642368de287570eac78983e11e310eae1e583cf1e59098629b854908ba0c140a2878304c230a45668c5b0e0603d472842618872538c7648f031c721b7413c8c2d0cbe30ba0c8c80b001a003c18283170426152429f830d0a6e1514433826104620eac0c881d503c6077c43b83130a8a37546f58dd90bd6185c968887090ef034c0c8487590ea201c1cb48718b96066437e419187560c5c1868261046214dc29f85490a8a219c405800d001e0c4c0c8887107123a2c0eb81d31b6a366c30b85e925a2172c3a786fc90e306446c1831710160c3413082310756393c365864704323684431887110f24b8ca684191901600f4a6585370a9200fc22e8305062e084c186826104620eac72781450a7e15140c88e8b1bb6075c0e98ef71d921fcc93192971e0e399c77984f909ae2b3c04d8c5483230c5c1868261101600f4a6585370a9200fc22e803b0d96191c1d582310432009418282130a7e15140c88dd510c621c443c80d70d46443430391e726a1064636581d703a6064421c8deb1b9e37643a784c31bed06462ec8647028a2b34334887110ee21e43cf86a3032217ec30280f5037638cc15c8e529c9f36f4a63803b03ae074c7278f5f1db6498c73f9297024a3d3a1d5c261101600941d58ebf1d1607f42ed924d0f921f3443c887329aa36f401f8efea9ab3a2c2ed81fd04320c5c18686470d961a8c334860729a200fca7191e71dd1534618b830d1b06369c06b91e71b553afe18283170426086418682350a9214dc1c4845d1d7e531c32386cb29a2360c06b88631b5621c48f3887925c6369aa68c5370a920e2422e8145007a532c6ea80d70872443462c84a502dd531e6de803d1d3d3afe2ec8025028a07f492687c90f9a21e44398ebf1be636f421c803b29a22b3275fc5d90712191c36586a310c619a430394c729c53a2e745804b007e364a745cda1007a3a321d5c261101600941d594cb1d16176c92687c910f20c5c186821901b2034c6f18df323ce191c36586a30c0e377a1d5c317061a098411a8219028e052490480d901a6378c6f98ebf23ce191c3658ddf0c0e015435183ab101e2202a66ce671d920adc94e4ebf9bb60f1475f54c988ce3ce275fcddb1bbe0f5c2338de29d17034c6ea4dd7828e04b40908e8b1cb60adc08b47dd8aea52c2130c7dd04c205240648dd7018a361a6ebc0d30fbb098418283170426202ca648ebf299637546c181d5060a0c5c109814929be2e82130c305062e084c40594c91d7e532ca6a8dd504c2075c0df8deb299a375a130c5db0d9600940a2924d0f9a1f74a678dcd0446120413054d58a6e1524405803f08ba0c1418b821329923afca65814929aa53940c687cd10e6218c06480c51c15539601f81491d1a10e460c8223018a3812a6ac03f29ca3a3421c94d4a9cb00fc0eb81bf29aa10e477b94cd1d5153561218c189d7f532c2a485371be63a7ca6a8dbd007e) (ReplayFast.packedGroup 6 0x3d6c78f8f4b062601cc73d81270ea63b5a7b5c31300d23c7c1e08f4b10e338f4438431383220c4c7ad8e3d1e6a4ea477d85d31ede3c7c2328f6b2822009401c80431b723a6c1ee81dd28560e5c21693cea85738f479a93a91df64764435930ea8230c4c7ad8e3d1e6a3dbc78f84651ed617f41c193a91df6174c0a38145029202b4973802308ce07d475d817f1c363a6c02c8227006e071475f53a9808a113493b4f6f86263d6c71e8f35279e113477d83c31c7a3cd49e7844d1df610b41898f5b1ede174c300802d27520e5a9e7c317060a05140a480af0166010c10753a980aa200492893d4862706441898f6fa5de36e2189ce3d1e6a06449f28efb27523aec02981c906263c7c1e2860f24de2c7440887db0352086405f92831c350c4e75d81c91c7a3cd49f28efb062e051c182830d062605241c1846708ca386c7b58239044e2edc4a383db00463d2c02180410e9a3a6c7258f6f053a09f45d853a99c7a3cd418b830d0c2e06e48f386170376060471e8f3503224f9477d8f1f078a4ea40ea81df1d363b5c02185eb05ce06729d4c317028e0c140a2814912b2008c021820f174a02cc12b849f17dd200e40193d8a5cf051c0a4818100ea008a75fd411249938f675f8e3d1bde121418b83052563083c2a481450a6e052405980ad008a115275fce3d1bde12142a481470a6e05240218ebf256212142a4853f08f6018c06c8db8a56301a40378db9019e386a779d2c30242392a75fd20908aa49da71ece3d01aa36e271ec0cb1c36025c03181909c0715ec0b34dd58c3e0eea6e9c56106661dda6e6d19b06dd37161ee83e51de536f603a93ce9b6b05140b64db180d211ea6d3c2eb06e9368600a80170c223afa6cbcda11b69363e0a2816e9b0f17943224ba78e5613d243bcba710ee03240668d8290ef2e9c0268d871b063734973806b1ba6051409488771bcd361e5d3804d009e0c140a2830d01ae034c6d58d8700de01b40358da71b2e363c307816d02de16841ba8db109aa380c40887db1b7a090c6ea81ad05563712701cd970c1e0eba6ded2b108da36f26eacba71b2e072c3a48db4974f0134032806900c637547018e4f174e377c0648e0e9c07380c6e680d71c21380e06480d11bc537566e980c91c052e9e02680631baa05140b6830d060a13541ba804d00c6375403380071d922e9c6f9c1251c5d2e9e0268007028a05b429f8ec900c63754032854500d213dc186831700ce08bc5d381251bfd37566f380c91c252e9e0a381450192087c5a38125021a373c64282e501f500be01b85e11baa00ba348c5ef007e100c71e404d809a1a440a2816f09420222348cba71bc650ac348923d29952e9e06b8ba69bab47441cb4ba7a8561a4491e94d68d234ea42a48537009a50ac0c094db08ae0c5c0a38305028a05246f98dd51bc63cc43488383004600f4106910d03ae2ad404d8ba69bab0134a1581810a92051c29f81491baa00f4a6f4dd5809a50ac9d4818129b65394012803b0d22035c6f58ddb07aa3752a72c549028e14fc0a494df804653761c184789be707d4a688df329bd534601e94e89be70604a6d94d11be60f546f581fb1d2d37ce0c094db29a2051c0a4939b29ba0e0c01180250076035c6eac1451baa37ac6f98dcf0bc2075c98784bf10d6379c3e583fb031e03d455d53a98a92013429f93a908f1537e6f181fb22195346a688ddaa93b03cca4e54dd8a9214fc29b85451bbe07ec9a854db828e05241c0803f0045535e0688dcca85750ac06b8dfaa9ab1acc11854d183f63a32a15d42b1e26378ca6394cb81923842a63c317061a05240628475046150ae7578de3009a06440a480610c1e032470880c504324e8c88681bf03521f543ec87cb101e00bc9378eed077a00fca26539b874e1a42736c1211ced05c60a281709bb3535c6ec4e538af650aa6c9c1211cd901360268e531b253afe2f283130a8a192c2e5874f0e921bf2729c04d25cd0ae62338e16809b0ae49cd804d1ca6152429f8ebf0c2a120a75fc04d1ca6064436f85e51d7e0fd432253078bca0c1429b86450b721d343bf868a90cf009c0168dda809b05241828317009a08340c886df1ca6051418680c50462219c983404d809a0514a49c49d02dd3afe2a4853f090501360c886df060a14dc2d8877f03221b7c2d88149028e179434785c30b8a008ca6381450e1e3afca4980ff00993afe6e48e53062e0c340a48231018a3afaa63c5e5089610041ce5493860a0c4c30b940b29d206ec387804705ce0a62a08c7fd03513c6678c83cf078a3bca78ccee907b63c629f7c3050a6e30629e6c02b004e37529cdcdeb01a636d2781c0472925394e729846d1d7d39fe18b830d0d8611b41174dc188ca36841ee83d11b8136866d383c31b4137de6fb83dd07c63bb26fbcdab07aa368215cc2b925ce364a15cc2b9077a064478183e507ba0f446fb8de71bb6377c2259411273537de9e684671bee39fa9e6cdf71dd13c0e15c83bd0322360c0648d8708ce369c1e18da11bef17bc78142b99bee0ae49734e679c723b6c0908e66a7731704349539b9b9e048476d8dd2a5cf03640698de2857337dc15c8e4f01a6379a75fc0cd01a637326fbc2b91b62393c6c9cebf1b051a462a4853f08f116960eb93ee8573051c0a482b90d22360c6d092091b26075c9f793ed0f9636f44358149028e)))) (q (q (ReplayFast.packedGroup 6 0x1b7c0b784a11b0d20260c880251136185c29f8549000e0134404822b07d611ec709840b269d226e6eb8191004a226c6ff80d91d5d226e003889b019a381a6ebc007004a06440d08dd71bde37fc44d8e13800e013402080cd1c7a04bc7094dff8dbe001c026864b0c2239fc36088089bdf001c026804507d6375c78c8191004a179403b82611bfe105436c86110c89375e02983eb000e01340c8802504c2375c6f78dff0c22202410c8e0f1c2f03647894e0f8c1e49926ffc1a1000e226c0668e0f273e387a6f7c007009a1b7c227840b260d375e003804d008a0ef46e2cdc50dbe113c9834dc59b8a0f141eb8f129b8b3ba41e58eec91370c5c1868231299d2026006800f0bca0c1429b864b0db21b0c6f7879f8d1602a434643eb804a18540c883eb01b23d0a1f5c6df07ea361a012c077032221dc01283bd25ca0fac1e883dd1bee37147748e1b000e010473343eb804a21dc0c883bd25ca3bdc1eb8f311b420f6c7a383c51e36001c0208e4702423b6c73b42b982fe010c0114025804a21dc1f580d9019a0ae479843eb83223c6c1f58e9700861e7a1f5c05507d63bdc0168261032205142f080d9019a3cc470b844f08da02cc7af81f50c0e4f9c926479f81b2368479843eb832205de2f780452725009643b8191028a05240bb80d910120094016802b1be61e7c05a83eb04164432404c0d902ee392c43b81771bae0e0c130889b25ce011402080431dfe1b3c404489b90ee05dc06c8dd71bfe06440a381491c7248241f5910d1e723abc2ea889a9c73531c0668e0a87d717bc1f54dff832237cc00392769baf03640bb88770322375c003806f1b4238426ebc0d902ee392c6eb85d301b237fc0bb4e1b9b4206426ffd4c7019a381c70d889b80a6226a6ebc0d902ee0e0c43b92e7008203346eb8e3f08ce37fa6ebce4b07064b9c02180750ba609840668e3910d61f2c6eb4e4b88ea1194708c0cd1c2138f60668dfe9c734c3c70dc5490a7e14dc2a294c92405375e71e8dd690133a3471c85d51dfe17f4318886b0f96491409094cc8f3f0c4c746417790ee386c0bb8025005a00ac06c8191028a05246f980b504164db4746417784c206440a2814902ee03640578da1015a392c0fa820b10121e7c8864e4b885a36e46f941778322001c0bb8e4b085a393c8ec8db901b237ca0bbc043000e09840fa8e4f0f9605dc06680d91c0a11b48864e4f9c9e203406680d9262a383c2368f129c9f052402a805300a23ab4707822b0189392e0a280b29c7b03cc0c7479f8f3e05da70dc87704c206440a280d91c3601543008e3d1e72113c6d080b3004a010c0fa8e9f27ce05da71ec60104c206440a286cf1c7a37cc93b80b3004a011402181f51d1a1754a6c4e3d8c02015413092b7261d386e1308191028a3c8c789844f1b424ea4059802500863ba40fa8e91261e48040bb4df3889e114c7764def820a14fc18687909b73174c1cb4db1a3c61dda130c2610321316e173811a84c3098443b831380860c4a130c2611b920754750440380923b221fecf1b078a3bda189c5f10416066a130c26100ca4d04026426184c236c494b8c2f080614fc2a28db91be60ff427b83131c3637bc033804d03a6316c72d4e1b80ce152429f85370a8a01340e98c5b26a137be0338def009a074c62d8e949bdf05240a380670302008c26a81450292013412e9277015a1a0453d43139bde071c1894df3880630bc6dc882b038e17940e98e890336082c43b4def838e39726dcce611c6604947674db19b72100c7698db1038e3ada6dcc4031b6207840e58ea49b63019c6d84da1889e49da201c5490a7e100c6d8806300ce01a40328e5d039639dc6d084829b634bc40264c5b84165342201c403185f00e4003804c8807100c04088718a9214fc0318db088070224040840d081e019c76483130396391c0928f46862737cc759426180763b220c8c3131c7a3cd40c88db9081a3d2c1308efb028e051425f8e4b007603f20c8c14503223d2c0b78e3d0b423cd20c8cc2f0806386c03581908807031c6f792c1080506460c883131c7a3cd418b8305028a083c026849b01650646438800700860642438c3131c7a3cd44388f5b081e102c6dc8f4b18b64f7476b4c5b862621c47ad8e3d1e6a102c7a5840f080636e2438cc5b1c7a3cd418988711b7210347a582611df612fc725487182fe0c4c71e8f35028e05244388f1f07060fcc0118f4b00e630be0948e7a90e30c4c03b862704c20e9c4388418880704bc725426184c2392c0248ebb04c338f479a8313080636e41ff826086270c4c7b58efb185e3a6c70d806f00c601ac7274ebb9d92392a74dce9b1edd393e78f8db91cf60f441e78f5b1de63d2a617ce4f185e0c4a74dcf6b1df638f479a93a9018e37ba727ce9b0626013c71e8f350a7e1514031806700d201947278e1b1d763c7c73d8f4b09ee183c26a931116f2204405f92569d373a6c7b7c0891b713a6e74d8f6f1eb53a6e7b58efb0626001c0ee8e9b0bee0e8a7b7cf6b1df60c4c0038e3d1e6a4f9418b8305042607549dd8e9a9ed70c4c7b580671b7201b47b74f6b86263dac617ce3d1e6a36e461781291cf601ac7b7c0cd1c353dae75d8f6b062638f479a83170a7e0c342a2806300d201947278e1b045e3c7c73d8f4b09ee087c26a8c9a9daf04cc76b4f6b9ed636e41ee83c507b6) (ReplayFast.packedGroup 6 0x2f961278be4a6a315ac0af473b8f5e04f239bc73b0e6d109e118934d04691096212842703e507c68dc81f10639137608884dca69b01b40dd534984b2094c5d5533f84862f92999c4a30d5e4c9632186e8a6130e041c18412a60f02fc0b35203a4060a72973c38529b90a0e19e8282a5cb373491f52dd8ffa063a37bc6f70b954b5612e8be4a59b019c0da4283841e0a0c18e46bd8d7a172a95cc25904be301a39bc7370b954ade24d8458a5271e9c1b752718af2059a932c7b51c25495e24d932ea49b0d0c05582129c9f02fc7275237868602ac8db5235822615e40b252298cbe51ca905c56129511ffe3ff8561237e52a2904c5cb0e4e06c4162520386220852393c7270e62172a353c6a70d56172a8fec58308fd478e0f5820ea3a30ec427d51a1892a4ff2873c3bf26193a7e3b292289bff15fc74f4df7878637fa273c60f09cd15261e485489b8337046fb50cb8bc24f0a832c3c92611417e1ea934ca0bb0f549b4489b87b2226a7cfc3c325713ade2f98eb69f2b0d6ca284ea988463aa26d0c5fd1b41219e2e88f068bbf177c4334f6f80aa4f527b5c32d29393d7e2b494c09eb70caca134f4b83ae4fb27a3c06b02313ce602c935a88430df421047ef86fa1fba779c32f1de53bb62bd8eec9daf0d5c76b4ec98afe3b22752c57f1d493a361a08e8c9c730ccc71c4e078b0e381a733c5631ccd3cd601b93d89e630184a0441998bea0662796c55928a53c8e19894689e3f01249f94e0583964d2242fc05f10bd0a262f88e0481c30a240704dc58be6371278dc04b27553c6619d94809e2715b4a4c440988124d6277fc07523f93bee1ae9199114a15ec77681650e2e041c27c4ef78aa2122c2c84ef38abe5312776c35d0f0d3ba619985610f6a46740a89433233d3b6e2ac80f10666054276bc577283d3b4e39387310cd93b3e2c083670f213b26211849d08fd3aee2b184ab0b453ade1ce856b296d3ace2ad94a89d5f15ec8cc88a502ca0aa43c34e138abe384a756c5730b1d3aa69aa84569bd315c42aa858e9bcf37a46f3854a9d4b158c24e85a29d4348d40b24e9f894a11fc29985a29d3715e408781649d2f142428f4e958b1e3a4691387869d1b1c3c3be4e7f846208d404794309cf70cf4a1282969c7315840a94e078d761ca43c641bd86c60da40de8e391a4e381c3578e77894a1b9a733c423093a116a727c10d02c106f61b18e391a4e194c7278d23037a15342b3856515f634ac04d83331cc3054c3de88a30eed397625285a2837b0da41b181bd291e381a0dece5d06c6393c6918e391a4e16041b48c8f16e202fc1b38cf7069234942bc811302ce1f0c3d18e61037a123c69492930b461c5c28091aa837b0d8c72e8e6116e20da464780bf1a4a0d9c67b8113023641748738e070442432c949806d037939861b18b7106d2323c05f8d2506ce33dc0898e391a4e160418687690b42046c3c687170a0e417c91b8463234139761b183691cb9393e1b18e391a4e16041b484230ac61274727944d100a384472ec6af1c0d3846708847e9c9f12742b184230b020da418687690012001c062847f0d2a4d14a4d85a29c970124a264e3d8d1248c271cc3632701387e35a85ca9c371ea40b34e17893e4cba709c09b02a53846941806f08f1383e1b486b10f1d382e39492dc9c0f381c123824b1a51381e64f825f191d3816021820b033d114622384510a9537fe30085d3251e21a49288df38a0e366a350c6470d41206e17a82f310350576020815d25aa4b32070c0e127f5117e029845e9bb31f2c9994dc580920e926d0c5cf267d30be2f484fc9137073c9b1487780ca482a273d31109ce4c5a438c87103c6072483248719f2a072c7cf42b9828e052415c486784fa063a2a4c061264910068ec8db887d701cc76d426189361a52014c2a50355009601480251b9100a661782610322051c0a2814910e20ef4014804d1b4249dc0568df3085a114c0fa84010302008c1c1854907d510066178149028a00a402680ad03ea064493b8453085a37cc43883bd04c2100494194c70432219c401889a880300a40268c2f032237cc43883bd24ee114c0a48145015a07d42168da104c20fae200880307d500a643883bd185e0644034806700c621dc01492771be6114c6e2906290e321c443b4dc58292051405681f524ee10b413088031b8921c661788710105200e2f0880290e330bc0c88da110e115262a4853f1c2611e26ebc06308f537167748ea924f6382a44dcee910123aa2433c5490a7e14dc2a293511d1220260308e0e900700dc6eb44019dda034470543eba21a034470243ab806e178492640278d0202ba012c1911012009c1f58025075621dc1de92e51b890eae78c8401075500a66d08876804f20240138e1b10ed009e0138e1710120e0c9738029298e3842014c06f1c21009e0128803004e00a444d8867279a373c96193dd1bb1226e0c88809100600ac0168dff11363a326ffc191101237ce0a28149041602b2401c809032221dc6d0939b10ee0e9c0c880250bca14fc32586d91bfe1a2c346842d089e082c70386951c26036475788031be5384e0a4822b00da0312708c0d91c21381e06c910c9bff202443b8191028a05240578689015937be00b92709baf0e5c8e8924c9137114c93b440188023cb2404c191004a0fac44d88090c2e15240a2853f08f2)) (q (ReplayFast.packedGroup 6 0x466445293ed062247caad7c1eb237a22a43e091f2ab5b1c5c3ae55ab8ca61162ad4c5e70e29569e2b08f5aa84f0cac2ad9426a8c7158407a9462a37b0ccc2b087b5233a46f28f9c35d23e54ec6a8991bf245148d61aa9234a37b38e48de8776a74f4e9c7f451a380964ec213cc7b5233a468c13c919eab4b002c13855a3a3960a02ad0c00b00260202a86c213041e4f1602193c4996754346598bbaab3f15ec0b2559d80360034057559b8086010414a5599a99a35ea35ec6b70d79565e2ea818eab2b120c1d884aeab271934241559182ae4ffaac7c011000e02c2ac6c01d001e02b2ac5c57b06ba0592701c35d1c0518d63e983bd0c6956261b7919b2999561e2c191aeaa871acca5554c1876231162c194c08327550c0c9934917cb2f946225585822204345c655838d2e02e41195479a8f208caaa1c2eb2a85550631c9540ab03507c3c45543aa8605caabfc183030208c2abed445055950a6a3a835d0af650a2ab3c2952ace066aabdc71f0f151ae635c86bf0b9555e62dc868caaef0d8419a8374aa870cd4a989542aaeb55d45d58257180d55d6127825d18cd55ce11a822f0c3a06eaab8c34128c103e62b5833f01f155be25b854aaadb1f0cab5c7af027150d623f847d085250d252dca5b14be008a9ffd56727fe0a52ab4c8970eed4fb62bd835d233222949f6546d86ce51b2ab3c2950bea0a62ab2c6ff0ebd558e38b84feaac31c5c3ab555f81123f92a95c5790a0e54aaaaec2970be22a1a09ac7c30f5e04d2aadc51107161314295843a884b109418e55438326550aaacc0e301f9555e00c80fcaaab22b43e28e9aaaa701e409f5551808a4a32aa7c72d058d5536321875eaa974a0c003928caa931edc3d78136aa8f0d8c1ba545386c64ea27e3c4a328a5076e7e98fc703b63f62aa2c7b306b646649835543aa8608fc1218baaaa872eec1278c1caa8318843ab51b3a3660dba750c5791d411c2e35a870aaa7f156ca9d52d5a506001c93c52b9a5724b52a9ec55b064a54ee0788150aa73018c033822eaa6f19fca10d42106e94c2e3b3833d0ada3c4ca33828f050a4c2c0af553581e2525aa99c3a5110a0114106553186c20dd2a97c00f004203f295dd2f300764aeaa96c61d0d851cde2c387930f221ad439b470b8d761c2aa6fc09b029d32ce1218cb28327537c0c9836102e5544e1998e12a9f7077c0f181c92231526634b94748e771cec3e14193a9be064c1b18172a84b0ccc8d1419383264cfe9c6933e8327537c1b894df06be064ca3d81b5259a01c41af949929f65094591810d20c153ee1218b492a262eea0c9d4df06be064ca4ccc8704862f5a384c4b50e4a1c241344651a8ae19442e54193a9be0d7ca7d949929be0c240d18b4905b601e408690d503263fa2a7dd4251646302c729810d29f621fc83382a720d953eea7d90ceaa5712cc75054dfa9be05ca96ad2d51a794ff61ae857b27fa51d2a94d01903ae3f42a93d19902c154965918bd717fe1c7c72954df85d6537aa91c3c31ff153a61ae94e8aa430994161551f9d0e54760908e589cc30ccc2b08e60aa3704947da5519804e0832a8bc8a51dad4cfe99f8c92aa2b14bc2998482aa2701e416d810d1f7132ce12e8cb2aa23108c241550f8a8e120aa86c24b0486301aa85c0932506084aa84c3b12a0f160c23c550586220832a4ed49d1fb9540e7728f6903ca372aa80c0fd052951a6a349046a9ff018c04094fd80120312a7dc57b06ba43540b282a70f8a22b47764e1f8b0e381c70f8792a9f315e41ae8ed702264ff2a7bc35929b90a1e143831ca9330b6c88d4193867a01940c98080a1f7446c7ee81d921f5064e0c99498a9eb068c16d8fd2a9e744f48758127202553c6132872d058953be38b878aa9db01ac04954e983d608bc8e080b90d2e465e8cb8e02a9cb019c0dd54df867a0dd2a6ec69d260e465e8cb9474a9b712f489a54d98aee3e52a6bc511027d534694e9376a357141c8d554cf821a0ac2a5ad441296953362bd923ea997157421b8776a6af1e5c9ab54c9a64251048ef81b528f6531e0389322a98b02ac2b5932ea9834a9c27b54b7a8fe477c0da807109f552d68ef947b08f952767e881c520310d2e1a582d906dd526601d8294a9030c9c3ba54738e1e3c4aa15c697285551a60638fe8a8a7190c20d5451876210529d4c6af275150ce33e9230a8630c94709542b817252aaa12cbbb017e2c8aa0fd293115d50461d8847ca81b4bec27d5409820e0b0a9fed19702c94fb6776940d02c94d660c29358a7cf07ac1b486b11c1e109c31091c097ef301c9148bf69d5f0d4475751f3a8ea47cc70153d986120a529eac76d03de0c729e6c33d032a1c4414b53c38b0652aa983c57b260d4eae34b86e49d5f225c4518eaf25254d8e3969362a6a302ac9a853a98b0e1e4a9cec1e7041d4e6e1ac8166a62746743bb51a581864c4a133c14704ce46929c9c56106664e4c0a840f981f252d2938c0bf06b249c29c9d1bf233d4db6254939ca6d301c40dc51d5a3aa19a29aac0f701f2008a915c36704ca190c91592170e5a4d5492086a50d520b141638def24d6008408c51d18a3247429b1c5870f214d6e689810f16d109a613486fc950f0a5c14c8047033526364c689910b952a165428a870b9548ae134870924551e5639587948ca310a4328535984ce008a9aac7110ead) (q (ReplayFast.packedGroup 6 0x2ca2b43c50d2d0b140c5205313864e4c4ab41c5730aea15c45c956818a7a11eab3fc0bf2c5559f61a78e9aacf701c4944539b817e4e6ab3cc0cd019203447c556778b0613dab3ad2df05293e0606c80d71f01588629c9620ace701cc1dd52038022001c0565121a2321642812c6230b953e367c68f9d01a64092839d1ef09e907760ee81c322412ed65da907301b23e721d7d2b5075d065638881948bf3480c1cf4195832a17e2328c5cb03de1942839cbb520e5594eb288fef2ca64042b38c2ab176559be2d783ba9f1b03240668f8cac6358c44564e919d221642a1fd43f109959b618482ff052d59ae00d80acacd3006400580b0accf06fc0ea8fd4acab05fcb2a56658ada1e0ab31c3511d3d59861c1965f8a7a151c23c565d80f604f2b2dc3dd229959664aa82471291595e1928152aca359448ab83c522d9438e80190e3024242c2b2ac183041d594e1e18ffaaca30f441ee9146ac4701547cf5359867e4d549ac9622ac9f194c01241fb83fa07ec8275625892658928ffd1ff073a1e6c2f9829aa09b400c069904c9fb307847ec564d8bce17ac14b564b81ae3e32901c04b24053e1e7c380d71fc559264a1825312a5591e7c5900708723fb2b16c52f2c593a562b98e94a9f753ec7ec81cb03c23f4a7ecd4fb1fb2071c7f356458ad211529dcc5b3277119de33b867d0749590e2b58454ac83026c55243a1874200342e554af8aea52bc0b140098012001c062563fac7e09641218c8eac7f2edc1238bdeac7b45948bb83d12005538ea718190ac7717bc1ce56398872312a88cc7bf02c944062ba94af02c943de04e809915553f3601e932c83b73f3488090f7038a07740ed51019f9a07940e781daa1ef3f240e890f29f9b3f3487b81c103b2076a87bd11903863f9a7e6d10121ee07347e65203867a01140249202ac6f0eec2dd84baac6b01ac03695209747154c2a88b8897432e845d15633a33248fab18c84b0b212ed606680d120052e8e5da8243047e2e8a5dacc17049e2ed2b17c681093e5312b16c53308f158ae1ac87dcac53248c48194651275589e249848d193158962468be8ac47057c011853101d552c62ba834f296158862a08482a0d741ac0668fe4abf7212c28f4ba184a6091c12c8ba0ab87144c03d849307cd48bea1392cf246908961ac8143044919c670385872b8619c491755c38c9e570c17f8790ab0b17b4347557d86ba0434abe94cc844b46643f387ed02c208941564cb384c657ea3efc7df23c232ca9add58526b547162f291c4ab33576cacc85caa9fb018ca7e8082ac3f17d438a42bd818e4142072c2bd01c940ce7c5904d025e40caa34d46920d9582e38180f51f65579601c9278ab4b4f54ad2819cab7f006400980c48def46bc37b854aab3337bc00e80c4aaeb11d42368412aa4b161c2329238a88b1a14386877c81cb039495c53518a0e339295cc6f904e12fde2f68714855f044cadf416984c60b4c2bd835b0e3e044c157944502d12e561a193508fbf1f7c6bd825d18151f7e0c987df19d609745e547dfa57255d43ef8b9502de3c4c2b681450ece0cdc0c98cb303d60d8418e960f06ea4fec3a88745002603940749573017211cc27d825d2a491f7e5ca957502de32cc19b836106ea0b3cae4825d03d630245918bd7065a47cc13187df112e582c5fb4b95980e0b84aba833719660d84ae48d1b04c60d5c5ca959929d204343e181a12bc958760af93f70419586e0e29004aaf70d5cabd530786b64c1ab0cc0f32c2556c61b295b0ac2f301c0c48c66abef57dc9795415a82a51bc3be5615a5e600ecafb561386ae15ec0868135826a0592b08c7330231583e19d95c8ab47098cad1560d808e0832b05c34301564d4410680ed030e09fab04c3270eed470e8e195f2ac031c94b005607896a152ab02c725096a13d2b01c7250e5e515ab00c72f0cd957fe276873ea4ab187c92a55fd81e6525a10dc21b0f3957ee0f483290f3957e6340924cabd7393c0a195eaa99f098c16a94ceabef004c08055f5881a4be2af9c32d0ef15256a4a8692ab2b160caca91fcabe30b5414055c986be5722af7c0a502bd57b63819142abd7098c08682d52bd31f043e1879d0fd6086c15655e7a48e1c5271ec3451c7957963f582acabc70d14383877eabc30d1418e55df841a192caeec5f10d15568e19595a3284d576e00d801501890ac616a82b0a83b0d4ca0e4523865605043ef87e50fda1e942918f5aa397472c7ad47bb84c61eea9d8c3332761576602080fa8df71bec25b8270ab5f0d8419b95aeab130d74ac455d784da0b12ac0c3512b0112e625c86fc91570d5cabd871f022222aaae8d5d101ae03647c755d5a0ea574e066900eaba34144069900eab9f1dac137831cab9b006400580aea3e7466445291f2a88f1c0c2ac80f3288d572e16a827eaaf715dcabd55bd8dd611b43715293865a48a2457d5bd284d09e619988a9115e09e494955c985d20dd2ad1c0f52b45571e2d786c2ab8b0444adf5231a33222947019475017248c2ae1c6831c153d7e1c083852b1a3d7a341c5690d0548c634b82388d071a0c386877a8c9f15a4918877f0ce21a0c32755c18c2a172a9b1c36726c555aeab587b6ab4b1be4ad24279866609e2adfc3570e3e22ac76b55bd8f7a228c79655bb835e08baadcc1eb236e56de10795b5808656ce2f5819cab63) (ReplayFast.packedGroup 6 0x200e1de8088892312443a482d310063fa401f8898900712443a480d3208e4f9406c913a8bb704bc84f44d58c1e49b2248c7490e8234fa16ec439006221d443142d7a2aa0f048b542d3ad6209e62f4874704f245643a3827920261d1c3a4864102ba09e4b53913c84f305742f487490e825ab413c84bd203d09e63a485e902ba5ab47fb415d85a612442f285eb0c821d0413c82d71a562f7ca338e8d0bbe1df43418afb198e310469180f50312027c331908f02ba40fa16bc27905a617a42f286410e821d1c16e8bf10bbe1a0c5d282d717d10b7612d82d285af198c8c7427985a612442f485e50bd619042e687490e821d1c26a8bdb04f20b745e285db05ae32f216ec2790e8e1d043a486410bd617942f4849105a613545ed82dd17a20b4489a913f220a197c330880285bb0b4c3a387410e9219042f585e50bd2124426a825b17b509e616987470e821d2432085eb0bca17a424884d517b61cb46a4827917e60b7460342798e821d2432085eb0bca17a41698747092213545ed873304f2096c5f542798e8e1d043a486410bd617942f4849105a613545ed871704f2352612d8bc484f309e4124825504b62edc5d283432b7109e61a8857728aa096c13c8aba97b7331c5ef82e1180d13562e68bdb09aa33dc5ef827305b6176a26acbdf0e66099469293cd052e310488b8661231245cc88a84d523de43ba2edd135227e441432f8661006e176a69ecd3d0e661cb46a94d3d99fe1cac6834be78a0637a25edc25504b639ec5d242d3892218fc3208d4905a62fbc1718d2885a71d1c2f48bdb1a921d242f5874105a60a6c32085e917ce34f41e083db097a40f47ff8fcf2d6a070439992fb1fb540f697c806700d2447c0e0910a9a7b2f9c6a487470bd634f25f3cd490e8e19042888be72d4e404a5f3c63f09222f9c6a487490e8217ac169966d0536190401d82d9207a4122846c06725f141261718bd8a07b021c03280672a4135263a087490bd234fe3a38c07a27a536c8a142d38c7e0b4c5e68491199a1d1c3a486410bd617a46038d3f29b644f269fccd705ae330c3998ce70a0a34f60e99110980f18fc32082d319ae2f342488ccd0e8e1d0482482d719861ccc81e8ce685a71d1c3a087490c8217ac31f85e50bd212446038d3f05a62fbc69482dd2bd91f3ea0f945485a71d1c3a087490c8217ac31f85e50bd212446038d3f05a62f9c38187cf17b20b4482447cf8e6640f460042d38f9e1d1c3a087490c8217ac31f85e50bd212446038d3f1a921c0c69e82d319f61ccc69b903d8a0a462a69ed13d0a1a3a9469e4d498e8e1d043a4863f0bca17a424886410bd6301c69f903d05ba44f41e083db1a9241263a08749228535267f49105226e09f403492f9213d1f3e3a387410e9219042f5863f0bca17a42488c071a7e1c0c3e78d48a07b1c0c8ac91330a0a0b741698d370e6633ea6a4c70317ce2fe41c59159226614141688c010e662f62603d4671d1a177c3be86830ef615946038d3d1a6233346238d2917ce0e2c0c4850d220d301e6038bef1606335c6278d4905ba03d40c4809f211a057481e4c07a1fa2b045e68bad17f2301c28680f5013e0e2c852815d209143f687e82dd19d6458cb5150fda1fe43f4286912aa1fb440c25e90fca1ff44bc87f916303120e2c62c51638716337a895d61719d5445e17f830110f63bfc1614d3f892218fc32087490e8e34fc6ad8c0d00fe0b8c288955ea21315d42c892271dd91f3e8c591172286458c28281c107160f046b0912b2d4245d2248c7470e821d2432085eb0bd2124404487cf221212f480f911703b2450a884d1091fed5ad6b5a8fd103823fa2b5ad0fb1fee3bfc1e090008a7314e42d156b3892612346a456b18c820222894c3352cda0dd2748c5731d21442688481d92269445689f9115038244a2b57ceff2d431ccc97d47cfa27a44440ec9012892317a42f2863f0c821d043a384912d423a943e75421866e5082b56c13307b644d2b55c12b200221ec7e247cf8e8e1d043a486410bd618fc2f285e909225a842e687cf0a1e1f7a403c30b06e91f3e8c591590e0644f4888842d006e063c3e788071e6a5a9cb54c08920255a9e1e296a5824e45bc43d90eaad4714348ac56a1ad422fbc5f4865f231f46248af84bd231d5a86044807b0a22404a5edc51122b112463a085e52d3e17a4320874717e212445fd8511011201ec1c58fee892319043a085e50c7e5a8424844dd829e474c2c64491ad3e30242a78bf10a1a303424887172d4630441b1872d046e2f6c601857109661634426883709b95a8e38b8e9506ba2c9ab50c7471d495a7e19d877ca58b153c2b892c5292d5a76086835522015a6e2b3815ead3315842c5883d233d56ae42787b5233a38e46e980972b554b3ea1292cf02c9571613195c4ad2f0ceca19478f86d21e3ab4ad475244e147aa78c51702dd5176796870328b9537e1ad8e94a9870b9ca7854458abe537a915c2e7245541760e5905c8bbf0d14a2240338066177a25cc32b298509be13784b8aaff0c5c0128653060a084a73fd57f1cfd526e2c1949aa95b15eca5653a1820e4e826d8c5531b6151de0399476ab9f051cae756938e6613d2b15d693139658ac4a05693a87e0d74b48c35b121150fe2b9943f0b1d5a3e2759672ac6758cc426568d9fde0f54808568b86621dd2b44c5730aea))))) (q (q (q (ReplayFast.packedGroup 6 0x18b443492510986217c9708e4d1cfa387406f806b1e8e4e8c2688d9b1b75000e0ef88090bea1734305837b011a191c0018ef91e0a18b4376886b10d24b649288179148e259c42f8eab081a39a490e95028007077c40485f50e2e12141d3808d0a7a150c00184ff020e1c5c3b387690a32145c3ab8d5d1ab62fbc6aa82cf243a1e142ac858b1d8e3da47be885103a2130c3d7813a800717d42e6880903be02347b486470c160dec3b4862d10d2494443c885f25c2000c3cb86ed1d02388c03588b30e3235743508c0f081a08646e181b903a23b0a459cd4f1b3610346e140038c1618b4434925100064c52404c60b0e2e077c1d3837b011a14f42a18f491dea13d42e988090be217d47a68f510d8e191c376862d10d621a496c925102f2217c75a875b243a39d2404c5d3011a1db42a3876b0a7a14d43b387690a8605fc2e588091e9a0c4c3458de7085a00c43679385072d2026363864711662a7453d871926ad077e8a1840b1f9a20242f5876d0ed605fc321863d0b96003cad9853d074e150c38b84f5222e134c26c8e7503be25541758ec51da1077e0e481df1d6a498c768511794f609744af4ec5860e0c3c1ba8ec49013450c2058fcd0bd602343b6876b02fe190c31e85cb1bde003cad98307061e20243a48375222e47bc4aa8ec503923a9a88bd1171d8b077c4aac96904be2552404cf53101206ec17381331dc1202618c830f1d8a07244b48809049608c44a441cd839a4b4a8a1cfcd26b217ac401808d0eda0c643b5830f02fe01e44ac85cb0c2e08c48a18ec6a717072476353598bd6200c7bc514384422eda7e6cdcb081e3f3429e83a70bd6200ca874eeb8c7a172a745ce8b07960f147774e8b9b5a0efc6d148038c225012046c803011a0ef427291428cd3151c29a8457062611522d6ceeb1b520f0c6d142399d163c6a0cbc6df0c8903761108bbc812b191c3638668811b02341de84e51e2102360bf876b0eda0e0c04685cb0c3617ec812823907aa0f742e983bd254a36b46cc8dbf08ce362436781cb10de3812046c23907aa0f641ee83bd00ae4a946d640578bea17c42e98379061e0c542338057009e01cc03a80691b2236646d98dbb1b86362430184651b7e191c113808d1b8e1d2c161912a811b05e437682ab0b5a1f6c0d640578bea015c01e80471b86130c6c640578b5e0eec23284670bea17c42e9838907060c642a383070a6a05fc0438db31b76370c6c48dbf2d1e13a436385fd0c8e36446e380570dda037404a845d011a12940b793590426065a06ec5af07765a3c1c1817f01ba129418383150a8605fc0b9816f02ae03ac01180a1032e0bac9ff40dd8b4212bca7883150a86055c051938a811b36241bc83190a8e361404a8031087202340118a6101ba516211cd12f047236dc1de92a4a25f05fc2f5913e84730f6c1eb8389077a3ccc7a4912f22c2500c73c874b1eca4bec75c82ab06320c3c23284671ec208e470c822700fe2ecaa01c74b06320c3c18a82cd23f7479c6de516189d64fa2897c077077a0c6418783151daa44bc8b0807323f613ac7b293450c4651dc2338f611d7208e470c81cd054e089c5d9512b8ed61da430f912aa78b119c711512fa25e3b52812c76d0ed60e0c81243a989a60ea29c4c51914350b063b587690c420b0439f52e9808e4faa936c0d71b093a2e0258319060e3a2a8c5c76b0ece0a34b0f5163a2c63c74233918aa2c74e7c93d91631ec1486e0908e489d17500c7458212a317033470c517581a637b28b1c46d1c3145861de887b2205450e88e8f2aa27f1db43b583832b8144de1e88055261920263b687690d860864404513388720e5a897c1271cf144ae274873e9dd70f441ee8eeaa23f173c363862ea23b3c441e28dcaa22f398c0948ed0a22b146427a51119d62018478a4edd8eda1dac0bf83810bee172a448c76d06320c3c3b488911d4e3b2c301930f268e3b7436286d70c361b0c8f38ecc91230e0c3b6876b02fe22442e585fb0c36444490d8f00a223174c319510b9eda4c3c77e48918be217d444886031d7a3b0c36992e8912322449b08f70a20f202479551039e3a3be41e28db6a1ff174c2e88f04a1fb0cec3bf50fb904a1ef477950a585d654c2847c48b0cbe36c2824c5d307864a3a81fc6030c6540f634e8e9e8c27125c05f86129fff0cc43308db08c2715d42a98e1a82bb057430986449cf70d042b2946097cf474c5f34d4986c61e4269fc10d247e0b54ab64c07881a4bba43ac28d2789139e0e084e690c7218c73d900080a31d1c248887500a2012401f8bdb97b6404c0988fb497b704cc09690ba910743ec0e681c11fa101461de874700a202245ed42d785ae45ac8a583d322dd014640182d30c260ef432286dd0dbe1b14248874710c634fc73d84671a925abc43d805111060f6c6034883a2be458488e8647110539ee8a583db22dd352683b83db20dd34fe16986130c8a1b7436284912002406c80e887b08ce191c7e28fa100ae220cb578fdc9107088c0e386090352220c9c44bdb97b63fdc80983d3201d2f6e5ed83e107b645525edd15907ae45e243ac74705a612444018875077a2f6cb529012980f049c8754bdb877a0b4c3a38491100621d409996ab092122660958fc490eb0ef41d1886390c6404c1e2915890c70f041e78ff685af0b5c8ac83bf22f10b5e1d383c705ad) (ReplayFast.packedGroup 6 0x2343b6876b02fe202402a85eb03ca10cc1d48be880ab202402a80350006023438d85f50f2e182c2618f3c8c174df48e4860a8f2f130c7b1471b9012176402a8035000619a41bd808d0eda1dac3b3876902fe215c4458f3308662fec4ae895b17fa0e5c5fc86550b96200436485fb0fa63d843cb926b0c323ae47b2871b2591222e42b8809000619a40f284330da22fe242bc8090ca6000c375480980063d1402a80030cd202340bf880910ae17d444584bf0eda1dac3b38f4d1e921a2c31c864312b2172a445c5470a7a14d42a184bf20ca21de7a683131bcd215e02a80030cd2215a404c055000619a4404885790ae03b41838535012e10d40af80f11579215e26185d090131d347b490651ee60c4c6fe460b8c021b449a345d19ee20c4c6fc43a992ba3baa02ac05503cb000c7a24031806244ca02ace5927ee000c33483a70eda1d9c0f28433086a01542f583a90ba21a2c36c965e8ba317ac046876d0ed605fc7b885d10b96185c3088ebd273e3db22e8c959082212f47a643a987520c4c06c8dba875303646c24055886a10cc1d485d10112182c6f68d8500aa439c824460b86263b646dd8127258239f22e8c04700060e9c20b85d12b4203f22e8c435008e020402781571f3e37b21d4d3f700060e9c04687670d420a2c2f88f711056182c20b41e59cb2000c334895d011a2fa402383a70eda1dac0bf81df082e17ac77541df8a8e14f46eb808083a339341898dd08277190c9844003811a000c09d81d10c02077c9fb81e5248612fc4349251262238ac1d48e5523de49bc71843a98c020ea20f2c1df00064fdc71d81e5024a39a20f2c1df00064fdc71d93b5025e368a0efc1d10c0204ec001808d21fe077c319886924a24c4473493b51be6368a0efc1d10276000c6fb8601011a12f46e193b524863a0443492512621074600181df1df2074425e8f6283a3077c77c800327ee12fc724413b83be3da409d81e31b9504ee00181df007a04ec9fb808b03a207940f08e3483cb04ec0458ee50262000a0e8ced526ee04ac73c413b8006077c09d81d103ca4ed473c41e582563b520e8c60b1c924ed40928e78827704ec0e881e50c1620220f2c003039604ac75341d1827600f40e893771cbe073c73141d1807a000c0bc93b50c1612fc7154179a6ee39a209dc0672745000e046800312aa074409d81791dea3b440f08ed11ea61744300936110d21f4c92884c31aaa39146d981e51d6a47bc9e48e7483cb018497681ab09aa39d415084d110ed05e609d81d1011a05e420681e51b9618049b0886924a2355478841e582f210344aa81df2a0505e609d895503be3b940f281cf2a0605e476341e58b42000c04687670ed22fc45f98bed0aa63a541ae8b1c83a3000c0ef81d11e923d8c3a18f6483a307442e98f1083a325540f288690fa649447ac888b1dbe3c145238d551b860744740885712cd35563008f6e9117000c3a18f7e83cb3d643008955011a35543198955000607943a18ee083cb07940e7888b02f21d0c6e34d55811a3b7c3198a4783ca073c6e1896782f23b0a4aac0031efe1d2c7ac488ba75a3662415cbf10e062f12305c03d051657da001c1df074e000c362888b12aa182c7a4882b0831182e4aa888b00061b1430581df011a1d442068f1112ce36dc6e185d30c5a21a492884c310be36349748d9092cf000c78881df1ed20154305808d0ba64c3471149559116000c362860b03be02344aa875112ce3be487f862d10d2494442f8e6903a235546d149678ea2182c046896703a2291c2e992e91b3a370c711886924a23872711c6c5011a078c3184e1d8c1635526cec5d30d8a182c261862d10d249446c68d559b3613449f44a4783be259c3a88f6309864ba472449678a7a1c5c2a183a709fe4fa24aac88b00061b1438b81df074e023429e85431e9213d44158db312aa39d426c81e317d5255677a80030d8a077c7a4888b105636cc04681e30a7a0e9c38b854309ea182c3b4934717e62fac434871f0fa64b245e882b71d69222e0ef95ad02763c4400181df12ce174c362860b011a3b94445862d10d2494442f89552a05259e362860b011a4d1c434925110be259c73181d11ede36724b3c08d0c161b149a3886924a2217c2e9888b12aa3dbc6e5495583a205e472f48b383963e7a445c061111520ae01e8ef50ba6182c046808b1ea218b443492510986217c72293eb1ce9074601e840d2495000e001860b03be02347b48f791e22174c0e88f730da618b4434925108da4c5402d8e2683a30c4c6fe80c908da389a001c13b0d9e077c00185af0e2e07443ab86a110133df43c2cf1109863962350c04727b507461d381df000616bc09d8f590e2e1a5c312860b011a1db43b393f70ea23c4472c85d3006a18b4435886923b249441cb885f085a3a1c34580711ee610e46fe8c072a06588c6e54179807a1034415413b83be3da2001c1df0eda1dac0bf88090006172c6f7813b1ed21d440ef86a1001e05e209dc17f0ed61db42e5800f033a37bc0ef813b03a202343678a4d081a372a0e8c7850d9e25a40e882e703763b1a3c2c1df00ee1a86a8186cf12d104ee007819d1df23d8c2618e49051605e46db813b1eba0c4c8ba4179881a021a09dc0770d96540c4b440038be2000c36581df0d9e3d72001c1df0bea17c42e6860b011a000c7ae8efd1ee2)) (q (ReplayFast.packedGroup 6 0x213c3da84c32849166e2cd85cf8ac20e0415a8563148a56ac2c7459b8b9e29142cd82388b9f121422fc3330a3e0fce42783a98f6a54fa15ac38507021c4c22b8653012e3982145c4bd097e4e4a11cc3811e1a3c44118c599235d07962ba891c83c30ce4ae4891d247e27e20efc38307020f841e7914483a30ad499841a78b5e16e43474199aaae4b7a0bcc2a70442069a075c0f11571037680881d71f9502360bb8dc502bd022e19886610aa61dda017c435005d015e0e9913880ab192cae3868a8097159487e40318c3e2182001c5430a7a1dac3b6808d00060e0478d85f71dba0154045804b1e5e037476684e5110a015c79981e101d6188c93586211e2a3cec9b68f3f09ea1b3c01840eb81d613f40998dac81d73ac40f08f1522224afc4468f3f0c323cea06ec08b00aa012c7978003234617dc14686a11e7a130472040578096015c001404b8006012c2fb9206811701547a282390005015602a80d9011636ec189926c811712140018edd0bf617dc04685470a7a05fc32980d9011601546db86d10b9e03746d484790c3a36640e5936681bb36dc18c830f204a186c6cc86e51b7e08c40e580dc80ab121402a80030096077a045c003090a015e76e912f03c900c62698c008007000c06c80308007000c02b912f1e55015e00180571b5200f40408031090a151c29e8dd680af00c4242866902fe015c075808b1b76368c18985f10e360a2c6c290250d8a17f40e88d98811705e40cc808b05163d340bf876b0eda0e0c7b6861b0b9617d425e8f7085170e0c01884850cd21db43b5817f062617c438d90250b961b142fd861b1bea3b040e8c1cb20bd06661c1876d0ed605fc77e8f010be2186c2e54179806205e477e831301ae37720bcc5fd00621b3404685d3011618b443591d9264e05e425f84bd0ba24fdc0e841798a8e14f429a854310ed022e034803d011503ae02b838300621214334808d0eda0c643b5830f02fe3d7477c8db7062617c46f690250b9610d475c861b1ec208c41108c9907f60ed47a485071949015e02a805681170fec043405780ae00c46db8dbf1b46022c6cc905d08ea3622045d23d01a2362202bc03100aa368c2198db70b9e1b2434b865307061214334808d06320c3c3b383150a86182c16e86e5194e36145fc8d6b0462010ca8191d71cfe462c0758dc305161c0c66f4055807a4dfa018c0031e8a00c402a805701163c7202bc5eb225e36a4207880300ae3c9202ac179225e00c47a2808d06320c3c02a91fb22c63ae202ad12f0392015475c403182f200c47a2805b88ca3de202bc03d0d2e151c29e932d090500c67a2817900b63d140bc85fd00621b1c2e7808d06320c3c02b8da303c618c443487d3033247ec75541998442117a02bcf4502f200c42e7808d05ba0ea40cc8d8510ea370c2618d8d0d4212f46d983f300ad066604685cf05ba194c0f1930f10d647640cc8875019a4f14046802d1b7210b425e84c30c4e119c7004627811a1d9c145882b07e64aa470a419986320c1c10981991bf2130c6e8828b281d0ea604686272a064c3c43488791e8a05e42fe80310d8e191c1d486a30c1708641108dbd1b310ea60468f4500621b1c9878179019a21a443c85fd0c8e0c6418786a308ce479c1108dbd1c1105e60018f2a8063000c795912f00623d741898ded01a6022e02d8db68063119418c830f006247ec0e581e31b32016e1fb92a4806300c40468319061e05fc77e8f010be240947558231044222345db805307ee368a018c383011a1db42a3831b0a7a14d40bf803122164c3c2f8902524aa22447bb918b10ce3dd2018c8690fa605fc0188f6d0be240947608e0508ce3882018c8690fa600c402ac319061e47ea018c319061e08c40468ec70442117c5db83f71b95000e001805500b605e43058f3301163cf440487970062379494883a9051620021d4c1e11d9900c6001805500b605e43058f33074e022c79e88090f2e3cdc2e9808d0a8e14f401891d910d6215ca07828b1d9a073c7588da107523cea42bc8011e7920262f881e11d9a1a84400c4c31c811e5e0fa805b000605e43058f330ba6023479b87971e76191c36388011bca10e48ea8030900305e4001860b1e66015402181e3039636b4758806701011e5e0bc80031e6e015402d860b1e66174c300808d03c607840e586d31b5a3b3475887f30c3a3cfc90e8e6f0c5a4ad442f408b83c607846d6808b1d99182e00183a72cbe05e400185eb00aa0e9c3b6876b02fe18442e5800f0eda1dac3088def0a8e14f423d923d1d6207240408dac82f3015400186690eda1dac0bf81790c1617ac3088def0b96003c9dd879706320c1c10980d11c4e48f49c592f11b951e5e3b687670db21a2a305c17900aa1e5c0688e19247a3ae40e4860b1b6d1e5e0bc8003074e151c29e847b00aa48f43cb81e30c1636623cbc1cb00a91c6e3b687672bb9016e02d8179874e000cb2f405b82f2016c77c85eb0ed61db4308923d1d5637bc02a81c92746368a0bcc003074e151cb40405b80063bbc02a808d0c0205e4706805b101e21b404681e103c61b5c7658da3011643fc31641798c02000c7778055011a07840f181cb0dae3b2c6d18eab007a018c04592d121fe3c24316886924a2217c0bc460b80c64e8a02dc05b2629015602a8f10875348f423d41e58c22597a02ac0030cd2) (q (ReplayFast.packedGroup 6 0x1acc74f835b135d167e4318a1b07060e0432184a30825040e2cf810284730e141c0948a82072754081823910c6003c1c28387003a2fa42cc86df0956355451d854b0ece0c1c18c800314a2083c4c180b10cce02746f84be9a60227564318ab89007077c47d41038206167e25086c88207218c2bf8021001e3a9451d8be90b3e06443b38e7b100627540a2927711be040c04d80f51b9d064651d8a4d0b8616d41c2838714a21a2c32f81911ee6152a5f4c863149a3a9451d848f0afe170c2da800f003a168c2b2856714a21a2c46f80af17d1355600b800f24ee0132403c807041932662c085a297d3197c04d904e8bf705142b385fa974f29cca32899e84730e0c1c082390942104a55ec0031d3a3d747b68f4b1be108e655e857f0b46218c11c8a1b02d6237c007801701060e0c1c0801d0ac654bc51d80af01e2026c8189035205e40dc5f48f82957b2af44318239143605ac46f891d0b3e2e9c40185fb0ece29545288bfb9c060ccc1d4c3a90f812e9e007801710c6020c4ac80791b912af64318239143605ac46f800f002e020c1c1838507020e1c00e80b90afe11ec2cf849d147602bc04d8de7157a200c6c18ddf1bb62fa46f54abd87060e046c28de11bba2fa46f6423990c60e0c00b800f157a12145d3880304723cac7ac8f690106372c5f4c0791bed2e9e007801d028a237c24e8a3b015e026c6fd4abd90c60e0c1c2857f03ca11ec34b80b9090205142b385fb123a29541a79196957315942b38a7794a2077c46f4a47926a02fc4e14989928202fc4e546618cc2299433389948cc3197c3308988948b098ca3149f983ae06fc892496786c249824adc38b143d218e00783bd002e020c4314955abf62282458d31d098d22464f88f5b11f5223608681111251222eb2883cf07ca0f6c8a4488587820f347f848798b0e352243bc1df11c5218e1c0838310c521d61c18387274921b652c8a7b0cbe29fa210c5870841217e1ec8ffc90070e141c3880290af0d7c1ba960f066a23d479688cc908715d41aa912090470e0c1c396928e27158c38948018c8e47520f2c57f25cd077e0f281df05af20041c18385070e0b5c1bb85970b3a0efc7938f2b0a950b5e400838310460b5c7aa83c11e4d208e40083831eb20f0479542d787060e141c0838705ae200e2cf85990a9520061c183810472121416b83810b2e16747888f0d235d19563fe93d688bf0f1480742b587ba548a0efc1e5077a005c007808708be07940ef900f07060ad41df9000856b0e047fb41df88be07941c183810caa0ad442781df0a3e0f5c1e5914a83bf0f6c0ef42b583ca0e043da919d056a38e46e980970ca6116403f895c8cab079403f8964856b0e0415a865522a9189e31394248d9b200ca89450d802e003c041445f890a0794372850d08bd196e4d48909246a08dc4dc461386b2184a318c33521490a2e2b088231ba507960f286e50d9a0a2c1bbc5a10b2e16747a18f45235d0a2e1bb86cd0c620a2c2cf91788c630ddc1458f591eaa15fc8d7442187060e1c5d342b184c60ac20f2c3770d9a0794145851e83cb18c421081e50702213c3da919d1c72374c04b8653256d18c61bb8631109e19563da919d1c7210e46e946318d9a07942b0851f0b2214042b985710ade0e0c1c386c9094618c427a872b27622a72318d3b114f5173e1c1838712522e9c4a044218d9a158421085910ade217a210c3770b9e213a1bbc6cd03ca0ccc2b081410ec60ddc11c88010946126c318885711622994436856f0b0e160c2c88db114e62964491884d0cb61954884835d0a0612cc38c871d0fba206442180bb084121b6366880103ca128c11c849b0c62215c2b085f510bf0e0c1c3851f0b2214042b8857314b22e9c53948578ac2544c04d87b90f6a2084427843d1013149c2c846318042005c007801d0c62296a401c09b282d20063668800847320042cf823890030e048aa4797904210ea366c1e50666158436687970b36140428c851b14ee12cca9f80f10ba31edc41884c68b371b3428085610ba2213c28c859a8f2f079436685010ac222bc2e7884f0f2e1464316859b8b36163a3cbc51b0d991c6e1a8836e8dcb22bc31646cd890a1b261c08383082a19a600b800f010118c62e185bd0b6a171c9d88a848c5b064c4f0459b8ae615c42b7848507060e1454184790d5e125c53d42b586661ed48ce94cb1c7108c6246892283cb0e0c1188a450b36121424684970c5a28ec52688a9056a58b434b86af0d6629544d881e506b61e222cdc231148a166c2b08383070e17d42c8856f0ae215cc5208ba714a918b6242833307021ed48ce8e391ba6025ca65865308b228ea313d1bf1ba5173e3da919d284a130c8cf42318b36173c1188a3a8c171bfc07693928463158c15a823905163d547ac82308b9f166c0a5800f07020074216809b015e412c14590528b370ccc0a5800f003a14042cd8a3b0b9e02bc04d8e130f6a1ef442788a31bd2374c5228381209610cc2d090508bf71da42c091ae8b9f14042cd8a3b0b9e0ccc2b08a410a2e29142c785f7a4ca213a2e7c59b14760e0c1c2856f0bee17ec5208517148a15cc2e745fb8ade0e0c1c285770b9f295423c86af276229322cdc59b0b9e17de24285a108be29122fac84f0ba31ed476d45cf856a158c0f28a448b37173c242859b0b4229142b0858f2d32) (ReplayFast.packedGroup 6 0xe0c1ae8103010e167c0b380b923260e1c0b281072cee248c516967d14f5248e1c08383082a040c043859f1dee248c00b838507024bc422b4df5926a246412d88fe94b3040c043859f0cb6218c3648a55144e24741ae94751d3e22b42aa87c503c2237a491c103010e15cc1c1838712460d740b281072cee3a6c52c4de98d1259126f3c5c30b6a0e141c0958d08ae11646efc5690d19361e0dc85731d3e1644177835d109e22e49328922951b125c5464d3f936a197c4e44a93acfa466ca734a858aa65a724d4c3351b4d22362a681b9028a46ba32dc88d0b0e2a4c2c393811a921c5c8f08363046e51b4542888d0aea196c4dc89a9233214240878355109a16342908ea095272a142ba87690b1202fc1ac8167233221340b782411b762524287858c911b16240b98021002e0d8c11b8119001e4d8c489888d010223fc03c8fc4951b12345324a85890a297a32dc36326c6478432d4a5f8b0e0e0c00b8385003a496c23c4a27892e124c5264a0d892e5aca4fac383070227d4a5283c3140b0f447f649f587060e048a282b522cd27861c283810dba1b64b2140c58b0e03124dfc58d1042214a4c8c509021e4402062d4890706005c1c2801d01891fee3fd836e931b38f47af40c58d5e0314241405783ae015a0f9c1f3117125262a9855114d91f460798d3e8f7f1efc2c64241828a15ac8d741f383be24ea0dcc5550aa2238a0b4c62d02d200742e18e3d03e606e4120960f0fa109067898347028a1d9c14282408fa30d1c0a287670042171c138824186e20c720dcc01728ce003c2b68f131c7a02042de81b9068e0e0c010838128e604040af844f048253ec6c3874d082909064a28949048225a20b4c62d28ce3c4c2b68347028a1d9c04385c30b7a16d40108017001e171c34787d102be02444c695c904e247b418e836306e202040b489911292092c4b44169802e008408b83830e9a1d0427d89bf04ba291c49a8a0d153a270c4f2816914f526fe00b800f01020074062894d12a20b54287906a9323005c00e80c510e20974523498da8ce0d1c2b6815f0416051440383712615201e9ec83748fa318b4a3385c30b6a1a3c789834702ae008400781010fa20a3c403462d868e15b46f3815f0042003ca398100847719f4a3340878c5a09cc11d87df0042003c00e80870ada0d1ca3394330cfe2596058827e925f0d1433f877c91d30d14a1742398ad208e23fcd427287a1322043c8e9010e289c11d87df0b8616f42da800f0b8e00741238253137e26340f58e3d068a19fc05782128fcb190c7a747bb827e1ebc3fc836e8dcb59f4087956c8a470b7c1b7427f8202057a122c38507021a044fa423b8c5a005c0078965010201e41398a8d1bbe16d4010800f0b8e1c5408087031f65067e329845c810f170c2de85b50b8e067c4df8087150a09144b240879bd2052c010800f01f61b946f489e105d22814131808682ab19fca3e40878dca0b3c0cf89bf1bd227841958ddf0b7a005c007815504fe0ba44b281b9140a068c0ea81d71f4a425c321808682ab1b940cf89bf1bd227842da800f0fca1e94174819d140a05541a981e70a45055611d83371bd227841958ddf041e083433f8097151a15840aa423b833e26444df823b12c91b963728a8d067637a44f0832b1bbe1eec3ef867f28fa15340a887b3233224ba3ddc19f137e170c2de85b50b8e26443dd824115091eee0cf89bf03d21b94546833b1bd2278419581412d2e551c1ba8a5f15260d241af8ef30eca1eec502492faa8e57245498a05299a24ba0cfc3611bd22784195814b1bbe16d4010800f1bea0dd419d8337151a26440cf958d0ac2509404c87bd114603ec6fbd02d205609dc0fe87789beb377c2de85b5002e003c1748deb010225940ce81bb1be701e47d281bf1f4537b633f91e29bd7008400780fa9bd309cc3164de7801e0074b4b80b11bc319fca334ddf81e618b26edc34702bd375e17293969b730cd46dc4dd184ca0d9caa74dbfa1f207247e74dbb8ece05142b691ae9b73099417282989b67238c47a85c30b6a003c1c0801d016a1a4c46094650cce22848af9055109610d428f434b864e0d2a6d4c35f0585362632186ea9b0b474c28f409f91be28ec04f89829b070d6ca1f40fd8042003c1c08d83235e051478680fd0986395a6c1cd8307023c440018307062a008400784c31b0a3964080829700063a8c1c18f2b07023c442de801705ce1d4c7b481bb1b12432a6d0c3bd1b3b0e0c7958381002e003c041911c9b1307147634d8580063a8c010800f04e609f40808e589b070e0478884bd1eb12fa61c283871ef63df42a549f58ad602ac22e4823909e173e8ce8f2c8b3f15bc2b985750ae2173a2c5c367298513762468590886303c426e44218842288c2a68103144e360c2cf8a2d17d228cc2b48a1f091615c42c5884d096615b446c8141001e0e0400e8f5722b2206421880af20a510866c18103144e167c5168be9146615a450f848b0a9a14bc1c18387084213d44118a370e2e27d42b983570f0e489c2c54d838206143c5134be98206289c5f48d831b0a14245114d85820614bc513859f145a2fa46c18a1f0cbe170c2da876f0d160e0c1c08387084213d44118a370e2e27d48af857306ae1e1c454919d097a494a6c1c59f145a1dbc2e185b5143e1a2c32f918897d315ac0ef88d893ab)))) (q (q (ReplayFast.packedGroup 6 0x56c36d9467090a003c00e84a308da02bc2fb85011007361425c45f7801e005c041850f1f19174e359815a88d3090c4d8413b827610b40ad86c507060e141c085f713c215ac2e9964308ae45548b5917f08d2180411c8313221911de1c1838108ed17de0ad898d0276056c0628697100615cc2fb85551d3e1644177884f0f6a54ea2fbc15b018a200c2b9813b0d2e23d42a98e9f0b220d441ab884f11b2234c8ce82e910ad174e24f815a88ef01ec7fb8477200108e62e9803703ae4f2a09dc15b070a0e0424282390bee1154b21813a8cc302e4a14413b82b60314401854d090a056c34b86610926077c46f813b0d6614046c188c68cc312140ad86970d66124c4e48a5106b650fc280813a8bef056c36c86810ca6121411c80c50d2e0e0c1c085f71546154c2498a5508261acc28089892c5517de0ad85f7115a1f14330893b260e1acc4e446618bee22b43e288a9233a056c2a987770662240c98386b312ed17de2b9815b0d2e51d43c4835b0d6624222cdc78906a20d6c35989ae88ef0f0c80c43778b8616d46ef868e845b198454c899b0cc629b2115c94512ba21544b641f39bf624ea0c8c5750b19056e0c88df502b506460ad88910b42297a0adc6970b8616f41c183850d8608640ad819103e608b41bb81f514b211dc043857f0ac61c4c23d8653045617dc01291ae88ef23bc49a8a9d06ba155474f4377845a056c0f98935153a2244280869707060e141bb847b0afe5a54043422d82b60e141c1822d06ee11ec0f9858314f624d454e835d0d2e5554a3a43778322056c2e185b5070a0e0423b8de72c8636ec346422d8b7a170c361815b03e624d454e819106ee08b411594e886ef29644778383070a0e048c9847b08aa15fc34480871532166c51341f3832216f42e186c302b616d41c1838506ee15fc2b1871308f6194c116822b004a46bc3b3868d14b207cca7488028bef000c1c183811d6244447778f15221a183c0df80370bc23afa1bbc19102b622442808697010e17dc1bb8a5904ae267a2fbc49711c65a542fb48e3870a0e046f3851f109a2294a3a8de903e517de52c825712050dde1c283811bce37a440142b39d1639aa0c8c15b11220acc2fb857f0322005c007851b0106238c5268a3b091e0dda471c9f50912125453241918b7a16d40c883bd0c89064628d8ab903212236001820e8bef0acc0ad85bd0b861b0c4488697010e170c2da868b0a022a347a28f430a3e38540b981eb0b6a003c1b0833706ea083c141819c8a7f0d74a1f446987060e048aa916b078645fa1fed4a329410ace2e185bd07fa15fc04384770b0615bc29f852f0d86056c44886970a02170c2da82b30bee0d141a3868f03721dec3a184688bef14043bf87430a9e11a2159c7670b8616f42da801706c20ceca3e868f03d60c741ba822f056606ea234c3830b1e21348cc88a50bee2a745398469091645aa2fbd43f28ea248a234ca9d146e29cc4a08a830b26122c26c918487fb1d9c6aa91af0aca36ec0b7415b91221684234889114ee056c1de850d095e0ff41208087090a14041c183850a3e213440194ad03e50ff64488383070215a48d793ef1b820ff46cb415b810e11a424288910a02056c28f8df91099056e53b85c30b7a11a436188910d2e126c0ad849b010e121428085c30b6a147c426884f114a4674446868b0bee051419c91af1c2a05648db45f7900617dc2b9878911de238c47a82ef2451223628080870a3e213c3da884d114a36ec44685730f120bbc28080870a3e213c3da953f11de097445e488d94e623ec078944482b729dc0438469090a16f42e186c31122140434b851f109a213c452919d02b636ec0ba415b810e223424285c30b6a1a2c0ba8e21028a46bc0ac815b236e2e9c33085730f120bbc3bb4a7788d2224434b8a77010d36761de850d0b5929de3b385010b8616d46ce8da114ee126c34585f71c1a36ca6cec4851c12126c6ce8e009c131d9c2e185b50d1638722d6c5ad220537e61c1838514aa52b448e492386a22462446c88d0ece2522448c103112237e40ba48919bf2248c43188911c12126c46f4e099122248c43181df1c12126c5284e098206021c2aa88911246218c3b385691c1211a423686c1093646bc4d8891d017e3892704c923090a040c04388630d2e126c52a8e9f06ba24722fbc1df037212144018a6d0ae63a7c2c882ef0bed224608180870cb637e408180870372248c24286970b8616f400b800f003a1b0c234846d1c6a1d9c711894111f602bc2ba8591109a213c3da8891297e38244b3804d27f138d64918df90d2e200c711c103010e12146c3480390062a8a6fcc923090a040c04388630d2e170c2de85b5028a37e436184691b7638043458e23235e05640ad850f0a3e46dc70a4e238206021c4918df908d236ec34b88630b8638042da868b090a3872710ca332cc62a8a70ec9491c1a38542c88e198ae615d44a04e15909a213c452919d2c5251d45d38aa29c1b000c18c8307041d38261c18385133e52b44814e019b76121424d8241149a294452a83070632000c2b98fff130602ac1064dfb94fe49c44e44df9820637d632d808694b30e141c0856b0156115a491c103010e1a5c32d8a5912462a7451b825b12e1248e6fa8103010e167c4318383070e51d41ae88ad0f8a212c0b281072cee248c74d8a409247) (ReplayFast.packedGroup 6 0x27c07e898304ae293207ec0fd10c6027c042815b010e170c2da83850702379c513856b0672590c4fa8c190d1903f6042809f016a005c97740b5870a0e0422b837708b1027e04f815b010e124c28683830702117a04fc15b010e03140429697006a0e141c0898314aa29442b985530662077c46f96430482194c3bb88a11096154c1c183870b1e1404b42887509e259da042c15b010e066c218819b0706005c00783810456027c8b49151010a401c1e28230813f066c07e85c30b6a1a3c349862d013e218c19d810307061d34b16877e813f003c00e80b5013e414207ec5c30b6a0acc07e868e856708ac0cd8383070245a48a8917b078608c651d8983001e0074058928a8457194c08186e70ca6040c1c182b30459066e2e185b503361a3c118810307060acc2e185b50d1e08b48c0419b8456003c11885b503364434007801d016a534c82842b3ac5a51f2115c15b010e031411883bd0206170c2da8383001e0e0400e862d0d2602c433484150a02066c886822b03aa40247c58fed200e176416e422b845615cc4b842318706040c23e80b9070a11e42c3856f0d9214040ad8087151a08c4219862d12920aca219c15b02dd0ace3ee858f06ba213c551919d174d03f608186e8806b040c1c1965f0ece1da40ad82b3006a218c04380fd0473121424d898314a208e452a40fd8ece0acc2e185b50d1a03f401a8863020616b41168abc8567128c24f803510c61d9c528898301fa170c2da86930b5a28ec33385d281fb0c1c29e830f0a6a03f43a78374847315cc7ff8a4c806b14f429a80350e9a03f201ac43305661d9c2e185b5006a127c3464035886610b4159853507060e141c0845d0bf63674216800302060e0401a8f011d1e3be436381fd132a12a44c140358006040c1c186cf006a3c9474986c70bfa08e2367c5d900063d8474c86cb1e6a07f44004035802e18042ec80030da608e401a93cb03c6301c6ca4035800600b401a8d952bea38b22fdc00302060e0c1c08f211eda3a7477e8f5d0d9e075c30380370bc20f0c9e544338866040c2e187670b6a1a4c3718307061e1d4c1ba45d387023bf41c18f2102063d741e18abc8b5b003c00e80b08867170c3b385b50d2608b47b942d78f421dda159c1032cc1079618c888c83730f241f18fea82b7040c21981e48277599c88641038276021c0dc816b02b60acc09d80870372159c0a28713235e040c1c183811e223cac7a283bf0a36286a0adc2b30276021c0dc8567028a1c4c8d7815b095a16b450d42b3856604ec04381b90bf6040c16b851b14a90ace1a882b30e2604ec04381b90ace040c34b82d701fa1bfc4488897114a174ca3a8515123922462ac94808e2704ec043859702051b762ac84b301e65172159c1b90276021c08187130276021c08185170a36165c53f8a510276021c0dc8567028a0e0c0108017001e0e048d785ad12760464041810f056516b60ad8383002e003c1c086dd010616b2389c5971b7503f607e8be8837304ec04381b90ac6056c25587130d020e041c2958d08ad21de03c8f828373224446681b910ee29b2219c5a1020506e646088910276021c08185c30b6a003c1c0801d0b3a165c05788c70d26538c8d7809b070206e46f884331bb92306448813b010e040c007801d119a16742cb80af118e23d42e185b507021a4c46094e30cce02746f891ae919b04ec04384a502b5231e00b804d235e0c1c18c80030419224609d80870206165c2ce815b002e003c00e8767288646bc05a804c8ba751d43c485771251166e87981c91f9106e608185a10206378c6f2859d0b2e46ba09dc1b90276166c2a888c7143d166e0dc859a886b0084007801d068e15b4a398de112c906e621a81b90ae604ec0ad86970ba6233431689491121233621a81b902761a5c6c3459b886a06e42b9859b0b21231e21a81b90d2e153cb314891ac6251d4b4887889007256c50d4435891a04ec0dc815b0d6626d434b857306b61e2445687c5260e08c2218c48d092628ea1a6d029086a420a0dcc15b018a04ec539848d02b603141a68a37027629cc2a881b9001e00744489051015e18b44a0857510061644427919d086122460ad81b9002e007406494eb20e9117e8aa845f22d50d360ad86b302b6031444841b982b603141a681b9146e1acc448c24713951b6e5398ba7133e2a8c779946711f5166e0ad8697109a22942cd41b9869a04ec0ad86db0372121434b966313a90d361a6813b02b61b6c0dc8485018a1a5c2fb88911d3e0d741ab89129123200c4a0485780f25272401c5750bee285cb1985908bef0cd46eb443983fa41020dcc94928ce06e2218caa31e5a27c21a6c15b0db6121409d80c50d2e10c41a694670372598c47d89f10a1e200a1a6c36b02b6121409d80c50d2e252471083272cc627c416f843906de0d3435989ca8873173c3fb44318a1e10c424284391006077c4f54439827610c44a48439119a27440ad8485018a1a5c19c95c90a3e213445285f72d3a250442ac3571d3d17de50b9475122510e6218815b0dba16d4010800f0b8e1c540808383070203cc85490af217a43141e1870309462942218c15b0db6519c6f58431119a236428780f32c1e5a7c85d88d30ea20b5484f44318276056c36d9467037237ac24280c5070217dc4f889d90ae603c42878431215210e485f45f78276)) (q (ReplayFast.packedGroup 6 0xc641878275248a0e1686587cb1e5621ac8ef862f23ce1b5c7a243839efe000c7518ee503a60c1c18783151d8e0b1415392f91cb20a5413a8bc28583000c75185d503a60b043e5886b0c5e41243698f110d223dca160c0031d4649140bcd2f91cb100c60bc8ec700621d74160818108424092018c1791d8e0e0c02881791d8e0e0c16081811eb21db47b483d91e2200c43af43839eb23b941c18181058240942e6887b070a10862f38758870b3b947bf80031d46074c7b48f0710d61f2c2d292451bfa4b0472c42c18a7a150c1c290731eb23cac0d5838500063a8c77281d305823dfc2698bea870b3d64772838382563a1a0d5c00f03021db43b583cd07823da478886170bd2172a0bccf5900063a8c77281d302f23a1c1c18f2b2706139c3ea87cb03550e0e0078e8700ba3b94152830f062a0684161876d0ed60e0c30f838500a20b4c4fb85ca870b3d640018ea31dca074c3b68f690ebe226c4a788611e210e0e74381a11eb2000c7518ee503a614f42a18f7f09f2135c9d0417983423b94187831502f21f5c424838310f63dfc162860d054e1d7400780031d46074c3b6876b2352185426887210dda3df42f3894f0b950e0e7728f5902f21f6440787d50f96000c75181d31e5649bc0d5c0031d460f1c1e683c11e8a3da478893e50d2237f40c68f7282f3000c75181d302f23cac30792c91e623ce4150821910fe389a0bcc0031d46074c43d8f7f0c1a05e479c8f7908ea389a014c0031d4617543b58769266e3cac03085491ef218640d58029054257fc7434381861e0c5438b82c5249d0dde0018ea303aa06fc6e5908d1d8d0ae67888f7300063a8c18c8547060e14d46fe821508ba0804b1c426785be2a4a0f2c0f1029d0526007836503d609948d38267029255fcacd80232c6a56ea0b4c3b7264503ae07980ea82b7143c2838bfe8207003c2f892e2810f003c15c804c803b002c94d401784ca4fb2007c00f02b6021a007c50f0862007400b800f0702079446c865b06ee28cc2a98103109a46641c184210ad605a428c80831436200c03d8ff6870700740f2865b06ee28cc2a98103109a46640b4801d086223640a29587003a3d646d0938886ef007432d843111b236ec1c18a2d092e147c42691990b0605a20f2c1e50cb609644b841e583ca094c1bb4383868e50cc21a437784b225120f2c01d04be09641c18385028a0d0c1bb965910b21e9c427919d06a225b42a983270eee0d2c1b7865312a20b7c0f291a712990e1621888bc870710c445e8de112d10dde756851f06ee2522081c10307060e142c7851f0ade121423c44318b1200749b54387892e147a122d36f109d08b6190852282d3007451b89190566288a07ed4b1044650fa04fc5810f190086192871a803b056c043865b01fa056c00e8103004249fc0b7856b0156296423588c6804303f404f81030b8616f42da83830042005c00783850b8e5664241847d0b06121424d8119010605a449a8a4714f62934087807b1f2505a60ad8087045a25044e58613086605a4551422d82b6021c1258909137207ce1ae8e9b0a1252e207ec15b02de056c043809f151a116470c81030b8616f42da8383070a171c1c0822d2b3205a423e959512921a2c2578591109a213c8cc88a5233a07cc796824505d603f43bb877105de1bfc8af907b231e12f44c4840b2ac23a5207ec15b010e027c54684591c3225242c8884d114a0e1c218886d0a0603f2122c09f02b6021c12289e488b3056c6fa443382b6021c70c8497086622e44a08555046110ce0ad808706b202fc0b39199109a125c2c894dd0aaa23ea0b4c15b02d110c669f89c2870f2a74539865f15450dde2428a58806b0d7c01a42dd85ca483a122c9a513e209062b98f948473125c118c35b207903161b091c0813f005c2de801d066e572411691ed02b6021c081800f0102027c0b782451bc2252406286e929f612144a888ff03c3043442140c58b7a170c00e822d0b8e16d419b815b02de566400b95c90042045c04380c51c323784122894902060e0c32184310b2221348cc81e110c60144991851c813f005c00780810b7a007419b95c9045a47b406285b505d6067404f82310ea6215a118c8630fca11a204fc2cf002e003c040897112a22534ae2895f0462027c16e8958846314643f2422d803a0cdcae481030b7a0d840f58426845715cc26e401d82b600740b740858a1e147a01ac2e527a1007600e856d0c5a170c2da80350d1e51f201ac01d1b7615bc0ad8085090a021c11885870b061474b4388630a3e295448e8a41109a0d74087934a803b007401a88a11096056c043854f010a12142c8851f0a02167a00ec22b0039027e23b8958806b170c2da8693003a056c04380c50a9e021424296290aea164442787b50db6021c2a784850aea16444268383070a128c04f94ac803b056c0438085006a196c00e8241010e126c11c85830a3a218a00ec00f003a02c411685c30b6a1a3400b90550102034c80d409f810e153c2b785830b2214744278863233a027a16ec75310c50ace1ae8e9a8463126c042422b893e02120efc5532d15066e321875c81fb0d6c7ca8935148e1f7205ad42d0115027e4c18a3b28ca2942042c09f010a170c2da83850702066c05a80fd1bcd066e04f8103264903f6b21868d0706005c1c08f1325e210543a68416813f) (q (ReplayFast.packedGroup 6 0x1f2c435802f1e8a1b5c317402f8052019c7ac802f00b6396408e87cb10d61f3443980311efe11947bc8095089a01d46fe40958bfe000c75185d50eda1d9c317911f0d8a4dcc7b9407580063a8c2ea842d08963dcc100809480b7000c75185d5005e019c7ac85470a6a3c7c2f7879b1ee610b403a8dfd08b608040c687cd10e6025402d4075805e1e6c03a844d1e8a0f8c6e5806925dd01d60018ea30baa00bc0338f5900623dfc01485470a6a01d40638e8702f2047472c8f1f0bde1e6c22d92b325de055c6e580ff005650020bcc7c90f961f4c435929910ce3b1c7be81810be6409208ec0031d4600cc3a88f7c818f019c7ac802f00623dfc01480031d465a3c2d787511e3e3df472c8867240200ca03ac1791b96031c743951d005e1e6c233844d00e9031e01780671eb25a3c2d7846710ca01d671380c71bf900be0338f5900623dfc0148f11023a00bc6e580750ea63da40d491611d0d06a62ff80031d46178401b81211cb218cc43591d90f960e5c1d5818f013a07d413988a71bf901d60178dcb01b23d12017c11d1e2201a403a8f6902f23d140018ea3005e4bbc6fe417980d2000c751846525de3de47a58dfc823b3c4408e8f6907ba0f546e58f4500d24bbc6fe80c908ce389a08ec0671eb2037e3a9802880eb3c440338f5900d24be43a68e5909863df2033c0311efe14f418783150a8614040338f1100ea3a1c27c84d71dfe3b1c16682ab19fe0f641ed8f6926a6372a03ac0671e2201d41ed80891b9501d600780311efe019c03a8f690c2a1db43b580df12ae172a06fcf110bce12f47be407580063a8c78880290ed61d9c2ff83d9097a12fc9218f7d1cb221ac14780df1bb201045fb82b880db00fc92540678062019c30a80750a023a1c092811c80cf14040188f7f00063a8c29e854300ce3da42ea806d1e0e21a43e981791d0e13e494c8eff1d8d05e6018806700eb01d46e58501025e047672c93e30ea901d6039930280db00c47bf80671ed217fc28080290a7a150c1f283df1b963d1403484650d22119c1dd8f791ee6389c27c911f23ae21a476387d3044e01640d44067801e14043b6876b0bd2172c1d08ea512ae144c4b0403180520b3c01884911ed100c643d8e8700521d2c7ac80031d4600c46e587f31d8e0714301805d00ce0f7c1ec8f451e22119434884671ef23dcc71386470d8e089c9824067805200c46e587f31d8e000c75181c500d2175481f886b0f961d147be803302f100c643d8e8700521d2c0948f5880533b940148dcb00ea3da4018806d1e5621ec033406d80063a8c2ea81d900560f44947813310d63d643e581b28063000c75180751ed2175403680311dca00a46e581d91efe17fc0e682771e560f449478127025a21a47438e5924a2037c08e8d9a839b01d47bf87571ed23b940018ea30052372c0ec8ec7039a0e043ea83dd0f963c4492293e31cb109de03a875d00da0c1c77f91df0a2e54c40b940759dca00a46e5807502663d6203ac0750e8e3dfa03ac06d00623b940018ea30052372c0ec802b0e9a3df49eb87c90fa607347638617037501b603680751e56188c0148dcb1dca049c0998e872d1e3d6203ac00f00da06040148ee500063a8c3b683190ed60c1c18a80751ed2185c2e585e70bd21794b268f7d223a3dcc107827703fa309a03acee50052372c03a8066836710840c740758c02000c75185d50052372c1e880311dca0764947812d10d2396492880df1b36134408c406d85423b940018ea30052372c0ec802b061e0c5476382c5058621ec03a40319dca000c75180291b960764015830f062a00c415082c100da3b1c161807300eb3cac96487d50f964f5c0998f7d1eb21d0421095971ed101b60188ee500063a8c0148dcb03b21db43b5806d00ea06cc0d78e271e5637bc18d8f6907a22edc05f8b1c86373b940018ea30052372c0ec8307062a179c2f4964d1efa447413b8bc485830c3c18a82c503a701c416340319dca00a46e5803100e2019a018c00f009e0054772876d0a8e0c6c29e85351d8e00c47bf81d31e5601cc89592551d0e3d64169875f0be60a947b4889b1e21074e763860f00623dfc77280031d4600a46e581d900561dac3b481331eb21d0c7be93d70f921f4c79893171d0e01ac2768e270e7e089c30c8f7880633b1c0278ee500063a8c0148dcb03b200ac15392730faa1f2c9eb8f7d03a601cc79580312675074e77280291b96019e0938e868063216c88e40299dca000c7518319061e0c540e9802900c6019c0328e27045e3b1c74382c3043e0a945d94029805200c43a68f7d25f210143c24029801e00c40018ea31dca074c3b583070ed20c547b48383266e3cac3008421070a1d0c16090cb052e3d1478886d7079200a401f8cd713a63b1caa086eb0e7e5804957442180063a8c13b87431ef90e160078f6900620e0c99b8f2b0c02000c7518ee503a60c1c18a87430582432c14b8f451e221b5c1e4803f19ae274c3758ed3255d0e0e7b4803100063a8c77281d3060e0c3c1ba83151efe1d5c9568f1107060e14163842121963cac311968e8843000c751827304ea396401d9284870b4ab478885ff00063a8c0e983190ed60c1c3b384211cb200ec1c282730e2a04042f680df1ee6083c74381fd05520b7c619438580063a8c01b85d506320c3c1c2818e8843000c75185d503a6) (ReplayFast.packedGroup 6 0x434a6687652102432486387c104f6086a336c66b054a007c13a8181030600540c28ee5063a19b447b8369022e22d4461810d2192068c45d466d8642562445a466b81de007c006866901f60a9484f42c391461e9c11642a5803e005408b82a4854f0b5416c89ce854b007c006866901f609d40c08183030a0b0c152831d06920b5416c89cf06c20d8c4d1890b13da04342bd94cd20fe1f1415388ad04421e2a152ce31054a38aa161c2d50cd203c44644275801a005400f81450cd203ec16181170cd609d448588c9021a03c47144275803e005416181171dc606040bf866d04ea396c1528e888cdb38bc1528e288cd7007c00a82c3022e00340a2866901f6243c46789cd01de38cc714812b021e390ca7889fc85870c340c08015003e06141614669801a007c0c2817f2a01196e0a28767068e46e232cc97901de22fa328c73d258d0b0e161864fac220b12319c24f0302060c12c824304ba25ec4ba899306c25352316c943013222ea168c2d12b45040e1b281eb046a05141a1831d04d609b408180a1014a008a303d6791f023e6c06990228bff027404d8ad68bfb17ec7df90d3025a42122fdc5fb1f5a049c84d45fb824604847f14217846a085c11745d9802255ca2e9c8851fd5173645a94e911ed00460088007015d09862c183b104c1172e6e681648b871d8c2ac87f08a57157c07881e507161ee43db8821106210f429584c6817b02f467d825917b116f62ab955a8a2703cc23bc70308ed11f6622847d020e1a5c9fe40c7871612248aa40bd8b7a2dac2ba85cb010a21443d7884d114a46642e182cf067205149cd8c8923c2347c1ae8e0328ea3bb474d816501721a5c38b8d15020e4c8c05e83b90762343468180290ad6108c289807b09c204fc80980ed018d172e5b58145141212142468d0d0ad6108c2e58d1f0ed20d8ca3885870d7647843c886b519121bdc11f8ea9015630f22e5c42306ba15d424284931a06172c0b38e9b017234542c183b10d29172e2ba91990f8a213445694750d2e542468a854f0b8f14242c745c3867254c4644824317b116f60b58d1a820b04143c845b58ae210ca2d6c57f09f613e423285310b4516962ba939a8b3f108c1a3856d0d1246d405592571d6e473a2a4c689246d148e37f8f128a1b15cc2a787a11e5911dea4b84771d35135e1d8967689931cac383820909d910ae98e84c8871f0d44116410383d608bc8db8103041903060f580a1018210aa1c6c5811a9102f62b98551091a1644427881f109a22948cc842d0b121d945058a0716d6050c1ae81651c0651d477680bb017a135c083810901721a5c38b8605187a4c8caca809d0762107c6818819087a10fc1c7838d0dde1964a2c44f1a332164a1f7c3ef0eb513b62c2878c89cf01ec2888fae89af380c983942328e913562b694671e26117cac244d38aca130e2509300898316042b28791020a1e4a25fd1b32a7d03d62ad80f50ff112a6087952a88ef20c43e142098d761ad40c74205840a082418e446ba54e4a52234c3c90932209c98a41d98b720b9c13285bb0b5e076222fc3452bc6177c8ed8673031d041630c91db0c96041222ec72d1d9d1166308934e8897192c30d818e886b146c32187548867153c2c744058af61012218c7b3112e10821cdc39b014e115a210ce391ba6025c3298e66880b0d748cc88a51c061e2405c86971d910eb6259857109b50c5618a8767060e000c14a8714875715d488c858c832f17940cb43a1808a05dc1d285f30f05003e0078650872f003c9aa4385801e19c21c1c00f2c050e06007864e86ef003c35c431b801e1af218cc00f0e150c3e007943485af003c35342cd801e387a160c00f0e6d0ae600791a483e3003c0f84279801e382a13bc00f1da5085e00792e28403003ca2b41d9801e48220e6c00f0e4d0716007866a8367003c33641ab801e49d20d4c00f0f0104160078104831f003c2e54023801e008a0c6c335100d05e62c2872b0f1900f601e819c823b154c2b982d681bf01049ef40c7a5de057a04ac55928b901d601f839e80db012494f40678eda1d9c2f2868a80b70b64ac440318c2e5392017c1bf03aa3662014c05b005e3d641bb8e59005212fc788402f8062037c7b4402980623da40148753001e00bc79580311ed2016c01485e90e923dfc1bb8e5900063a8c3b6876b0a7a150c7ac84f509a6019c51e85cb0c2e3b1c0e18dcb007e492c0928e8680cf3d640188f690bd200bc79583cf042e372a02dc0311ed200bc79580290a7a150c03387490ea601b427a8f5900ea0f3c1e0805b1b9501d67438f7f061e0c540d58ec7059a0aac5ea406780623da40178f2b0052019c036c7490ea63dfc2698f5880cf00c47b4802f1e5600a45f580671ef2181c03688110fb601d49db8ec680eb14f42a1926309fe1d2c27b406d89aa0eb4763805f24c63a1a033c00f17d600c47b4802f1e5600a40018ea30eda1dac29e87670a8618444ab8bf10e9e172c7be85cd0bd23c442618e5900ce203426a8ec724c6423413c84fe80cf00dc3e58703031d00c60178f2b0112372c1e880031d4600c42ea9137251d016e0368f108063000c0eb8ea2805f000c751802f0062075c7b44031805e0ddc014874f1cb23df43a984c11eb100be01480671eb200bc3a98f68805f019c7ac80311efe00a40018ea30baa17fc02d8e59023a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88e1b082231209196e35c86bd06c6196a237c54108de13d232dc65b02dd1af635c81728d770cac70940ad815a592412c824f12f511ae1d8846a844f060488d914120da435411382a7920a04344d3427b801a006c13d82a70b3202ba35cce7b005d09ee0c1817f0d6a09ec15346b5830605fc19d820d01591a9e24089ce852b06140bf833d0529182e19e860a8d2312cc07a460b830a05fc14b860b05291a3e2c08eba8d1b1604a4446898fea4664452866c85ef096445d42c385860bdca2346718aea48fa25fc325097d19b6701958328e919ae80990eb024242ea32cc5530b1d193e3da953c829b02640a646338a1e10ca316c33f2d3517861b484398302060ca6a43078ada376a153c2a71452095c4bd40ad815a0d843198947047e250a111c9a306be0d844d38015003e045c08682d506e243520fbc2230442419a056c0ad03ee12f44a141f7815a10e4017830705d207dc25ec18102fe12f20fbc7610ece1da40bf894b12d625bc4b0894f065a154c13183571b023a8c0fb81fd0fda55a2183c0ad060e0dd225ecec7037e3a8a21cc0ad060e369a056c183030a02b419d84bc815b17840568997067222fc19a88af12f102b62f08339015a18b40bf81ff087118b6006966a8bc3060c0c284bd8bc20c7218fc4bd1b7d03ee87a81cb221d02b601291b906720cd418f800d003e05fc00d80ad0c9e03ec32c862d1176252c4b589431c72158407787bd11460dcc6fb4659803e003407d818102fe093c32c8df28c9f003400a80808bc3003400a801b028a02b402645c98306061419b96552c9e0c722ccc689068a595225ec1d5037e3f6a10dc2e90435108619b800d030605fc00d95192ca90a9e129825f13250a9684a9099097a424a10dc181002a007c0c2835f0c9e17820e0c7b5233a1082017c01f001a0a940b580fb030200540bf821b054e00bc4a5808100f23e9c7d181c11f4900be006801506e20dcc4a58081005d086e00f800d054a05ac07d821b002a19ac167837106e60ba4040859901de00bc4b58a45129d00be0c08183030a05fca70831d005e38b22ccc00d002a02042db85c90e2a007c07d88f111760a9c38185988cd716dc2e4821b0e2a007c00680fb002a020433588bb054e19b2335c00d002a0204077866d12d603bc0068015010219ac381960b0a36427409990b88cdb06040bf82e10b3606fc848466b801a0054040895700f6582a334c4ad264917860c081851b51139e2bf8e5c889f09644b542a582da113c006801f020216dc2e4821b0e2a005415284e7145e1c0c04089530b3301e47d944e789ce24dc2cc8a9f048e47844e24599869e0b7c1908181030608b4ac482470fea283c4e283652461139e38184e70b3224f41a882c28b33060484c8015003e117408b890f2112044415589250e56430a273c34f05870b0c79642a584360a92227c21b054e03cc152c9cf1216279c2ac844f13da091c4d182a5064e06041a1965529d2194c1b287771d5e2732227c9cf028a1da42c0844f06d252248dc89e3068609544bc444f848e268a153c0f101e6232210dc21b0b42146c0068015010616fc28b83bb0b6e0e8c00f8101030205fc15389d3049203c44648f130ea21d340ed894a854f168428d800d002a020c2df8517077616dc1d1818102fe03cc12482a71f563ea47d18fa51f5a00dc2f091a11492510c4c0818912ad0a9e28d85170b6e00341d180150b7e0eec04185a101e6092403c89568493092415390ab07ae4282153c3c50796428a124cfab1f520efc7d6421b8492196c1a3821b0aca003400a801f020205ac0af82a7089e245451480f3049626ac1b2811713e60434845444f8aca130c0068015010603cc12f84e71491111603d94d6854f003400d9443286602c2124c01f001a03ec10d824901e642ec2b285110986236a124c01f001a03ec124821a84eb129c2d142499d4a09240c1817f04ea026404d898704f70d1410642758492159426180ef001a00540418f8300f201ec4ab4249801a006c0568e3d2b39086e13d8565088a15f42d18249059e06040c2821b0e660b1413a890a84370b3c4e6821b06760a9a13ac27b0aca11142be85a304920b3c17f834904ea1ecc8cc85990302117497b89ed020e567a124c565001a007c00d83470cb6519c0b589cf02020a9c0af89cd089e0d9405889a3288609244f1444584f60b3c0c08015003e276c48584450cb605ac1a48119054e12a4a2d89cc888b232413d82cf1216111413a87b3233248d44e6845d056627b213ac8c904f60b3c3b38183030a09d418e953d139e0d7c2ccc21b139909d613d82cf04e9111617f831f0676273c1a783a90af206040c2923502ca50244e6427b84f6242c33489db021e15e400f80150232050c2b28767001a17242428599020212ec25985071ce6421c73880f10a96232420f834728ce057c3298445012e521c4eb4669801a007c08085650afa168c006801b0cd20d1ca33816b02be273c22780b12886097c4f14669919203c484f86691c7a0d14006818302fe006c057820c8cd323240788767001a006c4bc816d015a02641b8833b1b9e46e2152c25312f109ee2b29300843719a410d82a5003e005408b890b021a435210dc2a5003e003433480fb04ea19ac33688d504363b948dc421b84c6060400a801f02fe0d241b08363022e22d446188f70286) (ReplayFast.packedGroup 6 0x11741ac8e4f13fd170e2bc814306fe0df428385c30f151f2e3b1856702d6168c2b78581150228d42ac810f069e14b23c0c5990a361d843b1814306fe0df42bd8781021e156440c87b31db623943e4c56709851e062bd835d0a361d843b187810a59166628d87610ec615f42d185310a9a0ec4b3b81070b320d742bd852c8b33146c2cc857d0b460ec48c980b90a6259dc08392950ace1d8447c8edb0e661ecc50a919906aa05822ccc57d0b3114b60a1837f06fa14b43e381648ec3146c3b08a7d0afa12842d185630ace29ac47980f10a9a14cc298837906fa026ca2287b9104210f42478a970762542494a86b32cee464c399887e8ec3146c26185790a9a141c3ad8761107111f623e80b902ce394c3e28717115a526425083b10f434b5ca8447938f861e8c3ad478d864e539a3c5c8390eb51e169cd88c50d8252123c0c54d098516661d884a10986478492085310b3109d62b182748ef7050c1bf837d0a5a1f1c3de81670196054a3b9c5610aba2382145c65f051511f61d8847c8ee30dfc1bd811309b620fc3e392348ed303c426344c18af21d6c41f87c7068e13041a48e9a8ec315e43ad883f0f8e050c38d82fb1d351d6e1bf837b021e136a39ec6ff0095133e03c82e1027d132e2658521099d1cde0ab960d020103ee4fc80fa8e4f07ac180826b041e46dc02180228887110c98d920c84571574115471b86fa0dfc3f84525893a486204ac50f1e5a02544508525109618ca389c06f2351066602081988e17154411546f786c60cec2b480ac8d2b127434a46db83263352367c0472b651b262bf849d263d1b1e07980f115d519363259592870317b4326818e801b00341c040ad801a02b2082c00d0209112e006844a84130034104445f801a117a26ac00d09a9132600684c8898300342604103801a040a0ecc00d03b1052600681488d7b003489f400f801a003a1cbc00d072d0e160068384870700341c14377801a0dda18dc00d06350c660068318830b00340c242d7801a0b5a166c00d059905c600681708573003415c4279801a09e213bc00d04ed08060068200839b00340e641c5801a07120d9c00d036506a600681a8831f00340c74023801a008a02ec05d25951ae696d877e8d6b194c9d546a783ae425a344c56709cd196e08681a3219d0ff6a5083fd22fe0f74807460b82020c1a113c883044d17e62be85e18a2e3aea2e6c5730b8917262ba85c48b6f22948cc857b0b6e05922e2c4971ffd16fe08395628b6f512c776438186760e022cdd44128fe1e3215fd24d0ca636c215dc2bf05760c722ccd19310fe13da2c9d21309cd01463ac80510ebd14ee1a39664897b179c2f2877a89732f9c25c405780ae4432237c3250fea1fdc8cc87b50b2604940a8444f8a7611ba18ac76b06290eb628183ac840b000c102439b8ad60e6a133c32104cd07962ad81e488430f3c44242b587aa0ad21b6c2d52b890c3e00193b285ef1b648e242dd866e54c2160c35f05b90abe1738dd0854f02f457c403d8bd600f2111c0031b29086e1a1961c83ef0cfcac841858b060c3a0c1d63b0bf1003e16b800e83030b3c7ec417f86aa533a0b8c3670581041619d8363015b041491c40278b06550a00fc363046d006e0f595f8802b1fec2c7400d815a009c0068171066e59540c1817f041a088c055801b0436194c01282af0302005400f816b022e576c1538185142627ec500835b03ed06160c0835305ee061448f893d03ee24aa17bc181153e29a454481f78aa207da0c2c653021a0d4c1b685530aea05943e0919d030a0bdc4eb436d83022a3c05f93fd0442416a17bc32d0eed0a9e4e289b3134e0a9c4dd89050aba0616246884280370cdc0c1817f041a088c055818502fe006c1759674855f060c0c2876906c60c72111c223138a10841258a948447060c0bf8337041a025cb2a86531cc2230c210824b11d500360138223001909ee3b395e08447091c12c894683ef12340fb8e9e804f009c056818302fe0abc0a5827b044628bc17b87bd1146374c3299195115e273a17bc561030605fc71c8f5b012e46c44e7422384320604062822312ce11d401483bd030212f48838ec684f71d9c111827a855f05c40568181030605fc1578361018a088c19b87691c1a08342e285b703021acc34580ab0b990abe013800d801a254a017c07b0912403a006c181001a005403c8081005e06fc7ee402f82fe3f42013c0ad030605fc15782cf06da009c0b882f70686595410686530156113c01788970b8a16dc34585e1059e0b8c16c896f129e56c447e4027855e0b3c1b5800d030605fc00d814b04f6166c19e91950c16083401385988b370dac16f86a684f705fc1a28ded04f50abe157843982961202157c5c50b6e060c0bf817105ee0d0cb2a820d01561a2c21c85c50b6e05c417b83432caa060c0bf820d01561a2c2f0865306ca166c1578327089d166e49b891f121e0d2c2ae93130fed166612f8a94855f0604a7382af0fee29bc54f919d0aba5822017c00d002a007c0c2817f00361dccb0486ff0aa6157414b802f14b50abe34494e6852b098c15742278b3606fc0ea8fd284470d842e441718d721d9c0568345044646e42e481708447196c05683450b8a16fc0c08015003e05fc00d86bd06e20d841af95370d6a1664aed86c325be0a5408b822303ee089c87881232181)) (q (ReplayFast.packedGroup 6 0x5c448843e782a224b2145c15106fe0df40a185990af2043c3ad85c3107e1e8c3e3816505f621042a7855711ce28945458a5d067250cc3ef4151851605440b5848f097e0f9c3e988e50f2623e225fc28b097e14443f243e7891e13041f3893e8983156c0a084c106f20dfc1be8765103220b43b443e78982123c1458a81021e0f9a260c48f051613042bd857915011306247828b124e15dc49f448f82a205ac24743e78ab605040a8837906fe0dec26d86af10721d8c4178aa10e7a13120a8c28b07ce288425f8a190a0a0de41bf84c111ae156c07884c7105a20d48cc87bd02a20bbc74d891689a70dfc1be87650aee2062260c28b07ce288425f8a190a0a245c3c985c3146a1304518448f83520a2c25f848f124e246c3e989390a161584a298933092a1b343fc892103822052247c38d0e2e06a414584bf06fe123c53e87fb021e3a841ac91e1138d123e91d828b091e514c3608a79049626da247c38d0e2e15e43b1814306fe0dec1be810f09be20e441f87f10f8e15843c2428b8a2e0a2a041c3b901050a2e1f3828b0a5a134c51a83e7091e12948f08a2b0d13092c4d6452d85160f9c2698a35097e28642968a1d0d1e1254515452d85160f9c25f84891431134e1f384bf051628647528a1d09120a2c1f38ea5143a1d9425f8a1906fe0df448b81430af6134c3fc88130aae2062269c3e7097e144450c448f87ce12fc50c807b0a221fca145c16b100615f425f848f05161dcc344855f0d9a157c1bc837f06fa026c21e882510421ef4709881b09a624e42bd8aa089a706a43b0428b891e200c3bd828b0abe0de41bf837d013610f441288210f7a384c35d881b003e14b426986530af63c6449c452d86fa157c1bc809b087a20943de86bb097e007c29684d389a62a823bdc4bf0d131a2446e448f890a200c2be84bf091e1f5c2af84891496514c2d185650912246c5278a5328d615ec1ae83330ef51f5e24488dc8ec3159478c85a30ca61d843b2880d0fae1294476480d8af61294499476186f20df447c8a9b0abe510c21d90fb133914b63b2814101361d842bd891b0a5a14aa3b9c4bf0ee61224a298a4a8ee706a4216877328a62a5c47686cd86f20df43664803897e3a9451c868980f6144434447738ee623cc2af8a6a8d5f0dfc1bd86ae8ff729f42858a4e8e3748cc26d43e787ce200c280871b0a2e295c2cc89208e37200c28b88030e3614041b5816d2c5e094c3fd48078aca139a401c71b06d6164a344c37906f61a2238dc25f0e351fce1bc837b0fe5200676487d5a68a1a5238dc71b0a02145c3ea471b87ce3a9453143e78e36097c1f391e1048e27023f9d00322ca4a8c8a6471b87ce1c6c2c084a50b46159c24047e58a0e28fa3e5c79b27ea5a6a344d01322b24a8c8b744f786f20dfc796870324bd0f9e3f283e709ee097c2b3871b097e14442738a4a89ef12fc296857b09ee144446e452d8a22246a27bc3250282155c3b2837f06fa20643d9953e87cf1f941a8876504be13dc499857b06f2155c1bf837d0286206441684c7102612fc525837b0a5a048424483e689ef1f94344855706fe0de43b2837d0fe6050c2bd8819105a131437f84c70fe21f043d983510e3614b41b584f7021a1f2c07988d111961ccc17387588d131c6c34447e58fca23e427b84bf0a22294a3f2c56704be2a6c273871b8a021c6c28b87e51502166449f47fb9316166448047f389ee22da3f2c7e50b02522428b8501097e51b43f9834f0b3228fc4db89ff09121fe405f810d2a4e204a3fcc37906f601ec1f347e58a2e140412f87d594f2166449947bb8af620623dcc39f073a001cb37471b8e360d443dc8e7b0a0212fc48d890d06420b7c079807b0f751ee628b871b0eca140425f837906fe0dec1be87b9123624e4493855d00f615dc1f38813103216847a047b9897e122448d471b8a2e14042cc857b02860d443b2837906fe0df42ab84f7103214b447287f5105a043411684c5098e27fc4ee86ff01da0cfc173944e8b3315e43ad92332cf90a2e1bc837d0515134e73d89ee897f128428d84bf0b32134c49c45d18aca168a27bc37906fe156c07885d12a7912fe28d84f70f721f541a8871b0c8603c425f9393059e559238dc4f70b321c6a3eac7b90fca166449f85990ff21b143ea47f989ee166449987f38d1a091c48347e58b32158c64c893e8fab1f9449047b98b321ee445b857d0ace168a3dcc599124e141c1bc837b22f245bc8ac83f101b2404a38dc25f12651abe38d883909b513de2cc84a109ee1abc48b478b8ac20de41bf80f10ba23b6a357c5990fa648ec2c0859906f20df43c585610faa168c2b189210136544c3dc88210882197c35789328fab0ccc28087d5287a54fa3ecc7b52a251f562b0837906fe1da23c5c1a90b3224e227bc4a10b321e2c3ec89390faa166449f85990ac205043b1837906fe0df476d80f10f661edc40c88310ade15dc26684c7124e1bfc381850107622434b0282eb09861d643af8531232658b439982d309ee0ddc43f47e592660de41be848f05151f6e28d8ea48fb3166448b47d782821d823eac5990fa705ac45b47cdad2e2a6a3c9c57b06ba3a6c28387928f973a6c510953d11c916662cc878b8aca1e0628d84c28ec30dfc1be855f01364f822ccc4a10b321e0428d87610f96170c54088e51db61ecc8cc91e1136e) (q (ReplayFast.packedGroup 6 0x112218cc72f0e4a063a0b8c15102e24dac04642d185ca55da0b8c15102e22a44046814b02820de41bf837b0ab603c40c989df01fe509c3d987b709a620c453a84c7099a140428886ff0e06290c54583b106761df485087df0cee00fc7e3417182a20d1c0a8817114ea24b42bc85070ee105c6395858502a21e44276830905fe0d8c1b48a25137a0b440a8817115161dfc29886fd0efa05440b88a8b047a263c342820885a30544046872b0b0a1e441b18a252482280c276817115161bfc168831913bd0e16342878282e305440c9817113bd0d2e1d884230936541a046c08d02a20d2c545817113be0544046819282e315640798170869702340a888e7069608ec3ef434b8b8602340a88a5d125a239c1a5838500322a421c2c14306fe0df43b287ba8697519c3298f130dfe0de41bf837d103a20b422084cd012e03b418342c385be0b0a1a3d36314050be6a5991fc85e70ec43c487870d2e1c5c3d0428b889a0e82058c347087a3adc14583068147028c05380228033161c2b68767028a0e1478994671c0e117c383870d070213242a584bb0032002c07180b1060d05c61bc837f0e063cb492e84cc811b143c0464105ac0a104c1cc82d6811b05c4046848b020a123c2a985730eca0dfc1be843b06964e5417c8e950e2e154c179858f109e46743ba86ff10a6205c1bc837b2b86246c27b890d05d614641f7434b8eca154c247857306f20dfc1bd837d272a163c42988170696570c50c851907623c5a1a5c55306fe15cc2c788590f4e0df43b2939505e6047417c8e95287e16ac2d3834b0e42222443e86cb0b4e16a412386a2891f1d942a98658820b0234245876502e20414247892685f75a5c0b94105811a122c08282fb09be12fc1b5857306f20dfc2a78f130dfe1314417884f0b1a123427e44df811a122c49c84bf8eca123e2a7843a85f7023424585730eca041417d8a31091e29ac2a8852d1271123e2b9848f01da2e54129899888930de41bf854f098d10f602493e3289a14ea17dc2fb01da02342458573091d0bee082808d091615cc1838097097e0bec515843d143a2e5412b897c85f70414245808d05f60c1c2b687670ae61d940a2837906fe0df42a7858f272a213c41784490a761bfc262444986f20dec22984491de2138477342fb811a122c08285730eca0de41bf837b06fa153c1d0939505f63bc47738e3709d6048c73244bf820a023424585730476153c1d08504891f0de41bf854f116210ca245c08d020a122c0a8896305c2123a245c151125a12fc2bd81430eca05441bc848b1516137c29184ca89bf054441a87b109be04fa245c37f06fa15649e3837906fe1564263428b82ee14ea0c8c56d05150236082817102a202340c8848b0b3218ec53a801f144918ee3b185530c76196621d89268c77007c31d948f145518ee395801f258e1a222ccca7d003e28c2245c36b090f05440b9419182e204140468191154110ee1bf837d028615d49ca419182a22a442cc893e811b02340a8837906fe519c78986ff03222a44538854f0cfa131454d882f109e05441c38a9083230d1c0468191090e295c71e94331316095453c419182a2122c0c8854f0b8629d421d8a2483233c4ca3385ed09923c4c37f837f06f21314417884f02a229d424b8190891702342438a790476295a243cf13090e519a21dc5850ded06460c88926811b10ec21683470ada0544a338f130ca61bfc04685c30916121c4938a750aea1412245c42d0b8605441bc837f06fa2a4454d84c509161e5c41944878bda132221dc42d02a20de41bf837d28ce3c4c0e286530742170c37f84c51066208421d848714ea15345484487890a121c31d8e07150118ee2a68a530a3218ea2a6c6a902f104160a888e70a9e054447381050ae61d941bf837d272a050c45b410582e223940a888e706fe0dec1be88f90b0a22dc0a185750cb2235c1b181050f224e5479484e91ead04160a888e70a9a154c08288f28cb323e40b888e504be523c47645998aea16622e1c1510a9e155c52e459982860df41bf87630aa61fc4427865889ef156427b452d86fe0df40a1939487df3c5c1f78ef085f70dfc1be858f05f6213417a82f3103114161bc837f06fa3c3c785939485f70dfc1be801505f20bec9ca443d86f20df42a8848d087913f649089172d2e125c499428b8b0e04120b8c151051605c449644df80f2258a1d0c3470ada0e8418380491b8a0e942f7853a89831d443bf44bf81e6123a0b8c1710aee13440a8837906f6153c25f84c11de23b9c28e83fb09fa367a260c171097e153c2bb84d102a20dec26f851d1e2e130427e8dae89bf05c425f854f0aee0dec26f84fd8b1e0de41bf837b109a213c41b882f09b6048426344df89be3c5c2038da489bf0fb41f88dae898301a4b3784fc897f153c2bb876506fe0df49ca443d937e10f21f3c151125a122ca29893282e30a2c0a8837906fe0dec0b888e70ae2153c2da884d109e20dc41784db098e131408880ed01e61bfc46888cb1b7205d20b8c17107ce24fc2ac815106fe0dec496857109ee16d4486884d106e136c0838111055e2442247c9df02a2064a1f3c15106f20dfc1bd8a8b154215c42a78433109a213c41b882f09b6131c083811101e6284415789e882e30f9c49f854f0ae20de41bf837b1e26519c37f85ed098a20b441b84db0222) (ReplayFast.packedGroup 6 0x399ca2691f089a715fc003800910010e5e1cb838d247616041b18563093a3a94166874b1d52134c26fd54b24061f52269c36323b905f632980250bca0cdc16e81eb24fe03143378617269a063c3b581d082f705ec0b884bf02fa121c059857f094a1acc33486e90dce022431f86070d261c4c8c8448786c207ac1bf84a50d660a7e3748639084d05f60be8ca5170602fca298bfb1ac905f6a8987b30f7a46644519453053e0bd4174837f02fa3c8c37f823f087614ac64d443b8a3655321bfc3372b910bd62438d1919620d54727429faa261ef445183330ac212942958b790a360dfc32186eb05ea194c17587790e062d620becc1b260e31920bdc4bf053e16a40bd91e1087505ee046833302821d8cad7835d09be1ecc3de87a52332229445194cd1dda51d48cf8dd30c0a191c2eb86ed0e42221c96c817b02fa0bf214fc4bf0b560a7c2d4930729ee1f043ec8d60853f12fc14f8170887735dc9d88d64853f134c2bf85ab0b520e34a36829f0b3610ec684865b17e910ee9d8843a8b5732b49d88ca48b532e3c9d88b828b4f1accaa186e90e261b222b7cea50a3612ac2b186811cce1bac9bd80a90c7e0e8a25fc1710ade12fc255857f28a63a9458985a70d66550c37486c907f21c4a2d3caad0af60d74211857f0956158c56f93070f8a22b43c4869729561b24708800923e23aa49f94599805211ca25fc1710ade2c2425284bf15be1acc3348aff011200ba2b7cb0f04ba2afa256c4ad1b1114ae04d84890a2214aa29dc0c702d914161aa810d094f03c496743978ac6129c28d8c98818f05c40b5817109fa031c282868d1a762dd42bf95430172380c3e0919d072e14b628d8592872f15fcaa186b30d921c4c35984ab0dc2194c1cb450589fa031c648962f047e310a063c4fd02e2031c621824f17c5031e1a184a51a5e164c28d8d250f96031a1cbc49d0afe1564796877719960cc407c8c4301562e54a6280c123e20e5ca2680c307661a5227ecd3704ba2f8a27bc259175113b61238259177110fe333809d113e2284410884b101210fa158c3530561137e905951318a9134e658824b1aed133624b848d1ac11326196908e897f090c55f448f909a213c452919d0f121ad43bb417182e205ca245c2d925c908ae0468331109a213c452919d045651d2172c08d06620d742a985911d3e213442788a5233a08ae776968b0eee1bb430285d70cae21720f0c2651dd1053e172814e82e305c40f08d7328a61f7a0f0c171045607848f08d7704ba301215fc25d18050786115816f057e0fbc19c81e0889332b412e8bb883c3154cae4843b092e184c0f08c84887732b41f9c24318010fbe5a3824b171d0afe657824b1ae908ae0b7833902e208ac15f945307dd056e5ea815b06aa04341d543ef8aea301403c843d1a32043491f82db0f861ebc287813c857f2e4cae493e707dd08ae0b8822b28a632c2115d453048630120b8c16f02e208ac6b8819319ca2e3415f8cab03d60d848f988971e590afe0c98ce5065a2e341ae876506724c1c5c681432b92344c9ad82d504c657a2115c17102de08ac1f981eb06c210ec15f91f3109a122a15fc1eb0ae62e3c2458497109e467415f832d0c622d6215fd229057e2e0a21dc1eb172235d48f98497109a02121f9c3f30aa610ec245884d2332121c245835f05d21122245c5730c6511262b9884d109e46649f6919d260e0c441328cad18ee125c19682bf2452329221dcb4704722e3a115c57302e205bc19c843b03d60d8400d84490aa6122c8f9884d0456164424284930d664c946a2448b8aa60d840f58b8304561234427919d2b922d9c42a86970c62109c5ac8639065a50dc371444980360d840f58b911ac647cc426870a887705c40b7843b0892154c2b9843d090e46643e2884d115a08ac2c89475090a124c34b86e70dd21a043218d44890f4c1ca668c8488932d1c1218b20887b0ce4ae4443b972232bc9839199109a1c2cb178d6282e305c40fccc5f049e2ffa0b8c57303f2112421d8553087a05c42b985c50aa6121c68a850f2d39121e2b982e92b621136426863282e315cc63084970b2221348cc94cd02e230e2224cc6304ae35d221ec57307e6154c21d835d087a171465680bf0883143c3ee443d983653dc630443b966a17145c743f3972232bca7b8d7483f305bc19c83e72b9218c408d876507de050c1ae83f3049e2f546018bc90a9e533419882630f821f1417e919d03f21dda1f9cc3918c62ea4086855300f24ff44218fc50d2e1214992808887df2cd41278b2087cf0f9c60d824f17710f9e11f824317510dfe59a823f168d0df601a967b05810dee100872686f315b40aa42cd8b0e0b321a3c00b09750b363c887230599053e19a82651dd2053a17ac19b0c861bac97e86e90c3208020b8c2e92b6105461dd80130975053e3e088a91dda562c38b81070069023624383ef011a053c3c583f2829f053c1f782f5029e0fbc04681710aaa05040a8837f06f60df49ca85051eae3ca41f6801f0a390bd60b882f50a3e213c4178171068e023217ac56f0dee0bd41f38920829f0fbc1bc808d02e215540788449106a20bc3de884f029e147c04d84970f9a29c21f9c93905eb05c42ba808d0aaa0fbc21d858f05ea0fca1f7c50f02e10e6628082f886f305c4046855506fe0df43b281410ae6143c9ca434781e2)))) (q (q (ReplayFast.packedGroup 6 0x12bc9c0801f2992022426591230392403a01ed381066e03941ba830b003e00f405294b709960854040937701120ee403180832982588420780552a1a1d7a10ac2272b6a53ea01ed381066e0dd4185801f0b12084c10680550be21a2c2e084290e2a56543af87592b7e00f4248873717b503969c094c906e2051400f833709960854052831f0e920394978937700d2018c3bd8775010503969c083370b12215c00182030df60c7407292b909ae56fc2578a0d2ba621c218fd381003e132ca6483370c02080c18f937723a2022218fc8570e9e090c12e831f18f61c0c65b4215a702007c26594c906e2051419b821502be036cb0a91e90abe1d24a038857008e081413f950b09ae18f22afd381066e18048e880930c79132e2a7855f09950af692395a8842b4e0400f83370b1214c42998535057a1cbc39282152b2a56fc43f82712cee0c741dc8092842b085494395a50d850af62c19381066e1624300929509f253b42578a0d01120af2332c54f0997132c33246018df6160c94a860100520c7237dc5430df60c723bec5472a1200a2041c4d7010659da3bdc01300ca01a427d831925724f523bad2872c4119965d88095177d18be05280090c0d180637d84f509f20ee48f5455f892e12345fc44cb8996025460682311821132e5e68231179d0fa613180ef2be10ebe079850f0abe163202fc50f01e61c0c1c5805f09961994418889d2be5017e28780f3071601ec2658833106a205c3d882f507d204dc267860100be0ebc317477387ca0f647f6477181b647a22fac5f50c651da6209803f08351d8637486e70c7208023adc6f705711cf6388863f0ebd060e1ce85f303051ca627282108bbf108c24f84788087010c93c41058a3204121a5c67f0bbe24bc383800f05ae18e43714105893e160c1d88643020a0d2a393d199114a1c8e701942b28e91abe2c486ae8def051cab74385868a1c341c246cd8bd20e92365c69517291b061098211008e06aa35ac06b23d11abe2578a0d22f11aa62ba8e1a8d2b15ac055842308ad1a4e1dc80a08d1f15b4397845e897f12fc9bb46898a624efa343c697287d1a163438675031d19f6ad991a3083119de42b82270ea61d2427d466f81a20324828445b8e1e46d222bc4571c96116a32dd16f224e461c0e5927a8cb341c4833906f116641e232bd0b521d2048c89d428f8eaa0a3c3ae428780060a1a323d4a5056a28148a242158d86015410a427f8a6212dc13f463d8b1212bc50682bc8077483401d84188c7718f4320818e8baf0edc39784fa8b8719ec1c184f9096a080438a86390ea916a689e90d502523fa204ac0f30129166e8bc90e90252403a15ed00f057a41d22b7c7590eba179c32244fd8a86445401444f7896a0802266c3e7031d12fe05283f380760c1a10ac1ef04290f9e25a86fc8143028427b41958402003c31f819485eb0e2cae142f39a663cb4664415b8a32056a0d1c1a3055907e6358879482b7128c17940dd8b1205bc056c02f015a071431c80dd090a13f206ec0ad005e071431c84492c1e51cc2b6947d02aa5a5c0b5833b02b60c1c14483e7023e03720adc0ad005e071431c84492c1e51cc789856d02aa05ac19d8f0301b60f9c97980ddaa6213040fc854f02b6093c2d4850f01b9085e78981c50e9e1ab437440db8026001c08040ad889205ac01787df015a13341f940ad805e11242b6947d1e2617b40b587df0b360c1c0a2833b0ece0fcc17a820706c21ae410b80ad2d0602e404b802f0892583c2b7884d10a646643d580db0b8612fa056c3610159170e91f807917a916ae090909e8b5301e45d445a7824643aa2cdc2f502ae00bc2b68f130b360fca0adc15b1641166e0f5821a8adf153c2c8455fa446133a056c33b0b0e02b229dd55126f511260b6802f02e611240e28639094a13f635586e884f3177c13c44f7814a008a18dc5df08be578c18d87290f1d04e6079813889db01e426fc2e10279134e3428673031d13362cf84cc8893137c27e43f387e62ea412b8c0087e709741278c6085eb112412583f285e316cc9a140518eb201440ae875e800b001404642bf8aa6164441e946482e35514a8941538aea1ea42d2402f82e200bc0a982bf1aea13b417a8cae82a700bc0a98d3904b2300a0a9c02f1ac605c45c884d31af213dc0b58b110136157c0a98c63049e300a0a9c36103d653a416e91f303420b3c3d981531eb60bc4674957d0bee345a27bccaf09db090c60144d3a3c20d8c0178caf04964ea46ba41db8112076a017c0c7005e094c27b402f818e134c01784ed090114b63b5921089db006c26f402f818e05c426f836b04b212942968beb011200bc5fa44df84be096460044d389da031a25fc07916410d1e1a383a2811b02344234431811a4b621f7c08d108900160468004872f02343cc42f587f20fba0bdc0971ccd031e0b880c70a7605ec17a839708620fe625586b31d4a1b241fc86e888630bd40b8839707de05ea202d33902310fbe255857f0b4d0e5e0bd817105ea1f6c255857f084615bc269852b09be384217ac17102f612fc17a91e11d4a146c0e084310f5a0fbc2028d771aa61ffc0788445072e31921f7cb8f16f21ffc0788445166a0e5e16782dc85eb05c425f817b072e15fc24e84231d4a146c269852b012e384471c87b323320fbc17a82e909be0bd41af91dc8a57) (ReplayFast.packedGroup 6 0xe5213fc50f0a320ec42c1960507fa0cec3b385891eaa003c0b794730ada519c78981a7067a0e04326854b00124a0413f44ff914a46642c194ad2b1613fc77645278ae6164442691990b0652b4884958b09ff15042df44fd847e2ce227bc1e5158513d604d809d158513ce11f824b18d911be5a5969d19110fa600f83fc848b048c12243b58aaa11ba18cc31907690ade15b94b685230cac1f4428785220a1a277c53d09f9135628185b4818f1dbc06344bf8a0e1b7223dc00f01b911b61f892a283b30d940ec446b8be6579a209c34f0b950e9628492c4867b071426a4149867a05221ccc5550b190e5628c83b10c86104c3b483a50bde1baa1c9c57511521f044278eed28ea562c701858f0e2e1a5c08380b90731059e1ae83b10b064664452816702ca02e40839411254e1a5ca7784fe800b0e541c9800488c704342a7884288c30afca3286670a4e504a221c2531825008616c802087fb003c5d043f39ada022c6b743b5876a325412b8c16876b092c11f8c4686f71c24388818e863f094c618431984be091c1298c1e85a700e41f941858e0e1c340c241af83d606ba0e3c025038e55fa15bcdbd26420adc27d4293807e0e92144c69d1b050a0e3d687af105e2144a2f858c84db1ce4aeb41e38e5e18920eac1e303aa444a10dc1b72882185c37142138da64602105c64b0c221b6436142039c1a0cdc14183748393575406c80d11f4106d627d84f5253a09fa0d7c1af036a021c18e410392ce06bc081404383d60cdc02141c78ca64f3a0dac26d03620dea0cacb8b2d3a34420c6cbb102a62c620c1d069019a3f8a0c0c771060d010e8e68043041d05de30b864482b356dc109400f8b12003c0b7413f8ebe04ee209841b007e4fc2072cbdb1fd2176c89e405f8b56435202bc1eb066e50ec8e640558b5e4e1a01ec14723f1003e0078e3d1e2615b41d094670d1e1c1c22f8673007a146431d83b5083212fc27d403da702003c2b68f1328ce38f46f0801f066e16242578a0d007a14043a8874d05ba0dd418583490112086c0ab820b00ae153c26585fb075500f60078e3d1bc20392007d381007a0dfcb178051001e18c43848183032a1cbc31c86ab076e032431240518b06146432184a307621ba437596050d560802007c03d2c5e160c9c0837f003e0cdc26880512a620dd4184830b00be022406494fb0c7e18e40078725096a1bf4a86874d0b861b7c43f813f00a903268ef947b288206d4a3f94c680bf58bc362854f2d125894287858d027621348cc805f019248fc5d9405f8a9e2c6458f805f164d04ee09d81532d3a320209dcb55012a2dfa064c5750f7e1692041c0f3163101563178607027656d4a1c86ea80a34e042c1803d06fe051419b802900a207ac1b086b3063a1bec93f80c501864b4497d91eb09fd01469c0803d06fe5324044962f0b06007c09f850f0a3e214402887af0ea21d2c3a98055001221fcade839f2872215c041846d08ce189427b84fe810705dc8c1405586fe532401482cf066e575402a80c910ae0dc404140c981923e847ee9021027a087cb3840c980f60334415907c80ab01547d080d3204d0146287851f109a0224064901300a2056403d846708c62fcca568b1c82b3404c066907681930224064887f0b3504feb1282432c4d03262878bb48107160c0a2815904060a2437d86e308c2152a02ac0cd01923e3a028d0130392449a027c41b082a0b4c1d2403da70200f417587090c62007c2c189a906120c2c1a493cd009e02ac2b58b95249a03b433a868504360c641db87570eb24b0c30b863b08b2140404488052a22121405c854f0a3e21443d786a9099601e409f81c71fb9013e01e938105d626a418493cd061617dc31883370b1254cc0278519095e2834041913b02ae063414c820b0e9a0224a5a918107fa45fc0c086d317dd013e01e938105d626a418493cd06160cdca9985f70e1218c42c4805102b2055c14c94b700aa12bc23d83bd07621d0420c92f100c6013c32c850f0cb50156235831f0e82104c0724051807a153c9c082eb13520c249e68349061617dc318801f066e1624109820d08860154345829308520144aca95090172121435484cb048609745a544cb96522c5c1188b2488f70ec41de8157270200f4175863109224a548e884b726820284038847b00f2143c7eb81c71fc911ee287906b08f63f5c7fd927b1f3911ee066812d20b111ae248846b005211ea248d28300d60ee427d447b8b06061422786f70d2611ea18fc4f309de0c7a221d381007a18c4175833702be14c418f887f253a4ddc5ed9468863f162426b84af141a02242cd4215977a054c592403da7020cdc01e80ab172a08540f582dd041a02043504215807a2e542b580ab2702051400f83370b06108c06d80a504c200a434a854b090a110c25a827f294e011c33a868525f20edcae4848323d254b433b8664814b56fc0048100807b4e0401e82dd014a162428c80890ea21d4c2578a0d230645fc80795d103c64fd40bbc3fd105502969c083372b920b741b081eb028a180439787250e92109c1bb8081014a05dca9c92f082ef4e0419b80e50762106433e8177041d039628786ae8103084c2f8820c807b4e0419b95c90b1200f428c84af141a020489d808302ae42d4096900f014a492c09190e88107574433794fd20e9020628c8a0d0b12)) (q (ReplayFast.packedGroup 6 0x1ebc269c4d300f202145b78cc5021e137a0d1c2db0345134e594969d17b911be5e08245165102160888084857f4de400280ad0e1621344528ed7091a0afc2a882c728e63c4c37f960f16a2110607983a488631c7c41d43ef84ae2cea15fc551000a02b416385730a12163c42688a51dae12341f7853d06720ba4a9882bf049e090c5954071806a0b0400e80712512559a1f7c005015a15442b985090b1e21344528ed7058e0dfc5b683ef0c6212fc5a843ef9682090c58d43b584862ad21c9d27f018a010c0d884d2872301e4b11433daa2e213217acc1f28ca32da163c35d13210b163ae82c7058a18e49b4424586b22642115c25f1ad907e617182df178d04f619183211851042e1a7848a800b1624002817281930c942aa8575069e0ed42c78015048a4402042c07905b604f2002c085003e003c0fc80050b122e2c6b68c5d092e15d42e28d6f0216153c67183af17f9021600781f90192001410c85890ae60214115854f1666171424b8b8902160a8e5ab83af163d08ae0648219000a07e404293790a9e125c2c1814506ba050c2b98765001e13442c491091d3e1aa429385910d2e1a6c34c80b9074e0ec4426884f10a65654257850f102e107c2a0969d0fe23bec3778721110e0a8c2e2833d14ce08ac6a542a3930a312c115c4310722570a042c573001e16245c38a6118b20d7415181450a9e143c3198e95287e1f74880884d04561c5c34b80b9020e02146b5833d05f10a8e0078c590ae6153c58582a3072652ea151d4a918b107e61519379067203240fc8005171618c4ae483ef19c50a8e9bc83390546032400295c9001e0bd41ae854f001e0bd424286b328f202e42204393890a1ed41c943ef87fa344213fc50f04fd0a8e064800f03f200141518395872a3172151c58901920424002854f0ae6003c2c8884d233222941f7850d05450fbe599923f186d0e5e5558f5b16ad0e561278bfc85eb2ccc151c24f163d04e616a813883170a8c3ce41858bde17ccb4f4167a53a1a22085d47302dd042690a95c8800b00142c48083803e05ca002c0050106003c0848257001e0424007846e82132ce41278b24800b123404180050212093c12b8c0e8213003c636825d175d001604180c90aa215d42c8884d114a51d434b8589010a213c8ce87b5000a3bcc127946504ae21348cc8e0301722b040c28c0c800b15442ba8591109a466470180bb114a51d477686050e2e1a5c05c958b0212042c0838589010a1d9491f8853102e212c0a1800f09a20e5434c84ff2b2a059c1d3841f10321bbc390888710920bd461a897f09e20fbc1cb8005174a309c32e8705031618a42f14395909a4664ac581070aea15441ca84f1175a0ebc6164185830a3c4a237c25d162902161f484ae8107020c2468084810713749bc800f0192162442787e1233a05cc24685510c620ce4ae49531059e11bc78986ff0b36093c58d8b1901060ca48d6459b967a2cb458a8573075d11be24684f50ae60afc127846f167513762a8857509ba4de4064858902e615d44269199247e003c19c95312b92166c2b681c509821cbc2d58c3f049e2f722d5c8a52332562c33681072819166e24688a5233215d42868594857f2c9c15f8b148b2b348415f8c3e8a7b2cbc15f8b6c835f000c0d744f185ce4f021dac3250a7a0ed4a7387b3025613c229ec595064a0ed409894e687fb15d41fe450d8cda4bec27f4395909a213c8cc87b5247e0e52237c09516590e668e9839882b714640ad43fd8a1e1f4213fcaed0fa22bd2118c35b0eca32ca064c54f019208c41fe827f003e32a213fc0c904620ff45a2857306ba143c319969d109a09fc64142318a9e08c2230c49712aa022a118c0c90a1e003cb3f823f1665056e399815a81931234064415b85d2066a0a9c09516b90326064815b02a608c404e846104ae32da230c55108c108c60a9815b001e03242a883fd09a2307c61089730cbe007c61185730e16423c426884f05de46648ce8e911d3e494c37686990d361c0421888870e425334595415382b603242a883fd0462054c21fc23f003e003c59e4231801e15442b982310b22213c8ce81530991056e00780c90aa20ff40ad801f0a1a32ec237843f184514361fe80c9001e056c385884f233a1434a32824f177d1436385884d0ae62cac8cc923f06ba09fc60a415b8a1e147c427919d109a22941fe801f001e03242a8815309ea15cc1ad815b047e2cec598807b0a1a0e2c59682eb23fe02247fb427f85d209fa27bc09d2c8113d65cf9465167913265cd9465167111be65d946518450fa61d884fe875715d42a8923f08de13246384381ad3a322a13fc5b71b7a13fa110c61d26d1078e32f866316750326287848d07fa0e0411081c50d5618e41db81e32c1e0322110c3e9001e02cc11085ff29e2414a110c27f07fa0eac2a88089001e02cc1ad943f0676572406482212086034c7ee43ab87d209fc1c0800f0a3e213c417881f0f6a154427a9467038a3c4c32986ff09ee14f4397851f109a22941ae83ab0d5251d42afc10701721a5c0b444f78b7a2d0a27ac4f509ee093ca548ab68a7b16f465143818a1e09fc506827f07d2162400784af0d5e3d0c19e8551016614f482891f7046217fa19ec5830ece15b4a338f13034e1c1c1c0833d09c24ca229ec0b309ea41421cac2a71de630f213fc27f0946) (q (ReplayFast.packedGroup 6 0x2ac09e80ed01ee2d041d2835f04ca1bfc9e6829727aa081414381cd0d82074c181449b8aa615d4b4e858f0a7a30546449267109d08862a38553032a0fcc110801f06d6031c284810f2d3a4d8c2c48c89023643ac24b90e9093614722a3c19507e6088400f83f3195e135442691990a1b19c49b18c8a8443007c5a68b470aa614241c088510f5e2c5c110850c86cf49041b34541892e2d2a29ecaa715ca2a1456d452f984632e42e28cba8a4f514c63f452195ce2b8c56185cd15c9017e02f812d024e422a26fcfc51fd2048c7da44c98e220822246c757277659b2046c35b0a12154ca1f869f29be1c6437f8701289e03b4046448b8a1e1182212c5470849112eb1781f8888700e4946443195ae3b5c56343f38ad255c210fc47b088508760a1810d2bd2058410f821d0fd10e26a37940b0dc50bc617884ba833f0e240cf4395872a0eb61d68773055d0eb61e983df07c23fc21cbd0052c7a0f347fc4395ad1a400a1c9c07302310e462f69494871f18640c743698aee123219ec5830e450c6e08793fc831306245eb42f389f61a2422591da84f30da418d852f29061e4435b827885a31c4c23f4285872248d213dc63f0cf61baa138c2d70ec1080eb1d92210dd505560f58361066e055433f892f0a6e080ca86405780963c642f6833b0aca1d9c1b081eb05ba071c13d86b902d60a141bb839304e2002cae68056855f453c8bb83db20090a8e35f862308ce08ca14ed6531116174a13fc5eb0539096e28b872b0b5a027e395809e84570b842648f5a83f316240b98195802a040c0c8c3631351040e00a858903f2040c0c8817282074e0400281f9015a14240818015031a046c0f1819521d608ac16a90d50e9621e2115cd0f16ca154cb3f91e1190507e60818005023606340fc857103c603fc84580f104fe2aaa0fccd0917060ff466e41e38222043c5b24195997e2d5c5428ce082074d8c00a40fda8a6005607e818d020634d400a822a820700140c680fd1aca040c284854f0329040eb078005031a03f46b280151ade154c1c0884f233a0fcc62e8b8b066e154c1c0884f233a21348cc8509021e3a6c12294af05de32a405c87770ca646f47068103161904f6284857306ae1c7c09e85211d2903f600a80fd03c606340fc82d10582096c58f41f98a122dcc0fc8d3083c703f4002844881fb063400280fd03c606342a782c707020cf45b241e38ae62e0c684923f2332113207ec0fd002a078c157818d05a2153c15141f983f20aca151c573031a0b1c24b947305450b465c382c18a9e0b1a157c2c103c700540c681e3055e153c1638381109a213c45287b504820e5c1688b44855f2e1c5858555058d03f60c68015000a03f42a98ba31ad6358c159850903f346644268386802b153c00a413d9dae04442184015800a063400a8d65070221348cc813d071e34d209ec2af26f200540c68379072900569bc82af28e60bcc1a88573031a378409e82c10a1207e400a42f3a8e6063400280ad058e2dcc5ab837906da0bcc5b242af831a001415780fd1aca0e044269199071f59f45c540fd855e4de41c783510ae6063400280fd0a120b1c5c48327002a0b8c58f40fd86a215cc6b18b83064e122c68482e70a1e10cc07e884d2b6232921c7c351031a0b041c088590f4e0e3c670832703f20dba160c00501590abe0c682af1a6a4de419c8005031a35942848b8b032a0914174953119510abe9bc82af031a0014056850907020b1c426884f114a467476b82c0811b14242598381109e20bc26388510f5e213441b94df0e2e1c749e8808d020e203c1d68f6f026d0b060028b7317122d94318837f168a2ccca6f968b0e2e1bfc01a82c12cf636e2157c18d000a02b41638b57070221344528ed7058e2d941c0884f233a0b1c15782f396e62ccc1748b1f05c206248828079274d0abe1bf82f283c30b9c0f04221a42e162c11082ae899303bcab541a384c6068a257d58f02bd0d9e13283670e5a48ac1738e0f0a3a0b12246c1110e3e46aa206c10f16350d061a0870f1d1a0b9c132955c88171c0cafe43918f8a22b4abd43818ae2171a17ac6b1242e4f9a15fc71723550ac608882b0831b16240b982bf0b120e040c641e3800a03720c6c18d091a0afc2a880050b1200bc2b885090b1a213c8ce84df0b620bd426481e3230246242579525081610341ff9173231a406c1c8915e85eb1544284848d0ae21634427919d109a4664938899105de478417a8257211e30820c6c2bf031a0eae2c48381832205ba10ac37902dd063615f91e1057e0d8c23d937928a626a42a88509091a15c42c688510f5e0afc1c0818d164e02149b18b6c831b1544284848d0ae2163442887af109e46749b18215252606340428b50842b14242b8858d10a21ebc05e808504290e062a88509091a15c42c6884d233249c49b183ab070114360428b4089eb03c40798aee83470d4c0d144f185b6435226fd453057d13761b5938089a709645e6446f84ae312215fd381057e15440029379015a14242b8848d0b1a213c8ce846f06721374a399379000a02b419c846f091a154428485710b1a21443d784d3091a154428485710b1a213c8ce960f09bb14242b8855109ea5a74ae4859488df4de42a88005015a15c4284858f10a21ebc1bf84dd135218c41a4846f132202145b744dd86fe15c4284858f10a2) (ReplayFast.packedGroup 6 0x11020b4c0fd043e07e41538235195a0d7400b85890a9e143c04a8e950fba50fc8808cb70e2e02e434b810702d108d621680bb86ba1d942ba81430a9e140c2598e950fba50fc9ca871d017608d210fc2a701fa07e4172847b05f600bc24b8575016a153c2c8884f0f6a087c290857506ba153c12f8303067215ac0a284970b22213474f86970d5202e4211858307d213fca4880290a1e1384187c6f70146057c97c8f8c8607005c04a8c9685f707e417282a70a9e125c1ae85750b12164474886a91d3e213438b869702de4664ac5810701721624056816982d205ca172c49703e60a9e07e80b51972125c2ba80b5002e04045e0416982d200320cac54f09aa12cc281842a816b4e048f083ab000a514c05a8017003e00bc2b88509032a2d7c2a9858f10a21ebc58c808526c62d420cac5a52cfe46642a9884d070e33c205ac19528a602d4007802f097e003c01784b90a120a9c5cd8ab1164e125c5ca82e100f2147c0769224854f14242b882fb2332213421940b586c6007c01785710a120b942a98381109a1f9c15380b5061e2cac2c393630f220c0c597430f8aa614242b880b50c265a749b18c14854f0e0442687e70972514c1b182a716962abc2c393630f220c0c05e42a787024d8c15342e5803e00bc284836305ca125c28f884d23321f9c17d8b4d0b0e4d8c3c88b6d06071c5c15842fb8b4a1432172d45318d608fc65b42a7909a213c8cc87b5246a0a9ca5f8c3c82330e64a13406580ca0462162c1011629075626881d50d222d7214ec0dd170d014e26a8b90805700ac02942978ab654d2144c50107590a1e2ac840a82fb1b640be4283867654c213bc01718f1001613980048203153c1d7403b80760402130c54f050507ee0fd910c848b2dfc2308b7c830b5a5c0c2839c846b192435187ef1101088641184d4843f509c00b41e9820e104a05ac497016907861bb82b90469077e5b68b9f1dae2e420eac503171d074e27b90f71665067e97d819f037507362c482fa83874e041398631000906ce21182b9076e160c1bb8482834b1194119419f8c4213ea029c05303864b740d2407184ca0cd40384191803a559a0c5c2610b06108c3ad40f9aca60a74445842110bd03de1e5916c811b0754a94405f80be137a045c5b30b5e1cfa002c005002e022c2a78244811707e49c08017000a0bac19a84d10b12062c132808b033e05bc2b580f903ee559c1be82771c2d022e9b1826506be07e41f982eb0a120cd4268854f070203dc426884f1dd22294045808d15665364557408d84ca0bac9e6835f066a05145ca93d5039a0df2045c381109e46740468b9d01162cf2046c381109e467442688a529b224c459c808d2d15062e0fc9381002e00141f982eb0b1206440e981b30316067e4d4830b2bf205ba0c5c5530702213c8ce84d1023614242c4818b165e2dbcb4594df0dfe1c5c0cf418b8aa60e044268837109e1d8c2b88353027a044459e91ab1d0643540f483310315074e5b6813d173d06ce0d985090a9e0e04144885116de1ebc0428b2883672dac09e8b9c833f1d5c0c6c7590c861472081c72710990376216818c800b0374081800482f3108c24f85830bbe38441db815b8366385a081c01701fb143c2a7967e800b4e0400b80fd0b1205bc28780050ad610fc2a783351b061a5c2c1849f020a108c708845702bd03f600283f3003e153c08180fc823b15cc1448b39297a2aba081c00f0206143c007828909f9040e5ce848b167903f65cd8239173d03de5cd8289173d0326384872b0a9a05e4352837b031e18fc3aa40c787625144366841a806b5a5c07e4017806a005c59f8103018e31ecb4b8c7d0aa6032463b82c70a4d032600b8035003e31fc08180c718f65a5c63e8b3f0aea26840078c1305ca124c0828c74818f005c0638c77002e2cfc284854f058e5a7463f936318e1031e00b80c718fa005c59f8575001e171460940c7802e2cfc01a801f18fe0d74081800d0e5e153c287853f2202157c3ee4035802e31cc01a801702062cfc0648ad9047631f41a785531322005c10f4035802e31cc12f8c7a802f4e0408e801701ee06541b58287018e154c4c883491351005e07b80170b1205bc2688195028a15ac143847b0aa600d428785750b1e5a744269199114a067a01ac2eb066a0d7c132815b0e661094014803509c60b120cfc33d191904769c09453002d03de0ca801707e616245a680f7169e15cc0e983f3169a154c1758335028a03e42b581df168e14241c0813d109e2d04417835f04ca0dfc21281f72ace2cac07683310966131c0cf811c83bf05142b9855305d60cd40078b2b0a1e18cc427919d03be1bfc0f0835f04ca1ccc90793d1052e0c3c3ab41e1801e0bac5a083571d2a1c5c24689a881ef0bac00f8367168e2d0408d8b17022213c200bc19507e6088407b83030a1e0bac00b85530aea163cb4e81e1191a126c163847a83c3213c42682eb066a0d7c13281e127da2b9a00bc575002d0c0e0ca83f3050e143c2a985750b1e5a7442887af060611ec5ca810f058e03b409b807917810c0e2ba85530b1e21348cc852f06ba3a54ac58717020e00d464485c518290a1e2ba83f305d6005e65d844d233219c4645835f002d03de1108b4f0ae606541f98b4d01ee074e2fa8aa681ef15cc1f98b4d16960bac19a81450a821714595847b172a))))) (q (q (q (ReplayFast.packedGroup 6 0xd5416a923f0f821f84079813500f2005e2b68339002e1dfc37f8281065209421d6c2d504c61c0c8e143ab848609421d2c26301de572a1cdc10f04890c06180950482f305e45ae43998af2043c253417982f205a40b6417982f233cc8f08c7b04862f32001c0030db50e560018468870f000c9ad438180064d421bdc0030fbd0dde001933e86cf000c60e436580062d221adc003190d0cf60018af68663000c660432f8006342a18fc0031a010c3e0018d1c8607000c5bd42fb80062e1217cc00316d10b960018b5a859b000c69342c7800630aa162c00319d90b060018cee855f000c61d42a780062cda14ec00318ad0a2e0018c668513000c5e5426180062eea128c003175509160018b228483000c5eb423b8006302211cc00315a108d60018b008443000c605421f80062fb20fcc003093107ce0018ae083c3000c64941df8006359a0eac003172d07360018d568387000c5cc41b5800635ea0d9c0031ad106be0018d7c8357000c65a4195800631a20c9c0031ab106360018d468317000c66a4189800632720c1c003189905e6001816915e233ac07881790f664664159958b299a339c0838cc30a2e1ccc2eb91d105d215ba0bcd425288a33c466f8e3d185a0536197814c82d3000c67584d302d633320adc57b08f9054e28b8ea4827b425c8668125224904e60f595df236d04763cd80490a5504662f2933482071dac3b6818e8203146c2618641059a0d8c90940fd8af20c9c08540dd8aca117a060c2ff275d02ee03483ba816b11c427040a78d2e02e417c409588360a2c20c408180064d22029c3950512014c15783d722ad014e1f1965a808f000c5f2403d8306034406c8f96806b0d0c0d580a10419005e0018016803715fc2a5401791d21f7a00ac0030325003e00181891875003637984ba800b1bfc14b4003a6f2001405a80150006006c00781c3001a005c1298b2c802f070c0078005016a0054001801b001a005c00280b5002a02040014017816a0c7a006c005016a0054001801b001e070c0068b2d049e2c62006c003014e02d400781c319a20ce42a7850f2d3a572466240038b124e34006800f0386001400b8035000a070c007800d002e15cc05a801516ba1714596847b027a000c5a840358ae6154c00781c3058e11ec05680350a1e00f201acccd0b92309200bc0b5002a2d8467984970b92118c6188003198900362c4938d002e003c0e1800d19e2333c5af84970a1e07cc0238ce8801b02d400a8017038600142c4803502e6583c0064035800a02d400a85490ae602b431981c3001e21348cc82b3165a095c5ae4017801e070c05a8015000a33cc67a854904ae30c2007c4dd012a001400780b5002a014c05d9381001e00d400b80ad06da2db421e93808177005c00780a7800a02d400a8081810202b4029c1450d66014a040c0050d8a037410c80ba801f02542878081002e15cc00780f30c6621443d784cf1649003e04080c101fa125c28f88510f5e2134452800f2702005c2b981c3016a0054002800d16da2cec079835705aa04e43c38445020e1c5c8e88244801b160c211833906c215ac3b3800d0d061bdc2dd872f076e06cc05381b509820dd207ec0c1001e02041f7960f270103060409381002e02b41b680c11736583c5b540c18102125c00280b5002a147c42688a50182095c00b85730589030605a85490006077a040d381002e0b0405680478ae600f62268583016a005421183390ad605148cc83e909fe380c01483b909c202e41874017812a005c01e8035016a10f4060403d816a005c00a823b1a85005e05a80150ad6001401e8047090a125c2498d7f084635743b3839b0316005c0564047816a011c04080c19a420ff45cf4081816a005400285491e261bfc0408b6f16520b5428780f304c2554a040c0b501020ff468f40818aea18cc05a884d233219c461f825117b9011e05a960f1afe02d400a80050006095c637403d816a350c05a8d41016a0054002854908dd005e78986ff002d000e1b28343028a07ac2968b95015608340408003008e00f40f040a38686051406086b303d60d9429691c1036206bc100820e80a7160c9e180c30bbe127c2b584230efa1bdc1db854b014612d40ad401781e60652002c0fd000a005c08c8095169900169bc814502060d6c02981f90ad600140568553020204742878686800b040c1ad80530aa6134407e8101089607e400285730b1204f428483811d2a213c38b919d048e054c1108b2d16a20cc4b45849f05d21bfc0c6848e82a708845a940538202040c0fc856b06b6051402980ad0a1e153c24f943f0d2e054a08ec49f02a5014e08080fd03f2001426893812d2e2d7c287805301e621443d784cf164d040e07e80b5000a2d8408c8095173d03f69bc8119020207e408e80fd085a1b1405d80ad0aea18cc2c1810282a7108c2c1877d2c0e05e208ec0b501fa005c04a8cba823307e40e6810182d2040408c8b9b000a054a08cc1690202153c08c80b5173a2d2c10f8aaf03aa143c08e41d588f646d437f845b03a9087e08c816902022d2c2cf84fc823305a414e8101892e05a405a81190ae604042a782388233046423d8169016a13cc5a74119838605a408c8571092e02d410f8101802e04042a784ca843f125c12088ad10963a5a08cc571092e02d45b08503044204645cf8ab30a46) (ReplayFast.packedGroup 6 0x8fc61a4171804e320418f819116c64c1c0b894f70f8233f468187b50d0205ec71c4191814e33dc0138c81063e341c1c68d3d063e0e3438b8b6306b212a2013c0271a06060612e8bd0804f029c67b831f0d1a18c46838cbd2b4e1ecc8cc8181186a506c67e8b631c06562c05c802726bd060618f80a7090e33da053c0a704a6091c61a8c8104be0bd468140a7863e097c6818d07094a029a0aac70d26e9029e05382e317a1029e5b1857b063e0d440c08cbd1cf63414193815515260dbc0c8958119fe1fd438b85172332029c701418196c60c7c1a88321152608b467f87f7062e46747968d0482ab2d8c2bd81e8826b1b5c8c6411f8052006a08bc14b0d8e509466c40e19db62dfa040d2ed039e21ba03ec6c506f5003e0078330808f02040234017802e07541bd834b00f902568e5829080fb005c153837d002f0dec0b98135032a5a5c04a801501c208541cb82150af6005c91f87c10f6a09440f940178af60b54131923f0f861fac3e087e10f6a0434b4b81430462068c14e86bb01e6005c03e40e1865e0d6c19893070f821ed435d833d1bc208fc157409582de15b4ab8816f1e2615b414182cf1b1e0d840aa81952d2e0cec3b381c5042e13043a2874f0742047c35680e1060e59a4ac7811727f60c740d7823325f6067c04a80f9015a0c7c14a800281c305bc6c7836106761d9c0ab80e101b6060418e81af04663e3497d819f0a2210640568381052a0c7a0d7c229054618920cad453032a088209ac1af061e005416282d5021a0d542bd823b00f203cc09a41afa8a606ba07bc1df056a03dc16f8ffa83c708ac0f18d088207040c0f8409d85ca0b84122401b8ac6108c00d409983ea027404c8afc87530ea409781251f090ea681481291f0504ee09d84348733182498c435781e203cc574412b86ae0e64095813121150e662d390ba86af44f484f812521a90d0e1a195ee869f064c0c18357069d027604d809d02250e5e163823f04ed0d9e1cb8367049e09821cbc23f07550df61278244869f1fb419b939c86931d943b181ae83e709dca1381f284f703cc1d6427184f609c2194c2d514890c5e2bf85170ba10b7e15a83c92021077688681dd2c363f5215ac1df01ee0f7c1e38ffc81ef0f8c1f080f683bf0e5cb1e83e5079e459a0dcc1df0c8e0ad40dc42d989d20fb46ea42bf9f523eb41ea8fb084731384b1b422b83c604345c1420384060b8c16d8cf884072f8416c8bd283bf191c0ef83d7077e3ff20efcff1079645220a7cb87045635b40a78d0d057e35ac0ef82091a6215ec0b585051615053e0ef82091a622e1c15f8d6b047208ac6b6814f04050afe0ef8e7b047308246988239170e043468682bf2c1e35aa15fc1df047208246988107170e043c6b0857d021a34343b7828b8a2e0ba4399875d0d1213e4a5987590bce1514af3423982f208ac6b682091a62077c0b58b871616562c19583a8845708ac8f08ca68457090c5fc420984b22fe2101c16b161507de079817883230d443e741698a2e1c2404f872b0eba1d642f3820882b7327c1238d2881eb58ec39440bd9672318405e811301ea311cb3e864f0f8103d614580bd01ea05e419a82eb02b60d241ba415b851602f407a81791cf631ac6308399022502f6630828b0ace141c101815b0226043c1458191188e0d3cb3e84a90f861ebc11580ed01e605a4316965d03ee0b64636845d017907de38f80bd04ca0b9c0fb422b8af2043c259815b02260644623967d0f861e8c26d87af0f8220bc14586e5026e0b7c1e28169098e39ec2ac8c6a832305ac145415b8516052c07a81791cf631ac1cc835d06b231b48f08c1e81eb044c07a85010a2e3184087855b04562eb207ac113284e1ecc8cc80f518c248bc1598c3d08ba31b207ac0f5115e31aa07ac57d0656509c3d9815b020e043461e873309f212c434492f50ba2064437f80f50a22080e3c08c4e83231d541fa84bd27a5056e8cc958b18da1174a468c3d183e098c16a923f0a520892089caa500e308e40898ad700e2056c565851100f6145cb54415b8472145c1ae82390942056a0b2c57b06ba1cec0b24071959e043c0898ad70af60d742408ac900fa2b4c0b287c10f861f148ce87af115a064456a84311dda0ba438b8ab5040601c45624203847213b494985011d4a2b320c8c2391cf62b14283832882271204564801f159e08e42c0946d158e15e491f87c30f46044c15f8d4880fb05b4552807d159e06441018ac28323064418b407d80fa0ed45614191a60e1f0c3d187af06ba1344087850709520da438b8ac703222b14194c4ed156906461af82e9066a09941be819127a10c5ea298ad6840701f45678203159a155c11c868d15ae0d743188ac501e60db4563960f08ee2b52101c2390d1a2b5c1ae807d159e5a5c56a85590c62144c562407d847215f410185e100f9080e252823880fb08e42be820315aa18c428b8ac501fe168c07987030a661acca8486e7156a0224565839100fa3eca101c239159a15f42b285a30a2a080c565807b071612247f6929726790b4e24e85630a76399a140d203268a14920dac5af2af1051e2b1937a804b051c01282b8809b364c71f4025804a194c0a28007009a021ca4993ce810f01340438317060a009432992b0823f0b4c00a95a1023e182a0cac25d0486093c0da81ab02aa0652128c263021a)) (q (ReplayFast.packedGroup 6 0x26e0fa909f03fe229c823407d86f6062c02d8763000600c4ad387b301de189c32987b70fc601c419581fd074901c60018031065605040c1837f066e009c13183a5030e0d3c10782f503ce50740c4405b800600c40c580ef039a5a5c0c6821f0112026c03c8f8f1f6a5734aec400380e200841668003093a016c69691e101461b2c18c405b80420b340018145023e008416680031d4a2dc4211849d0ad605142a1805b0d2e0c6c69286612935016e2a184b10af61404211849d0afe15ac0a286c908fe0e9c27080b9015a380c087871a800701c4001802100fa323c02d8d291a46159c2bf84a5014634b43b291c7008e139c28b8d2b0a0202b42ae8b71096615dc0a19307021e12a43e087c30e2e1c7c41787f10f46009c143841f09b6331c1d382e708f249a491e95bf1e8e0b22051c02102f501f6001807100b600846948d23008e008403e8c410ace34ac2ae8667004234ac3468d2d16e20d742bd81430d6612942bf876509ce06042808bdf005e01e408782b309523dac25981650f821c5c38f8cc70fe20b3c013841f27820764b39847880fb00843468d2d2886028c5b88027299a1f0c3d1818106d200ba038c16b00070084166800303120c0c19c801523c2064cae49531004e087c167807901e6584a001c37b000608fc0c1400380420b34181800306720de40e68763065a000c1ac8021059a5724af5802680b701f40b5802104ba2f7a010c02100e24e32010c1c504a6008412c8ba48043029c010825917e100860858171064e0084013805b04b22c72010c36b004200c40a28029234e58fa010c149004e00842b087f70f6a03743fb81c1271905260bc802906d60b9c0a4963e82f3042c0b8c2591789042e21c80310642029c12f82c31ab62dfc2bd824702163284051802682971274169932f05023b22079c0f3031503760a594312cae063404c8171288603720b8d4311db6352a06ec25f01360822053c25f008e029a04ace7b0d8e03fc01880dd02f205b42ad804b0dfe02540b841799cf6011c0bc824b18e9037673d80dd198e015c04c80b3178a022443b40dd8062156c2b294270f661edc8cc8831034651241c2834501ba578c02b82790dfe2dc469680952bfa380cac580271a4a02e408387310362145c17991ba826f509c66940fd9cf603f41ae8079026e3494663810f05c2141c0b2413780f239ec023815b026e09746a741379d36043c3e187af0a0e04da0adc16b0d8d03f607e8031064a0b8c1b58a93089103f6171836b0892099c0a2835d1d3646643fa878d0f8a22b45498ed70646009c07e8c510682309a07ec0290f1a0dac12c824704be03f48d38bc481fb3284023815a81db354c0ed8d2d01da336c1338b8081db354c0ea8031032a357c0ed8d2d064e1564a3584b30a0e064c2b3833f01fa09941738b8104be050c2bc967d1aba1f04417919d0fe2107c0ef80ed27220a6427286ff0ef21314329842f1a9a12ac22a41df8a0e1b941718bf281fb06546af8b8101fa009a0edc1d5006205ac0c94195832639ec5c08cdb04ce06520eacd53032607546af8e7b19b6141c34886ff009651246968c53049a2fca0eacd5306662e040878bf300f2141c07895492a7d073e013811b05b63ee20e2c25917e506560b58d2c82eb14c429c4155873a58ec0aa40478ede011c00b856502ea07140ca804a838b1dbc02380171cf60bb40ba41bd857e06f485183e3214d06f61ee83d72165068e0598099207106563a884e6830b02cc07f86c701320ea481a417582ea1dbc02381a282eb1dbc0238017037a146c0ba80b1030a05b20bac1bd032a05d40b68f130e9a1ba20bac76f008e005c0de851b062e510c73d81a91e32012cb4b946f0e9a05ac08d8089016603fc0e281b91dfe076c0ba8bfd178e2fd41b68bd2838b03fc059811b26be1b1c04c9028837b1dbc0238807002d05d60758175035e2c6c0888b20835f043c0868bd482eb0d348424047808e15942738175032a011c0e286390b421ba20bad60f02d9011eb0781750cfe011a0bad4672c1e05d473b81958ede065400b960f02e506560ca8f13009605b20d1c4a5002d0656383870d05ad026604c8e508323519cb4f937502e9060628b8592814f09645f7407180e21604a44836b2c7d01c612391e104be327a018caa900622c1411a8181160e16040d48afb014e2c0ca218071291208f456e418182da00c4582960f004e08d40188b051cf61b1c5548aeb05aa584c03c8aba82e3583c0134031955200c457d823502e22bfc0c0802729f22c1c1c6871706aa12a20c0c03115f657240188afb02e22bfc19a84bf15d505c611a851702e105ee0de93a882e305ec581817104ae044a0b8c23502e22c1c0bd8b031d4a2aa4a7b8add00622bec1b081eb23e6225c57e92930c622baa0bdc2350afa00c457d8ebb15fa05c45838aa902f6044ca32889709ce14c477d417b846a2aa40bd8add017e50a472986970e2e12946ff849129fa57420bdc487046905c60188afb06c64ea458180a7a3c2092c56e403184b22aea013c0a719ee0c7c0138d050352341c0b88af316c605ec61a81811a065a5c67e80b31de61ecc8cc84a5260e380c64080b90d6659e43748031046505ee0538cf7063e009c68294431c7a340c02b824b190105c60538cf702d60c7a013c0a719ee0c7c013816b15e5009e0138c8102e2) (q (ReplayFast.packedGroup 6 0x53a01bcfa1006e3f7202cc1a122a900de7f4901d203e3fdc7e88059006e195209bc01d249503e607c81370006452a07cd00101f23fda02ec60d00b90406080914d1fda04dc8a241018382000c080916483833fe407c9002837b39b472341b9a2aa403c0b0917e83633ec408b8faa835b06c40d6814d02923f9a0d8d12d1fc6058489c41ad9fbe03bc89841a99fd244d40a6913a834b43940a690d882d300c40b490048347068c07b81191fed068e800814d2295044e0a48161201503c607881128343403c080916a826b1b5409a402b84fa00aa05fc49d0afe158c24395430d66139c1fc80c3004a0b4c37485df0cf21af405f419f8bde0a4a0cdc245049e0a9a03ec07d0511065616a82e10481064e9098780831b47bc0cf418b80f6403a0c4cfb90ea63f020c3c0b303d617620c2c4670309047e8099019023e40020c2d2fb0349060e321837a82e3492431b817080bb0174155888e83033e243cd8f8282ff0074901840482f70be41b28245006253d20bbc6690a3610ec256864b02ee066a0bcc61b2ce505de378838e82e30ef40fc400387b6000a0b4c62b000505861ee800282bb0f64001415b8912000a0a9c495000505361eb800282930f54001414387c2000a0a0c50b000504ee1e88002826f0f3c001411f879a000a08cc3cb0005045e1e4800282170f1c0014101878a000a07ec3c3000503e61e0800281ef0efc00140f587ca000a077c3e3000500061e480008103180c040401f8c1e007a064d3f501e9016602c8398813f1b6408c40839cf60052030c3530439007e030880b035900660778019010603bc2b3801f0f02000a00fc0830b0a145c07785670b4608dc186809f08ba032439583bd04b6113c00f8465253a11ac15e924b01f103ce1e98002803f020c28b845d0192007c39582ed0eb103be00f816c819300540b4872b0a2e03bc1478101013e08dc18580c9291a007c0798459232a0c62077c72b0a2e032411b830905fe027c38480ef02021844322871104fd03ce14687550202184490f40ef89921d52076c5110005038625091930985034e0f5833706c20c72027c57d0a2e09d41d88781094214c407684d7252a1ccc94e804e80f701ec001405b81a6016c7c340d381c20364069903281c303bc09880e081df3eb406b8f8281db4a5426b873329a10386b25904c816b167405a40dd804211d437440bf8c2a029e05a83ba81473eb40688f908137438c04d8125025e3efa04dd0b1210a04a47d6405380a610740014099837e1a9a006c473016a003204bc7fd00b9025600181bd23520922046c5ef24b1021602a8426800307e41ca88290002100203fc04706f501f612782c680e3146c321813a80b703640699044806301fc0014027883603dc0014021882e06e400140058716000e002800302d9001602d802700420014001803102b651140a681371c7a509c6134027804200140018031022e00140019427006100860108e7b00b5008601080030062001476d800500b6000c018953f01e23acc0f282ef288a314404b8d4b004e357c1c6923b0e2e18642548d510e6a01c2013c005000600c407894451a9617dc013805b299a1f0c3d183691aa218c42fc8ca10496356a010c005000600c401080e080e31a147334021800a000c01880f11d662cc471e944516ed0016010800500e22d52002c0050676016c02581a900421ecc4529199000601f40388cdb1c06562ca3a80b9020e1a5c93f8ec9178a505404481850e9a023203ec05b000a06a401087b3233201c466d930718e901c602d8e7b000b016c01087b3233201c4268807d16aa016c3d9919900e2134403e87b70f5e00142808b1d0bee021401340058f6e20c400282eb0eb21d7c0ae82eb066a1cf40448b1d00f20254132837f150d0256268935d039d00160018005006101c6038802f012a00845aa409580b6145c38480950c622d0c11f8b31094a09c204ac00300622dfc19987bd11463a9404c407180421ecc8cc802f003e01c401394cd06aa043466d8161017e18c465140718bee007c02d80210f6646640518cda80431ecc8cc805b004201c404a802f00fb48d4159807c812b1edc418807116fe00841438b7880fb009c22e80ec80e300843db88310f66466402d80030062012c37f8071052e2de2038c05b035203b415980fd17d50086010802700b601c4001803106561ef445187b70fc6007c03e82910dfe012c04a809996fa2ddc9148b7e812b016c3db87e3000600c414886ff009651ac19582d504c61ecc3f391990f4a05040868355299a089415682fd02c2328c0d081e701720d84117407d82a6016a010c05b00e2145c752851705d21ccc3ae87590bce0d7c13981770a2e1ccc3ae87590bce09b40018021012a1c52038c07100fa1dbc017807d0f6e20c4143407184e6000c07f805b02b601c41bf82e90bf2145c04c80b3206a40b404481331f0501f6038805b04e61ecc8cc807d013635449208b7f1abe028eac581070afa0a2a04dc07100fa1ecc8cc805b08ba357c1598b7e80fb09cc00180ff00b6056ca219697034501c63d987e72332016c013807d008e01c45bf94cd1abd01f600180310652009a038c38d0d1a007c38b802f02fe0ac45a1405b802a0dec0018031031603bc02d87632b4e189c3d987b70ca61f8c038807d004e0ba40018031031603bc04d82e1043d) (ReplayFast.packedGroup 6 0x44408d801d2512316c3a882a1033a0254060802b0362062a015c0dd0846201400d8e11043206cc7588dad221a3ccc79e85d5005506ce0d98db70292368a0d9c0ef029a3be20d8c6e9034104460d680212542039c27596730b5e21ec1f5807302f2046c1c992890eae09ac04a831528ee006c17f835f02da04b408896690ec206960d0900e83470e4c08d826b28ed05ae0b581a502c203bc86b413b823204ec8724175836205d40d18119203106c68bf916b0276403a0d5c8572032403c77f81a3822e05d20cdcfe31fc2045c7f34197a2aa452c08b915c832b13647fc40fd81fa45aa0c9d3450dd106361ab81f704aa03c20c2c0a501924dea007c0c9001e108c05284e102a3041c00d8045074616cc2d781508307060c08b81492141060e85680f7214d05f60d88fac82f7022403d902082ef04ec08b8fac82eb45c4077900080bb1bb402e4173a1b603dc874416fa14e03bc7d440bd81f202f20a3c147216505ae7df8fbb02923f0a089d01502263fca053c06f014d051e85580fd214504069968128818704040618101028e3fbc07b8ffa828f040408c814d228d02062ee8080801f051c00740bf817e003a0b3c177001d05969b8800e82c7064c00740b5816a003a027c04f001d052e0a5800e82bf09d400740e181c2003a038c071001d05660ba800e8037006c007415582aa003a0a2c2d3001d05062e8800e823b0474007405780ae003a09ac487001d04ce21d800e826314ac007412f8d92003a094c525001d047e21a800e822b130c007404b8096003a088d69b001d0436764800e82133a9400741079cce003a082d449001d040e93e800e81f3145c00740dd8afe003a066c51b001d032624e800e818f168c00740c18b3a003a05cc567001d02b62b2800e814b158c00740a1826a084c8bf409d8b2e003a04dc09b013a40340a49016813b05840a6917c8137456c7fa80ef22a500e6007932d007211b48f8407f82b6591a03ec4a1001d016ea7985a902662262028c66b00a2546c7e24051825e04a4845403d8f92003a01dc5a1001d00d63c0800e803f47c4007401982d6003a00bcbf70ea90056a0c91df259a009a007c17306f6005c007801906ce363c0b783610d660ce40839531053e1ba437387490e9e0c442f2863907ce040a007c37b002e003c3598366801f0dec00b80f906f6005c00a83890032011c01786e90c8601ec1c3811b011205047db8189001e0b5403e4019821205ca00bc17306fe05bc1bd803b00a200ec1bd807f07061a04329801902e600d400b8015011200f402d82cf01361d5428080c9031a027400f816501ba0084086860725f609041898856813b005c00a82f905ca0bec196855d04f5026e00a807f002e1dbc5fb805b0ea205cc1b8837b002a00ec03f803d01121a046c7876b0dea0324069820500a60adc42b801f0489016e1bd8173002a00ec03f803d01120e0c00b876f066e54c43ab8eb717ee16ec0db817b29f6007c1448195035900f60448383006a0cdc31c819702fa1b64100809b06ea0c2418583e70e9a00f410686cf00b500f60ab8491176a028c098803c813712d43a9874f013a1bf4137830101421244a4f407f807605cc1bd8337002a01e403f809b0c7218fc3a4874f02b20c440f784cc813b4f74ada95b302ce057a04dc37b0dd61b8c00f86b3048a090c1b2407f82e6022419b801506f654c41ba942104360304ada817b003e1baa01dc173006a0dec1c3811b007601e40448fc480f3128c6c4403b82e6046c1c380ad06f6005403c84a30c861ba434b803b05f20b9404e82631156514c0e1403b86f60e1c08d80790946190c37486970ca602b41bd8017002a071401d82851ed60cc203cc0ad02e600d404481410a3a3f0201dcf6b058100d601a807f005e05ac03c82450af208ec00a8289007603340b187c1105e0a1a01dc16b006a01e403f839b005d00d601a851900f500d603d8079018e00ec1af816b00ee0ce400a824501720ec408295bf0012029433e809b022a00d2082c14503d6194411094e90e664bd427782ba817301fc0b580790476005414480c70076041412280b90ca2088470185cf0f8104160b58366818f05ac063807a807705ac03d803b018f047c088403b82d6041403d80770076026c94e80c702d6047c03d409b80f6026c08fc4a306f500ee03d816b0762005435a84d7096e060c01d409b80ee036404d411180ee181c5da8157025e033406c9056820b0444082807a822305ac1bd410786f603e600f819a80ff05ac03f40c38286042c0798fea80b3068c02c40618222141c843401f894a007c1b384a3003e129400a807b0396030c03081ab023e098413b833705c25724b0c835a8187129410a817280c3072c2528349003e00541218377051208ec196806106fe0902030c26305aa018200fc4a502de073419c95c9094a127c0e6833906c21acc00a84a300f6072c044818506ea03e400f80c301b64794a8a84ae81f30614251807b093e140407c401f859e005c10c801f0ea61d44371963b031a0594086832f06620014083418d858206cc083c7031fe5007e00f8107253a05941cf81b31fdd007e7fd8fc1021e0e1c086801f09f606347eb41cd894a05ca0e5c4a50389047e9c681e081f3047c809922101f106ce00281b2838b514c0b9414f886e053a0e0ce05039618d20d0c15302b6)))) (q (q (ReplayFast.packedGroup 6 0x33400287530076002400f87510e9603e43dc80f700421ee401580ef013a00c40de80068063486c73c402b9dfe00ac06e87b91b92001a015cdc31b2236646c682231b8e025c0194029819a00143a9803b0012007c07c84e5006206aa003c0a502a21144a2680fd0016001c11c4021814a033407c80491e3e51342d780210775003e06680050ea600ec004801f01f2003c3cd8049014a51343708087268a00869598e16803f0234375400f807600143a980cd01f2003c0888e411c7e03043dc803702a1003e0048047007600143a58753019a03e400f802f005600e401087b9005201fc007401f8076025401c801f009a36aa01ccdad024239ba00fc0cd289a0254003800b2c76481407e803b000a1d2c3a980f9003e00e427a80210472006a01cc0cd289a001c005963b240a03f401d80050e961d4c07c8019012a02742248451047200860bd80810242065200fc0cd289a001c005963b240a17bc07e84e5007600143a8874b0ea603e40a3802b013a11441a382390b7605ec04081bb02423f548058ff902fa077402e4009807600143a88753019a00243b380ad0982020c0c881071e260c1400f81550bde496401b81f7004205a40754037a89a001c00585ef24b203f4088809d04721142010c083019a054a00fc0050ea200240838191020a020c01d8753019a03e400f8021006e054c0394037817600e40d340218042054c02c402180ee05340a9816e803f00143a880091e26041c0828083009600ec0c690b48013007c01b8021000a00ec07c80cd0012513402a87530371008606680f9003e00dc004944d00aa00143a980a1029a0082050c0a1019a03e400f803700aa00143a990188143033407c801f006e0024a268055000a1d4c04dc1490041015605d803900a9025601d80050ea603340154009819a03e477f803b000e0eec9a285af0b7206d402a810d0f3e0294402811d068605b40628008806f00dc043c03b019a00143a98174810302c40804037803e00ec0028753019a023401b407f88060fac02640298f7236b46d58150803f00ec0028753019a03e40148013003e01fc8bf8f43201e05848aa81510f7101fe014805f00421ee40a88dc901de3d9a02fc14d00bd00867fb80ef22b9007e01d80050ea6033407c8069014200e497793bd042202f40d081fa80270014066803b0ea602240ba40058076004c010874d000a3c4c0b640058042001404d818501f2033403f801f00260bdc055816c80ff108c06e82d1025d0086002809b0026033407c807f004206b4015816b024604dc09380871b6a007c00d92b301c658da01cc069268a00e4086407f800a01fc0348063025101fe06692ef013600140528804806f039c04a40058076001401b807f019a04b404d80a3035a049c0d2407f819a029c096800500d2068497c8656800b1b1401b812d0146033407c80a71dfe026c00287430596187c0d683bb024e048c0378113010e4acc03f8fed1faa0204802407f825a028c0918127019a026c03f818101963e6203fc0cd00bf052480c40059dfe0b240f1815b000a455201bc12d0146033407c80a71dfe026c3a6874726a61c4c30a91a901ba01fc168938f085200dc0c7826901b6017a01bc5eb0352089c093803680ff1d3409d80cd01f2029c77f812d0e8e0b248d493530146026c03f413b820a4bfc0c8407f83c6027c02f81a92566049c03f4137835a06cc0938dac825b0334053803b112a00aa051c1370076033407c80a71dfe1d1c1649353025a004c280813b0bfa05340518188827703e409b80cd014e00ec8d4871326a64acc3034137807604b40668131a1d20524876412d8136436a083c0831e2603fa053c0cd011200ec04d818a8147056c101409b819a026c01d80a300ea48843cd81770259028e01d809b019a028c0538174820305e47de40b18276437c07790dc814f00fc08040a3819a004c04d92c3253e01140b680b1172a04bc17b81068137026c07c80cd0f72028c003944d00520542051c0f9019a1ee405283bb268a16ec2d7810d068e166204dc0131b69021e2fe80599f5205247d84013832e04dc01d80cd00320164009812d004203fc9f184e52251004e02c80c1013a00640cb803b019a03e404d87b900261d5c9f1885b255617cc043934500160c5400692ea80271ee416c8013000e4d94a2681830295026e0cb8059019a03e477f94fb0182006409b803b02d606b409381230136187c1dd92bd1b1a362c05380a2813706b40b582c9013606bc1548b1a80b300640cb803b01f203343a3887900b21c4c8d481310022181a098c007253e04c4086818524060b7410540598e9a012c0cb803b019a016404e929f244204a40228009020e108c23c82dd0d66224a0cbc0cd011105ce0b990e082a7054c0fb413781f2033409b80f9007605dc066811b06be068c02c417781f20074066929f02ed062e06680588307060c03d8dc88307383400d412d825a04420bbc03b005504b60bb85fd024204b408c90d082fb13640bccfc3022e3efa0bbc111033617f40918fc3022e3ef2088c17d022242b408c90b2828f0b9c14d411182fa05dc07790aa81fb111cb1d402b80564cac0ba84eb01ef59cc0bc87b90b5e04341d1800b1e8d039e0cb80f7029245c204ad15501fa45fa039c183028d00ae91680212542039c27596730b5e3bfc1f5807302f2) (ReplayFast.packedGroup 5 0x5c00d80090002436c00d8015090a003c3b4802721da004c08a8165033e02e493c903b21de1b440a7400f8036000486d83f11f8a0054028800f01aa40ea00dc01b0027000486d8021004617a400990e10216046487592591f89004e01180210002436c6178fc50286004a011c0210002436c87680ef022e3f1495190e08043000486d80150211000600080f30027001487540018026008c00084110211006e00d80208003000436b90ec8003121409890ed004610b40008fc5005a05c2000c0230212008c21690ed090a04c41fd800121c1008e00290eb01e6008406b903b01a2418401e95e480433f1406a903b019e4184954800500a1005e002848501ba031c20485e9002e040a00fd22121b5006e00d806925de035c81d401b890a43840b98117081243b200bc04900a1005620383ff21d2004e06c8fc4801f01047428e8702ae003c0cc4011807643aa006c08921d63f1400180f521b643b403680508017023c00c800b2bca02bc022800d000a014a006c0110017006400a800b001a018c22192830d7e004a006c00b08ea00542298005082a030a005c0150846029400c80dd025e384405f8025002e4a34005801b0bca1af4239800d02b1006e052801508a604bc00c80dd0846384405f8025002e110c946800b01be014c006877d003205fca8f8dca801b02d4239800d00960bc200bc36100de081c8fa8012802b00640a28185008a0054941806b00c6383400b92b31b923a140908e56802f006c0028158802b009470682b901a603a400d401386c20cdc05480930d0a573c15c401180320374059801125aa004c19b81c700ae024c02182dd0bca019c04f868b018a46440e892fa80270064059813525a9003eaac801a80134ccc004816305d201e409985ed02cd002632180050946042499e80090eba4bf409f861f07621cfa004c005021200d405c85370c86011c2518163009e0dc437489a900f2046c017801501fe0024038811f002e11d437a8391040a418c00780eb037e075c09e400f813200142838061081a421a004c0350172058c1b889a901fe128c32186e90d56001400a8047009e00bc08d807906e6042429b85350d8a1d1439f808b0df24e649dc8009063a081407081ed01220ecc0118607007e141c00780fb01d5003e28382a5216e070482c4009800a0424321957508ea0a4c7e340078282001606680050ea600ec00380f90012004c0078021013603e40668013007600143a98009001e007c8074021800e00143a9915d001203e4002875300760334009800f00be00143a9803b22fd007e066807a801f01a40c940078076001406687530012007c0ba8029001e)) (q (ReplayFast.packedGroup 3 0xdcc002800705d2004c00a815f00120bac00c800103d604e404291cc800303fc0008011207100560278002801f003c0014013809e046a008c0f104ae07da007c04f001e004400280192576016a000c1d3000200ba008c0050255003e007800501ca007400c80b68003043c000400fab420192006c00307ee01a4000800d024a4bcc97890b501ae40e2006c00307ee45e403492f101ae414a001c089000a03b403d90128003000487480c9000243a403e800121d2004400190ed02ba03d486d80751f89000e00090e90006103c0068001007643a2001c00121d200ec00090e900fa3f148758003003d000600090db0026) (q (ReplayFast.packedGroup 1 0x1ca7f8050800f003c001807d000a0ba400980e1001a0722000c0dd001e000c03e8371000a057c17480190002002c0c3400181ba003c001807d06e2) (ReplayFast.packedGroup 0 0x80b9006a000a000c16d000a003c00182eb05d2006400980ff0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34359 : (runProg 6 (evenMask 217) (s34359,get4 s34359 0) p34359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h42 h64 h72 h76 h79 h80 h84 h103 h106 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R (R Z6855 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1114,Z4494,Z1114,Z1114⟩,⟨Z1856,(R Z5404 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z6104,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3824,Z7177,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1330,Z4691,Z1330,Z1330⟩,⟨(R u103 Z2028 103),Z5522,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2776,Z6284,Z2776,Z2776⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4195 u79 79),Z7516,(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1485 93),Z5152,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2242,Z5667,Z2242,Z2242⟩,⟨(R u42 Z2963 42),Z6556,(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4330,(R (R Z7811 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5276 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2411 109),(R (R Z5950 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3208 u128 128),Z6713,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R (R Z6883 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u24 Z1155 24),Z4531,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1894 u39 39),Z5429,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2616 113),Z6156,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z3878,Z7248,Z281⟩,⟨Z1360,Z4731,Z1360,Z1360⟩,⟨(R u103 Z2061 103),Z5549,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2809,(R (R Z6398 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u12 Z567 12),(R Z4219 u79 79),Z7606,(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),(R (R Z5202 u79 79) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),Z5707,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3023 u60 60),Z6584,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z936,Z4369,Z936,Z936⟩,⟨Z1761,(R Z5313 u84 84),Z1761,Z1761⟩,⟨(R u80 Z2479 80),Z5990,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3331,(R (R Z6747 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R (R Z6958 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u24 Z1205 24),Z4568,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1949,Z5454,Z1949,Z1949⟩,⟨(R u124 Z2668 124),Z6204,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4132,(R (R Z7289 u64 64) u128 128),(R u103 Z342 103)⟩,⟨Z1406,(R Z5084 u84 84),Z1406,Z1406⟩,⟨(R u42 Z2152 42),Z5593,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u103 Z2833 103),Z6436,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4252 u79 79),(R (R Z7729 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5223 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z5749,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3080 124),(R (R Z6625 u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z991,Z4407,Z991,Z991⟩,⟨Z1820,(R Z5339 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2515 113),Z6018,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,Z6772,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R (R Z7067 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u24 Z1223 24),Z4605,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u103 Z2006 103),Z5495,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2749,Z6250,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z4155,(R (R Z7369 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u12 Z1427 12),Z5110,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2217,Z5623,Z2217,Z2217⟩,⟨(R Z2887 u128 128),Z6528,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4294 u84 84),(R (R Z7765 u64 64) u128 128),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5246 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2339 45),Z5803,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3105,Z6660,Z3105,Z3105⟩⟩,⟨⟨(R u24 Z1007 24),Z4452,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1836,(R Z5364 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z6068,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3564,Z6830,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z6859,(R u65 Z20 65)⟩,⟨Z1139,Z4498,Z1139,Z1139⟩,⟨Z1860,(R Z5410 u84 84),Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6120,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3853,Z7185,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1343,Z4702,Z1343,Z1343⟩,⟨(R u8 Z2043 8),Z5528,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2780,Z6350,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z513 12),(R Z4200 u79 79),(R (R Z7530 u64 64) u128 128),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),Z5159,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2249 12),Z5674,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z2976 124),Z6564,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z894,Z4336,(R (R Z7826 u64 64) u128 128),Z894⟩,⟨Z1712,(R Z5283 u79 79),Z1712,Z1712⟩,⟨Z2435,Z5960,Z2435,Z2435⟩,⟨(R Z3235 u64 64),Z6721,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,Z6901,(R u1 Z37 1)⟩,⟨Z1186,Z4538,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5434,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2641,Z6170,Z2641,Z2641⟩⟩,⟨⟨Z292,Z3882,(R (R Z7256 u64 64) u128 128),Z292⟩,⟨Z1370,(R Z5063 u79 79),Z1370,Z1370⟩,⟨Z2068,Z5558,Z2068,Z2068⟩,⟨Z2818,Z6410,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z574 12),(R Z4232 u79 79),(R (R Z7626 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u29 Z1505 29),(R (R Z5207 u79 79) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2304 45),Z5713,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3030 124),(R (R Z6599 u64 64) u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z959,Z4376,Z959,Z959⟩,⟨(R Z1786 u39 39),(R Z5321 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2500 49),Z5996,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3341,Z6754,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,Z6994,(R u65 Z70 65)⟩,⟨(R u24 Z1210 24),Z4574,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1960,Z5463,Z1960,Z1960⟩,⟨(R u49 Z2693 49),Z6212,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4138,Z7321,(R u24 (R u8 Z356 8) 24)⟩,⟨Z1410,Z5091,Z1410,Z1410⟩,⟨(R u42 Z2159 42),Z5599,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2843,Z6494,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4260 u84 84),Z7735,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R Z5230 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z5757,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3087 124),Z6632,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u24 Z995 24),Z4416,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1824,(R Z5346 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,Z6795,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,Z7120,(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),Z4614,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2011 103),Z5502,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2757,Z6256,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R (R Z7376 u64 64) u128 128),(R u65 Z452 65)⟩,⟨(R u124 Z1446 124),Z5116,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2223,Z5641,Z2223,Z2223⟩,⟨(R (R Z2891 u88 88) u128 128),Z6534,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z750,(R Z4300 u84 84),Z7771,Z750⟩,⟨(R u93 Z1594 93),(R Z5253 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),Z5810,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6672 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),Z4463,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1844,(R Z5373 u84 84),Z1844,Z1844⟩,⟨(R u113 Z2551 113),Z6076,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,(R (R Z6838 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z6863,(R u65 Z24 65)⟩,⟨(R Z1144 u88 88),Z4507,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,(R Z5417 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z6138,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,Z7216,(R u65 Z226 65)⟩,⟨Z1350,Z4707,Z1350,Z1350⟩,⟨Z2047,Z5536,Z2047,Z2047⟩,⟨Z2784,Z6366,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z522 12),(R Z4207 u79 79),(R (R Z7551 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),Z5181,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z5679,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u124 Z2987 124),(R (R Z6568 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z908,Z4352,Z908,Z908⟩,⟨(R u42 Z1726 42),(R Z5301 u79 79),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5968,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3260 u128 128),Z6731,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z6908,(R u1 Z42 1)⟩,⟨(R Z1196 u88 88),Z4547,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1931,Z5442,Z1931,Z1931⟩,⟨Z2651,Z6184,Z2651,Z2651⟩⟩,⟨⟨(R Z296 u72 72),Z3938,Z7265,(R Z296 u72 72)⟩,⟨Z1383,(R Z5071 u79 79),Z1383,Z1383⟩,⟨Z2083,Z5576,Z2083,Z2083⟩,⟨Z2822,Z6420,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z581 12),(R Z4237 u79 79),Z7691,(R u12 Z581 12)⟩,⟨(R u29 Z1509 29),(R Z5212 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),Z5721,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3034 124),Z6606,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z980,Z4384,Z980,Z980⟩,⟨(R u103 Z1796 103),(R Z5327 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2507 113),Z6002,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3439,Z6758,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R (R Z7015 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u24 Z1214 24),Z4584,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1967,Z5471,Z1967,Z1967⟩,⟨Z2731,Z6222,Z2731,Z2731⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4143,Z7344,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1414,Z5097,Z1414,Z1414⟩,⟨Z2189,Z5607,Z2189,Z2189⟩,⟨Z2852,Z6508,Z2852,Z2852⟩⟩,⟨⟨(R Z694 u16 16),(R Z4268 u84 84),Z7743,(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5235 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),Z5777,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3094 124),Z6644,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z999,Z4428,Z999,Z999⟩,⟨Z1828,(R Z5353 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2524 49),Z6036,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R (R Z6805 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R (R Z7144 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1304,Z4619,Z1304,Z1304⟩,⟨(R u103 Z2016 103),Z5509,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2768,Z6266,Z2768,Z2768⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4182,(R (R Z7394 u64 64) u128 128),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u29 Z1469 29),Z5123,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2234,Z5648,Z2234,Z2234⟩,⟨(R u113 Z2921 113),Z6541,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4312 u84 84),(R (R Z7786 u64 64) u128 128),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u80 Z1638 80),(R Z5258 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2383 45),Z5855,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3179 u64 64),Z6680,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4468,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R Z5380 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2555 113),Z6084,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,Z6842,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R (R Z6873 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1148,Z4515,Z1148,Z1148⟩,⟨Z1868,Z5422,Z1868,Z1868⟩,⟨(R u113 Z2612 113),Z6148,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3874,Z7224,(R u8 Z261 8)⟩,⟨Z1356,Z4716,Z1356,Z1356⟩,⟨(R Z2051 u39 39),Z5542,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2789,Z6380,Z2789,Z2789⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4212 u79 79),Z7582,(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),(R (R Z5195 u79 79) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2276 124),Z5697,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3011,Z6574,Z3011,Z3011⟩⟩,⟨⟨(R Z931 u84 84),Z4363,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,(R Z5306 u79 79),Z1750,Z1750⟩,⟨(R u80 Z2470 80),Z5980,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3319,Z6738,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R (R Z6916 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1200,Z4555,Z1200,Z1200⟩,⟨Z1943,Z5448,Z1943,Z1943⟩,⟨(R u124 Z2659 124),Z6194,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z300,(R Z4124 u79 79),Z7275,Z300⟩,⟨Z1395,(R Z5075 u84 84),Z1395,Z1395⟩,⟨(R u109 Z2128 109),Z5583,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2829 103),Z6428,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4247 u79 79),Z7706,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1529 93),(R Z5218 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2318 109),Z5741,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,Z6614,Z3041,Z3041⟩⟩,⟨⟨(R Z985 u84 84),Z4400,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1809 103),(R Z5334 u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2511 113),Z6010,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,Z6768,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,Z7046,(R u1 Z100 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4600,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1973,Z5477,Z1973,Z1973⟩,⟨Z2744,(R (R Z6232 u64 64) u128 128),Z2744,Z2744⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4148,Z7356,(R u24 (R u8 Z372 8) 24)⟩,⟨(R u12 Z1419 12),Z5102,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2209,Z5615,Z2209,Z2209⟩,⟨Z2867,Z6516,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z712 80),(R Z4276 u84 84),(R (R Z7753 u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R u29 Z1567 29),(R Z5241 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z5782,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6652 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z1003,Z4436,Z1003,Z1003⟩,⟨Z1832,(R Z5359 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2528 49),Z6058,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3505,Z6812,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3818,(R (R Z7162 u64 64) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1323,Z4679,Z1323,Z1323⟩,⟨(R u103 Z2024 103),Z5516,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2772,Z6272,Z2772,Z2772⟩⟩,⟨⟨Z502,Z4187,Z7498,Z502⟩,⟨(R u29 Z1475 29),Z5134,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2238,Z5654,Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6548,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4318,(R (R Z7802 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5271 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),Z5862,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3183,(R (R Z6700 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u24 Z1099 24),Z4476,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1852,(R Z5386 u84 84),Z1852,Z1852⟩,⟨Z2574,Z6092,Z2574,Z2574⟩,⟨Z3616,Z6848,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3633,Z6856,(R u1 Z10 1)⟩,⟨Z1127,Z4495,Z1127,Z1127⟩,⟨Z1857,(R Z5406 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2579 49),Z6106,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3825,Z7178,(R (R Z189 u72 72) u76 76)⟩,⟨Z1335,Z4692,Z1335,Z1335⟩,⟨(R u103 Z2029 103),Z5523,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2777,(R (R Z6289 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R Z510 u106 106),(R Z4196 u79 79),Z7519,(R Z510 u106 106)⟩,⟨(R u93 Z1486 93),Z5153,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u42 Z2243 42),Z5668,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u42 Z2965 42),Z6558,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4332,(R (R Z7816 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5279 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5954,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3209,Z6714,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z6893,(R u65 Z34 65)⟩,⟨(R u24 Z1158 24),Z4532,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5430,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),Z6160,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,Z3879,Z7249,Z282⟩,⟨Z1364,Z4732,Z1364,Z1364⟩,⟨(R u103 Z2062 103),Z5550,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2810 u39 39),(R (R Z6400 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4220 u79 79),(R (R Z7611 u64 64) u128 128),(R u12 Z568 12)⟩,⟨(R u29 Z1502 29),(R (R Z5203 u79 79) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),Z5708,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3026 124),Z6586,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z941,Z4370,Z941,Z941⟩,⟨(R Z1762 u106 106),(R Z5316 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2482 u128 128),Z5992,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3333,Z6750,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R (R Z6970 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4571,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1951,Z5458,Z1951,Z1951⟩,⟨(R u124 Z2671 124),Z6206,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4134,Z7290,(R u103 Z345 103)⟩,⟨Z1407,Z5088,Z1407,Z1407⟩,⟨(R u42 Z2156 42),Z5594,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2835,Z6440,Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4254 u84 84),(R (R Z7731 u64 64) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5225 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z5752,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3081 124),(R (R Z6626 u64 64) u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z992,Z4408,Z992,Z992⟩,⟨Z1821,(R Z5340 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2516 113),Z6020,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,Z6773,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R (R Z7094 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z4607,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2007 103),Z5497,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2750,Z6252,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z4156,Z7370,(R u65 Z441 65)⟩,⟨(R u12 Z1430 12),Z5111,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2219,Z5624,Z2219,Z2219⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6530 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4295 u84 84),(R (R Z7767 u64 64) u128 128),(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),(R Z5248 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2357 109),Z5805,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6664,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z1008 24),Z4454,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1837,(R Z5367 u84 84),Z1837,Z1837⟩,⟨Z2548,Z6070,Z2548,Z2548⟩,⟨Z3566,Z6831,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z6860,(R u65 Z21 65)⟩,⟨Z1140,Z4499,Z1140,Z1140⟩,⟨Z1861,(R Z5411 u84 84),Z1861,Z1861⟩,⟨(R u49 Z2589 49),Z6130,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3854,(R (R Z7187 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1347,Z4703,Z1347,Z1347⟩,⟨Z2044,Z5530,Z2044,Z2044⟩,⟨Z2781,Z6358,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z517 12),(R Z4202 u79 79),Z7536,(R u12 Z517 12)⟩,⟨(R u93 Z1490 93),Z5161,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2251 12),Z5675,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2979,(R (R Z6565 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z903,Z4347,(R (R Z7831 u64 64) u128 128),Z903⟩,⟨(R u42 Z1723 42),(R Z5284 u79 79),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2456 u64 64),Z5962,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3237,Z6723,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z6903,(R u1 Z38 1)⟩,⟨Z1193,Z4539,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5438,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2647,Z6172,Z2647,Z2647⟩⟩,⟨⟨Z293,Z3883,Z7257,Z293⟩,⟨Z1380,(R Z5064 u79 79),Z1380,Z1380⟩,⟨Z2070,Z5572,Z2070,Z2070⟩,⟨(R u103 Z2819 103),Z6412,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4234 u79 79),(R (R Z7631 u64 64) u128 128),(R u12 Z575 12)⟩,⟨(R u29 Z1506 29),(R Z5208 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2306 45),Z5715,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3031 124),(R (R Z6600 u64 64) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z960,Z4378,Z960,Z960⟩,⟨(R Z1788 u39 39),(R Z5322 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2502 49),Z5998,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3395,Z6755,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R (R Z7000 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4575,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1962,Z5464,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6214,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4139,Z7324,(R u8 Z357 8)⟩,⟨Z1411,Z5092,Z1411,Z1411⟩,⟨(R u42 Z2160 42),Z5602,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u24 Z2844 24),Z6496,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z671,(R Z4262 u84 84),(R (R Z7740 u64 64) u128 128),Z671⟩,⟨(R u29 Z1554 29),(R Z5231 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),Z5759,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3088 124),Z6634,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u24 Z996 24),Z4420,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1825,(R Z5347 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,Z6799,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,Z7121,(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),Z4615,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2012 103),Z5504,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2762,Z6260,Z2762,Z2762⟩⟩,⟨⟨Z455,Z4174,(R (R Z7382 u64 64) u128 128),Z455⟩,⟨(R u124 Z1452 124),Z5117,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2224,Z5643,Z2224,Z2224⟩,⟨(R (R Z2892 u88 88) u128 128),Z6536,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4306 u84 84),(R (R Z7775 u64 64) u128 128),(R u80 Z819 80)⟩,⟨Z1606,(R Z5254 u79 79),Z1606,Z1606⟩,⟨(R u109 Z2364 109),Z5812,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6674,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),Z4464,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z5376 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z6078,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,Z6839,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R (R Z6868 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1145 u88 88),Z4510,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1865,Z5418,Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z6142,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,Z7217,(R u65 Z232 65)⟩,⟨Z1353,Z4708,Z1353,Z1353⟩,⟨(R u8 Z2048 8),Z5537,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2785,Z6368,Z2785,Z2785⟩⟩,⟨⟨Z531,(R Z4208 u79 79),(R (R Z7556 u64 64) u128 128),Z531⟩,⟨(R u93 Z1494 93),Z5182,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u12 Z2260 12),Z5693,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2990,Z6570,Z2990,Z2990⟩⟩,⟨⟨Z926,Z4354,Z926,Z926⟩,⟨(R u42 Z1729 42),(R Z5302 u79 79),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5974,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),Z6732,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,Z6909,(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),Z4548,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1936,Z5443,Z1936,Z1936⟩,⟨(R Z2652 u60 60),Z6190,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3958,Z7266,(R Z297 u72 72)⟩,⟨Z1388,(R Z5072 u79 79),Z1388,Z1388⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5577,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u103 Z2823 103),Z6422,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4239 u79 79),Z7694,(R u12 Z585 12)⟩,⟨(R u29 Z1510 29),(R Z5213 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),Z5723,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3035 124),Z6608,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z982,Z4386,Z982,Z982⟩,⟨(R u103 Z1798 103),(R Z5328 u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2508 113),Z6004,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,Z6761,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R (R Z7021 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4587,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1969,Z5472,Z1969,Z1969⟩,⟨Z2734,Z6226,Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4144,Z7345,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1415,Z5098,Z1415,Z1415⟩,⟨Z2197,Z5608,Z2197,Z2197⟩,⟨(R u24 Z2853 24),Z6510,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4270 u84 84),Z7746,(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5236 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2332 45),Z5778,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3098 124),Z6648,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u24 Z1000 24),Z4430,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1829,(R Z5354 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2525 49),Z6038,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z6807,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,Z7145,(R u65 Z129 65)⟩,⟨Z1307,Z4620,Z1307,Z1307⟩,⟨(R u103 Z2021 103),Z5510,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2769,Z6267,Z2769,Z2769⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4183,Z7490,(R u42 (R u12 Z475 12) 42)⟩,⟨(R u29 Z1471 29),Z5128,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2235,Z5649,Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z6542,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4313,(R (R Z7790 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1644 80),(R Z5259 u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2385 45),Z5856,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3180 u64 64),(R (R Z6688 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1091,Z4470,Z1091,Z1091⟩,⟨Z1849,(R Z5381 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6086,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,Z6845,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3668,(R (R Z6877 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u24 Z1149 24),Z4516,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1869,Z5425,Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z6150,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3875,Z7240,(R u8 Z262 8)⟩,⟨Z1357,Z4719,Z1357,Z1357⟩,⟨(R u103 Z2057 103),Z5545,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2792,Z6382,Z2792,Z2792⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4215 u79 79),(R (R Z7587 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1498 93),(R (R Z5196 u79 79) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2285 124),Z5698,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3012,Z6578,Z3012,Z3012⟩⟩,⟨⟨(R Z932 u84 84),Z4364,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,(R Z5308 u79 79),Z1751,Z1751⟩,⟨Z2472,Z5986,Z2472,Z2472⟩,⟨Z3320,Z6740,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R (R Z6931 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u24 Z1202 24),Z4556,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1945,Z5449,Z1945,Z1945⟩,⟨Z2660,Z6196,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z302 8),(R Z4126 u84 84),(R (R Z7277 u64 64) u128 128),(R u8 Z302 8)⟩,⟨Z1400,(R Z5078 u84 84),Z1400,Z1400⟩,⟨(R Z2133 u106 106),Z5586,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2830 103),Z6430,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4248 u79 79),(R (R Z7711 u64 64) u128 128),(R u12 Z589 12)⟩,⟨(R u93 Z1530 93),(R Z5220 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2319 109),Z5742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,Z6616,Z3043,Z3043⟩⟩,⟨⟨(R Z986 u84 84),Z4402,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1815,(R Z5335 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z6769,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,Z7055,(R u1 Z101 1)⟩,⟨(R u24 Z1219 24),Z4602,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1974,Z5479,Z1974,Z1974⟩,⟨Z2745,Z6238,Z2745,Z2745⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4150,(R (R Z7361 u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨(R u12 Z1421 12),Z5103,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2211,Z5616,Z2211,Z2211⟩,⟨Z2869,Z6518,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z713 80),(R Z4277 u84 84),Z7757,(R u80 Z713 80)⟩,⟨(R u29 Z1568 29),(R Z5242 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z5784,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨(R u124 Z3102 124),Z6654,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1004,Z4446,Z1004,Z1004⟩,⟨Z1833,(R Z5361 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z6062,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3506,Z6815,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3820,(R (R Z7166 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1324,Z4680,Z1324,Z1324⟩,⟨(R u103 Z2025 103),Z5517,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2773,Z6274,Z2773,Z2773⟩⟩,⟨⟨(R Z506 u76 76),Z4188,(R (R Z7500 u64 64) u128 128),(R Z506 u76 76)⟩,⟨(R u29 Z1476 29),Z5138,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,Z5659,Z2239,Z2239⟩,⟨(R u113 Z2939 113),Z6550,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4326,Z7803,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5272 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),Z5865,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3205 u128 128),(R (R Z6706 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u24 Z1107 24),Z4478,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1853,(R Z5388 u84 84),Z1853,Z1853⟩,⟨Z2575,(R (R Z6098 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3618,Z6849,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z6857,(R u1 Z18 1)⟩,⟨Z1128,Z4496,Z1128,Z1128⟩,⟨Z1858,(R Z5407 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2586 49),Z6114,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3830,Z7180,(R (R Z190 u72 72) u84 84)⟩,⟨Z1337,Z4694,Z1337,Z1337⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨Z2778,(R (R Z6290 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4198 u79 79),(R (R Z7521 u64 64) u128 128),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1487 93),Z5155,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u42 Z2244 42),Z5670,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u42 Z2966 42),Z6560,(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4333,(R (R Z7817 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5280 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2420 109),Z5956,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3228,Z6715,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z35,Z3679,Z6894,Z35⟩,⟨Z1160,Z4535,Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z5432,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R (R Z6166 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z290,Z3880,Z7250,Z290⟩,⟨Z1368,(R Z5058 u79 79),Z1368,Z1368⟩,⟨(R u103 Z2064 103),Z5553,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2815,Z6406,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z569 12),(R Z4230 u79 79),Z7612,(R u12 Z569 12)⟩,⟨(R u29 Z1503 29),(R (R Z5204 u79 79) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2302 45),Z5711,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3028 124),Z6588,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z957,Z4372,Z957,Z957⟩,⟨(R Z1763 u106 106),(R Z5317 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2490 49),Z5993,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,Z6751,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z6984,(R u65 Z68 65)⟩,⟨(R u24 Z1208 24),Z4572,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1953,Z5459,Z1953,Z1953⟩,⟨(R Z2677 u84 84),Z6208,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4135,(R (R Z7291 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨Z1408,Z5089,Z1408,Z1408⟩,⟨(R u42 Z2157 42),Z5597,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2840,Z6444,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4256 u84 84),Z7733,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5226 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2324 109),Z5755,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3082 124),(R (R Z6628 u64 64) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z993,Z4414,Z993,Z993⟩,⟨Z1822,(R Z5342 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z6022,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,(R (R Z6778 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,Z7101,(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),Z4608,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2009 103),Z5498,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2751,Z6253,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z446 65),Z4167,Z7371,(R u65 Z446 65)⟩,⟨Z1440,Z5113,Z1440,Z1440⟩,⟨Z2220,Z5638,Z2220,Z2220⟩,⟨(R Z2889 u88 88),(R (R Z6532 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4296 u84 84),Z7769,(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5249 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2358 109),Z5806,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6668,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1009,Z4456,Z1009,Z1009⟩,⟨Z1838,(R Z5368 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2549 113),Z6072,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3569,Z6832,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z6861,(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),Z4500,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1862,(R Z5413 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2590 49),Z6132,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3855,Z7204,(R u1 Z195 1)⟩,⟨Z1348,Z4704,Z1348,Z1348⟩,⟨(R u8 Z2045 8),Z5531,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2782,Z6362,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z518 12),(R Z4203 u79 79),(R (R Z7545 u64 64) u128 128),(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),Z5164,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u42 Z2253 42),Z5676,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u124 Z2983 124),(R (R Z6566 u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z906,Z4350,(R (R Z7836 u64 64) u128 128),Z906⟩,⟨Z1724,(R Z5298 u79 79),Z1724,Z1724⟩,⟨(R Z2457 u16 16),Z5964,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3258 u128 128),Z6724,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z6906,(R u1 Z39 1)⟩,⟨Z1194,Z4540,Z1194,Z1194⟩,⟨Z1924,Z5439,Z1924,Z1924⟩,⟨(R Z2649 u60 60),Z6180,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z294 u72 72),Z3885,Z7259,(R Z294 u72 72)⟩,⟨Z1381,(R Z5067 u79 79),Z1381,Z1381⟩,⟨Z2073,Z5573,Z2073,Z2073⟩,⟨Z2820,Z6414,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z579 12),(R Z4235 u79 79),Z7689,(R u12 Z579 12)⟩,⟨(R u29 Z1507 29),(R Z5209 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),Z5716,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3032 124),Z6602,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z962,Z4379,Z962,Z962⟩,⟨Z1789,(R Z5323 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z6000,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,Z6756,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3758,Z7009,Z87⟩,⟨(R u24 Z1212 24),Z4576,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1963,Z5468,Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6216,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4140,Z7326,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1412,Z5093,Z1412,Z1412⟩,⟨(R u42 Z2161 42),Z5604,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2846,Z6504,Z2846,Z2846⟩⟩,⟨⟨(R Z692 u16 16),(R Z4264 u84 84),Z7741,(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5233 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z5760,Z2329,Z2329⟩,⟨(R u124 Z3092 124),Z6636,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z997,Z4422,Z997,Z997⟩,⟨Z1826,(R Z5348 u84 84),Z1826,Z1826⟩,⟨Z2522,Z6030,Z2522,Z2522⟩,⟨Z3491,Z6800,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R (R Z7127 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),Z4616,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2013 103),Z5505,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2763,Z6262,Z2763,Z2763⟩⟩,⟨⟨Z459,Z4175,(R (R Z7387 u64 64) u128 128),Z459⟩,⟨(R (R Z1460 u76 76) u84 84),Z5118,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2225,Z5645,Z2225,Z2225⟩,⟨(R u49 Z2895 49),Z6538,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4308 u84 84),Z7776,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u24 Z1617 24),(R Z5256 u79 79),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2365 109),Z5813,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6676,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),Z4466,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R Z5377 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2553 113),Z6080,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,Z6840,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,Z6871,(R u65 Z26 65)⟩,⟨Z1146,Z4511,Z1146,Z1146⟩,⟨Z1866,Z5419,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6144,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3868,Z7220,Z244⟩,⟨Z1354,Z4714,Z1354,Z1354⟩,⟨(R u8 Z2049 8),Z5538,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2786,Z6374,Z2786,Z2786⟩⟩,⟨⟨Z558,(R Z4210 u79 79),(R (R Z7560 u64 64) u128 128),Z558⟩,⟨(R u93 Z1495 93),(R (R Z5193 u79 79) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2273,Z5694,Z2273,Z2273⟩,⟨(R Z2997 u106 106),Z6572,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z927,Z4356,Z927,Z927⟩,⟨(R u42 Z1730 42),(R Z5303 u79 79),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5976,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3263,Z6735,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z6910,(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),Z4551,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1937,Z5444,Z1937,Z1937⟩,⟨(R Z2653 u60 60),Z6192,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z298,(R Z4122 u79 79),(R (R Z7271 u64 64) u128 128),Z298⟩,⟨Z1391,(R Z5073 u84 84),Z1391,Z1391⟩,⟨(R u109 Z2121 109),Z5580,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2827 103),Z6424,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4240 u79 79),(R (R Z7696 u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5216 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),Z5724,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,Z6610,Z3037,Z3037⟩⟩,⟨⟨(R Z983 u84 84),Z4388,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,(R Z5329 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2509 113),Z6006,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,(R (R Z6763 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R (R Z7030 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u24 Z1216 24),Z4588,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1971,Z5475,Z1971,Z1971⟩,⟨Z2736,Z6228,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z366 8),Z4146,(R (R Z7352 u64 64) u128 128),(R u8 Z366 8)⟩,⟨(R u12 Z1416 12),Z5100,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2198,Z5612,Z2198,Z2198⟩,⟨(R u24 Z2856 24),Z6512,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z696,(R Z4272 u84 84),(R (R Z7747 u64 64) u128 128),Z696⟩,⟨(R u29 Z1565 29),(R Z5237 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),Z5779,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6650 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u24 Z1001 24),Z4432,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1830,(R Z5357 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2526 49),Z6046,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,Z6810,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R (R Z7151 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1321,Z4675,Z1321,Z1321⟩,⟨(R u103 Z2022 103),Z5511,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2770,Z6268,Z2770,Z2770⟩⟩,⟨⟨(R u42 Z478 42),Z4184,Z7494,(R u42 Z478 42)⟩,⟨(R u29 Z1472 29),Z5129,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2236,Z5652,Z2236,Z2236⟩,⟨(R u113 Z2928 113),Z6544,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4314,(R (R Z7795 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5262 u79 79),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2386 45),Z5858,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3181 u64 64),Z6692,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1095,Z4472,Z1095,Z1095⟩,⟨Z1850,(R Z5384 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6088,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,Z6846,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3671,(R (R Z6880 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u24 Z1151 24),Z4519,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1870,Z5426,Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z6152,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3876,Z7245,(R u8 Z263 8)⟩,⟨Z1358,Z4720,Z1358,Z1358⟩,⟨(R u103 Z2058 103),Z5546,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2796,Z6384,Z2796,Z2796⟩⟩,⟨⟨(R Z562 u76 76),(R Z4216 u79 79),(R (R Z7596 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z5198 u79 79) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5700,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3016,Z6580,Z3016,Z3016⟩⟩,⟨⟨(R Z933 u84 84),Z4367,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1759 u106 106),(R Z5309 u79 79),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u80 Z2474 80),Z5988,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3325,Z6741,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,Z6948,(R u65 Z64 65)⟩,⟨(R u24 Z1203 24),Z4566,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1946,Z5450,Z1946,Z1946⟩,⟨(R u124 Z2662 124),Z6198,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4128 u84 84),(R (R Z7282 u64 64) u128 128),(R u8 Z305 8)⟩,⟨Z1402,(R Z5079 u84 84),Z1402,Z1402⟩,⟨(R u42 Z2150 42),Z5588,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2831,Z6432,Z2831,Z2831⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4250 u79 79),(R (R Z7717 u64 64) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5221 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),Z5743,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z6620,Z3044,Z3044⟩⟩,⟨⟨Z988,Z4403,Z988,Z988⟩,⟨Z1818,(R Z5336 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2513 113),Z6014,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,Z6770,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,Z7060,(R u1 Z102 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4603,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1975,Z5480,Z1975,Z1975⟩,⟨Z2746,Z6242,Z2746,Z2746⟩⟩,⟨⟨Z406,Z4151,Z7362,Z406⟩,⟨Z1424,Z5105,Z1424,Z1424⟩,⟨Z2212,Z5619,Z2212,Z2212⟩,⟨Z2872,Z6520,Z2872,Z2872⟩⟩,⟨⟨Z714,(R Z4280 u84 84),(R (R Z7758 u64 64) u128 128),Z714⟩,⟨(R u29 Z1569 29),(R Z5243 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2337 45),Z5785,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6656,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z1005,Z4447,Z1005,Z1005⟩,⟨Z1834,(R Z5362 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z6064,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3547,(R (R Z6817 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3821,(R (R Z7171 u64 64) u128 128),(R u8 Z160 8)⟩,⟨Z1327,Z4687,Z1327,Z1327⟩,⟨(R u103 Z2026 103),Z5519,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2774,Z6276,Z2774,Z2774⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4190 u79 79) u84 84),Z7512,(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),Z5148,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2240,Z5663,Z2240,Z2240⟩,⟨Z2942,Z6552,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4327,Z7806,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5273 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z5868,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3206 u128 128),(R (R Z6708 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u24 Z1108 24),Z4490,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1854,(R Z5389 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2576 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,Z6850,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z6858,(R u65 Z19 65)⟩,⟨Z1131,Z4497,Z1131,Z1131⟩,⟨Z1859,(R Z5408 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6118,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3852,Z7181,(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,Z4696,Z1341,Z1341⟩,⟨Z2041,Z5527,Z2041,Z2041⟩,⟨Z2779,(R (R Z6292 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z512,(R Z4199 u79 79),Z7524,Z512⟩,⟨(R u93 Z1488 93),Z5156,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5671,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u124 Z2973 124),Z6562,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z883,Z4334,(R (R Z7822 u64 64) u128 128),Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5281 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5958,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3234 u64 64),Z6720,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R (R Z6900 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1167,Z4536,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5433,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R (R Z6168 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z291,Z3881,Z7251,Z291⟩,⟨Z1369,(R Z5059 u79 79),Z1369,Z1369⟩,⟨Z2067,Z5555,Z2067,Z2067⟩,⟨(R u103 Z2816 103),Z6408,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4231 u79 79),(R (R Z7617 u64 64) u128 128),(R u12 Z573 12)⟩,⟨(R u29 Z1504 29),(R (R Z5206 u79 79) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),Z5712,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3029 124),(R (R Z6598 u64 64) u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z958,Z4374,Z958,Z958⟩,⟨Z1765,(R Z5318 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2497 49),Z5994,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3339,Z6753,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R (R Z6991 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4573,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1956,Z5460,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z6210,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4136,Z7309,(R u8 Z354 8)⟩,⟨Z1409,Z5090,Z1409,Z1409⟩,⟨(R u42 Z2158 42),Z5598,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2841,(R (R Z6448 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4258 u84 84),Z7734,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5229 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2325 109),Z5756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3086 124),Z6630,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u24 Z994 24),Z4415,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1823,(R Z5343 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3467,Z6793,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3782,(R (R Z7106 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),Z4613,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2010 103),Z5499,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2754,Z6254,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4171,Z7373,(R u65 Z447 65)⟩,⟨(R u124 Z1443 124),Z5114,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2222,Z5639,Z2222,Z2222⟩,⟨(R (R Z2890 u88 88) u128 128),Z6533,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4297 u84 84),Z7770,(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5252 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2359 109),Z5807,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6670 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1042,Z4462,Z1042,Z1042⟩,⟨Z1840,(R Z5369 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z6074,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,Z6833,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R (R Z6862 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1143 u88 88),Z4506,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1863,(R Z5414 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6134,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3857,Z7210,(R u65 Z221 65)⟩,⟨Z1349,Z4706,Z1349,Z1349⟩,⟨(R u8 Z2046 8),Z5532,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2783,Z6364,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z519 12),(R Z4206 u79 79),Z7546,(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),Z5179,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5678,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u124 Z2985 124),(R (R Z6567 u64 64) u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z907,Z4351,(R (R Z7847 u64 64) u128 128),Z907⟩,⟨Z1725,(R Z5299 u79 79),Z1725,Z1725⟩,⟨(R (R Z2458 u16 16) u64 64),Z5966,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3259 u128 128),(R (R Z6730 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z6907,(R u1 Z41 1)⟩,⟨(R Z1195 u88 88),Z4546,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1930,Z5441,Z1930,Z1930⟩,⟨(R Z2650 u60 60),Z6182,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3886,(R (R Z7264 u64 64) u128 128),(R Z295 u72 72)⟩,⟨Z1382,(R Z5069 u79 79),Z1382,Z1382⟩,⟨(R Z2082 u72 72),Z5575,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2821 103),Z6418,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4236 u79 79),Z7690,(R u12 Z580 12)⟩,⟨(R u29 Z1508 29),(R Z5210 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2313 109),Z5719,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3033 124),Z6604,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z979,Z4380,Z979,Z979⟩,⟨(R Z1791 u39 39),(R Z5326 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2506 113),Z6001,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,Z6757,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7011,Z88⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4583,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1966,Z5469,Z1966,Z1966⟩,⟨(R u113 Z2714 113),Z6218,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4142,(R (R Z7331 u64 64) u128 128),(R u8 Z360 8)⟩,⟨Z1413,Z5096,Z1413,Z1413⟩,⟨(R u42 Z2162 42),Z5606,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u24 Z2847 24),Z6506,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4266 u84 84),Z7742,(R Z693 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5234 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z5775,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨(R u124 Z3093 124),Z6638,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z998,Z4426,Z998,Z998⟩,⟨Z1827,(R Z5351 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2523 49),Z6034,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3495,Z6803,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R (R Z7136 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),Z4618,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2015 103),Z5508,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2764,Z6264,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z471 12),Z4176,(R (R Z7391 u64 64) u128 128),(R u12 Z471 12)⟩,⟨(R u29 Z1468 29),Z5121,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,Z5646,Z2229,Z2229⟩,⟨(R u49 Z2907 49),Z6540,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4310 u84 84),(R (R Z7781 u64 64) u128 128),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5257 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2382,Z5816,Z2382,Z2382⟩,⟨Z3158,Z6678,Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1077 93),Z4467,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5378 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z6082,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,Z6841,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,Z6872,(R u65 Z27 65)⟩,⟨(R Z1147 u88 88),Z4512,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1867,Z5420,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6146,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3873,Z7221,Z247⟩,⟨Z1355,Z4715,Z1355,Z1355⟩,⟨(R u8 Z2050 8),Z5540,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2787,Z6378,Z2787,Z2787⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4211 u79 79),(R (R Z7565 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),(R (R Z5194 u79 79) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2274 124),Z5696,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2999,Z6573,Z2999,Z2999⟩⟩,⟨⟨(R Z930 u84 84),Z4362,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,(R Z5305 u79 79),Z1735,Z1735⟩,⟨(R u80 Z2468 80),Z5978,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3318,Z6737,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z6911,(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),Z4552,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1940,Z5445,Z1940,Z1940⟩,⟨(R Z2654 u60 60),Z6193,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4123 u79 79),Z7272,(R Z299 u72 72)⟩,⟨Z1394,(R Z5074 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2122 109),Z5582,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,Z6426,Z2828,Z2828⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4246 u79 79),(R (R Z7704 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5217 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2317 109),Z5739,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,Z6612,Z3038,Z3038⟩⟩,⟨⟨(R Z984 u84 84),Z4399,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1808 103),(R Z5330 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2510 113),Z6008,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,Z6765,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,Z7045,(R u1 Z99 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4599,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1972,Z5476,Z1972,Z1972⟩,⟨Z2743,(R (R Z6230 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4147,Z7354,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1418,Z5101,Z1418,Z1418⟩,⟨Z2199,Z5613,Z2199,Z2199⟩,⟨(R u24 Z2859 24),Z6514,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4274 u84 84),Z7748,(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),(R Z5238 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z5781,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6651 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u24 Z1002 24),Z4434,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1831,(R Z5358 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2527 49),Z6050,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3503,Z6811,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R (R Z7157 u64 64) u128 128),Z141⟩,⟨Z1322,Z4676,Z1322,Z1322⟩,⟨(R u103 Z2023 103),Z5515,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2771,Z6270,Z2771,Z2771⟩⟩,⟨⟨Z491,Z4186,Z7495,Z491⟩,⟨(R u29 Z1473 29),Z5133,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,Z5653,Z2237,Z2237⟩,⟨(R u113 Z2933 113),Z6546,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4316,Z7797,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,(R Z5268 u79 79),Z1659,Z1659⟩,⟨(R u45 Z2394 45),Z5859,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3182 u64 64),Z6696,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1096 24),Z4474,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1851,(R Z5385 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z6090,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R (R Z6847 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3672,(R (R Z6882 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u24 Z1154 24),Z4520,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1871,Z5427,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6154,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3877,(R (R Z7247 u64 64) u128 128),Z267⟩,⟨Z1359,Z4730,Z1359,Z1359⟩,⟨(R u103 Z2059 103),Z5547,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2802,Z6386,Z2802,Z2802⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4218 u79 79),Z7602,(R (R Z563 u76 76) u79 79)⟩,⟨Z1500,(R (R Z5199 u79 79) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z5704,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,Z6582,Z3018,Z3018⟩⟩,⟨⟨Z934,Z4368,Z934,Z934⟩,⟨(R Z1760 u106 106),(R Z5312 u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u80 Z2476 80),Z5989,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3328,Z6742,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,Z6954,(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4567,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1948,Z5453,Z1948,Z1948⟩,⟨(R u124 Z2665 124),Z6202,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z308 8),Z4130,(R (R Z7286 u64 64) u128 128),(R u8 Z308 8)⟩,⟨Z1403,(R Z5082 u84 84),Z1403,Z1403⟩,⟨(R u42 Z2151 42),Z5589,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u103 Z2832 103),Z6434,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4251 u79 79),(R (R Z7726 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1532 93),(R Z5222 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),Z5748,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,Z6624,Z3051,Z3051⟩⟩,⟨⟨(R u24 Z990 24),Z4404,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1819,(R Z5338 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,Z6771,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,Z7061,(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4604,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1976,Z5494,Z1976,Z1976⟩,⟨Z2748,Z6244,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z4152,Z7364,(R u65 Z434 65)⟩,⟨(R u12 Z1425 12),Z5109,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2215,Z5621,Z2215,Z2215⟩,⟨Z2878,Z6524,Z2878,Z2878⟩⟩,⟨⟨Z722,(R Z4292 u84 84),(R (R Z7762 u64 64) u128 128),Z722⟩,⟨(R u93 Z1580 93),(R Z5245 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2338 45),Z5788,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6658,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u24 Z1006 24),Z4451,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1835,(R Z5363 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2531 49),Z6066,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3563,Z6829,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3823,Z7175,(R u12 Z161 12)⟩,⟨Z1328,Z4688,Z1328,Z1328⟩,⟨(R u103 Z2027 103),Z5520,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2775,Z6278,Z2775,Z2775⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4192 u79 79) u84 84),Z7515,(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1484 93),Z5151,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z5666,Z2241,Z2241⟩,⟨Z2946,Z6554,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4329,(R (R Z7807 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5275 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5871,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3207 u128 128),(R (R Z6712 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u24 Z1111 24),Z4491,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1855,(R Z5403 u84 84),Z1855,Z1855⟩,⟨(R u49 Z2577 49),Z6102,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,Z6853,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34359 ok34359)
